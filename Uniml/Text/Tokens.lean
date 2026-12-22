/-
Text to token ids and back, for a byte-level tokenizer that joins pairs (BPE), as Qwen's is.

The vocabulary and the list of pairs that join are not in the image. They come as one flat file, made
by `scripts/pack-tokenizer` (which describes the layout) from the model's `tokenizer.json`. The guest
hashes the file as it does the weights. Every number used from it is checked against the file's size
here, and a file that does not hold together is refused.
-/
import Uniml.Text.Split

namespace Uniml.Text

/-- The 32-bit number at `at_`, least significant byte first; 0 past the end. -/
@[inline] def word (b : ByteArray) (at_ : Nat) : UInt32 :=
  if at_ + 3 < b.size then
    b[at_]!.toUInt32 ||| (b[at_ + 1]!.toUInt32 <<< 8) ||| (b[at_ + 2]!.toUInt32 <<< 16) ||| (b[at_ + 3]!.toUInt32 <<< 24)
  else 0

structure Tokens where
  file : ByteArray
  /-- How many ids there are; ids below `plain` are made by joining, the rest are found whole. -/
  count : Nat
  plain : Nat
  joins : Nat
  /-- Where in the file the ids' bytes start, and how many bytes there are. -/
  bytesAt : Nat
  bytesSize : Nat
  joinsAt : Nat
  /-- The ids that are found whole in text, with their bytes, longest first. -/
  whole : Array (ByteArray × UInt32)

namespace Tokens

def offsetsAt : Nat := 24 + 4 * 256

/-- The bytes of an id; none for an id there is not. -/
def bytes (t : Tokens) (id : UInt32) : ByteArray :=
  if id.toNat ≥ t.count then ByteArray.empty else
    let first := (word t.file (offsetsAt + 4 * id.toNat)).toNat
    let last := (word t.file (offsetsAt + 4 * id.toNat + 4)).toNat
    if first ≤ last && last ≤ t.bytesSize then t.file.extract (t.bytesAt + first) (t.bytesAt + last) else ByteArray.empty

/-- Takes the file apart, or says what is wrong with it. -/
def read (file : ByteArray) : Except String Tokens := do
  if file.size < offsetsAt + 4 || file.extract 0 8 != "UNIMLTOK".toUTF8 then throw "not a packed tokenizer"
  if word file 8 != 1 then throw "a packed tokenizer of a version this does not read"
  let count := (word file 12).toNat
  let plain := (word file 16).toNat
  let joins := (word file 20).toNat
  if plain > count || count > 1 <<< 24 || joins > 1 <<< 24 then throw "a packed tokenizer with counts that cannot be"
  let bytesAt := offsetsAt + 4 * (count + 1)
  if bytesAt > file.size then throw "a packed tokenizer cut short"
  let bytesSize := (word file (bytesAt - 4)).toNat
  let joinsAt := (bytesAt + bytesSize + 3) / 4 * 4
  if joinsAt + 16 * joins > file.size then throw "a packed tokenizer cut short"
  let t : Tokens := { file, count, plain, joins, bytesAt, bytesSize, joinsAt, whole := #[] }
  for b in [0:256] do
    if (word file (24 + 4 * b)).toNat ≥ plain then throw "a packed tokenizer with a byte that has no id"
  let mut whole : Array (ByteArray × UInt32) := #[]
  for id in [plain:count] do
    let content := t.bytes id.toUInt32
    if content.isEmpty then throw "a packed tokenizer with an id that has no bytes"
    whole := whole.push (content, id.toUInt32)
  return { t with whole := whole.qsort fun a b => a.1.size > b.1.size }

/-- The id of one byte. -/
@[inline] def single (t : Tokens) (b : UInt8) : UInt32 := word t.file (24 + 4 * b.toNat)

/-- If the pair of ids joins: how early in the list of joins it stands, and the id it makes. -/
def join (t : Tokens) (left right : UInt32) : Option (UInt32 × UInt32) := Id.run do
  let mut low := 0
  let mut high := t.joins
  for _ in [0:32] do
    if low ≥ high then break
    let middle := (low + high) / 2
    let at_ := t.joinsAt + 16 * middle
    let l := word t.file at_
    let r := word t.file (at_ + 4)
    if left < l || (left == l && right < r) then high := middle
    else if left > l || right > r then low := middle + 1
    else
      let made := word t.file (at_ + 12)
      return if made.toNat < t.plain then some (word t.file (at_ + 8), made) else none
  return none

/-- One piece of text, as the ids of its bytes, joined: the pair that stands earliest in the list is
joined wherever it occurs, and again, until no pair in the piece joins. -/
def joined (t : Tokens) (ids : Array UInt32) : Array UInt32 := Id.run do
  let mut ids := ids
  for _ in [0:ids.size] do
    if ids.size < 2 then break
    let mut best : Option (UInt32 × UInt32 × UInt32 × UInt32) := none
    for i in [0:ids.size - 1] do
      match t.join ids[i]! ids[i + 1]! with
      | some (rank, made) =>
        let better : Bool := match best with
          | some (r, _, _, _) => rank < r
          | none => true
        if better then best := some (rank, ids[i]!, ids[i + 1]!, made)
      | none => pure ()
    let some (_, left, right, made) := best | break
    let mut next : Array UInt32 := Array.mkEmpty ids.size
    let mut i := 0
    for _ in [0:ids.size] do
      if i ≥ ids.size then break
      if i + 1 < ids.size && ids[i]! == left && ids[i + 1]! == right then
        next := next.push made
        i := i + 2
      else
        next := next.push ids[i]!
        i := i + 1
    ids := next
  return ids

/-- Plain text to ids: no id that is found whole is looked for. Refused: bytes that are not UTF-8,
and text that is not composed (NFC), since composing is not done here. -/
def plainIds (t : Tokens) (text : ByteArray) (out : Array UInt32 := #[]) : Except String (Array UInt32) := do
  if text.isEmpty then return out
  let some (found, starts) := points text | throw "text that is not UTF-8"
  if !composed found then throw "text that is not in composed form (NFC); it is not composed here"
  let cuts := pieces found
  let mut out := out
  for k in [0:cuts.size - 1] do
    let first := starts[cuts[k]!]!
    let last := starts[cuts[k + 1]!]!
    let mut ids : Array UInt32 := Array.mkEmpty (last - first)
    for i in [first:last] do ids := ids.push (t.single text[i]!)
    out := out ++ t.joined ids
  return out

/-- The id found whole at `i` of `text`, and its length: the longest that fits. -/
def wholeAt (t : Tokens) (text : ByteArray) (i : Nat) : Option (UInt32 × Nat) := Id.run do
  for (content, id) in t.whole do
    if i + content.size ≤ text.size && content[0]! == text[i]! then
      let mut same := true
      for k in [1:content.size] do
        if content[k]! != text[i + k]! then
          same := false
          break
      if same then return some (id, content.size)
  return none

/-- Text to ids, with the ids that are found whole (a model's control words) looked for first, as a
reference tokenizer does. Not for text from someone who should not be able to write control words:
that goes through `plainIds`. -/
def ids (t : Tokens) (text : ByteArray) : Except String (Array UInt32) := do
  let mut out : Array UInt32 := #[]
  let mut start := 0
  let mut i := 0
  for _ in [0:text.size] do
    if i ≥ text.size then break
    match t.wholeAt text i with
    | some (id, length) =>
      out ← t.plainIds (text.extract start i) out
      out := out.push id
      i := i + length
      start := i
    | none => i := i + 1
  t.plainIds (text.extract start text.size) out

/-- Ids to the bytes they stand for. -/
def text (t : Tokens) (ids : Array UInt32) : ByteArray :=
  ids.foldl (fun out id => out ++ t.bytes id) ByteArray.empty

end Tokens

end Uniml.Text
