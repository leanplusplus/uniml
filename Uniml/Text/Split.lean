/-
Text cut into the pieces a GPT-2 style tokenizer joins byte pairs within.

Qwen's tokenizer first composes its text (Unicode NFC), then cuts it with this pattern, trying the
alternatives in order at each place:

    (?i:'s|'t|'re|'ve|'m|'ll|'d) | [^\r\n\p{L}\p{N}]?\p{L}+ | \p{N} | ?[^\s\p{L}\p{N}]+[\r\n]*
      | \s*[\r\n]+ | \s+(?!\S) | \s+

`piece` is that pattern written out by hand: there is no regular expression engine here. Composing is
not done either. `composed` says whether a text is already composed, by the standard's quick check,
and text that is not is refused by the caller, so that what is tokenized is never something other
than what a reference tokenizer would have seen.
-/
import Uniml.Text.Classes

namespace Uniml.Text

/-- Whether `c` is in one of `ranges`, which rise. -/
def within (ranges : Array (UInt32 × UInt32)) (c : UInt32) : Bool := Id.run do
  let mut low := 0
  let mut high := ranges.size
  for _ in [0:32] do
    if low ≥ high then break
    let middle := (low + high) / 2
    let (first, last) := ranges[middle]!
    if c < first then high := middle
    else if c > last then low := middle + 1
    else return true
  return false

def isLetter (c : UInt32) : Bool := within Classes.letters c
def isNumber (c : UInt32) : Bool := within Classes.numbers c

/-- Unicode's white space. -/
def isSpace (c : UInt32) : Bool :=
  (c ≥ 0x09 && c ≤ 0x0d) || c == 0x20 || c == 0x85 || c == 0xa0 || c == 0x1680 ||
  (c ≥ 0x2000 && c ≤ 0x200a) || c == 0x2028 || c == 0x2029 || c == 0x202f || c == 0x205f || c == 0x3000

def isBreak (c : UInt32) : Bool := c == 0x0a || c == 0x0d

/-- Neither space, letter nor number. -/
def isOther (c : UInt32) : Bool := !isSpace c && !isLetter c && !isNumber c

/-- The combining class of `c`: 0 for all but marks. -/
def combining (c : UInt32) : UInt8 := Id.run do
  let ranges := Classes.combining
  let mut low := 0
  let mut high := ranges.size
  for _ in [0:32] do
    if low ≥ high then break
    let middle := (low + high) / 2
    let (first, last, value) := ranges[middle]!
    if c < first then high := middle
    else if c > last then low := middle + 1
    else return value
  return 0

/-- The code points of `bytes` read as UTF-8, and where each starts, with the length of `bytes` last.
Nothing for bytes that are not UTF-8 in its shortest form. -/
def points (bytes : ByteArray) : Option (Array UInt32 × Array Nat) := Id.run do
  let mut found : Array UInt32 := Array.mkEmpty bytes.size
  let mut starts : Array Nat := Array.mkEmpty (bytes.size + 1)
  let mut i := 0
  for _ in [0:bytes.size] do
    if i ≥ bytes.size then break
    let b := bytes[i]!.toUInt32
    let (more, least, first) : Nat × UInt32 × UInt32 :=
      if b < 0x80 then (0, 0, b)
      else if b &&& 0xe0 == 0xc0 then (1, 0x80, b &&& 0x1f)
      else if b &&& 0xf0 == 0xe0 then (2, 0x800, b &&& 0x0f)
      else if b &&& 0xf8 == 0xf0 then (3, 0x10000, b &&& 0x07)
      else (4, 0, 0)
    if more == 4 || i + more ≥ bytes.size then return none
    let mut c := first
    for k in [1:more + 1] do
      let next := bytes[i + k]!.toUInt32
      if next &&& 0xc0 != 0x80 then return none
      c := (c <<< 6) ||| (next &&& 0x3f)
    if c < least || c > 0x10ffff || (c ≥ 0xd800 && c ≤ 0xdfff) then return none
    found := found.push c
    starts := starts.push i
    i := i + more + 1
  return some (found, starts.push bytes.size)

/-- Whether these code points are composed text (NFC), by the standard's quick check: every one may
stand as it is, and marks are in the order of their classes. False for some text that is composed;
never true for text that is not. -/
def composed (text : Array UInt32) : Bool := Id.run do
  let mut last : UInt8 := 0
  for c in text do
    if c ≥ 0x300 then
      if within Classes.uncomposed c then return false
      let now := combining c
      if now != 0 && last > now then return false
      last := now
    else last := 0
  return true

/-- A letter of a contraction, whichever case it is written in. -/
def folded (c : UInt32) : UInt32 :=
  if c ≥ 0x41 && c ≤ 0x5a then c + 0x20 else if c == 0x17f then 0x73 else c

/-- Where the run of code points from `i` that satisfy `p` ends. -/
def run (text : Array UInt32) (p : UInt32 → Bool) (i : Nat) : Nat := Id.run do
  let mut j := i
  for _ in [i:text.size] do
    if j < text.size && p text[j]! then j := j + 1 else break
  return j

/-- Where the piece that starts at `i` ends: the pattern above, at one place. `i` is within the text,
and what is returned is beyond `i`. -/
def piece (text : Array UInt32) (i : Nat) : Nat := Id.run do
  let n := text.size
  let c := text[i]!
  let at_ (j : Nat) : UInt32 := if j < n then folded text[j]! else 0
  -- 's 't 're 've 'm 'll 'd
  if c == 0x27 then
    let d := at_ (i + 1)
    if d == 0x73 || d == 0x74 then return i + 2
    if (d == 0x72 || d == 0x76) && at_ (i + 2) == 0x65 then return i + 3
    if d == 0x6d then return i + 2
    if d == 0x6c && at_ (i + 2) == 0x6c then return i + 3
    if d == 0x64 then return i + 2
  -- Letters, with at most one thing before them that is neither letter, number nor line break.
  if isLetter c then return run text isLetter i
  if !isBreak c && !isNumber c && i + 1 < n && isLetter text[i + 1]! then return run text isLetter (i + 1)
  -- One number.
  if isNumber c then return i + 1
  -- Things that are none of space, letter, number, after at most one space, with line breaks after.
  let from_ := if c == 0x20 then i + 1 else i
  if from_ < n && isOther text[from_]! then return run text isBreak (run text isOther from_)
  -- Space from here on. Up to its last line break, if it has one.
  let end_ := run text isSpace i
  let mut last := n
  for j in [i:end_] do
    if isBreak text[j]! then last := j
  if last < n then return last + 1
  -- All of it at the end of the text; all but the last when more follows and there is more than one.
  if end_ == n || end_ - i < 2 then return end_
  return end_ - 1

/-- The text cut into pieces: where each starts, and the length of the text last. -/
def pieces (text : Array UInt32) : Array Nat := Id.run do
  let mut cuts : Array Nat := #[]
  let mut i := 0
  for _ in [0:text.size] do
    if i ≥ text.size then break
    cuts := cuts.push i
    i := max (piece text i) (i + 1)
  return cuts.push text.size

end Uniml.Text
