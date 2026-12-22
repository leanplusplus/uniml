import Kernel.Efi
import Kernel.Hw
import Kernel.Quote

/-! # Evidence of which program said something

A service in a trust domain can have 64 bytes of its choosing put in a report (`Efi.report`), beside
the measurements of the firmware and the image that started it. What those bytes mean is the service's
to say: a hash of an answer, a key, a challenge and a count. Whoever checks the evidence learns that a
machine with those measurements chose those bytes, and nothing about the connection the evidence came
over, which anyone on the way can have carried.

A report can be checked only on the machine that made it, so the host is asked to have it made into a
quote (`Kernel/Quote.lean`), which can be checked anywhere. A cloud's host does that. Under QEMU the
host does it only if it was started with a quoting service to go to, and where it will not the report
itself is the evidence: whoever runs that host can have it quoted.

Asking the host takes memory the host can see, taken once, and a wait of up to five seconds in which
the machine does nothing else; `Witness` is what is kept between one asking and the next. -/

namespace Kernel

inductive Evidence where
  /-- A quote of a report of the bytes: for anyone to check, anywhere. -/
  | quote (bytes : ByteArray)
  /-- The report alone, 1,024 bytes, and why the host made no quote of it. -/
  | report (bytes : ByteArray) (why : String)
  /-- Nothing, and why: this is no trust domain, or the bytes were not 64. -/
  | nothing (why : String)

private def hex (b : ByteArray) : String :=
  b.foldl (fun s x => s ++ String.ofList [Nat.digitChar (x.toNat / 16), Nat.digitChar (x.toNat % 16)]) ""

/-- The evidence as one line of text without its end, for a service that answers in lines: `quote` or
`report` and the bytes in hexadecimal, or `no evidence:` and why. -/
def Evidence.line : Evidence → String
  | .quote bytes => s!"quote {hex bytes}"
  | .report bytes _ => s!"report {hex bytes}"
  | .nothing why => s!"no evidence: {why}"

/-- What a machine keeps between one request for evidence and the next. -/
structure Witness where
  /-- The memory the host is asked through: none until the first asking. -/
  room : UInt64 := 0
  /-- The host took a request and never finished it. That memory is then the host's to write whenever
  it likes, so the host is not asked again and reports are all there is. -/
  lost : Bool := false

/-- Evidence that this machine chose `data`, which must be 64 bytes. -/
def Witness.evidence (w : Witness) (data : ByteArray) : IO (Witness × Evidence) := do
  if data.size != 64 then return (w, .nothing "evidence is of exactly 64 bytes")
  let report ← try Efi.report data catch _ => pure .empty
  if report.size != 1024 then return (w, .nothing "this machine is not a trust domain")
  if w.lost then return (w, .report report "the host never finished an earlier request")
  let room ← if w.room != 0 then pure w.room else Hw.alloc Quote.room
  let w := { w with room }
  let clock : BaseIO UInt64 := do
    match ← Efi.millis.toBaseIO with
    | .ok t => pure t
    | .error _ => pure 0
  match ← Quote.ask room report clock with
  | .quote bytes => return (w, .quote bytes)
  | .refused why => return (w, .report report why)
  | .lost => return ({ w with lost := true }, .report report "the host took the request and did not finish it")

end Kernel
