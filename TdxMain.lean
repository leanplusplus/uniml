import Demo
import SelfTest
import Kernel.Net.Serve

/-! The TDX demo takes framed requests on TCP and echoes UDP datagrams on the
same port. Each TCP connection has its own incremental frame decoder. The
machine around it, from the card to the connection, is `Kernel/Net/Serve.lean`. -/

open Kernel Kernel.Net Demo

private def servicePort : UInt16 := 5005

private def perform (request : ByteArray) : IO ByteArray := do
  if request[0]? == some 5 then
    let data := body request
    if data.size != 64 then return refusal .malformed
    let result ← Efi.report data
    return if result.size == 1024 then ok 5 result else refusal .unavailable
  match decide request with
  | .reply payload => return payload
  | .selfTest => return ok cmdSelfTest SelfTest.digest
  | .random count =>
    try return ok cmdRandom (← Platform.random count.toUSize)
    catch _ => return refusal .unavailable
  | .attest _ => return refusal .unavailable

/-- The demo service: it keeps nothing, and each connection has the frames it has sent part of. A
connection that stops sending frames, or asks for more at once than the TCP will hold, is hung up on. -/
private def demo : Service Unit Wire.Decoder where
  fresh := {}
  receive _ decoder bytes := do
    match decoder.feed bytes with
    | .error _ => return ((), none, ByteArray.empty)
    | .ok (decoder, requests) =>
      let mut replies := ByteArray.empty
      for request in requests do
        let payload ← perform request
        if replies.size + payload.size + 4 > Tcp.maxQueued then return ((), none, ByteArray.empty)
        replies := replies ++ Wire.frame payload
      return ((), some decoder, replies)

def main : IO UInt32 := serve servicePort demo () (datagrams := some fun bytes => pure (some bytes))
