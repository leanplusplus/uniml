import Kernel.Service
import Kernel.Efi
import Kernel.Net.Tcp
import Kernel.Net.Fragment
import Kernel.Net.Wire
import Platform

/-! # A machine in a trust domain that serves

What every service does the same way on the TDX target: take frames from the card, hand them to the network
above it, and hand each TCP connection's bytes to the service as they arrive. It is `Kernel/Server.lean`'s
counterpart for a machine reached over Ethernet, and takes the same `Kernel.Service`: a function from bytes
to bytes that never sees a frame, a segment or an address.

The machine has one address, the one `Internet.Config` gives it, and listens on one port. Datagrams to that
port go to a second function if the service has one.

The card is this program's own to drive if it is one it knows (`Kernel/Net/Wire.lean`: the virtio card QEMU
gives a guest, and the card of Google's machines), and the firmware's otherwise. One image then serves under
QEMU and on Compute Engine, where the firmware has no driver for the card at all. -/

namespace Kernel.Net

/-- What answers a datagram sent to the service's port: the bytes to send back to where it came from, or
nothing. -/
abbrev Datagrams := ByteArray → IO (Option ByteArray)

/-- Everything the machine has while it serves. -/
private structure Served (σ κ : Type) where
  state : σ
  tcp : Tcp.Endpoint
  fragments : Fragment.Cache := {}
  nextIpId : UInt32 := 0
  clients : Array (Tcp.Key × κ) := #[]
  /-- Frames to be sent, gathered until the loop next hands them to the card. -/
  out : Array ByteArray := #[]
  /-- Whether at least one client requested cooperative streaming steps. -/
  hasPending : Bool := false

private def Served.send {σ κ : Type} (s : Served σ κ) (frame : ByteArray) : Served σ κ :=
  { s with out := s.out.push frame }

private def Served.without {σ κ : Type} (s : Served σ κ) (key : Tcp.Key) : Served σ κ :=
  { s with clients := s.clients.filter (·.1 != key) }

/-- Deals with everything in `events`, including whatever dealing with it stirs up. -/
private partial def settle {σ κ : Type} (cfg : Internet.Config) (now : Nat) (service : Service σ κ)
    (s : Served σ κ) (events : List Tcp.Event) : IO (Served σ κ) := do
  let ev :: rest := events | return s
  match ev with
  | .emit peer segment =>
    let s := if let some frame := Internet.tcpFrame cfg peer segment then s.send frame else s
    settle cfg now service s rest
  | .opened key =>
    settle cfg now service { s with clients := s.clients.push (key, service.fresh) } rest
  | .closed key => settle cfg now service (s.without key) rest
  | .finished key =>
    -- Keep a half-closed connection open while cooperative streaming output is still active.
    match s.clients.find? (·.1 == key) with
    | some (_, conn) =>
      if service.active conn then
        settle cfg now service { s with hasPending := true } rest
      else
        let (tcp, more) := s.tcp.close now key
        settle cfg now service { (s.without key) with tcp } (rest ++ more.toList)
    | none =>
      let (tcp, more) := s.tcp.close now key
      settle cfg now service { (s.without key) with tcp } (rest ++ more.toList)
  | .data key bytes =>
    let some (_, connection) := s.clients.find? (·.1 == key) | settle cfg now service s rest
    let (state, connection, reply) ← service.receive s.state connection bytes
    -- An answer longer than the TCP will hold for one connection ends the connection there, with a reset.
    let (tcp, sent) := if reply.isEmpty then (s.tcp, #[]) else s.tcp.send now key reply
    let s := { s with state, tcp }
    match connection with
    | some connection =>
      let clients := s.clients.map fun c => if c.1 == key then (key, connection) else c
      let hasPending := s.hasPending || service.active connection
      settle cfg now service { s with clients, hasPending } (rest ++ sent.toList)
    | none =>
      -- The service wants no more of this connection; the others carry on.
      let (tcp, more) := s.tcp.close now key
      settle cfg now service { (s.without key) with tcp } (rest ++ sent.toList ++ more.toList)

/-- Drives at most one cooperative streaming step on the first active client (when `s.hasPending`). -/
private def runStep {σ κ : Type} (cfg : Internet.Config) (now : Nat) (service : Service σ κ)
    (s : Served σ κ) : IO (Served σ κ) := do
  if !s.hasPending then return s
  let rec go (before : Array (Tcp.Key × κ)) (rest : List (Tcp.Key × κ)) (state : σ) :
      IO (Served σ κ) := do
    match rest with
    | [] => return { s with state, hasPending := false }
    | (key, conn) :: tail =>
      let (state', conn', reply, more) ← service.step state conn
      match reply.isEmpty, more, conn' with
      | true, false, some c =>
        go (before.push (key, c)) tail state'
      | _, _, _ =>
        let (tcp, sent) := if reply.isEmpty then (s.tcp, #[]) else s.tcp.send now key reply
        let base := { s with state := state', tcp, hasPending := more || !tail.isEmpty }
        match conn' with
        | some c =>
          let clients := before ++ #[(key, c)] ++ tail.toArray
          settle cfg now service { base with clients } sent.toList
        | none =>
          let (tcp2, closed) := tcp.close now key
          let clients := before ++ tail.toArray
          settle cfg now service { base with tcp := tcp2, clients } (sent.toList ++ closed.toList)
  go #[] s.clients.toList s.state
/-- Four bytes from the platform's random source as one word, for where a new connection's numbering
starts. -/
private def freshWord : IO UInt32 := do
  let b ← Platform.random 4
  return (b.get! 0).toUInt32 <<< 24 ||| (b.get! 1).toUInt32 <<< 16 ||| (b.get! 2).toUInt32 <<< 8 ||| (b.get! 3).toUInt32

private def input {σ κ : Type} (cfg : Internet.Config) (now : Nat) (port : UInt16) (service : Service σ κ)
    (datagrams : Option Datagrams) (s : Served σ κ) (frame : ByteArray) : IO (Served σ κ) := do
  let (fragments, event) := s.fragments.receive now cfg frame
  let s := { s with fragments }
  match event with
  | some (.transmit answer) => return s.send answer
  | some (.fragmentReply peer proto body) =>
    let s := (Fragment.ipFrames cfg peer proto body s.nextIpId).foldl Served.send s
    return { s with nextIpId := s.nextIpId + 1 }
  | some (.udp peer src dst bytes) =>
    if dst == port then
      let some answer := datagrams | return s
      let some bytes ← answer bytes | return s
      if let some frame := Internet.udpFrame cfg peer dst src bytes then return s.send frame
      let s := (Fragment.udpFrames cfg peer dst src bytes s.nextIpId).foldl Served.send s
      return { s with nextIpId := s.nextIpId + 1 }
  | some (.tcp peer segment) =>
    -- Only a new SYN needs an initial sequence number. Dropped traffic and
    -- bulk data must not consume hardware entropy.
    let iss ← if segment.size ≥ 20 && segment[13]! &&& 0x12 == 2 then do
      try pure (some (← freshWord))
      catch _ => pure none
    else pure (some 0)
    let some iss := iss | return s
    let (tcp, events) := s.tcp.receive now iss peer segment
    return ← settle cfg now service { s with tcp } events.toList
  | _ => pure ()
  return s

/-- Frames sent, by this program's driver if it has the card and by the firmware's otherwise. -/
private def transmit (card : Option Wire.Own) (frames : Array ByteArray) : IO (Option Wire.Own) := do
  if frames.isEmpty then return card
  match card with
  | some own => return some (← Wire.sendAll own frames)
  | none =>
    for frame in frames do Efi.send frame
    return none

/-- `quiet` counts the turns in a row with nothing from the card, and `asked` is when the card was last
asked whether it had started over. -/
private partial def loop {σ κ : Type} (cfg : Internet.Config) (port : UInt16) (service : Service σ κ)
    (datagrams : Option Datagrams) (card : Option Wire.Own) (s : Served σ κ) (lastTick quiet asked : Nat) :
    IO UInt32 := do
  let now := (← Efi.millis).toNat
  let (card, frame) ← match card with
    | some own => do
      let (own, frame) ← Wire.receive own
      pure (some own, frame)
    | none => do pure (none, ← Efi.receive)
  let s ← if frame.isEmpty then pure s else input cfg now port service datagrams s frame
  let (s, lastTick) ← if now ≥ lastTick + 20 then do
    let (tcp, events) := s.tcp.tick now
    pure (← settle cfg now service { s with tcp, fragments := s.fragments.expire now } events.toList, now)
  else pure (s, lastTick)
  let s ← if frame.isEmpty && s.hasPending then runStep cfg now service s else pure s
  let card ← transmit card s.out
  let s := { s with out := #[] }
  -- Google's card can start over by itself, and has to be brought up again when it has. Asking costs a
  -- question to the host, so it is asked once a second, and after it was brought up not for ten.
  let (card, asked) ← match card with
    | some own =>
      if now < asked + 1000 then pure (some own, asked) else do
        let (own, said) ← Wire.mend own
        if said == "" then pure (some own, now) else do
          Platform.write s!"silo: {said}\n".toUTF8
          pure (some own, now + 9000)
    | none => pure (none, asked)
  -- With nothing from the network the firmware is asked for a millisecond of sleep; but not, when this
  -- program drives the card itself, until nothing has come some twenty thousand times running, since
  -- the frames of one request come moments apart and a millisecond slept between two of them is long.
  if !frame.isEmpty || s.hasPending then loop cfg port service datagrams card s lastTick 0 asked
  else if card.isSome && quiet < 20000 then
    Hw.pause
    loop cfg port service datagrams card s lastTick (quiet + 1) asked
  else
    Efi.idle
    loop cfg port service datagrams card s lastTick quiet asked

private def serveReady {σ κ : Type} (port : UInt16) (service : Service σ κ) (state : σ)
    (datagrams : Option Datagrams) (card : Option Wire.Own) (mac : ByteArray) (mss : UInt16) : IO UInt32 := do
  if mac.size != 6 then
    Platform.write "silo: no network: no card this program drives, and none the firmware does\n".toUTF8
    return 2
  let cfg : Internet.Config := { mac }
  let tcp : Tcp.Endpoint := { listenPort := port, mss }
  -- Announce the static IPv4 address at link-up (RFC 5227). Routers can
  -- deliver an inbound connection immediately, before the first ARP lookup.
  let announce := match Internet.solicit cfg cfg.ipv4 with
    | some announcement => #[announcement]
    | none => #[]
  let card ← transmit card announce
  match datagrams with
  | some _ =>
    Platform.write s!"silo: Ethernet ready, serving TCP and UDP {port}\n".toUTF8
    loop cfg port service datagrams card { state, tcp } 0 0 0
  | none =>
    Platform.write s!"silo: Ethernet ready, serving TCP {port}\n".toUTF8
    loop cfg port service none card { state, tcp } 0 0 0

/-- Brings the network up and serves `service` on TCP port `port` for as long as the machine runs. `state`
is what the service starts with. With `datagrams`, UDP to the same port is answered too. Returns only if
the machine has no card to serve on, with the status to stop with. -/
def serve {σ κ : Type} (port : UInt16) (service : Service σ κ) (state : σ)
    (datagrams : Option Datagrams := none) : IO UInt32 := do
  -- The card is this program's own to drive if it is one it knows; the firmware's driver otherwise.
  let (card, said) ← Wire.start
  match card with
  | some own =>
    Platform.write s!"silo: the network card is driven from here: {said}\n".toUTF8
    let mac := Wire.mac own
    let mss := (Wire.around own).mss
    serveReady port service state datagrams (some own) mac mss
  | none =>
    if said != "" then Platform.write s!"silo: the network card could not be brought up: {said}\n".toUTF8
    let mac ← Efi.mac
    serveReady port service state datagrams none mac 1460

end Kernel.Net
