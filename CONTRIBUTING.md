# Working on uniml

The rules are silo-os's (`CONTRIBUTING.md` in the cluck repository). The ones that matter most here:

- **All logic is Lean.** C exists only underneath it (`boot/`, `rt/`) and never interprets bytes that
  came from outside the guest. The card's answers are bytes from outside the guest.
- **One exception: programs that run on the card.** They are compiled by Mesa's compiler on a build
  machine and kept in the image as numbers (`Uniml/Gpu/Programs.lean`), with the source of each
  beside it, the Mesa commit, and the script that produced the file. Nobody edits that file by hand.
  A program for the card is arithmetic over arrays; anything that decides what the guest does stays
  in Lean. `THREAT_MODEL.md` says what trusting them means.
- **A second exception: two loops of a cipher.** `boot/cipher.c` lays an AES key stream over bytes
  and takes a tag's running value through bytes, with the processor's instructions for both. It
  decides nothing: keys, counters, what is hashed and whether a tag is right are Lean's
  (`Uniml/Crypto/Quick.lean`). The same mode in Lean alone stays (`Uniml/Crypto/Gcm.lean`), and
  `crypto-check` holds the two to each other. Nothing else of the kind goes into C without its
  case made the same way.
- **No Linux, no C library, nobody else's library for parsing or cryptography in the image.** A new
  dependency in the image needs its case made in `THREAT_MODEL.md`.
- **`THREAT_MODEL.md` changes with the code**, in the same commit.
- **Status goes in `TODO.md`**, with the date, the hardware and the numbers. The README says what the
  project is, not how far it has got.
- **Say what was not run.** A result is a command, a machine and an output. A guess is marked as one.
- **Secrets never pass through `Nat` or `Int`.** Their arithmetic takes time that depends on the value.
- Small commits, messages a cold reader can follow, no rewriting of pushed history. Check the exit
  status of `lake build`.

One exception is expected and is not yet in use: programs that run on the card cannot be Lean. When the
first one arrives it comes with the compiler's exact version, the command that produced it and a way to
reproduce the bytes, and this file and `THREAT_MODEL.md` say so.

Code ported from other projects keeps their licence notices. The open Linux driver for these cards
(nouveau) is MIT-licensed and is the reference for starting the card's firmware.
