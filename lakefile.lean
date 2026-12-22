import Lake
open Lake DSL

/-! uniml: unified Lean unikernel (AWS Nitro bare-metal + UEFI/TDX), minimal runtime and proofs,
constant-time cryptography, and confidential GPU/ML stack.

Layering (enforced by `scripts/check-boundaries`):
  Layer 0: `Mini`, `Runtime`, `Proofs`, `Platform`, `Secret`, `SelfTest`, `BigTest`
  Layer 1: `Kernel`, `Demo`, `Relay`, Nitro bare-metal + UEFI/TDX entrypoints & tests
  Layer 2: `Fast` (`Fast.Bytes` only), `Tls`, `Uniml.Crypto`
  Layer 3: `Uniml` (`Uniml.Gpu`, `Uniml.Model`, `Uniml.Text`, `Uniml.Proof`, `Uniml.HwSecond`)
-/

package «uniml»

/-! ## Layer 0: minimal runtime, proofs, platform interface, and constant-time primitives -/

@[default_target]
lean_lib Mini

@[default_target]
lean_lib Runtime

@[default_target]
lean_lib Proofs

@[default_target]
lean_lib Platform

@[default_target]
lean_lib Secret

@[default_target]
lean_lib SelfTest

@[default_target]
lean_lib BigTest

lean_lib MiniStringTest

lean_lib MiniMapTest

@[default_target]
lean_exe «mini-print» where
  root := `MiniPrint

@[default_target]
lean_exe «mini-test» where
  root := `MiniTest

@[default_target]
lean_exe «mini-fuzz» where
  root := `MiniFuzz

/-! ## Hosted C shims for running and type-checking targets as ordinary processes -/

target platformHosted pkg : System.FilePath := do
  let src ← inputTextFile (pkg.dir / "rt" / "hosted" / "platform.c")
  buildO (pkg.buildDir / "rt" / "platform_hosted.o") src
    #["-I", (← getLeanIncludeDir).toString] #["-O2", "-fPIC"] "cc"

target efiHosted pkg : System.FilePath := do
  let src ← inputTextFile (pkg.dir / "rt" / "hosted" / "efi.c")
  buildO (pkg.buildDir / "rt" / "efi_hosted.o") src
    #["-I", (← getLeanIncludeDir).toString] #["-O2", "-fPIC"] "cc"

target machineHosted pkg : System.FilePath := do
  let src ← inputTextFile (pkg.dir / "rt" / "hosted" / "machine.c")
  buildO (pkg.buildDir / "rt" / "hosted" / "machine.o") src
    #["-I", (← getLeanIncludeDir).toString] #["-O2", "-fPIC"] "cc"

target secondHosted pkg : System.FilePath := do
  let src ← inputTextFile (pkg.dir / "rt" / "hosted" / "second.c")
  buildO (pkg.buildDir / "rt" / "second_hosted.o") src
    #["-I", (← getLeanIncludeDir).toString] #["-O2", "-fPIC"] "cc"

target cipherHosted pkg : System.FilePath := do
  let src ← inputTextFile (pkg.dir / "boot" / "cipher.c")
  buildO (pkg.buildDir / "rt" / "cipher_hosted.o") src
    #["-I", (← getLeanIncludeDir).toString] #["-O2", "-fPIC"] "cc"

target secretHosted pkg : System.FilePath := do
  let some printer ← findLeanExe? `«mini-print» | error "no mini-print"
  let printed ← (← printer.fetch).mapM fun exe => do
    let c := pkg.buildDir / "printed" / "secret.c"
    IO.FS.createDirAll (pkg.buildDir / "printed")
    IO.FS.writeFile c (← captureProc { cmd := exe.toString, args := #["secret"] })
    return c
  buildO (pkg.buildDir / "printed" / "secret.o") printed
    #["-I", (← getLeanIncludeDir).toString] #["-O2", "-fPIC"] "cc"

@[default_target]
lean_exe «rt-test» where
  root := `RtTest
  moreLinkObjs := #[platformHosted, secretHosted]

@[default_target]
lean_exe «big-test» where
  root := `BigTestMain
  moreLinkObjs := #[platformHosted]

/-! ## Layer 1: unikernel drivers, networking, demo service, Nitro bare-metal + UEFI/TDX -/

@[default_target]
lean_lib Demo

@[default_target]
lean_lib Kernel

@[default_target]
lean_lib Relay

@[default_target]
lean_exe «demo-sim» where
  root := `DemoSim
  moreLinkObjs := #[platformHosted]

@[default_target]
lean_exe «demo-test» where
  root := `DemoTest

@[default_target]
lean_exe ask where
  root := `Ask

@[default_target]
lean_exe «sim-test» where
  root := `SimTest

@[default_target]
lean_exe mkimage where
  root := `MkImage

@[default_target]
lean_exe «kernel-test» where
  root := `KernelTest

@[default_target]
lean_exe «driver-test» where
  root := `DriverTest
  moreLinkObjs := #[machineHosted]

@[default_target]
lean_exe «vsock-test» where
  root := `VsockTest

@[default_target]
lean_exe «nsm-test» where
  root := `NsmTest

@[default_target]
lean_exe «net-tcp-test» where
  root := `NetTcpTest

@[default_target]
lean_exe «net-route-test» where
  root := `NetRouteTest

@[default_target]
lean_exe «net-dns-test» where
  root := `NetDnsTest

@[default_target]
lean_exe «virtio-probe» where
  root := `ProbeMain
  moreLinkObjs := #[platformHosted]

@[default_target]
lean_exe «silo-os» where
  root := `OsMain
  moreLinkObjs := #[platformHosted]

@[default_target]
lean_exe «tdx-os» where
  root := `TdxMain
  moreLinkObjs := #[platformHosted, efiHosted]

/-! ## Layer 2: fast byte access and TLS cryptography (zero EVM) -/

@[default_target]
lean_lib Fast where
  roots := #[`Fast.Bytes]

@[default_target]
lean_lib Tls

@[default_target]
lean_exe «tls-test» where
  root := `TlsTest
  moreLinkObjs := #[platformHosted, secretHosted]

/-! ## Layer 3: GPU, model, tokenizer, attestation, and crypto executables -/

@[default_target]
lean_lib Uniml

@[default_target]
lean_exe «gpu-boot» where
  root := `GpuBoot
  moreLinkObjs := #[platformHosted, efiHosted, secondHosted, cipherHosted, secretHosted]

@[default_target]
lean_exe «firmware-check» where
  root := `FirmwareCheck
  moreLinkObjs := #[platformHosted, efiHosted, secondHosted, cipherHosted]

@[default_target]
lean_exe «gpu-probe» where
  root := `GpuProbe
  moreLinkObjs := #[platformHosted, efiHosted, secondHosted]

@[default_target]
lean_exe «model-check» where
  root := `ModelCheck
  moreLinkObjs := #[cipherHosted, secretHosted]

@[default_target]
lean_exe «crypto-check» where
  root := `CryptoCheck
  moreLinkObjs := #[platformHosted, efiHosted, secondHosted, cipherHosted]

@[default_target]
lean_exe «crypto-check-efi» where
  root := `CryptoCheckEfi
  moreLinkObjs := #[platformHosted, efiHosted, secondHosted, cipherHosted, secretHosted]
