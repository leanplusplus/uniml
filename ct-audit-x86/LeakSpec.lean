import Init.Data.CT

namespace SiloCtLeak

@[secret]
structure SecretKey4 where
  a0 : UInt64
  a1 : UInt64
  a2 : UInt64
  a3 : UInt64

set_option compiler.ignoreBorrowAnnotation true in
@[extern "silo_ct_same_leak", secret]
opaque siloCtSameLeak (a b : @& SecretKey4) : @pub UInt64

end SiloCtLeak
