import Tls.Sha256

/-!
SHA-256, for hashing a model's weights as they arrive.

It is silo-os's own (`evm/Tls/Sha256.lean` in the cluck repository at the commit `lakefile.lean`
names), built where it lies as the `Tls` library in `lakefile.lean` says, and given this project's
name here. `model-check` holds it to the standard's examples.
-/

namespace Uniml.Sha256

export Tls.Sha256 (State rotr compress blocks padded run start word hash)

end Uniml.Sha256
