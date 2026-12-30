import ZKVM.Transparent

/-! The UXN zkVM implements the adaptive programmable-oracle specification
in `ZKVM.ZK`. The proofs of `Transparent.Expanded.impl` use an ideal oracle.
The CLI instantiates it with SHAKE256. `Transparent.Tiles.issue_eq` and
`Transparent.Expanded.accepted` relate its prover and receipt verifier to
the same system. -/

namespace Uxn.ZK
export Transparent.Expanded (system impl)
end Uxn.ZK
