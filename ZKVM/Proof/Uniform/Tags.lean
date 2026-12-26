import ZKVM.Proof.Uniform.Distinct

/-!
The finite sample space for a production run following the chooser.
The first tape is the remaining oracle randomness. The second is
the producer's tape. Their lengths need not agree.
-/
namespace Uxn.ZK.Proof.Uniform
open Proximity View

abbrev Tapes (u v : Nat) := VectorBits u × VectorBits v

def oracle (t : RO.History) {u v : Nat} (x : Tapes u v) : Oracle := ⟨tape x.1,t⟩

end Uxn.ZK.Proof.Uniform
