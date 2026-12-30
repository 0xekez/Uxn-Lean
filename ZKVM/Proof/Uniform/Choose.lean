import ZKVM.Proof.Uniform.Total

/-!
Deferred decisions for two experiments with a shared adaptive
chooser. The continuation needs to be bounded only on messages
and tables the chooser can actually produce. The remaining tape
is counted independently at its exact residual length.
-/
namespace Uxn.ZK.Proof.Uniform
open RO

def Distance (n c u : Nat) (t : History) (f g : Oracle → Nat) :=
  Gap n (2^u*c) (tally u fun r => f ⟨r,t⟩) (tally u fun r => g ⟨r,t⟩)

variable {A : Type} {n c u q k : Nat} {f : Read A} {t : History}

def play (f : Read A) (x : A → Oracle → Nat) (g : Oracle) :=
  x (f g).1 (f g).2

end Uxn.ZK.Proof.Uniform
