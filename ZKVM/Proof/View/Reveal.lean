import ZKVM.Proof.View.Hidden

/-!
The comparison run discloses only the leaves in the final query
schedule. The actual observer agrees unless one of its bounded
queries contains an undisclosed salt. Its key list is generated on
the comparison run, where those salts do not occur.
-/
namespace Uxn.ZK.Proof.View
open RO
open scoped Classical

def suffix (n : Nat) (x : Bits) := x.drop (x.length - n)

theorem suffix_eq {n : Nat} {z : Bits} (size : z.length = n) (x : Bits) :
    suffix n (x ++ z) = z := by
  simp only [suffix,List.length_append,size,Nat.add_sub_cancel,List.drop_left]

theorem suffix_leaf {n : Nat} {z : Bits} (size : z.length = n) (id : Nat) (x : Bits) :
    suffix n (Merkle.frame n id (.leaf (x ++ z))) = z := by
  simp only [Merkle.frame,Merkle.Node.encode,← List.cons_append,← List.append_assoc]
  exact suffix_eq size _

structure Watch (m : Nat) where
  see : Protocol.Transcript → Read Bool
  bound : ∀ t, Reads m (see t)

namespace Watch
variable {m : Nat} (w : Watch m)

def verdict (out : Protocol.Transcript × Oracle) := (w.see out.1 out.2).1

noncomputable def keys (out : Protocol.Transcript × Oracle) :=
  (consulted (w.bound out.1) out.2).choose

theorem size (out : Protocol.Transcript × Oracle) : (w.keys out).length ≤ m :=
  (consulted (w.bound out.1) out.2).choose_spec.1

theorem follow {out other : Protocol.Transcript × Oracle} {P : Bits → Prop}
    (same : out.1 = other.1) (agree : Agree P out.2 other.2)
    (safe : ∀ k ∈ w.keys other, ¬ P (frameOf k)) :
    w.verdict out = w.verdict other := by
  rw [verdict,verdict,same]
  exact (consulted (w.bound other.1) other.2).choose_spec.2 P out.2 agree safe

end Watch

end Uxn.ZK.Proof.View
