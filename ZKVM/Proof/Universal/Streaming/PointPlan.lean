import ZKVM.Proof.Universal.Normalized

/-! A masked column needs only its two coefficient trees. A queried
point can be evaluated directly by specializing each inverse butterfly
to the one branch selected by the address. All columns in a row share
the same multipliers. -/
namespace Uxn.ZK.Proof.Universal.Streaming
open Proximity Geometry Circuit Transform Uxn.ZK.Proof.Additive

namespace PointPlan
variable {K : Type} [Field K] {d : Nat}

inductive Path (K : Type) : Nat → Type where
  | endAt : Path K 0
  | step {d : Nat} (x : K) (next : Path K d) : Path K (d+1)

def path : {d : Nat} → Plan K d → VectorBits d → Path K d
  | _, .point, _ => .endAt
  | _, .step x _ _ p, i =>
    let j := fun l => i (Fin.succ l)
    .step (if i 0 then x.get j + 1 else x.get j) (path p j)

@[noinline,nospecialize] def read (r : K) :
    {d : Nat} → Path K d → Tree K d → Tree K d → K
  | _, .endAt, .one a, .one b => a+r*(b-a)
  | _, .step x p, .pair a b, .pair c e => read r p a c + x*read r p b e

open private Transform.both Transform.both_get Transform.combine from ZKVM.Proof.Universal.Normalized

theorem read_eq (r : K) (p : Plan K d) (a b : Tree K d) (i : VectorBits d) :
    read r (path p i) a b = (normalizedInverse r p a b).get i := by
  induction p with
  | point => cases a; cases b; rfl
  | step x _ _ p ih =>
    cases a
    cases b
    simp only [path,read,ih,normalizedInverse,Table.get]
    cases i 0 <;> simp only [Bool.false_eq_true,if_true,if_false]
    · rw [(Transform.both_get ..).1]
      rfl
    · rw [(Transform.both_get ..).2]
      simp only [Transform.combine,add_mul,one_mul,add_assoc]
      rfl

end PointPlan

end Uxn.ZK.Proof.Universal.Streaming
