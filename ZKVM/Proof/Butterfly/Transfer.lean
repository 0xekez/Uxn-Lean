import ZKVM.Proof.Butterfly.Step

/-! Two sequences of d passes compute the recursive transfer exactly. -/
namespace Uxn.ZK.Proof.Butterfly
open Proximity Uxn.ZK.Proof.Additive
variable {d : Nat} {f : Binary}

theorem transfer (s : Cube f d) (c t : f.K) (v : Additive.Table f.K d) :
    up s t (down s c v.get d) d = (Additive.transfer s c t v).get := by
  induction d generalizing c t with
  | zero => rfl
  | succ d ih =>
    cases v
    rename_i lo hi
    let child := fun b : Bool => if b then slope s lo hi else base s c lo (slope s lo hi)
    let move := fun b => Additive.transfer s.drop (project s c) (project s t) (child b)
    have before : up s t (down s c (Table.pair lo hi).get (d+1)) d =
        (Table.pair (move false) (move true)).get := by
      funext x
      obtain ⟨⟨b,i⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (d+1) => Bool)).surjective x
      change up s t _ d (Cube.push b i) = (Table.pair _ _).get (Cube.push b i)
      rw [ascending _ _ _ _ _ _ le_rfl,Table.get_pair]
      have eq : (fun j => down s c (Table.pair lo hi).get (d+1) (Cube.push b j)) =
          down s.drop (project s c) (child b).get d :=
        funext fun j => descending s c lo hi b j d
      rw [eq,ih]
      cases b <;> rfl
    rw [up,Nat.sub_self,before,Additive.transfer]
    funext x
    obtain ⟨⟨b,i⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (d+1) => Bool)).surjective x
    change step true s t 0 _ (Cube.push b i) =
      (Table.pair (expand s t (move false) (move true) false)
        (expand s t (move false) (move true) true)).get (Cube.push b i)
    rw [last,Table.get_pair]
    cases b <;> rfl

end Uxn.ZK.Proof.Butterfly
