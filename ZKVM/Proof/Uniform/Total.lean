import ZKVM.Proof.Uniform.Gap

/-!
Convert freely between independent finite bit vectors and the
zero-padded tapes in Game.wins. Splitting a tape of odd length
gives its first component the additional bit.
-/
namespace Uxn.ZK.Proof.Uniform
open Proximity Finset
open private total total_split total_bool total_succ prepend from ZKVM.Proof.RO.Split

def tally (m : Nat) (f : Coins → Nat) := ∑ x : VectorBits m, f (tape x)

def cons (b : Bool) (x : Coins) : Coins
  | 0 => b
  | i+1 => x i

theorem tape_cons {m : Nat} (b : Bool) (x : VectorBits m) :
    tape (m := m+1) (Fin.cons b x) = cons b (tape x) := by
  funext i
  cases i with
  | zero => simp [tape,cons]
  | succ j =>
    by_cases lt : j < m
    · rw [cons,tape,tape,dif_pos (Nat.succ_lt_succ lt),dif_pos lt]
      exact Fin.cons_succ (α := fun _ => Bool) b x ⟨j,lt⟩
    · simp [cons,tape,lt]

theorem tally_next (m : Nat) (f : Coins → Nat) :
    tally (m+1) f =
      tally m (fun r => f (cons false r)) + tally m (fun r => f (cons true r)) := by
  rw [tally,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Bool)),Fintype.sum_prod_type,
    Fintype.sum_bool,Nat.add_comm]
  simp only [Fin.consEquiv,Equiv.coe_fn_mk,tape_cons,tally]

private theorem tally_eq (m : Nat) (f : Coins → Nat) : tally m f = total m f := by
  induction m generalizing f with
  | zero =>
    have zero (x : VectorBits 0) : tape x = (0 : Nat).testBit := by
      funext i; simp [tape]
    rw [tally,Fintype.sum_unique,zero]
    simp [total]
  | succ m ih =>
    rw [tally_next,total_succ,ih,ih]
    rfl

theorem tally_wins (m : Nat) (f : Coins → Bool) :
    tally m (fun x => (f x).toNat) = Game.wins m f :=
  (tally_eq ..).trans (total_bool ..)

theorem split (m : Nat) (f : Coins → Coins → Nat) :
    tally m (fun r => f r.split.1 r.split.2) =
      tally (m/2) (fun c => tally ((m+1)/2) (fun h => f h c)) := by
  simp only [tally_eq,total_split m f]

theorem commute (m n : Nat) (f : Coins → Coins → Nat) :
    tally m (fun a => tally n (f a)) = tally n (fun b => tally m (fun a => f a b)) :=
  sum_comm

theorem Gap.tally {m n c : Nat} {f g : Coins → Nat}
    (each : ∀ x, Gap n c (f x) (g x)) :
    Gap n (2^m * c) (Uniform.tally m f) (Uniform.tally m g) := by
  rw [← Cube.card_bits m,← card_univ]
  exact Gap.sum _ fun _ _ => each _

end Uxn.ZK.Proof.Uniform
