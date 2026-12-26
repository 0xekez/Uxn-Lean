import ZKVM.Proof.TreeMachine.Stack

/-! Every prefix of the postorder scan fits in polynomial local space. -/
namespace Uxn.ZK.Proof.Traversal
open Compiler RO.Merkle

def cell (n d h : Nat) := 2*(2*n+1+(h*(2*n+9)+(2*d+9)))+1

variable {d h : Nat} {v : Index h → Bits}

private theorem one (n id : Nat) (s : Stack) (g : Oracle) (t : Index h)
    (small : ∀ x, (v x).length ≤ d) :
    (dump (keep t (build n id h v g) s).1).length ≤ cell n d h + (dump s).length := by
  have ok := Size.tree n id h d v small g
  have len := Serial.length_path (ok.2 t)
  have room := Nat.mul_le_mul_left h (show Serial.chunkCost n ≤ 2*n+9 by
    unfold Serial.chunkCost; omega)
  unfold Serial.chunkCost at len room
  dsimp only [keep,dump]
  rw [pair_length,pair_length,ok.1]
  unfold cell
  omega

theorem space (n id : Nat) (s : Stack) (g : Oracle) (t : Index h)
    (small : ∀ x, (v x).length ≤ d) (k : Nat) :
    (dump (((events v t).take k).foldl (step n id) (s,g)).1).length ≤
      (h+1)*cell n d h + (dump s).length := by
  induction h generalizing s g k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      rw [List.take_of_length_le (by simp [events]),run,Nat.one_mul]
      exact one n id s g t small
  | succ h ih =>
    rw [Nat.succ_mul]
    by_cases full : (events v t).length ≤ k
    · rw [List.take_of_length_le full,run]
      exact (one n id s g t small).trans (by omega)
    let a := events (subtree v false) (down t)
    let b := events (subtree v true) (down t)
    have left : ∀ x, (subtree v false x).length ≤ d := fun _ => small _
    have right : ∀ x, (subtree v true x).length ≤ d := fun _ => small _
    have next : cell n d h ≤ cell n d (h+1) := by
      unfold cell
      rw [Nat.succ_mul h]
      omega
    have more := Nat.mul_le_mul_left (h+1) next
    rw [events]
    by_cases l : k ≤ a.length
    · rw [List.take_append_of_le_length l]
      exact (ih s g _ left k).trans (by omega)
    have r : k - a.length ≤ b.length := by
      change ¬ (a ++ (b ++ [merge (t 0)])).length ≤ k at full
      simp only [List.length_append,List.length_cons,List.length_nil] at full
      omega
    rw [List.take_append,List.take_of_length_le (le_of_not_ge l),
      List.take_append_of_le_length r,List.foldl_append,run]
    let root := build n id h (subtree v false) g
    apply (ih (keep (down t) root s).1 root.2 _ right (k-a.length)).trans
    have first := one n id s g (down t) left
    unfold root
    omega

end Uxn.ZK.Proof.Traversal
