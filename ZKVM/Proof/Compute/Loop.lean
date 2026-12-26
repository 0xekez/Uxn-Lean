import ZKVM.Proof.Compute.Bit

/-!
A loop step reads the encoded current state and emits either the
next state or the final result. Only states on the stated trajectory
need to satisfy the step specification. No loop counter is supplied
unless the state itself contains one.
-/
namespace Uxn.ZK.Proof.Compute
open Compiler

def transition (state : Nat → Bits) (out : Bits) (n j : Nat) :=
  if j < n then true :: state (j+1) else false :: out

private theorem iterate (p : Routine Unit) (state : Nat → Bits) (out : Bits) (n cap : Nat)
    (step : ∀ j ≤ n, ∃ t ≤ cap, p.Carries (frame (state j)) t (frame (transition state out n j))) :
    ∃ t ≤ (n+1)*(cap+2), p.repeatUntil.Carries (frame (state 0)) t (frame out) := by
  suffices ∀ left j, j+left = n → ∃ t ≤ (left+1)*(cap+2),
      p.repeatUntil.Carries (frame (state j)) t (frame out) from this n 0 (by omega)
  intro left
  induction left with
  | zero =>
    intro j eq
    obtain ⟨_,cost,done⟩ := step j (by omega)
    rw [transition,if_neg (by omega)] at done
    exact ⟨_,by rw [Nat.one_mul]; omega,done.finish⟩
  | succ m ih =>
    intro j eq
    obtain ⟨_,cost,more⟩ := step j (by omega)
    rw [transition,if_pos (by omega)] at more
    obtain ⟨_,le,rest⟩ := ih (j+1) (by omega)
    exact ⟨_,by rw [Nat.succ_mul]; omega,more.more rest⟩

variable {I : Type}

structure Round (n : I → Nat) where
  index : I
  pos : Nat
  le : pos ≤ n index

variable {e : Env I} {n : I → Nat} {state : I → Nat → Bits} {out : I → Bits}

def rounds (e : Env I) (n : I → Nat) (state : I → Nat → Bits)
    (size : Poly (fun a : Round n => e.scale a.index)
      (fun a => (state a.index a.pos).length)) : Env (Round n) where
  scale a := e.scale a.index
  data a := state a.index a.pos
  small := size

theorem loop (count : Poly e.scale n) (start : Computes e (fun i => state i 0))
    (size : Poly (fun a : Round n => e.scale a.index)
      (fun a => (state a.index a.pos).length))
    (step : Computes (rounds e n state size)
      (fun a => transition (state a.index) (out a.index) (n a.index) a.pos)) :
    Computes e out := by
  obtain ⟨p,t,⟨d,clock⟩,ok⟩ := step
  have enough (i : I) : ∃ u ≤ (n i+1)*((e.scale i+2)^d+2),
      p.repeatUntil.Carries (frame (state i 0)) u (frame (out i)) :=
    iterate p (state i) (out i) (n i) _ fun j le =>
      ⟨_,clock ⟨i,j,le⟩,ok ⟨i,j,le⟩⟩
  choose u hu work using enough
  exact start.apply p.repeatUntil
    (((count.add (Poly.const 1)).mul ((Poly.power d).add (Poly.const 2))).mono hu) work

end Uxn.ZK.Proof.Compute
