import ZKVM.Proof.TreeMachine.Send

/-! A counted pass in descending order. The state may depend on
the current level and the proof that the level is in range. -/
namespace Uxn.ZK.Proof.Stream
open Compute
variable {I : Type} {e : Source I} {n m : I → Nat}

theorem Counter.sub (a : Counter e n) (b : Counter e m) :
    Counter e (fun i => n i - m i) := by
  obtain ⟨_,p,x⟩ := a.params
  obtain ⟨_,q,l,y⟩ := p.more b
  exact q.counter ((x.pull l).sub y)

theorem Calls.down {mode : Cost.Access} (num : Counter e n)
    (state : (i : I) → (j : Nat) → j ≤ n i → Bits)
    (g : (i : I) → (j : Nat) → j ≤ n i → Oracle)
    (start : Produces e (fun i => state i (n i) le_rfl))
    (space : ∃ k, Fits e.toClock k ∧ ∀ i j h, (state i j h).length ≤ k i)
    (step : ∀ {J : Type} {a : Source J} (f : J → I) (j : J → Nat),
      Link e a f → Counter a j → (lt : ∀ x, j x < n (f x)) →
      Produces a (fun x => state (f x) (j x+1) (lt x)) →
      Calls a mode (fun x => g (f x) (j x+1) (lt x))
        (fun x => state (f x) (j x) (lt x).le) (fun x => g (f x) (j x) (lt x).le)) :
    Calls e mode (fun i => g i (n i) le_rfl)
      (fun i => state i 0 (Nat.zero_le _)) (fun i => g i 0 (Nat.zero_le _)) := by
  let s := fun i t => state i (n i - t) (Nat.sub_le ..)
  let h := fun i t => g i (n i - t) (Nat.sub_le ..)
  have size : Bounded e.toClock n s := by
    obtain ⟨k,p,le⟩ := space
    exact ⟨_,p,fun _ _ _ => le ..⟩
  have work : Calls e mode (fun i => h i 0) (fun i => s i (n i)) (fun i => h i (n i)) := by
    refine iterate num s h start size ?_
    intro J a f t link idx lt prev
    have lt' : ∀ x, n (f x)-(t x+1) < n (f x) :=
      fun x => Nat.sub_lt (by have := lt x; omega) (Nat.succ_pos _)
    have same (x : J) : n (f x) - (t x+1) + 1 = n (f x) - t x := by
      have := lt x
      omega
    have st := prev.congr (y := fun x => state (f x) (n (f x)-(t x+1)+1) (lt' x))
      (fun x => by simp only [s,same])
    simpa only [h,s,same] using step f _ link ((num.pull link).sub idx.succ) lt' st
  simpa only [s,h,Nat.sub_zero,Nat.sub_self] using work

end Uxn.ZK.Proof.Stream
