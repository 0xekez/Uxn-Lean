import ZKVM.Proof.Stream.Path

/-! Sum a uniform bound on the cost of processing one record. -/
namespace Uxn.ZK.Proof.Stream
open Compiler Compute

variable {I : Type}

abbrev Row (n : I → Nat) := (i : I) × Fin (n i)

variable {c : Clock I} {n : I → Nat}

def PerRow (c : Clock I) (n : I → Nat) (f : (i : I) → Fin (n i) → Nat) :=
  Poly (fun j : Row n => c.scale j.1) (fun j => f j.1 j.2)

def Small (c : Clock I) (n : I → Nat) (s : I → Nat → Bits) :=
  ∃ a, Poly c.scale a ∧ ∀ i t, t ≤ n i → (s i t).length ≤ a i

namespace Small
variable {s : I → Nat → Bits}

theorem atStep (h : Small c n s) (a : I → Nat) (le : ∀ i, a i ≤ n i) :
    Poly c.scale (fun i => (s i (a i)).length) := by
  obtain ⟨_,p,h⟩ := h
  exact p.mono fun i => h i (a i) (le i)

theorem before (h : Small c n s) : PerRow c n (fun i j => (s i j.val).length) := by
  obtain ⟨_,p,h⟩ := h
  exact (p.map (fun j : Row n => j.1)).mono fun j => h _ _ j.2.isLt.le

end Small

private theorem sum_le {m b : Nat} {f : Fin m → Nat} (le : ∀ j, f j ≤ b) :
    (List.ofFn f).sum ≤ m*b := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ,List.sum_cons,Nat.succ_mul,Nat.add_comm _ b]
    exact Nat.add_le_add (le 0) (ih fun i => le i.succ)

theorem PerRow.sum {f : (i : I) → Fin (n i) → Nat} (p : PerRow c n f) (l : Fits c n) :
    Fits c (fun i => (List.ofFn (f i)).sum) := by
  obtain ⟨d,k⟩ := p
  exact (l.mul (Poly.power d)).mono fun i => sum_le fun j => k ⟨i,j⟩

theorem block_size {x : (i : I) → Fin (n i) → Bits}
    (p : PerRow c n (fun i j => (x i j).length)) (l : Fits c n) :
    Fits c (fun i => (blocks (x i)).length) := by
  refine (p.sum l).mono fun i => ?_
  simp only [blocks,List.length_flatten,List.map_ofFn,Function.comp_def]
  exact le_rfl

theorem Scan.fit {x y : (i : I) → Fin (n i) → Bits} {t : (i : I) → Fin (n i) → Nat}
    {s : I → Nat → Bits} (len : Fits c n) (state : Small c n s)
    (input : PerRow c n (fun i j => (x i j).length))
    (output : PerRow c n (fun i j => (y i j).length)) (ticks : PerRow c n t) :
    Fits c (fun i => cost (s i) (x i) (y i) (t i)) := by
  have each : PerRow c n (fun i j => charge (s i j.val) (x i j) (y i j) (t i j)) := by
    have h := state.before
    unfold PerRow at input output ticks h ⊢
    unfold charge
    with_reducible
      repeat' first | assumption | apply Poly.const | apply Poly.add | apply Poly.mul
  have first := Fits.small (state.atStep (fun _ => 0) (fun _ => Nat.zero_le _))
  have last := Fits.small (state.atStep n (fun _ => le_rfl))
  have total := block_size output len
  have work : Fits c (fun i => fees (s i) (x i) (y i) (t i)) := each.sum len
  unfold cost initial final
  with_reducible
    repeat' first | assumption | apply Fits.const | apply Fits.add | apply Fits.left (Poly.const _)

end Uxn.ZK.Proof.Stream
