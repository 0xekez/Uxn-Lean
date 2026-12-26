import ZKVM.Proof.Universal.Cpu.MulStep

/-! Full 2n-bit multiplication in 3n² quadratic constraints. The high
half prevents wraparound in unsigned quotient certificates. -/
namespace Uxn.ZK.Proof.Universal.Cpu.Air.Mul
open Polynomial Proximity

abbrev Columns (R : Type) (n : Nat) := Fin n → Stage R n
variable {R : Type} {n : Nat}

def stages [CommRing R] (x y : Lane R n) (w : Columns R n) :
    Nat → List R × Lane R (n+n)
  | 0 => ([],fun _ => 0)
  | k+1 =>
    let prev := stages x y w k
    if h : k < n then
      let i : Fin n := ⟨k,h⟩
      (checks i x (y i) prev.2 (w i) ++ prev.1,advance i prev.2 (w i))
    else prev

def residuals [CommRing R] (x y : Lane R n) (w : Columns R n) := (stages x y w n).1
def output [CommRing R] (x y : Lane R n) (w : Columns R n) := (stages x y w n).2

def honest (f : Binary) (x y : BitVec n) : Columns f.K n := honestStage f x y

theorem stages_honest (f : Binary) (x y : BitVec n) (k : Nat) (hk : k ≤ n) :
    let row := stages (bits f.K x) (bits f.K y) (honest f x y) k
    Vanish row.1 ∧ row.2 = bits f.K (prefixProduct x y k) := by
  induction k with
  | zero =>
    rw [stages,start]
    exact ⟨by simp [Vanish],by funext i; simp [bits,liftBit]⟩
  | succ k ih =>
    obtain ⟨hp,ho⟩ := ih (by omega)
    simp only [stages,dif_pos (show k < n from hk),vanish_append,ho]
    let i : Fin n := ⟨k,hk⟩
    exact ⟨⟨(checks_exact f x y i _).mpr rfl,hp⟩,advance_honest f x y i⟩

theorem stages_sound (f : Binary) (x y : BitVec n) (w : Columns f.K n)
    (k : Nat) (hk : k ≤ n) :
    let row := stages (bits f.K x) (bits f.K y) w k
    Vanish row.1 → (∀ i : Fin n, i.val < k → w i = honest f x y i) ∧
      row.2 = bits f.K (prefixProduct x y k) := by
  induction k with
  | zero =>
    rw [stages,start]
    exact fun _ => ⟨by simp,by funext i; simp [bits,liftBit]⟩
  | succ k ih =>
    simp only [stages,dif_pos (show k < n from hk),vanish_append]
    rintro ⟨hc,hp⟩
    obtain ⟨hw,ho⟩ := ih (by omega) hp
    rw [ho] at hc ⊢
    let i : Fin n := ⟨k,hk⟩
    have eq := (checks_exact f x y i _).mp hc
    constructor
    · intro j hj
      by_cases e : j.val = k
      · rw [show j = i from Fin.ext e]
        exact eq
      · exact hw j (by omega)
    · rw [eq]
      exact advance_honest f x y i

theorem correct (f : Binary) (x y : BitVec n) (w : Columns f.K n) :
    Vanish (residuals (bits f.K x) (bits f.K y) w) ↔ w = honest f x y := by
  constructor
  · intro h
    funext i
    exact (stages_sound f x y w n le_rfl h).1 i i.isLt
  · rintro rfl
    exact (stages_honest f x y n le_rfl).1

theorem product (f : Binary) (x y : BitVec n) (w : Columns f.K n)
    (h : Vanish (residuals (bits f.K x) (bits f.K y) w)) :
    output (bits f.K x) (bits f.K y) w = bits f.K (wide x * wide y) := by
  rw [← finish]
  exact (stages_sound f x y w n le_rfl h).2

theorem low (f : Binary) (x y : BitVec n) (w : Columns f.K n)
    (h : Vanish (residuals (bits f.K x) (bits f.K y) w)) (i : Fin n) :
    output (bits f.K x) (bits f.K y) w ⟨i.val,by omega⟩ = bits f.K (x*y) i := by
  rw [product f x y _ h]
  have eq : (wide x * wide y).setWidth n = x*y := by
    rw [BitVec.setWidth_mul _ _ (by omega)]
    simp [wide,BitVec.setWidth_setWidth_of_le]
  rw [← eq]
  simp only [bits,BitVec.getLsbD_setWidth,decide_eq_true i.isLt,Bool.true_and]

theorem degree [CommRing R] {d : Nat} {x y : Lane R[X] n} {w : Columns R[X] n}
    (hx : Bounded d x) (hy : Bounded d y) (hw : ∀ i, (w i).Bounded d) :
    Quadratic d (residuals x y w) ∧ Bounded d (output x y w) := by
  suffices h : ∀ k, Quadratic d (stages x y w k).1 ∧ Bounded d (stages x y w k).2 from h n
  intro k
  induction k with
  | zero => simp [stages,Quadratic,Bounded]
  | succ k ih =>
    rw [stages]
    dsimp only
    split
    · rw [quadratic_append]
      exact ⟨⟨checks_degree _ hx (hy _) ih.2 (hw _),ih.1⟩,advance_degree _ ih.2 (hw _)⟩
    · exact ih

def map {S : Type} (g : R → S) (w : Columns R n) : Columns S n := fun i => (w i).map g

theorem eval_stages [CommRing R] (t : R) (x y : Lane R[X] n) (w : Columns R[X] n) (k : Nat) :
    ((stages x y w k).1.map (eval t),eval t ∘ (stages x y w k).2) =
    stages (eval t ∘ x) (eval t ∘ y) (map (eval t) w) k := by
  induction k with
  | zero => simp [stages,Function.comp_def]
  | succ k ih =>
    simp only [stages,← ih]
    split
    · simp only [List.map_append,eval_checks,eval_advance]
      rfl
    · rfl

end Uxn.ZK.Proof.Universal.Cpu.Air.Mul
