import ZKVM.Proof.Universal.Privacy.Columns
import ZKVM.Proof.Universal.FriSupport

/-!
The high quotient is independently masked. The low quotient can then
be reconstructed at a query from the local constraint, since the trace
vanishing polynomial is nonzero everywhere on the public grid.
-/
namespace Uxn.ZK.Proof.Universal.Privacy
open Geometry Proximity Finset

abbrev Matrix (c h k s : Nat) := Mat (Key k s) (Point h) (Scalar c h)
abbrev RowMasks (c h k s : Nat) := CoinsAt c h k × CoinsAt c h s

variable {c h k s : Nat} {slots : Fin s → Row h} {J : Finset (Point h)}
    (g : Air (grid c slots) (Fin k))

open scoped Classical in
noncomputable def window (c : Nat) (slots : Fin s → Row h) (J : Finset (Point h)) :=
  J ∪ (J ×ˢ (univ : Finset (Fin s))).image fun p => (grid c slots).shift p.2 p.1

theorem window_card : (window c slots J).card ≤ J.card * (s+1) := by
  unfold window
  refine (card_union_le ..).trans ((Nat.add_le_add_left card_image_le _).trans ?_)
  rw [card_product,card_univ,Fintype.card_fin,Nat.mul_succ,Nat.add_comm]

theorem current (c : Nat) (slots : Fin s → Row h) {i : Point h} (hit : i ∈ J) :
    i ∈ window c slots J := mem_union_left _ hit

theorem shifted (c : Nat) (slots : Fin s → Row h) {i : Point h} (hit : i ∈ J) (a : Fin s) :
    (grid c slots).shift a i ∈ window c slots J :=
  mem_union_right _ (mem_image.mpr ⟨(i,a),mem_product.mpr ⟨hit,mem_univ _⟩,rfl⟩)

def low (z : Scalar c h) (trace : Public c h k) (hi : Public c h s)
    (a : Fin s) (i : Point h) :=
  let d := grid c slots
  let x := d.publicPoint i
  let value := fold z (g.run a x (fun j => trace j i) (fun j => trace j (d.shift a i)))
  value / d.zero x + d.splitter x * hi a i

def simulateRows (z : Scalar c h) (r : RowMasks c h k s) : Matrix c h k s :=
  let trace := dummy r.1
  let hi := high r.2
  fun j => match j with
    | .inl a => trace a
    | .inr (a,false) => low g z trace hi a
    | .inr (a,true) => hi a

def realRows (z : Scalar c h) (t : Secret c h k) (r : RowMasks c h k s) :=
  Geometry.prove g z t r.1 r.2

private theorem recover_low {z : Scalar c h} {x : Matrix c h k s} {i : Point h} {a : Fin s}
    (valid : g.check z x i a) {trace : Public c h k} {hi : Public c h s}
    (left : ∀ j, trace j i = x (.inl j) i)
    (right : ∀ j, trace j ((grid c slots).shift a i) = x (.inl j) ((grid c slots).shift a i))
    (second : hi a i = x (.inr (a,true)) i) :
    low g z trace hi a i = x (.inr (a,false)) i := by
  have ne : (grid c slots).zero ((grid c slots).publicPoint i) ≠ 0 :=
    (Constraint.domain c 0 (h+1)).away (Constraint.outside_domain c 0 (h+1))
      (Constraint.fits _ _) _
  simp only [low,left,right,second]
  rw [valid,mul_div_cancel_left₀ _ ne,sub_add_cancel]

def Match (slots : Fin s → Row h) (J : Finset (Point h)) (x y : Matrix c h k s) :=
  (∀ j, ∀ i ∈ J, x j i = y j i) ∧
  (∀ j, ∀ i ∈ window c slots J, x (.inl j) i = y (.inl j) i)

theorem rows_match (room : J.card * (s+1) ≤ 2^h) (z : Scalar c h) {t : Secret c h k}
    (ok : g.Valid t) :
    ∃ e : Equiv.Perm (RowMasks c h k s), ∀ r,
      Match slots J (simulateRows g z (e r)) (realRows g z t r) := by
  obtain ⟨trace,toZero⟩ := trace_match ((window_card (c := c) (slots := slots)).trans room) t
  have few : J.card ≤ 2^h := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans room
  choose quotient highEq using high_match g few z t
  refine ⟨trace.prodShear quotient,?_⟩
  intro r
  let x := realRows g z t r
  have base (j) : ∀ i ∈ window c slots J, dummy (trace r.1) j i = x (.inl j) i :=
    toZero r.1 j
  have hi (j) : ∀ i ∈ J, high (quotient r.1 r.2) j i = x (.inr (j,true)) i :=
    highEq r.1 r.2 j
  refine ⟨?_,base⟩
  rintro (j|⟨a,_|_⟩) i hit
  · exact base j i (current c slots hit)
  · exact recover_low g ((Geometry.complete g ok z r.1 r.2).2 i a)
      (fun j => base j i (current c slots hit))
      (fun j => base j _ (shifted c slots hit a)) (hi a i hit)
  · exact hi a i hit

end Uxn.ZK.Proof.Universal.Privacy
