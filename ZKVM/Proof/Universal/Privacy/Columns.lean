import ZKVM.Proof.Universal.Wire
import ZKVM.Proof.Hiding.High

/-!
Fix the challenges and all sampled positions. Interpolate a polynomial
that cancels the private rows and vanishes on every opened public point.
This translates the trace masks. A second translation, depending on the
original trace masks, hides the high quotient at the current points.
-/
namespace Uxn.ZK.Proof.Universal.Privacy
open Geometry Proximity Constraint Uxn.ZK.Proof.Additive Finset

abbrev CoinsAt (c h k : Nat) := Fin k → Cells c h
abbrev Secret (c h k : Nat) := Mat (Fin k) (Row h) (Scalar c h)
abbrev Public (c h k : Nat) := Mat (Fin k) (Point h) (Scalar c h)

variable {c h k s : Nat} {J : Finset (Point h)}

def dummy (r : CoinsAt c h k) : Public c h k :=
  Hiding.trace (Hiding.empty c 0 (h+1) k) r

def high (r : CoinsAt c h s) : Public c h s :=
  Hiding.high r

theorem expand_read (v : DataAt c h) : expand v = Hiding.read v := by
  funext i
  simp only [Geometry.expand,Table.get_build,Hiding.read]

open Polynomial in
private theorem cancel (room : J.card ≤ 2^h) (v : Cells c h) :
    ∃ q : (Scalar c h)[X], q.natDegree < 2 * 2^h ∧
      Hiding.move (subspace c 0 (h+1)) (outside c 0 (h+1)) q v = Table.build (fun _ => 0) ∧
      ∀ i ∈ J, q.eval ((domain c 0 (h+1)).point i) = 0 := by
  let pub := domain c 0 (h+1)
  let src := values (subspace c 0 (h+1)) (outside c 0 (h+1))
  have inj := (show Function.Injective src from values_inj _ _).sumElim
    (pub.inj.comp (Subtype.val_injective (p := fun i => i ∈ J)))
    (fun i j => (pub.outside_coset (outside_domain c 0 (h+1)) (fits 0 (h+1)) j.val i).symm)
  have card : Fintype.card (Row h ⊕ ↥J) = 2^h + J.card := by
    rw [Fintype.card_sum,Geometry.size,Fintype.card_coe]
  obtain ⟨q,small,ok⟩ := Constraint.interpolate inj
    (by rw [card]; exact Nat.add_pos_left (Nat.two_pow_pos _) _)
    (Sum.elim (fun i => -v.get i) (fun _ => 0))
  rw [card] at small
  refine ⟨q,by omega,?_,fun i hit => ok (.inr ⟨i,hit⟩)⟩
  apply Hiding.entries.injective
  funext i
  have eq : q.eval (values (subspace c 0 (h+1)) (outside c 0 (h+1)) i) = -v.get i :=
    ok (.inl i)
  change (Hiding.move _ _ _ _).get i = (Table.build _).get i
  rw [Hiding.moved,eq,add_neg_cancel,Table.get_build]

theorem trace_match (room : J.card ≤ 2^h) (v : Secret c h k) :
    ∃ e : Equiv.Perm (CoinsAt c h k), ∀ r j, ∀ i ∈ J,
      dummy (e r) j i = expand (extendAll (fun t => Table.build (v t)) r j) i := by
  choose q small zero vanish using fun j => cancel room (Table.build (v j))
  refine ⟨Equiv.piCongrRight fun j => Hiding.move (subspace c 0 (h+1)) 0 (q j),?_⟩
  intro r j i hit
  rw [dummy,Hiding.trace,Hiding.read_cache,expand_read]
  change (Uxn.ZK.Proof.Additive.extend _ _ _ (Hiding.empty _ _ _ _ j)
    (Hiding.move _ 0 (q j) (r j)) _).get _ = _
  rw [Hiding.empty,← zero j,Hiding.shift (sepA c 0 (h+1)) (small j),value_eq,
    vanish j i hit,add_zero]
  rfl

variable {slots : Fin s → Row h} (g : Air (grid c slots) (Fin k))

theorem high_match (room : J.card ≤ 2^h) (z : Scalar c h)
    (v : Secret c h k) (r : CoinsAt c h k) :
    ∃ e : Equiv.Perm (CoinsAt c h s), ∀ t j, ∀ i ∈ J,
      high (e t) j i = Geometry.prove g z v r t (.inr (j,true)) i := by
  let data := extendAll (fun j => Table.build (v j)) r
  choose e ok using fun j => Hiding.high_match (n := c) (b := 0) (h := h+1)
    (J := J) room (rawGroup g z data j)
  refine ⟨Equiv.piCongrRight e,?_⟩
  intro t j i hit
  rw [high,Hiding.high,Hiding.read_cache,Geometry.prove,encoded,Geometry.assemble,expand_read]
  exact ok j (t j) i hit

end Uxn.ZK.Proof.Universal.Privacy
