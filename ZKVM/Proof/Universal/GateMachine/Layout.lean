import ZKVM.Proof.Universal.GateMachine.Select

/-! The zero shift runs the local residuals with the two endpoint
selectors. Every other shift compares matching ports using a carry. -/
namespace Uxn.ZK.Proof.Universal.GateMachine
open Compute Arithmetic Geometry AdjacentAir
open Uxn.ZK.Proof.Domain (Known)
variable {I : Type} {u : Env I} {c h k l : I → Nat}
    {j : (i : I) → Fin (h i+1)} {t : (i : I) → Scalar (c i) (h i)}
    {p : Site u c h j t} {v : (i : I) → Layout (c i) (h i) (k i) (l i)}

theorem link {a : (i : I) → Fin (h i)} {r s : Rows c h l}
    (p : Site u c h j t) (idx : Count u (fun i => (a i).val))
    (left : Read u c h r) (right : Read u c h s) :
    Known u (Producer.F c h) (fun i => List.ofFn fun k =>
      Adjacent.carry (c i) (a i) (t i) * (r i k - s i k)) := by
  have gate := p.carry (a := a) idx
  have num : Count u l := left.count.congr (fun _ => by simp)
  refine Known.ofFn p.ready.width num _ ?_
  intro J z g b access pos
  have f := p.ready.pull access
  have lo := (left.pull access).lookup f.width b pos
  have hi := (right.pull access).lookup f.width b pos
  exact f.mul (gate.pull access) (lo.sub hi)

theorem Evaluated.air (ev : Evaluated p v) : Checked p (fun i => (v i).air) := by
  intro r s left right
  refine Known.cases p.index.zero ?_ ?_
  · let yes := fun i => ((j i).val == 0) = true
    have same := ((ev.body r left).append ((ev.entry r left).scale p.ready p.first)).append
      ((ev.exit r left).scale p.ready p.last)
    refine (same.pull ((Compute.Access.id u).on yes)).eq ?_
    intro i
    change _ = (v i.val).run (j i.val) _ _ _
    rw [show j i.val = 0 from Fin.ext (eq_of_beq i.property),Layout.run,Fin.cases_zero]
    rfl
  · let no := fun i => ((j i).val == 0) = false
    let b : (i : Subtype no) → Fin (h i.val) := fun i =>
      ⟨(j i.val).val-1,by have ne := ne_of_beq_false i.property; have := (j i.val).isLt; omega⟩
    have keys := (Compute.Access.id u).on no
    have result := link (a := b) (p.pull keys) (p.index.pred.pull keys)
      ((ev.output r left).pull keys) ((ev.input s right).pull keys)
    refine result.eq ?_
    intro i
    have eq : j i.val = (b i).succ := by
      have ne := ne_of_beq_false i.property
      exact Fin.ext (by simp only [Fin.val_succ,b]; omega)
    change _ = (v i.val).run (j i.val) _ _ _
    rw [eq,Layout.run,Fin.cases_succ]
    rfl

theorem Evaluated.combine {m : I → Nat} {w : (i : I) → Layout (c i) (h i) (k i) (m i)}
    (a : Evaluated p v) (b : Evaluated p w) : Evaluated p (fun i => (v i).combine (w i)) where
  body r y := (a.body r y).append (b.body r y)
  entry r y := (a.entry r y).append (b.entry r y)
  exit r y := (a.exit r y).append (b.exit r y)
  input r y := ((a.input r y).append (b.input r y)).eq fun _ => by simp only [Layout.combine,Port.append,List.ofFn_fin_append]
  output r y := ((a.output r y).append (b.output r y)).eq fun _ => by simp only [Layout.combine,Port.append,List.ofFn_fin_append]

end Uxn.ZK.Proof.Universal.GateMachine
