import ZKVM.Proof.Universal.ControllerWord
import ZKVM.Proof.Universal.ControllerMotion

/-! Produce one host row using the current cursor pair and the short
word. The same construction also supplies the next cursor pair. -/
namespace Uxn.ZK.Proof.Universal.Controller.Compact
open Cpu.Air Cpu.PageUnit Proximity Cpu.WitnessBits Compute Arithmetic
open Uxn.ZK.Proof.Domain (Known)
variable {I : Type} {u : Env I} {f : I → Binary} {d n : I → Nat} {T : Type}

private theorem scalarOf {x : I → T} (ready : Ready u f) (v : Fixed u x) (pick : T → B) :
    Value u f (fun i => embed (f i) (pick (x i))) :=
  (Value.select (v.bit (fun q => decide (pick q = 1))) ready.one ready.zero).eq (fun _ => rfl)

private theorem fixedOf {x : I → T} (ready : Ready u f) (v : Fixed u x)
    {k : Nat} (pick : T → Lane B k) :
    Known u f (fun i => List.ofFn (embed (f i) ∘ pick (x i))) := by
  induction k with
  | zero =>
    simp only [List.ofFn_zero]
    exact ⟨Count.const _ 0,Computes.const _ []⟩
  | succ k ih =>
    refine ((Known.singleton (scalarOf ready v (fun a => pick a 0))).append
      (ih (fun a j => pick a j.succ))).eq fun _ => ?_
    rw [List.ofFn_succ]
    rfl

private theorem bitsOf {b : (i : I) → Lane Bool (d i)}
    (ready : Ready u f) (sz : Count u d) (v : Computes u (fun i => List.ofFn (b i))) :
    Known u f (fun i => List.ofFn ((liftBit (R := (f i).K)) ∘ b i)) := by
  refine Known.ofFn ready.width sz _ ?_
  intro J z g t access idx
  exact (Value.select ((v.pull access).lookup t idx) ((ready.pull access).one)
    ((ready.pull access).zero)).eq fun _ => rfl

theorem digitsOf (ready : Ready u f) (v : Digits u d n) :
    Known u f (fun i => List.ofFn (bits (f i).K (BitVec.ofNat (d i) (n i)))) := by
  simp only [physical]
  exact bitsOf ready v.size v

theorem carryOf (ready : Ready u f) (v : Digits u d n) :
    Known u f (fun i => List.ofFn (Add.honest (f i) (BitVec.ofNat (d i) (n i)) 1 false)) :=
  bitsOf ready v.size (carries v)

private theorem advice_map {k : Nat} {R S : Type} (g : R → S) (p : Advice R k) :
    Advice.layout.symm (p.map g) = g ∘ Advice.layout.symm p := by
  apply Advice.layout.injective
  rw [Equiv.apply_symm_apply,Advice.layout_map,Equiv.apply_symm_apply]

theorem assembled {w : I → HostCols B 0}
    {a b p q x y : (i : I) → Lane (f i).K (d i)}
    (ready : Ready u f) (info : Fixed u w)
    (ha : Known u f (fun i => List.ofFn (a i)))
    (hb : Known u f (fun i => List.ofFn (b i)))
    (hp : Known u f (fun i => List.ofFn (p i)))
    (hq : Known u f (fun i => List.ofFn (q i)))
    (hx : Known u f (fun i => List.ofFn (x i)))
    (hy : Known u f (fun i => List.ofFn (y i))) :
    Known u f (fun i => assemble ((w i).map (embed (f i))) (a i) (b i) (p i) (q i) (x i) (y i)) := by
  simp only [assemble,HostCols.map,Result.map,Link.layout_map,advice_map]
  exact (Known.singleton (scalarOf ready info HostCols.enabled)).append
    (((fixedOf ready info (fun t => Link.layout.symm t.now)).append (ha.append hb)).append
    ((fixedOf ready info HostCols.payload).append
    ((Known.singleton (scalarOf ready info HostCols.final)).append
    (((hp.append hq).append (fixedOf ready info (fun t => Advice.layout.symm t.advice))).append
    ((fixedOf ready info HostCols.weights).append
    (((fixedOf ready info (fun t => Link.layout.symm t.out.next)).append (hx.append hy)).append
    ((fixedOf ready info (fun t => t.out.write)).append
    (Known.singleton (scalarOf ready info (fun t => t.out.query))))))))))

variable {c h : I → Nat} {x : I → PublicInput} {t : I → Frame} {en : I → Bool}

def Cards (u : Env I) (x : I → PublicInput) (t : I → Frame) (en : I → Bool) :=
  Computes u (fun i => record (x i) (t i) (en i))

namespace Cards

theorem host (cards : Cards u x t en) :
    Fixed u (fun i => small (x i) (t i) (en i)) :=
  ⟨_,525,cards,fun _ => (record_width ..).le,fun _ _ eq =>
    register.inj (List.append_inj eq (by rw [key_length,key_length])).2⟩

theorem arm (cards : Cards u x t en) :
    Fixed u (fun i => choice (x i) (t i) (en i)) :=
  ⟨_,525,cards,fun _ => (record_width ..).le,fun _ _ eq =>
    same_arm (register.inj (List.append_inj eq (by rw [key_length,key_length])).2)⟩

theorem cpu (cards : Cards u x t en) : Computes u (fun i => key (device (t i))) := by
  refine Computes.fixed cards 525 (fun _ => (record_width ..).le) ?_
  intro i j eq
  exact (List.append_inj eq (by rw [key_length,key_length])).1

end Cards

theorem compose (ready : Ready u (Producer.F c h)) (cards : Cards u x t en)
    (idx : Digits u (fun i => (x i).logSteps) (fun i => (pointer (before (t i))).1))
    (off : Digits u (fun i => (x i).logSteps) (fun i => (pointer (before (t i))).2)) :
    Computes u (fun i => Batch.row (Producer.F c h i)
      (HostCols.layout.symm (fill (c i) (h i) (x i) (t i) (en i)))) := by
  simp only [Batch.row_eq]
  have a := moves (cards.arm.map indices) idx
  have b := moves (cards.arm.map offsets) off
  have known := assembled ready cards.host (digitsOf ready idx) (digitsOf ready off)
    (carryOf ready idx) (carryOf ready off) (digitsOf ready a) (digitsOf ready b)
  apply (known.eq ?_).data
  intro i
  rw [words,strip_fill,fill_input]
  obtain ⟨l,r,_⟩ := link_inputs (K := (Producer.F c h i).K) (d := (x i).logSteps) (before (t i))
  obtain ⟨p,q⟩ := movement (d := (x i).logSteps) (Producer.F c h i) (x i).args.isEmpty
    (en i) (before (t i)) (device (t i)) (byte (x i) (t i)) (choice (x i) (t i) (en i))
  rw [l,r]
  simp only [fill,model] at p q ⊢
  rw [p,q]
  rfl

end Uxn.ZK.Proof.Universal.Controller.Compact
