import ZKVM.Proof.Rounds.Down

/-! Compare a short field against a possibly long public input.
Only if the label fits in the field do we use local string operations. -/
namespace Uxn.ZK.Proof.Compute
variable {I : Type} {u : Env I} {x y : I → Bits}

theorem Computes.equal (a : Computes u x) (b : Computes u y) :
    Bit u (fun i => x i == y i) := by
  let p := fun i (j : Fin (x i).length) =>
    (x i)[j.val]?.getD false == (y i)[j.val]?.getD false
  have check : Bit u (fun i => decide (∀ j, p i j = true)) := by
    refine a.length.all p ?_
    intro J d f t access idx
    exact ((a.pull access).atBit idx).binary ((b.pull access).atBit idx) (· == ·)
  refine ((a.length.eq b.length).binary check (· && ·)).congr fun i => ?_
  simp only [List.cons.injEq,and_true]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,p,beq_iff_eq]
  constructor
  · rintro ⟨len,same⟩
    apply List.ext_getElem len
    intro j hx hy
    simpa [List.getElem?_eq_getElem hx,List.getElem?_eq_getElem hy] using same ⟨j,hx⟩
  · intro eq
    simp [eq]

theorem Computes.compact (a : Computes u x) (b : Computes u y) :
    Computes u (fun i => Serial.compact (x i) (y i)) := by
  have n := b.length.sub a.length
  exact ((b.drop n).equal a).ite ((b.take n).cons true) (b.cons false)

end Uxn.ZK.Proof.Compute

namespace Uxn.ZK.Proof.Stream
open Compiler Compute
open private discard inspect cost from ZKVM.Proof.Compute.Bit
variable {I : Type} {e : Source I} {x y : I → Bits} {n : I → Nat}

theorem Produces.tail (a : Produces e x) : Produces e (fun i => (x i).tail) := by
  refine a.apply (Routine.choose discard) (Fits.const 3) ?_
  intro i
  cases x i with
  | nil =>
    exact Routine.choose_nil (f := discard) (n := 1)
      (fun i k w => Routine.put_bit i k w false)
  | cons b x =>
    exact Routine.choose_bit (f := discard) (b := b) (n := 1)
      (fun _ _ _ => Routine.given _ ())

theorem Produces.head (a : Produces e x) (f : Option Bool → Bool) :
    Flag e (fun i => f (x i).head?) := by
  have size : Fits e.toClock (fun i => cost (x i)) := by
    refine ((Fits.left (Poly.const 3) a.fits).add (Fits.const 9)).mono ?_
    intro i
    cases x i <;> simp only [cost,List.length_cons,List.length_nil] <;> omega
  refine a.apply (Routine.choose (inspect f)) size ?_
  intro i
  change (Routine.choose (inspect f)).Carries (Compiler.frame (x i)) (cost (x i)) (Compiler.frame [f (x i).head?])
  cases x i with
  | nil =>
    exact Routine.choose_nil (f := inspect f) (n := 4)
      (fun i k w => Routine.pushed i k w (Compiler.frame [f none]))
  | cons b x =>
    exact Routine.choose_bit (f := inspect f) (b := b)
      (Routine.constant_cost x [f (some b)])

theorem Produces.drop (a : Produces e x) (num : Counter e n) :
    Produces e (fun i => (x i).drop (n i)) := by
  refine num.iterate (fun i t => (x i).drop t) (by simpa using a)
    ⟨_,a.fits,fun _ _ _ => by simp⟩ ?_
  intro J d f t _ _ _ prev
  exact prev.tail.congr fun _ => List.tail_drop

theorem Produces.short (a : Produces e x) (num : Counter e n) :
    Flag e (fun i => decide ((x i).length ≤ n i)) := by
  refine ((a.drop num).head Option.isNone).congr fun i => ?_
  simp only [List.head?_drop,List.cons.injEq,and_true]
  exact Bool.eq_iff_iff.mpr (by simp)

theorem Produces.compact (a : Produces e x) (b : Produces e y)
    (size : Poly e.scale (fun i => (y i).length)) :
    Produces e (fun i => Serial.compact (x i) (y i)) := by
  apply (a.short ⟨size,b.length⟩).cases
  · let test := fun i => decide ((x i).length ≤ (y i).length) = true
    have small : Poly (e.on test).scale (fun i => (x i.val).length) :=
      (size.map Subtype.val).mono fun i => of_decide_eq_true i.property
    obtain ⟨u,p,_,left⟩ := (Params.empty _).extend (a.on test) small
    obtain ⟨z,q,l,right⟩ := p.extend (b.on _) (size.map Subtype.val)
    exact q.get ((left.pull l).compact right)
  · refine ((b.on _).cons false).congr fun i => ?_
    have lt := Nat.lt_of_not_ge (of_decide_eq_false i.property)
    have diff : y i.val ≠ x i.val := fun eq => lt.ne (congrArg List.length eq)
    simp [Serial.compact,Nat.sub_eq_zero_of_le lt.le,diff]

end Uxn.ZK.Proof.Stream
