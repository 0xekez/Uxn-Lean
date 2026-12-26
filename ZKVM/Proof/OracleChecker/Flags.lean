import ZKVM.Proof.OracleChecker.Authenticate

/-! Public fields may be long. Compare them in one pass and keep
only a bit for subsequent decisions. -/
namespace Uxn.ZK.Proof.Stream
open Compiler Compute
variable {I : Type} {e : Source I} {b c : I → Bool} {x y : I → Bits}

theorem Flag.unary (a : Flag e b) (f : Bool → Bool) : Flag e (fun i => f (b i)) :=
  (a.head (fun o => f (o.getD false))).congr fun _ => rfl

theorem Flag.ite (a : Flag e b) (left : Produces e x) (right : Produces e y) :
    Produces e (fun i => if b i then x i else y i) := by
  apply a.cases
  · exact (left.on _).congr fun i => (if_pos i.property).symm
  · exact (right.on _).congr fun i => (if_neg (Bool.eq_false_iff.mp i.property)).symm

theorem Flag.binary (a : Flag e b) (d : Flag e c) (f : Bool → Bool → Bool) :
    Flag e (fun i => f (b i) (c i)) :=
  (a.ite (d.unary (f true)) (d.unary (f false))).congr
    fun i => by dsimp only; cases b i <;> rfl

theorem Produces.equal (a : Produces e x) (d : Produces e y) :
    Flag e (fun i => x i == y i) := by
  have s := a.strip d
  have first : Flag e (fun i => Routine.matchesHead (x i) (y i)) :=
    s.head (fun o => o.getD false)
  refine (first.binary (s.tail.head Option.isNone) (· && ·)).congr fun i => ?_
  simp only [List.cons.injEq,and_true,List.tail_cons]
  apply Bool.eq_iff_iff.mpr
  simp only [Routine.matchesHead,
    Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  constructor
  · rintro ⟨eq,done⟩
    have emp : (y i).drop (x i).length = [] := by simpa using done
    rw [emp,List.append_nil] at eq
    exact eq.symm
  · intro eq
    simp [eq]

end Uxn.ZK.Proof.Stream
