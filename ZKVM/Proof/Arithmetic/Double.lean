import ZKVM.Proof.Arithmetic.Matrix

/-!
Construct the next multiplication table using arithmetic at the
current level. Both the limb split and recombination use the exact
encoding of the quadratic extension.
-/
namespace Uxn.ZK.Proof.Arithmetic
open Proximity Compute

theorem write_double (f : Binary) (x : f.Double) :
    f.double.write x = f.write x.re ++ f.write x.im := by
  change List.ofFn (Fin.append (f.encode.symm x.re) (f.encode.symm x.im)) = _
  rw [List.ofFn_add]
  congr 1
  · exact congrArg List.ofFn (funext (Fin.append_left _ _))
  · exact congrArg List.ofFn (funext (Fin.append_right _ _))

variable {I : Type} {e : Env I} {f : I → Binary}
    {x y : (i : I) → (f i).Double}

def Extended (e : Env I) (f : I → Binary) (x : (i : I) → (f i).Double) :=
  Value e (fun i => (f i).double) x

theorem pair (re : Value e f (fun i => (x i).re)) (im : Value e f (fun i => (x i).im)) :
    Extended e f x :=
  (re.append im).congr fun i => (write_double _ (x i)).symm

theorem Extended.re (h : Extended e f x) (w : Width e f) :
    Value e f (fun i => (x i).re) := by
  refine (Computes.take h w).congr ?_
  intro i
  change ((f i).double.write (x i)).take (f i).width = _
  rw [write_double,← (f i).write_length (x i).re,List.take_left]

theorem Extended.im (h : Extended e f x) (w : Width e f) :
    Value e f (fun i => (x i).im) := by
  refine (Computes.drop h w).congr ?_
  intro i
  change ((f i).double.write (x i)).drop (f i).width = _
  rw [write_double,← (f i).write_length (x i).re,List.drop_left]

theorem Ready.extendedMul (r : Ready e f) (a : Extended e f x) (b : Extended e f y) :
    Extended e f (fun i => x i * y i) := by
  have xr := a.re r.width
  have xi := a.im r.width
  have yr := b.re r.width
  have yi := b.im r.width
  apply pair
  · exact (r.mul xr yr).add (r.mul (r.mul r.delta xi) yi)
  · simp only [QuadraticAlgebra.im_mul,one_mul]
    exact ((r.mul xr yi).add (r.mul xi yr)).add (r.mul xi yi)

theorem Ready.make (one : Value e f (fun _ => 1)) (delta : Value e f (fun i => (f i).delta))
    (mul : ∀ {J : Type} {d : Env J} (a : J → I), Access e d a →
      ∀ u v : (j : J) → Fin (f (a j)).width,
        Count d (fun j => (u j).val) → Count d (fun j => (v j).val) →
        Value d (fun j => f (a j)) (fun j => unit (f (a j)) (u j) * unit (f (a j)) (v j))) :
    Ready e f := by
  have w := one.width
  apply one.pair
  apply delta.pair
  refine Compute.build (f := fun i => row (f i)) w (w.bound.mul w.bound)
    (fun i => row_size (f i)) ?_
  intro J d a u access j
  have h := w.pull access
  refine Compute.build (f := fun i k =>
    (f (a i)).write (unit (f (a i)) (u i) * unit (f (a i)) k))
    h h.bound (fun i _ => (f (a i)).write_length _) ?_
  intro K c b v more k
  exact mul _ (access.trans more) (fun i => u (b i)) v (j.pull more) k

theorem Ready.double (r : Ready e f) : Ready e (fun i => (f i).double) := by
  have one : Extended e f (fun _ => 1) := pair r.one r.zero
  have delta : Extended e f (fun i => (f i).double.delta) := pair r.zero r.delta
  refine Ready.make one delta ?_
  intro J d a access u v j k
  have h := r.pull access
  have w : Width d (fun i => (f (a i)).double) := h.width.add h.width
  exact h.extendedMul (x := fun i => unit (f (a i)).double (u i))
    (y := fun i => unit (f (a i)).double (v i)) (Value.basis w u j) (Value.basis w v k)

end Uxn.ZK.Proof.Arithmetic
