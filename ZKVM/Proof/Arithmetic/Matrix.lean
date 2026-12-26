import ZKVM.Proof.Arithmetic.Sum

/-!
Field operations from polynomial-size data. The entry at (i,j)
is a field element, the product of the ith and jth basis vectors.
-/
namespace Uxn.ZK.Proof.Arithmetic
open Proximity Compute

def row (f : Binary) (i : Fin f.width) :=
  blocks fun j => f.write (unit f i * unit f j)

def matrix (f : Binary) := blocks (row f)

def description (f : Binary) :=
  Compiler.pair (f.write 1) (Compiler.pair (f.write f.delta) (matrix f))

theorem row_size (f : Binary) (i : Fin f.width) :
    (row f i).length = f.width*f.width := blocks_length fun _ => f.write_length _

theorem size (f : Binary) :
    (description f).length = 2*f.width+1+(2*f.width+1+f.width*(f.width*f.width)) := by
  simp only [description,Compiler.pair_length,Binary.write_length,matrix,blocks_length (row_size f)]

variable {I J : Type} {e : Env I} {d : Env J} {f : I → Binary} {a : J → I}

def Ready (e : Env I) (f : I → Binary) :=
  Computes e (fun i => description (f i))

namespace Ready

theorem pull (r : Ready e f) (access : Access e d a) : Ready d (fun j => f (a j)) :=
  Computes.pull (f := a) r access

theorem one (r : Ready e f) : Value e f (fun _ => 1) := Computes.first r

theorem width (r : Ready e f) : Width e f := r.one.width

theorem zero (r : Ready e f) : Value e f (fun _ => 0) := Value.zero r.width

theorem delta (r : Ready e f) : Value e f (fun i => (f i).delta) :=
  Computes.first (Computes.second r)

theorem table (r : Ready e f) : Computes e (fun i => matrix (f i)) :=
  Computes.second (Computes.second r)

theorem entry (r : Ready e f) (u v : (i : I) → Fin (f i).width)
    (j : Count e (fun i => (u i).val)) (k : Count e (fun i => (v i).val)) :
    Value e f (fun i => unit (f i) (u i) * unit (f i) (v i)) := by
  have cell : Computes e (fun i => row (f i) (u i)) :=
    Computes.block (f := fun i => row (f i)) r.table (r.width.mul r.width)
      (fun i => row_size (f i)) u j
  exact Computes.block (f := fun i t => (f i).write (unit (f i) (u i) * unit (f i) t))
    cell r.width (fun i _ => (f i).write_length _) v k

theorem mul (r : Ready e f) {x y : (i : I) → (f i).K} (s : Value e f x) (t : Value e f y) :
    Value e f (fun i => x i * y i) := by
  refine Value.eq (y := fun i => x i * y i) (x := fun i => ∑ j, ∑ k,
    if (f i).encode.symm (x i) j && (f i).encode.symm (y i) k then
      unit (f i) j * unit (f i) k else 0) ?_ (fun i => (product (f i) _ _).symm)
  refine Value.sum r.width r.width (fun i j => ∑ k,
    if (f i).encode.symm (x i) j && (f i).encode.symm (y i) k then
      unit (f i) j * unit (f i) k else 0) ?_
  intro J d a u access j
  have h := (r.pull access).width
  refine Value.sum h h (fun i k =>
    if (f (a i)).encode.symm (x (a i)) (u i) && (f (a i)).encode.symm (y (a i)) k then
      unit (f (a i)) (u i) * unit (f (a i)) k else 0) ?_
  intro K c b v more k
  have both := access.trans more
  have known := r.pull both
  exact Value.select
    (((s.pull both).coord (fun i => u (b i)) (j.pull more)).binary
      ((t.pull both).coord v k) (· && ·))
    (known.entry (fun i => u (b i)) v (j.pull more) k) known.zero

end Ready
end Uxn.ZK.Proof.Arithmetic
