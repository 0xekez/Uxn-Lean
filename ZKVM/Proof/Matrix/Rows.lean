import ZKVM.Proof.Matrix.Collect

/-! Row-major field matrices with a shared address and one salt per row. -/
namespace Uxn.ZK.Proof.Batch
open Compiler Compute Uxn.ZK.Proof.Stream Proximity Arithmetic Domain
variable {I J : Type} {e : Source I} {a : Source J} {u : Env I} {d k : I → Nat}
  {f : I → Binary} {v w : (i : I) → Fin (k i) → VectorBits (d i) → (f i).K}

def row {k : Nat} (f : Binary) (x : Fin k → f.K) := blocks (fun j => f.write (x j))

theorem row_eq {k : Nat} (f : Binary) (x : Fin k → f.K) :
    row f x = symbols f (List.ofFn x) := by
  rw [row,blocks,symbols,List.flatMap_def,List.map_ofFn]
  rfl

theorem row_length {k : Nat} (f : Binary) (x : Fin k → f.K) :
    (row f x).length = k*f.width := blocks_length (fun _ => f.write_length _)

theorem known {x : (i : I) → Fin (k i) → (f i).K} (num : Count u k)
    (h : Computes u (fun i => row (f i) (x i))) :
    Known u f (fun i => List.ofFn (x i)) :=
  ⟨num.congr (fun _ => by simp),h.congr (fun _ => row_eq ..)⟩

def Matrix (e : Source I) (f : I → Binary) {d k : I → Nat}
    (v : (i : I) → Fin (k i) → VectorBits (d i) → (f i).K) :=
  Table e (fun i x => row (f i) (fun j => v i j x))

namespace Matrix

theorem pull (m : Matrix e f v) {g : J → I} (l : Link e a g) :
    Matrix a (fun j => f (g j)) (fun j => v (g j)) := Table.pull m l

theorem eq (m : Matrix e f v) (same : ∀ i, v i = w i) : Matrix e f w :=
  (funext same : v = w) ▸ m

theorem collect (params : Params e u) (dim : Count u d) (rows : Fits e.toClock (fun i => 2^d i))
    (num : Count u k) (width : Width u f)
    (each : ∀ {J : Type} {a : Source J} {z : Env J} (g : J → I) (j : (x : J) → Fin (k (g x))),
      Link e a g → Params a z → Access u z g → Count z (fun x => (j x).val) →
      Column a (fun x => f (g x)) (fun x => v (g x) (j x))) :
    Matrix e f v :=
  Table.collect params dim rows num width.bound (fun i j x => (f i).write (v i j x))
    (fun i _ _ => (f i).write_length _) each

theorem column (m : Matrix e f v) (params : Params e u) (width : Width u f)
    (j : (i : I) → Fin (k i)) (idx : Count u (fun i => (j i).val)) :
    Column e f (fun i => v i (j i)) := by
  unfold Column
  refine Table.map m params ?_
  intro J a g x access _ data
  exact Computes.block (f := fun t z => (f (g t)).write (v (g t) z (x t)))
    data (width.pull access) (fun t _ => (f (g t)).write_length _) (fun t => j (g t))
    (idx.pull access)

theorem salted {salt : (i : I) → VectorBits (d i) → Bits}
    (m : Matrix e f v) (r : Table e salt) :
    Table e (fun i x => Columns.encodeRow (f i) (fun j => v i j x) (salt i x)) := by
  refine (Table.zip m r).map (Params.empty e) ?_
  intro J a g x _ _ data
  exact (data.first.append data.second).congr fun _ => by simp only [Columns.encodeRow,block_eq,row]

end Matrix
end Uxn.ZK.Proof.Batch
