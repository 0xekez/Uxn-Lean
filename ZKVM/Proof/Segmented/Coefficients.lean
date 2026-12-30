import ZKVM.Proof.Segmented.Coefficients.Packed
import ZKVM.Proof.Segmented.Rows

/-! Keep both transforms for each private column behind one column reader.
The vector of expanded trees is the logical reference, never an intermediate
in the column-at-a-time implementation. -/

namespace Uxn.ZK.Proof.Segmented
open Universal Universal.Geometry Universal.Transform Universal.Streaming Universal.Circuit
open Uxn.ZK.Proof.Additive (Table)

structure Columns (c h k : Nat) where
  get : Fin k → Pair c h

namespace Columns
variable {c h k l : Nat}

def unpack (x : Columns c h k) : Coefficients c h k := Vector.ofFn x.get

@[simp] theorem unpack_get (x : Columns c h k) (j : Fin k) : x.unpack[j.val] = x.get j :=
  Vector.getElem_ofFn ..

def ofVector (x : Coefficients c h k) : Columns c h k := ⟨x.get⟩

@[simp] theorem unpack_ofVector (x : Coefficients c h k) : (ofVector x).unpack = x := by
  apply Vector.ext
  intro i hi
  rw [unpack,Vector.getElem_ofFn]
  rfl

def join (x : Columns c h k) (y : Columns c h l) : Columns c h (k+l) :=
  ⟨Fin.append x.get y.get⟩

@[simp] theorem unpack_join (x : Columns c h k) (y : Columns c h l) :
    (x.join y).unpack = Streaming.join x.unpack y.unpack := by
  have access {m : Nat} (z : Columns c h m) : z.unpack.get = z.get := by
    funext j
    exact z.unpack_get j
  simp only [Streaming.join,access]
  rfl

private def flatten {α : Type} : {d : Nat} → Table α d → Array α → Array α
  | _, .one a, xs => xs.push a
  | _, .pair u v, xs => flatten v (flatten u xs)

private def read {α : Type} [Zero α] (xs : @& Array α) : (d : Nat) → Nat → Nat → Table α d
  | 0, i, _ => .one (if hi : i < xs.size then xs[i] else 0)
  | d+1, i, len =>
    let half := len / 2
    .pair (read xs d i half) (read xs d (i+half) half)

private theorem flat_size {α : Type} {d : Nat} (t : Table α d) (xs : Array α) :
    (flatten t xs).size = xs.size + 2^d := by
  induction t generalizing xs with
  | one => simp [flatten]
  | pair _ _ l r => rw [flatten,r,l,Nat.pow_succ]; omega

private theorem flatten_append {α : Type} {d : Nat} (u : Table α d) (a b : Array α) :
    flatten u (a ++ b) = a ++ flatten u b := by
  induction u generalizing b with
  | one => simp [flatten]
  | pair _ _ l r => rw [flatten,l,r,flatten]

private theorem read_flat {α : Type} [Zero α] {d : Nat} (t : Table α d) (xs ys : Array α) :
    read (flatten t xs ++ ys) d xs.size (2^d) = t := by
  induction t generalizing xs ys with
  | one a =>
    have lt : xs.size < (xs.push a ++ ys).size := by simp; omega
    rw [flatten,read,dif_pos lt,Array.getElem_append_left (by simp),Array.getElem_push_eq]
  | @pair d t u l r =>
    have eq : flatten u (flatten t xs) = flatten t xs ++ flatten u #[] := by
      simpa using flatten_append u (flatten t xs) #[]
    have half : 2^(d+1)/2 = 2^d := by rw [pow_succ,Nat.mul_div_cancel _ (by decide : 0 < 2)]
    rw [flatten,read,half,← flat_size,r,eq,Array.append_assoc,l]

private def arrays (x : Table (Scalar c h) h) := flatten x (Array.mkEmpty (2^h))

private theorem read_arrays (x : Table (Scalar c h) h) :
    read (arrays (c := c) (h := h) x) h 0 (2^h) = x := by
  simpa [arrays] using read_flat x (Array.mkEmpty (2^h)) #[]

@[noinline] def flat (p : Setup c h) (t : PrivateRows c h k) (m : Fin k → Cells c h) :
    Columns c h k :=
  let pairs := Gates.distribute 4 fun j : Fin k =>
    (arrays (c := c) (h := h) (wordForward p.left (materializeColumn (t j))),
      arrays (c := c) (h := h) (wordForward p.right (m j)))
  let len := 2^h
  ⟨fun j => (read pairs[j.val].1 h 0 len,read pairs[j.val].2 h 0 len)⟩

@[simp] theorem unpack_flat (p : Setup c h) (t : PrivateRows c h k) (m : Fin k → Cells c h) :
    (flat p t m).unpack = Streaming.coefficients p t m := by
  apply Vector.ext
  intro i hi
  simp only [unpack,flat,Streaming.coefficients,Stripe.generate_eq,Gates.distribute_eq,Vector.getElem_ofFn,read_arrays]
  rfl

/-- Compress each transform immediately, leaving only the packed pair in
the vector. A read reconstructs the two trees for one column. -/
@[noinline] def build (p : Setup c h) (t : PrivateRows c h k) (m : Fin k → Cells c h) :
    Columns c h k :=
  let width := (FieldAt c h).width
  let pairs := Gates.distribute 4 fun j : Fin k =>
    (Packed.pack (w := width) (d := h) (wordForward p.left (materializeColumn (t j))),
      Packed.pack (w := width) (d := h) (wordForward p.right (m j)))
  ⟨fun j => (Packed.unpack width h pairs[j.val].1, Packed.unpack width h pairs[j.val].2)⟩

@[simp] theorem unpack_build (p : Setup c h) (t : PrivateRows c h k) (m : Fin k → Cells c h) :
    (build p t m).unpack = Streaming.coefficients p t m := by
  apply Vector.ext
  intro i hi
  simp only [unpack,build,Streaming.coefficients,Stripe.generate_eq,Gates.distribute_eq,Vector.getElem_ofFn]
  erw [Packed.unpack_pack,Packed.unpack_pack]
  rfl

end Columns
end Uxn.ZK.Proof.Segmented
