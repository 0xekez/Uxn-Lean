import ZKVM.Proof.Universal.Transform
import ZKVM.Proof.Universal.Adjacent.Order

/-! The column transform splits on the least significant bit. Lay out
a coset once, with one contiguous row per numeric index. A branch of
the transpose writes a strided subset of a single destination array.
Both arbitrary and translated AIR accesses then read a row once. -/
namespace Uxn.ZK.Proof.Universal.Geometry
open Proximity Constraint Uxn.ZK.Proof.Additive

namespace Coset
open Adjacent
open Transform (Tree)
variable {A : Type} {d k m : Nat}

abbrev addr (d : Nat) (i : Fin (2^d)) : VectorBits d := row d i

private def child (b : Bool) (i : Fin (2^d)) : Fin (2^(d+1)) :=
  ⟨2*i.val + b.toNat,by rw [Nat.pow_succ']; cases b <;> simp; omega⟩

private theorem children (i : Fin (2^(d+1))) : ∃ b j, i = child (d := d) b j := by
  have le := i.isLt
  have size : 2^(d+1) = 2*2^d := Nat.pow_succ'
  let j : Fin (2^d) := ⟨i.val/2,by omega⟩
  by_cases r : i.val % 2 = 0
  · exact ⟨false,j,Fin.ext (by simp [child,j]; omega)⟩
  · exact ⟨true,j,Fin.ext (by simp [child,j]; omega)⟩

private theorem child_row (b : Bool) (i : Fin (2^d)) :
    addr (d+1) (child b i) = Cube.push (m := d) b (addr d i) := by
  funext j
  cases j using Fin.cases with
  | zero =>
    change (child b i).val.testBit 0 = b
    cases b <;> simp [child,Nat.testBit_zero]
  | succ j =>
    have half : (child b i).val / 2 = i.val := by cases b <;> simp [child]; omega
    change (child b i).val.testBit (j.val+1) = i.val.testBit j.val
    rw [Nat.testBit_add_one,half]

private def part (b : Bool) : Tree A (d+1) → Tree A d
  | .pair l r => if b then r else l

private theorem part_read (w : Tree A (d+1)) (b : Bool) (i : VectorBits d) :
    (part b w).get i = w.get (Cube.push b i) := by
  cases w
  exact (Uxn.ZK.Proof.Additive.Table.get_pair ..).symm

private def single : Tree A 0 → A
  | .one x => x

private theorem single_read (w : Tree A 0) (i : Row 0) :
    single w = w.get i := by cases w; rfl

/-- A single pass over all column trees. A recursive call with first
row `a` and stride `s` writes row `a + s*i` for each local index `i`. -/
private def spread : {d : Nat} → Nat → Nat → Vector (Tree A d) k →
    Vector (Vector A k) m → Vector (Vector A k) m
  | 0, a, _, x, y => y.setIfInBounds a (x.map single)
  | _+1, a, s, x, y =>
    let low := spread a (s*2) (x.map (part false)) y
    spread (a+s) (s*2) (x.map (part true)) low

private theorem address (a s : Nat) (i : Fin (2^d)) (b : Bool) :
    a + s*(child b i).val = (if b then a+s else a) + (s*2)*i.val := by
  cases b <;> simp [child,Nat.mul_add,Nat.mul_assoc]; omega

private theorem untouched (a s : Nat) (x : Vector (Tree A d) k)
    (y : Vector (Vector A k) m) (j : Fin m)
    (outside : ∀ i : Fin (2^d), a+s*i.val ≠ j.val) :
    (spread a s x y)[j.val] = y[j.val] := by
  induction d generalizing a s y with
  | zero =>
    rw [spread,Vector.getElem_setIfInBounds_ne j.isLt]
    simpa using outside ⟨0,by decide⟩
  | succ d ih =>
    rw [spread,ih,ih]
    · intro i; simpa only [address,Bool.false_eq_true,if_false] using outside (child false i)
    · intro i; simpa only [address,if_true] using outside (child true i)

private theorem placed (a s : Nat) (x : Vector (Tree A d) k)
    (y : Vector (Vector A k) m) (j : Fin m) (q : Fin k) (pos : 0 < s)
    (i : Fin (2^d)) (eq : a+s*i.val = j.val) :
    (spread a s x y)[j.val][q.val] = x[q.val].get (addr d i) := by
  induction d generalizing a s y with
  | zero =>
    have lt := i.isLt
    have bound : i.val < 1 := lt
    have same : a = j.val := by rw [show i.val = 0 by omega] at eq; simpa using eq
    rw [spread,Vector.getElem_setIfInBounds j.isLt,if_pos same,Vector.getElem_map,single_read]
  | succ d ih =>
    obtain ⟨b,i,rfl⟩ := children i
    rw [address] at eq
    rw [spread,child_row,← part_read (x[q.val]) b (addr d i)]
    cases b
    · simp only [Bool.false_eq_true,if_false] at eq
      rw [untouched]
      · rw [ih _ _ _ _ (by omega) i eq,Vector.getElem_map]
      intro r outside
      have e : a+s*(2*r.val+1) = a+s*(2*i.val) := by
        simp only [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc]
        omega
      have := Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel e)
      omega
    · simp only [if_true] at eq
      rw [ih _ _ _ _ (by omega) i eq,Vector.getElem_map]

def rows [Zero A] (x : Fin k → Tree A d) : Vector (Vector A k) (2^d) :=
  spread 0 1 (Vector.ofFn x) (Vector.replicate _ (Vector.replicate _ 0))

theorem rows_get [Zero A] (x : Fin k → Tree A d) (i : Fin (2^d)) (q : Fin k) :
    (rows x)[i.val][q.val] = (x q).get (addr d i) := by
  rw [rows,placed _ _ _ _ _ q (by decide) i (by simp),Vector.getElem_ofFn]


private def tabulate (f : Fin m → A) :
    {d : Nat} → (a s : Nat) → (∀ i : Fin (2^d), a+s*i.val < m) → Tree A d
  | 0, a, _, ok => .one (f ⟨a,by simpa using ok ⟨0,by decide⟩⟩)
  | d+1, a, s, ok =>
    .pair (tabulate f a (s*2) (fun i => by
        simpa only [address,Bool.false_eq_true,if_false] using ok (child false i)))
      (tabulate f (a+s) (s*2) (fun i => by simpa only [address,if_true] using ok (child true i)))

private theorem tabulate_get (f : Fin m → A) (a s : Nat)
    (ok : ∀ i : Fin (2^d), a+s*i.val < m) (i : Fin (2^d)) :
    (tabulate f a s ok).get (addr d i) = f ⟨a+s*i.val,ok i⟩ := by
  induction d generalizing a s with
  | zero =>
    rw [tabulate,Uxn.ZK.Proof.Additive.Table.get]
    exact congrArg f (Fin.ext (by simp))
  | succ d ih =>
    obtain ⟨b,i,rfl⟩ := children i
    rw [tabulate,child_row,Uxn.ZK.Proof.Additive.Table.get_pair]
    cases b
    · rw [if_neg (by decide),ih]
      exact congrArg f (Fin.ext (address a s i false).symm)
    · rw [if_pos rfl,ih]
      exact congrArg f (Fin.ext (address a s i true).symm)

def fill (f : Fin (2^d) → A) : Tree A d :=
  tabulate f 0 1 fun i => by simp

theorem fill_get (f : Fin (2^d) → A) (i : Fin (2^d)) :
    (fill f).get (addr d i) = f i := by
  rw [fill,tabulate_get]
  exact congrArg f (Fin.ext (by simp))

def shift (mask i : Fin (2^d)) : Fin (2^d) :=
  ⟨i.val ^^^ mask.val,Nat.xor_lt_two_pow i.isLt mask.isLt⟩

theorem shift_row (mask : Row d) (i : Fin (2^d)) :
    row d (shift (index mask) i) = Cube.flip mask (row d i) := by
  funext j
  change (i.val ^^^ (index mask).val).testBit j.val = xor (i.val.testBit j.val) (mask j)
  rw [Nat.testBit_xor]
  exact congrArg _ (congrFun (row_index mask) j)

end Coset


variable {c h k s : Nat} {slots : Fin s → Row h}

/-- Quantities independent of which group of AIR equations is scored. -/
structure Coset.Sample (c h k : Nat) where
  rows : Vector (Vector (Scalar c h) k) (2^h)
  points : Vector (Scalar c h) (2^h)
  den : Scalar c h

def cosetCache (v : Fin k → DataAt c h) (t : Scalar c h) : Coset.Sample c h k :=
  let u := subspace c 0 (h+1)
  ⟨Coset.rows (d := h) (fun j => v j t),
    Vector.ofFn (fun i => values u t (Adjacent.row h i)),
    (u.vanish (t-outside c 0 (h+1)))⁻¹⟩

variable (g : Air (grid c slots) (Fin k)) (z : Scalar c h)

/-- Pass the two row vectors by value so each projection in the AIR
is a single indexed read, even for high fan-out gates. -/
@[noinline] private def score (a : Fin s) (p : Scalar c h)
    (x y : Vector (Scalar c h) k) :=
  fold z (g.run a p (fun j => x[j.val]) (fun j => y[j.val]))

def evalGroup (w : Coset.Sample c h k) (a : Fin s) : Cells c h :=
  let mask := Adjacent.index (slots a)
  Coset.fill (d := h) fun i =>
    let j := Coset.shift mask i
    score g z a w.points[i.val] w.rows[i.val] w.rows[j.val] * w.den

def fastGroup (v : Fin k → DataAt c h) (a : Fin s) : DataAt c h :=
  fun t => evalGroup g z (cosetCache v t) a

theorem rawGroup_fast (v : Fin k → DataAt c h) (a : Fin s) :
    fastGroup g z v a = rawGroup g z v a := by
  funext t
  apply Transform.ext
  intro i
  obtain ⟨r,rfl⟩ : ∃ r : Fin (2^h), i = Adjacent.row h r :=
    ⟨Adjacent.index i,(Adjacent.row_index i).symm⟩
  have read (b : Fin (2^h)) :
      (fun j : Fin k => (cosetCache v t).rows[b.val][j.val]) =
       fun j => (Vector.ofFn (fun l => v l t))[j.val].get (Adjacent.row h b) := by
    funext j
    rw [Vector.getElem_ofFn]
    exact Coset.rows_get (d := h) (fun l => v l t) b j
  have point : (cosetCache v t).points[r.val] =
      values (subspace c 0 (h+1)) t (Adjacent.row h r) := by
    simp only [cosetCache,Vector.getElem_ofFn]
  rw [rawGroup,Uxn.ZK.Proof.Additive.Table.get_build,fastGroup,evalGroup]
  erw [Coset.fill_get _ r]
  dsimp only [score]
  rw [read,read,point,Coset.shift_row]
  rfl

/-- Construct all shifts with shared storage for exactly the three
cosets consumed by the quotient. Other requests have the same semantics
as `fastGroup`, including for an arbitrary input column family. -/
def groups (v : Fin k → DataAt c h) : Vector (DataAt c h) s :=
  let b := second c 0 (h+1)
  let t := third c 0 (h+1)
  let zero := cosetCache v 0
  let left := cosetCache v b
  let right := cosetCache v t
  Vector.ofFn fun a x =>
    if x = 0 then evalGroup g z zero a else
    if x = b then evalGroup g z left a else
    if x = t then evalGroup g z right a else
    fastGroup g z v a x

theorem groups_get (v : Fin k → DataAt c h) (a : Fin s) :
    (groups g z v)[a.val] = rawGroup g z v a := by
  rw [← rawGroup_fast]
  funext x
  simp only [groups,Vector.getElem_ofFn,fastGroup]
  split_ifs with eq eq eq
  · rw [eq]
  · rw [eq]
  · rw [eq]
  · rfl

end Uxn.ZK.Proof.Universal.Geometry
