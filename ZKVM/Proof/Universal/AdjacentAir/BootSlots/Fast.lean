import ZKVM.Proof.Universal.AdjacentAir.BootSlots
import ZKVM.Proof.Universal.Wide.Transform
import ZKVM.Proof.Universal.Direct
import Std.Data.TreeMap

/-! Precompute the public ROM polynomials for the prover's three
quotient cosets. Each wire needs just one forward transform and three
inverse transforms. Keys use the exact binary representation of the
field element so this index introduces no collision allowance. -/
namespace Uxn.ZK.Proof.Universal.AdjacentAir.BootSlots
open Geometry Adjacent Cpu.Air Polynomial
open Uxn.ZK.Proof.Additive (Table values Represents transfer_correct second third)
open Constraint (subspace outside)
variable {c h k : Nat}

abbrev Word (c h : Nat) := Vector (Scalar c h) 34
abbrev Cache (c h : Nat) := Std.TreeMap Nat (Word c h)

def key (t : Scalar c h) : Nat :=
  (index (h := (FieldAt c h).width) ((FieldAt c h).encode.symm t)).val

theorem key_inj : Function.Injective (key (c := c) (h := h)) := by
  intro t s eq
  exact (FieldAt c h).encode.symm.injective
    ((order (FieldAt c h).width).symm.injective (Fin.ext eq))

def privateCol (c h : Nat) (xs : Array Access) (j : Fin 34) : Cells c h :=
  Table.build fun a => encode (Scalar c h) xs[(index a).val]? j

private def indexed (c h : Nat) (xs : Array Access) (j : Fin 34) : Cells c h :=
  Coset.fill (d := h) fun i => encode (Scalar c h) xs[i.val]? j

@[csimp] private theorem indexed_eq : privateCol = indexed := by
  funext c h xs j
  simp only [privateCol,← Circuit.column_eq,Circuit.materializeColumn,index_row,indexed]
  rfl

/-- These public columns have no second mask polynomial. With the same
column on both inputs, the normalized inverse transfers that column
unchanged to the requested coset. -/
def coefficients (c h : Nat) (xs : Array Access) : Vector (Cells c h) 34 :=
  let plan := Transform.normalizedPrepare (subspace c 0 (h+1)) (outside c 0 (h+1))
  Vector.ofFn fun j => Transform.wordForward plan (privateCol c h xs j)

def columns (v : Vector (Cells c h) 34) (t : Scalar c h) : Vector (Cells c h) 34 :=
  let plan := Transform.normalizedPrepare (subspace c 0 (h+1)) t
  Vector.ofFn fun j => Transform.wordInverse 0 plan v[j.val] v[j.val]

def atRow (t : Scalar c h) (n : Fin (2^h)) :=
  values (subspace c 0 (h+1)) t (row h n)

def gather (v : Vector (Cells c h) 34) (n : Fin (2^h)) : Word c h :=
  Vector.ofFn fun j => v[j.val].get (row h n)

open private Transform.normalized_recenter from ZKVM.Proof.Universal.Normalized in
theorem gather_eq (xs : Array Access) (size : xs.size ≤ 2^h)
    (t : Scalar c h) (n : Fin (2^h)) :
    gather (columns (coefficients c h xs) t) n =
      Vector.ofFn (interpolate c h xs (atRow t n)) := by
  obtain ⟨q,small,eq⟩ := interpolate_small c h xs
  have ok (j : Fin 34) : Represents (subspace c 0 (h+1)) (outside c 0 (h+1))
      (privateCol c h xs j) (q j) := by
    intro a
    have value := interpolation c xs size (index a)
    rw [eq,point,row_index] at value
    rw [privateCol,Table.get_build]
    exact congrFun value.symm j
  apply Vector.ext
  intro j hj
  simp only [gather,columns,coefficients,Vector.getElem_ofFn,Transform.wordInverse_eq,
    Transform.wordForward_eq,Transform.normalized_recenter,Transform.blend_at,zero_mul,add_zero,eq]
  exact transfer_correct (small ⟨j,hj⟩) (ok ⟨j,hj⟩) t (row h n)

def fill (v : Vector (Cells c h) 34) (t : Scalar c h) (init : Cache c h) : Cache c h :=
  let cols := columns v t
  (List.finRange (2^h)).foldl
    (fun m n => m.insert (key (atRow t n)) (gather cols n)) init

def cache (c h : Nat) (xs : Array Access) : Cache c h :=
  let v := coefficients c h xs
  let a := fill v 0 ∅
  let b := fill v (second c 0 (h+1)) a
  fill v (third c 0 (h+1)) b

/-- On a given key a fold either hits the exact point or leaves its
existing record untouched. This also certifies coverage for every row. -/
theorem fill_at (xs : Array Access) (size : xs.size ≤ 2^h) (t s : Scalar c h)
    (m : Cache c h) :
    (fill (coefficients c h xs) t m)[key s]? =
      if ∃ n, atRow t n = s then some (Vector.ofFn (interpolate c h xs s))
      else m[key s]? := by
  classical
  unfold fill
  suffices ∀ ls : List (Fin (2^h)), ∀ a : Cache c h,
    (ls.foldl (fun b n => b.insert (key (atRow t n))
      (gather (columns (coefficients c h xs) t) n)) a)[key s]? =
    if ∃ n ∈ ls, atRow t n = s then some (Vector.ofFn (interpolate c h xs s))
    else a[key s]? by
    simpa using this (List.finRange (2^h)) m
  intro ls
  induction ls with
  | nil => simp
  | cons n ns ih =>
    intro a
    rw [List.foldl_cons,ih,Std.TreeMap.getElem?_insert,gather_eq xs size]
    simp only [compare_eq_iff_eq,key_inj.eq_iff,List.mem_cons]
    by_cases other : ∃ u ∈ ns, atRow t u = s
    · obtain ⟨u,mem,hit⟩ := other
      rw [if_pos ⟨u,mem,hit⟩,if_pos ⟨u,Or.inr mem,hit⟩]
    · rw [if_neg other]
      by_cases hit : atRow t n = s
      · rw [if_pos hit,if_pos ⟨n,Or.inl rfl,hit⟩,hit]
      · rw [if_neg hit,if_neg]
        rintro ⟨u,rfl|mem,eq⟩
        · exact hit eq
        · exact other ⟨u,mem,eq⟩

abbrev QuotientPoint (s : Scalar c h) :=
  (∃ n, atRow (0 : Scalar c h) n = s) ∨
  (∃ n, atRow (second c 0 (h+1)) n = s) ∨ (∃ n, atRow (third c 0 (h+1)) n = s)

theorem cache_at (xs : Array Access) (size : xs.size ≤ 2^h) (s : Scalar c h) :
    (cache c h xs)[key s]? = if QuotientPoint s then
      some (Vector.ofFn (interpolate c h xs s)) else none := by
  rw [cache,fill_at xs size,fill_at xs size,fill_at xs size]
  unfold QuotientPoint
  split_ifs <;> first | rfl | tauto

/-- Provers only query quotient points, as witnessed by `cache_hit`.
The sparse expression retains the AIR semantics at *all* field points,
including when the layout is built with an insufficient height. -/
def prepare (c h : Nat) (xs : Array Access) : Cache c h :=
  if xs.size ≤ 2^h then cache c h xs else ∅

theorem cache_hit {x : PublicInput} (height : bootClockBits x ≤ h)
    (s : Scalar c h) (hit : QuotientPoint s) :
    (prepare c h (boot x).toArray)[key s]? =
      some (Vector.ofFn (interpolate c h (boot x).toArray s)) := by
  have size : (boot x).toArray.size ≤ 2^h := by
    rw [List.size_toArray]
    exact (boot_fits height).trans (Nat.sub_le ..)
  rw [prepare,if_pos size,cache_at _ size,if_pos hit]

def fetch (xs : Array Access) (m : Cache c h) (t : Scalar c h) : Word c h :=
  match m[key t]? with
  | some w => w
  | none =>
    let marks := weights c h xs.size t
    Vector.ofFn (weighted xs marks)

theorem fetch_eq (xs : Array Access) (t : Scalar c h) :
    fetch xs (prepare c h xs) t = Vector.ofFn (interpolate c h xs t) := by
  by_cases size : xs.size ≤ 2^h
  · rw [fetch,prepare,if_pos size,cache_at _ size]
    by_cases hit : QuotientPoint t
    · rw [if_pos hit]
    · rw [if_neg hit]; rfl
  · rw [fetch,prepare,if_neg size]
    simp [interpolate]

@[noinline] def cached (x : PublicInput) (w : Cpu.Slot (Fin k)) (xs : Array Access)
    (m : Cache c h) (t : Scalar c h) (r : Lane (Scalar c h) k) : List (Scalar c h) :=
  let scale := 1 - suffix c h x t
  let expected := fetch xs m t
  let wires := Cpu.Slot.layout.symm w
  List.ofFn fun i => scale * r (wires i) - expected[i.val]

private def replaceRun {K : Type} [Field K] {d a : Nat} (b : Block K k d a)
    (run : K → Lane K k → List K) (same : run = b.run) : Block K k d a :=
  ⟨run,b.count,by rw [same]; exact b.bounded,by rw [same]; exact b.degree⟩

private theorem replaceRun_eq {K : Type} [Field K] {d a : Nat} (b : Block K k d a)
    (run : K → Lane K k → List K) (same : run = b.run) :
    replaceRun b run same = b := by subst run; rfl

/-- Store the table in the closure, once per layout. -/
def fastBlock (c h : Nat) (x : PublicInput) (w : Cpu.Slot (Fin k)) :
    Block (Scalar c h) k (budget h) 2 :=
  let xs := (boot x).toArray
  let m := prepare c h xs
  let run := cached x w xs m
  have same : run = residuals c h x w := by
    funext t r
    simp only [run,xs,m,cached,fetch_eq,Vector.getElem_ofFn,residuals_eq]
  replaceRun (block c h x w) run same

theorem fastBlock_eq (c h : Nat) (x : PublicInput) (w : Cpu.Slot (Fin k)) :
    fastBlock c h x w = block c h x w := by
  unfold fastBlock
  exact replaceRun_eq _ _ _

def fastLayout (c h : Nat) (x : PublicInput) (w : Cpu.Slot (Fin k)) : Layout c h k 0 :=
  {layout c h x w with body := fastBlock c h x w}

theorem fastLayout_eq (c h : Nat) (x : PublicInput) (w : Cpu.Slot (Fin k)) :
    fastLayout c h x w = layout c h x w := by
  rw [fastLayout,fastBlock_eq]
  rfl

end Uxn.ZK.Proof.Universal.AdjacentAir.BootSlots
