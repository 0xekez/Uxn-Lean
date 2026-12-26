import ZKVM.Proof.Universal.AdjacentAir.Memory.Ordered
import ZKVM.Proof.Universal.AdjacentAir.Recorded
import ZKVM.Proof.Universal.Challenges

/-! Binding depends only on the base packet columns. The sorted-table
witness, all clock bits, and the two auxiliary products are checked by
the memory AIR. The CPU/host component supplies the ordered transactions
and their correspondence with the first 34 columns. -/
namespace Uxn.ZK.Proof.Universal.AdjacentAir.Memory
open Geometry Cpu.Air MemoryAir
variable {c h k l : Nat}

abbrev Before (c h : Nat) := Matrix c h (width h)
abbrev After (c h : Nat) := Matrix c h 4

def fields (b : Before c h) (i : Fin (2^h)) : Base (Scalar c h) h :=
  base _ h (read b i)

def Linked (b : Before c h) (x : PublicInput) (rs : List Sample) :=
  ∀ i, (fields b i).slot =
    Cpu.Slot.encode (Scalar c h) ((Padding.schedule x h rs)[i.val]?.getD none)

def FrontOK (b : Before c h) (x : PublicInput) (y : PublicOutput) :=
  x.rom.size ≤ 0xff00 ∧ ∃ rs, Links cpu x.steps (start x) false rs y ∧
    (∀ r ∈ rs, r.accesses.length ≤ 13) ∧ Linked b x rs

theorem read_append (b : Matrix c h k) (a : Matrix c h l) (i : Fin (2^h)) :
    read (Fin.append b a) i = Fin.append (read b i) (read a i) := by
  funext j
  cases j using Fin.addCases <;> simp [read]

theorem data_append (b : Before c h) (a : After c h) (i : Fin (2^h)) :
    data (Fin.append b a) i = fields b i := by
  rw [data,read_append,cells_append]
  rfl

theorem linked_iff (b : Before c h) (a : After c h) (x : PublicInput) (rs : List Sample) :
    Padding.Linked (adapter h) (Fin.append b a) x rs ↔ Linked b x rs := by
  change (∀ i, (data (Fin.append b a) i).slot = _) ↔ _
  simp only [data_append,Linked]

def test (b : Before c h) : Batch.Check (Scalar c h) :=
  let weights := basis (FieldAt c h) (33+h)
  .permutation (List.ofFn fun i => linear weights (fields b i).source)
    (List.ofFn fun i => linear weights (fields b i).sorted.packet)

theorem test_eq (b : Before c h) (a : After c h) :
    Padding.test (streams h) (Fin.append b a) = test b := by
  have left : Scan.data (streams h) (Fin.append b a) 0 =
      fun i => linear (basis (FieldAt c h) (33+h)) (fields b i).source := by
    funext i
    rw [Scan.data,source_get,← data_append b a]
    rfl
  have right : Scan.data (streams h) (Fin.append b a) 1 =
      fun i => linear (basis (FieldAt c h) (33+h)) (fields b i).sorted.packet := by
    funext i
    rw [Scan.data,sorted_get,← data_append b a]
    rfl
  rw [Padding.test,left,right]
  rfl

theorem test_size (b : Before c h) : (test b).size = 2^h := by
  simp [test,Batch.Check.size]

theorem extract {x : PublicInput} {y : PublicOutput}
    (height : bootClockBits x ≤ h) (wide : 33+h ≤ (FieldAt c h).width)
    {b : Before c h} {a : After c h} {z : Scalar c h}
    (front : FrontOK b x y) (valid : (layout c h z).air.Valid (Fin.append b a))
    (safe : (test b).SoundAt z) :
    ∃ t, execution.valid x y t := by
  obtain ⟨rom,rs,ticks,limit,link⟩ := front
  obtain ⟨ready,scan⟩ := (valid_iff _ z).mp valid
  rw [← test_eq b a] at safe
  apply (execution.realizable x y).mp
  apply Padding.executes (adapter h) (streams h) (Fin.append b a) height wide rom ticks limit
    ((linked_iff ..).mpr link) ready.1 rfl (table _) _ (ordered ready) scan safe
  rw [table,List.map_ofFn,List.map_ofFn]
  rfl

/-- All choices of the auxiliary matrix share the same exceptional set. -/
theorem implication {x : PublicInput} (y : PublicOutput)
    (height : bootClockBits x ≤ h) (wide : 33+h ≤ (FieldAt c h).width) (b : Before c h) :
    ∃ bad : Finset (Scalar c h), bad.card ≤ 2^h ∧ ∀ z ∉ bad, ∀ a : After c h,
      (layout c h z).air.Valid (Fin.append b a) → FrontOK b x y → ∃ t, execution.valid x y t := by
  obtain ⟨bad,bound,safe⟩ := (test b).exceptions
  rw [test_size] at bound
  exact ⟨bad,bound,fun z ok _ pass front => extract height wide front pass (safe z ok)⟩

/-- The projection to the memory columns must be fixed before the
memory challenge. The remaining layout can use arbitrary extra columns. -/
theorem binding {n s : Nat} (v : Circuit n c h k l s) {x : PublicInput} (y : PublicOutput)
    (height : bootClockBits x ≤ h) (wide : 33+h ≤ (FieldAt c h).width)
    (budget : 2^h ≤ 2^(2*n + scalarExtra n c h))
    (project : Matrix c h k → Before c h)
    (parts : ∀ b z a, (v.gates z).Valid (Fin.append b a) →
      FrontOK (project b) x y ∧ ∃ aux : After c h,
        (layout c h z).air.Valid (Fin.append (project b) aux)) :
    v.Binding (∃ t, execution.valid x y t) := by
  intro b
  obtain ⟨bad,small,ok⟩ := implication y height wide (project b)
  refine ⟨bad,small.trans budget,?_⟩
  intro z safe a valid
  obtain ⟨front,aux,pass⟩ := parts b z a valid
  exact ok z safe aux pass front

end Uxn.ZK.Proof.Universal.AdjacentAir.Memory
