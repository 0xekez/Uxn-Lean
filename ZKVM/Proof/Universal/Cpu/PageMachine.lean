import ZKVM.Proof.Universal.Cpu.WitnessMap
import ZKVM.Proof.Universal.Cpu.PageKey
import ZKVM.Proof.Universal.Producer.Tables
import ZKVM.Proof.FixedMachine.Cases

/-! Generate the CPU matrix on the cost machine from a stream of
fixed-size input records. Each table row is processed separately.
The finite-control argument applies only to the 227-bit record and
four low address bits. The field and the number of rows vary. -/
namespace Uxn.ZK.Proof.Universal.Cpu.PageUnit
open Compute Uxn.ZK.Proof.Stream Geometry Proximity Arithmetic AdjacentAir.Slots
variable {I : Type} {u : Env I} {e : Uxn.ZK.Proof.Stream.Source I} {f : I → Binary} {c h : I → Nat}

private theorem fixedRow {k : Nat} (x : (i : I) → Fin k → (f i).K)
    (hx : ∀ j, Value u f (fun i => x i j)) :
    Computes u (fun i => Batch.row (f i) (x i)) := by
  induction k with
  | zero => simpa [Batch.row,blocks] using Computes.const u []
  | succ k ih =>
    have rest := ih (fun i (j : Fin k) => x i j.succ) (fun j => hx j.succ)
    refine ((hx 0).append rest).congr fun i => ?_
    simp [Batch.row,blocks,List.ofFn_succ]

theorem computes_row (ready : Ready u f) {x : I → Data} (ok : ∀ i, (x i).Valid)
    {s : I → Fin 16} {input : I → Bits} (read : Computes u input)
    (bound : ∀ i, (input i).length ≤ 231)
    (same : ∀ i j, input i = input j → key (x i) = key (x j) ∧ s i = s j) :
    Computes u (fun i => Batch.row (f i) (witness (f i) (x i) (s i))) := by
  apply fixedRow
  intro j
  have control : Bit u (fun i => WitnessBits.bit (x i) (s i) j) := by
    apply read.fixed 231 bound
    intro p q eq
    have h := same p q eq
    dsimp only
    rw [key_injective (ok p) (ok q) h.1,h.2]
  exact (Value.select control ready.one ready.zero).eq
    (fun i => (WitnessBits.bit_eq _ _ _ _).symm)

section
variable {n : Nat}

private theorem same_slot (height : 4 ≤ n) (x : Geometry.Row n) {m : Nat} (high : 4 ≤ m)
    (y : Geometry.Row m) (same : (List.ofFn x).take 4 = (List.ofFn y).take 4) :
    AdjacentAir.Slots.slot (Adjacent.index x) = AdjacentAir.Slots.slot (Adjacent.index y) := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases lt : j < 4
  · have low : j < ((List.ofFn x).take 4).length := by
      rw [List.length_take,List.length_ofFn]
      exact lt_min lt (lt.trans_le height)
    have eq := List.getElem_of_eq same low
    simp only [List.getElem_take,List.getElem_ofFn] at eq
    change ((Adjacent.index x).val % 2^4).testBit j =
      ((Adjacent.index y).val % 2^4).testBit j
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,decide_eq_true lt,Bool.true_and,
      Bool.true_and]
    change Adjacent.row n (Adjacent.index x) ⟨j,lt.trans_le height⟩ =
      Adjacent.row m (Adjacent.index y) ⟨j,lt.trans_le high⟩
    rw [Adjacent.row_index,Adjacent.row_index]
    exact eq
  · have large : 2^4 ≤ 2^j := Nat.pow_le_pow_right (by decide) (show 4 ≤ j by omega)
    rw [Nat.testBit_lt_two_pow ((AdjacentAir.Slots.slot _).isLt.trans_le large),
      Nat.testBit_lt_two_pow ((AdjacentAir.Slots.slot _).isLt.trans_le large)]

end

abbrev Pages (h : I → Nat) := (i : I) → Page (h i) → Data

def RepeatedKeys (e : Uxn.ZK.Proof.Stream.Source I) (height : ∀ i, 4 ≤ h i) (p : Pages h) :=
  Batch.Table e (fun i (x : Geometry.Row (h i)) =>
    key (p i (page (height i) (Adjacent.index x))))

theorem matrix_of_repeated (grid : Producer.Grid e u c h)
    (height : ∀ i, 4 ≤ h i) (p : Pages h) (ok : ∀ i b, (p i b).Valid)
    (input : RepeatedKeys e height p) :
    Batch.Matrix e (Producer.F c h) (fun i => matrix (height i) (p i)) := by
  refine Batch.Table.map input grid.params ?_
  intro J a g x access addr data
  let r := fun j => Adjacent.index (x j)
  let recs := fun j => p (g j) (page (height _) (r j))
  let pos := fun j => AdjacentAir.Slots.slot (r j)
  refine computes_row (grid.ready.pull access) (x := recs) (fun _ => ok _ _)
    (s := pos) (data.append (addr.take (Count.const _ 4))) ?_ ?_
  · intro j
    rw [List.length_append,key_length,List.length_take]
    omega
  · intro i j eq
    obtain ⟨a,b⟩ := List.append_inj eq (by simp [key_length])
    exact ⟨a,same_slot (height _) (x i) (height _) (x j) b⟩

end Uxn.ZK.Proof.Universal.Cpu.PageUnit
