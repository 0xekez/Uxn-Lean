import ZKVM.Transparent.Tiles

/-! Distribute the sixteen expensive targets even when there are too few
columns for column parallelism. The index used to read a completed job
is the inverse of the one that selects its target. -/
namespace Uxn.ZK.Transparent.Cosets
open Proof.Universal Proof.Universal.Transform
open Proof.Additive (Label Table label)
open Proof.Proximity (Binary Cube)
open private Tiles.parallel Tiles.parallel_eq from ZKVM.Transparent.Tiles

variable {α : Type}

def together (g : Label → α) : Table α 4 :=
  let v := Tiles.parallel (g ∘ Adjacent.row 4)
  Table.build fun i => v[(Adjacent.index i).val]

@[simp] theorem together_eq (g : Label → α) : together g = Table.build g := by
  apply Transform.ext
  intro i
  simp only [together,Tiles.parallel_eq,Table.get_build,Vector.getElem_ofFn]
  exact congrArg g (Adjacent.row_index i)

def traverse (m d : Nat) (g : Label → α) : Table α 4 :=
  if m ≤ 4 ∧ d ≤ 19 then together g else Table.build g

@[simp] theorem traverse_eq (m d : Nat) (g : Label → α) :
    traverse m d g = Table.build g := by
  simp [traverse]

variable {d : Nat} {f : Binary} (u : Cube f d) (x y : f.K) (t : Label → f.K)

def plan : Mix f.K d :=
  let left := Task.spawn fun _ => normalizedPrepare u x
  let right := Task.spawn fun _ => normalizedPrepare u y
  let inv := (u.vanish (y-x))⁻¹
  let targets := together fun j => (normalizedPrepare u (t j),u.vanish (t j-x)*inv)
  ⟨left.get,right.get,targets⟩

theorem plan_eq : plan u x y t = Proof.Segmented.Plan.make u x y t := by
  rw [Proof.Segmented.Plan.make_eq]
  simp only [plan,Task.spawn,together_eq,normalizedMix]

def base (c h : Nat) : Streaming.Setup c h :=
  plan (Proof.Constraint.subspace c 0 (h+1))
    (Proof.Constraint.outside c 0 (h+1)) 0 (label c 0 (h+1))

theorem base_eq (c h : Nat) : base c h = Proof.Segmented.Plan.base c h :=
  plan_eq ..

end Uxn.ZK.Transparent.Cosets
