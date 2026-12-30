import ZKVM.Proof.Segmented.Rows

/-! Generate independent transform targets in parallel. The two quotient
interpolation plans use the same evaluation domain, so only the source
and interpolation weights need updating in the second plan. -/
namespace Uxn.ZK.Proof.Segmented.Plan
open Universal Proximity Geometry Transform Uxn.ZK.Proof.Additive

variable {d : Nat} {f : Binary}

private def targets (g : VectorBits 4 → α) : Table α 4 :=
  let v := Gates.distribute 4 (g ∘ Adjacent.row 4)
  Table.build fun i => v[(Adjacent.index i).val]

private theorem targets_eq (g : VectorBits 4 → α) : targets g = Table.build g := by
  apply Transform.ext
  intro i
  simp only [targets,Gates.distribute_eq,Table.get_build,Vector.getElem_ofFn]
  exact congrArg g (Adjacent.row_index i)

variable (u : Cube f d) (x y z : f.K) (t : VectorBits 4 → f.K)

def make : Mix f.K d :=
  let left := Task.spawn fun _ => normalizedPrepare u x
  let right := Task.spawn fun _ => normalizedPrepare u y
  let inv := (u.vanish (y-x))⁻¹
  let ts := targets fun j => (normalizedPrepare u (t j),u.vanish (t j-x)*inv)
  ⟨left.get,right.get,ts⟩

theorem make_eq : make u x y t = normalizedMix u x y t := by
  simp only [make,Task.spawn,targets_eq,normalizedMix]

def next (p : Mix f.K d) : Mix f.K d :=
  let inv := (u.vanish (z-y))⁻¹
  ⟨p.right,normalizedPrepare u z,
    Table.build fun j => ((p.targets.get j).1,u.vanish (t j-y)*inv)⟩

theorem next_eq :
    next u y z t (make u x y t) = normalizedMix u y z t := by
  simp only [next,make_eq,normalizedMix,Table.get_build]

def base (c h : Nat) : Streaming.Setup c h :=
  make (Constraint.subspace c 0 (h+1)) (Constraint.outside c 0 (h+1)) 0 (label c 0 (h+1))

theorem base_eq (c h : Nat) : base c h = Engine.plan c h := make_eq ..

end Uxn.ZK.Proof.Segmented.Plan
