import ZKVM.Proof.Matrix.Rows

/-! Turn a fixed number of indexed segments into a single table. -/
namespace Uxn.ZK.Proof.Batch
open Compiler Compute Uxn.ZK.Proof.Stream Proximity

variable {d k m : Nat}

def groups (f : VectorBits d × VectorBits k ≃ VectorBits m) :=
  (order k).flatMap fun b => (order d).map fun x => f (x,b)

theorem perm_groups (f : VectorBits d × VectorBits k ≃ VectorBits m) :
    (groups f).Perm (order m) := by
  have fresh : (groups f).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun b _ => (nodup d).map ?_,(nodup k).imp ?_⟩
    · intro x y eq
      exact congrArg Prod.fst (f.injective eq)
    · intro a b ne
      apply List.disjoint_left.mpr
      intro x hx hy
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,_,eq⟩ := List.mem_map.mp hy
      exact ne (congrArg Prod.snd (f.injective eq.symm))
  apply (List.perm_ext_iff_of_nodup fresh (nodup m)).mpr
  intro x
  obtain ⟨⟨u,b⟩,rfl⟩ := f.surjective x
  exact iff_of_true (List.mem_flatMap.mpr
    ⟨b,mem _,List.mem_map.mpr ⟨u,mem _,rfl⟩⟩) (mem _)

variable {I : Type} {e : Source I} {u : Env I} {d m : I → Nat}

theorem concat {A : Type} (xs : List A) (v : I → A → Bits)
    (h : ∀ a, Stream.Produces e (fun i => v i a)) :
    Stream.Produces e (fun i => xs.flatMap (v i)) := by
  induction xs with
  | nil => exact Stream.Produces.const _ []
  | cons a xs ih => exact (h a).append ih

theorem Table.segments {v : (i : I) → VectorBits (m i) → Bits}
    (params : Params e u) (dim : Counter e m) (small : Compact e.toClock v)
    (f : (i : I) → VectorBits (d i) × VectorBits k ≃ VectorBits (m i))
    (supply : ∀ b, Table e (fun i x => v i (f i (x,b))))
    (index : ∀ b, Local u (fun i x => v i (f i (x,b)))
      (fun i x => List.ofFn (f i (x,b)))) : Table e v := by
  refine gather dim small ?_ (fun i => perm_groups (f i))
  simp only [pack,groups,List.flatMap_assoc,List.flatMap_map]
  refine concat (order k) _ ?_
  intro b
  refine (supply b).emit params ?_
  intro J a g x access addr data
  exact framed ((index b g x access addr data).pair data)

end Uxn.ZK.Proof.Batch
