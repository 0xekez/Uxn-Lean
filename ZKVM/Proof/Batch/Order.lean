import ZKVM.Proof.Batch.Emit

/-! Canonical order of the rows in an additive table. -/
namespace Uxn.ZK.Proof.Batch
open Proximity Additive.Entropy
variable {d : Nat}

def order (d : Nat) := List.ofFn fun j : Fin (2^d) => Routing.bits d j.val

@[simp] theorem length (d : Nat) : (order d).length = 2^d := List.length_ofFn

@[simp] theorem mem (x : VectorBits d) : x ∈ order d :=
  List.mem_ofFn.mpr ⟨⟨_,number_lt x⟩,Routing.bits_number x⟩

theorem nodup (d : Nat) : (order d).Nodup :=
  List.nodup_ofFn.mpr (Routing.equiv d).symm.injective

theorem ordered (d : Nat) : (order d).Pairwise (fun a b => number a ≤ number b) := by
  refine List.pairwise_ofFn.mpr ?_
  intro i j lt
  rw [Routing.number_bits i.isLt,Routing.number_bits j.isLt]
  exact lt.le

theorem perm (p : Equiv.Perm (VectorBits d)) : ((order d).map p).Perm (order d) := by
  apply (List.perm_ext_iff_of_nodup ((nodup d).map p.injective) (nodup d)).mpr
  exact fun a => iff_of_true (List.mem_map.mpr ⟨_,mem _,p.apply_symm_apply a⟩) (mem _)

theorem split (d : Nat) :
    order (d+1) = (order d).flatMap (fun x => [Cube.push false x,Cube.push true x]) := by
  rw [order,List.ofFn_congr (show 2^(d+1) = 2*2^d from Nat.pow_succ'),List.ofFn_mul',order,List.flatMap_def,
    List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  simp [List.ofFn_succ,Ending.push_bits]

theorem siblings (d : Nat) :
    ((order d).map (Cube.push false) ++ (order d).map (Cube.push true)).Perm
      (order (d+1)) := by
  have inj (b : Bool) : Function.Injective (Cube.push (m := d) b) := by
    intro x y eq
    funext j
    simpa [Cube.push] using congrFun eq j.succ
  have diff : ∀ a ∈ (order d).map (Cube.push false), ∀ b ∈ (order d).map (Cube.push true),
      a ≠ b := by
    intro a ha b hb
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    intro eq
    simpa [Cube.push] using congrFun eq 0
  apply (List.perm_ext_iff_of_nodup (List.nodup_append.mpr
    ⟨(nodup d).map (inj _),(nodup d).map (inj _),diff⟩) (nodup _)).mpr
  intro a
  obtain ⟨⟨b,x⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (d+1) => Bool)).surjective a
  change Cube.push b x ∈ _ ↔ _
  have h (z : Bool) : Cube.push z x ∈ (order d).map (Cube.push z) := List.mem_map_of_mem (mem x)
  cases b
  · exact iff_of_true (List.mem_append_left _ (h false)) (mem _)
  · exact iff_of_true (List.mem_append_right _ (h true)) (mem _)

end Uxn.ZK.Proof.Batch
