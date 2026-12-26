import ZKVM.Proof.SourceMachine.Verifier

/-! Follow the bits of a fixed-width value in the finite control.
Each execution takes just the branch indicated by the next input bit.
The width is fixed before choosing a machine, independently of the
security parameter, public input length and execution bound. -/
namespace Uxn.ZK.Proof.Compute

variable {I : Type} {u : Env I} {x y : I → Bits}

private theorem invariant (same : ∀ i j, y i = y j) : Computes u y := by
  by_cases h : Nonempty I
  · exact (Computes.const u (y h.some)).congr fun _ => same _ _
  exact (Computes.const u []).congr fun i => False.elim (h ⟨i⟩)

private theorem eq_tail {x y : Bits} (a : x.isEmpty = false) (b : y.isEmpty = false)
    (c : x.head?.getD false = y.head?.getD false) (d : x.tail = y.tail) : x = y := by
  cases x <;> cases y <;> simp_all

theorem Computes.fixed (h : Computes u x) (n : Nat) (short : ∀ i, (x i).length ≤ n)
    (same : ∀ i j, x i = x j → y i = y j) : Computes u y := by
  induction n generalizing I with
  | zero =>
    have eq (i : I) : x i = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (short i))
    exact invariant (fun i j => same i j ((eq i).trans (eq j).symm))
  | succ n ih =>
    apply h.empty.cases
    · have eq (i : {i // (x i).isEmpty = true}) : x i.val = [] :=
        List.isEmpty_iff.mp i.property
      exact invariant (fun i j => same _ _ ((eq i).trans (eq j).symm))
    let a := fun i => (x i).isEmpty = false
    let b := fun i : Subtype a => (x i.val).head?.getD false
    have next (t : Bool) : Computes ((u.on a).on (fun i => b i = t))
        (fun i => y i.val.val) := by
      apply ih ((h.tail.on a).on _)
      · intro i
        rw [List.length_tail]
        have := short i.val.val
        omega
      intro i j eq
      exact same _ _ (eq_tail i.val.property j.val.property
        (i.property.trans j.property.symm) eq)
    exact ((h.on a).head (·.getD false)).cases (next true) (next false)

end Uxn.ZK.Proof.Compute
