import ZKVM.Proof.Compiler.Budget

/-! The verifier clock is uniform in all proofs below the public size limit. -/
namespace Uxn.ZK.Proof.Executable
open Compiler Code Logic.Processor

/-- Above the public byte limit, deterministic execution precludes early acceptance. -/
theorem clocked {p : Program} {d : Nat} {limit : Size.Quantity}
    {accept : Nat → PublicInput → Receipt → Oracle → Bool}
    {after : Nat → PublicInput → Receipt → Oracle → Oracle}
    (act : ∀ n x z g, Returns p .readOnly (bits (n,x,z)) (fun _ => false) g (verifierTime d n x z)
      (some [accept n x z g],after n x z g))
    (poly : Size.Poly limit)
    (long : ∀ n x z g, ¬ z.proofBytes.size ≤ limit n x z.output → accept n x z g = false) :
    ∃ k, ∀ e ≥ k, ∀ prover, (System.ofMachines prover p.compile e).verify = accept := by
  obtain ⟨k,cap⟩ := Size.Poly.base.add poly
  refine ⟨max k (k*d),fun e le prover => ?_⟩
  funext n x z g
  have b := cap n x z.output
  by_cases ok : z.proofBytes.size ≤ limit n x z.output
  · have short : z.proofBytes.size ≤ System.ofMachines.overhead e n x :=
      ok.trans ((Nat.le_add_left ..).trans (b.trans (Nat.pow_le_pow_right
        (show 0 < size n x from Nat.succ_pos _) (show k ≤ e+1 by omega))))
    have time : verifierTime d n x z < System.ofMachines.verifierTicks e n x z.output := by
      have power := Nat.pow_le_pow_left ((Nat.add_le_add_left ok _).trans b) d
      rw [← pow_mul] at power
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ power)
        (slack (Nat.succ_pos _) (Size.Poly.two ..) (show k*d ≤ e by omega))
    simp only [System.ofMachines,if_pos short,(act n x z g).eval time]
    simp
  · have fail := long n x z g ok
    simp only [fail,System.ofMachines]
    split
    · apply Bool.eq_false_iff.mpr
      intro yes
      have eq := (act n x z g).only (beq_iff_eq.mp yes)
      rw [eq,fail] at yes
      simp at yes
    · rfl

end Uxn.ZK.Proof.Executable
