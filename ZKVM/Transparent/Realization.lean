import ZKVM.Transparent.Security
import ZKVM.Transparent.System
import ZKVM.Proof.Universal.ControllerProduction
import ZKVM.Proof.Universal.GateMachine.Uxn

/-! Recover the machine schedules before applying the history-dependent
privacy estimate. The prover and simulator consume their coins at different
ticks. Each schedule gives exact joint counts for the receipt and the
post-production oracle, uniformly in the continuation. -/
namespace Uxn.ZK.Transparent
open Proof.Oracles
open Proof.Universal
open Proof.Realization (Aligned Draws)
open Code (bits decode)

theorem programs :
    ∃ (P : Protocol) (S : Proof.Simulator), P.system = Proof.Universal.system execution uxn.argument ∧
      Aligned (interpret (actual P)) (Proof.real (raw execution uxn.argument)) ∧
      Aligned (interpret (simulated S)) (Proof.Universal.view uxn.argument) := by
  have plans := uxn_programs uxn_local uxn_stream
  have failure : Proof.Executable.Producer.Rejects (raw execution uxn.argument) := by
    intro i bad
    simp only [raw,Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp bad)]
  obtain ⟨p,k,produce⟩ := Proof.Executable.Producer.machine (raw execution uxn.argument)
    (Proof.Universal.complete execution uxn.argument uxn.algebra) failure plans.prove
  obtain ⟨v,d,act⟩ := plans.checkBytes
  obtain ⟨j,accept⟩ := Proof.Executable.clocked (accept := check uxn.argument)
    (after := fun n x z g => (receive uxn.argument n x z g).2)
    act plans.succinct (fun n x z g h => Bool.eq_false_iff.mpr fun yes =>
      h ((check_accepts uxn.argument ..).mp yes).1)
  obtain ⟨draws,same⟩ := produce (max k j) (le_max_left ..)
  obtain ⟨s,l,run⟩ := plans.simulate.sampled
  refine ⟨⟨p,v.compile,max k j⟩,⟨s.compile,l+1⟩,?_,?_,?_⟩
  · exact congrArg₂ Proof.System.mk (same v.compile) (accept _ (le_max_right ..) p)
  · rw [interpret_actual]
    intro n u
    have h := (draws n u).map (fun m g => ((decode Receipt (m g).1).map bits,(m g).2))
    have id : (fun r g => ((decode Receipt (Proof.real (raw execution uxn.argument) n u r g).1).map bits,
        (Proof.real (raw execution uxn.argument) n u r g).2)) =
        Proof.real (raw execution uxn.argument) n u := by
      funext r g
      unfold Proof.real
      cases (raw execution uxn.argument).prove n u.input u.stdin r g with
      | mk output oracle =>
        cases output
        · rfl
        · simp only [Option.map_some,decode_receipt]
    rw [id] at h
    exact h
  · rw [interpret_simulated]
    intro n u
    have ok := run (n,u)
    rw [show Proof.Sources.simulate.span (n,u) = 1 from rfl,Nat.one_mul] at ok
    exact (ok.draws (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self l))).map
      fun t g => ((t g).1.map (bits u.output ++ ·),(t g).2)

theorem masked_complete (oracle : Oracle) : Complete (maskedSystem oracle) := by
  obtain ⟨P,_,eq,_,_⟩ := programs
  rw [linked P eq]
  apply complete_eval
  rw [eq]
  intro n r c g
  exact Proof.Universal.complete execution uxn.argument uxn.algebra n r
    (c ∘ Proof.Executable.Request.position ⟨n,r.input,r.stdin⟩) g

def fuel (n B d : Nat) := (n+B+3)^(d+3)

variable {P : Protocol} {S : Proof.Simulator} {B n v q : Nat}

private theorem prover_time (d : Nat) (r : Run) (s : ByteArray)
    (small : (bits (r,s)).length ≤ B) :
    Proof.System.ofMachines.proverTicks d n r.input r.stdin ≤ fuel n B d := by
  have l := Proof.Privacy.run_length r s
  have xy : (bits (r.input,r.stdin)).length =
      (bits r.input).length + (bits r.stdin).length := List.length_append
  have z : r.input.logSteps < r.input.steps := Nat.lt_two_pow_self
  rw [Proof.System.ofMachines.proverTicks,Proof.System.ofMachines.overhead,fuel,
    @Nat.pow_succ' _ (d+2)]
  apply Nat.mul_le_mul (by omega)
  exact (Nat.pow_le_pow_left (by omega : n+r.input.logSteps+2 ≤ n+B+3) _).trans
    (Nat.pow_le_pow_right (by omega) (by omega))

private theorem simulator_time (d : Nat) (r : Run) (s : ByteArray)
    (small : (bits (r,s)).length ≤ B) :
    ((bits (n,r.input,r.output,r.input.steps)).length + 2)^d ≤ fuel n B d := by
  have l := Proof.Privacy.run_length r s
  apply le_trans _ (Nat.pow_le_pow_right (n := n+B+3) (by omega) (show d ≤ d+3 by omega))
  apply Nat.pow_le_pow_left
  change (bits n ++ (bits r.input ++ (bits r.output ++ bits r.input.steps))).length + 2 ≤ _
  simp only [List.length_append,Proof.Privacy.nat_length]
  omega

theorem actual_law (limit : fuel n B P.degree ≤ q) (space : q ≤ v) :
    Law (actual P) n B v q := by
  intro r s small
  have h := (prover_time P.degree r s small).trans limit
  constructor
  · intro p
    exact (((Calls.steps _ _ _ _ _ _).map (decode Receipt)).map (Option.map bits)).weaken h
  · intro a b eq
    unfold actual Protocol.prove exec
    rw [steps_coins _ _ _ _ _ (p := b) (r := a)
      (fun i hi => eq i (hi.trans_le (h.trans space)))]

theorem simulated_law (limit : fuel n B S.degree ≤ q) (space : q ≤ v) :
    Law (simulated S) n B v q := by
  intro r s small
  have h := (simulator_time S.degree r s small).trans limit
  constructor
  · intro p
    exact ((Calls.steps _ _ _ _ _ _).map (Option.map (bits r.output ++ ·))).weaken h
  · intro a b eq
    unfold simulated ppt exec
    rw [steps_coins _ _ _ _ _ (p := b) (r := a)
      (fun i hi => eq i (hi.trans_le (h.trans space)))]

end Uxn.ZK.Transparent
