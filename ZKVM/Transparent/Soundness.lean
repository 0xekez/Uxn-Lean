import ZKVM.Transparent.Realization

/- A finite corollary for the actual system in the specification.
   Q counts bit queries of the combined interaction on all branches. -/
namespace Uxn.ZK.Proof.Accounting
open Universal RO Code

open Classical in
noncomputable def decideClaim (a : Forger) (n : Nat) (msg : Option Bits) : Read Bool :=
  match decode (PublicInput × Receipt) msg with
  | none => pure false
  | some (x,z) =>
    if (bits (x,z)).length ≤ Protocol.limit a n ∧ z.proofBytes.size ≤ uxn.argument.limit n x z.output then do
      let yes ← receive uxn.argument n x z
      return decide (yes = true ∧ ¬ ∃ w, Executes x w z.output)
    else pure false

noncomputable def interaction (a : Forger) (n : Nat) : Interaction :=
  fun c => a.eval .readOnly (bits n) c >>= decideClaim a n

theorem outcome_eq (a : Forger) (n : Nat) :
    forgery (Universal.system execution uxn.argument) a n = (interaction a n).outcome := by
  classical
  funext r
  simp only [forgery,interaction,Interaction.outcome,bind,StateT.bind,decideClaim,system,check]
  cases eq : Code.decode (PublicInput × Receipt) (a.eval .readOnly (bits n) r.split.2 {tape := r.split.1}).1 with
  | none => rfl
  | some z =>
    rcases z with ⟨x,z⟩
    have len := Protocol.ppt_limit a n r.split.2 {tape := r.split.1} (Protocol.decoded eq)
    by_cases h : z.proofBytes.size ≤ uxn.argument.limit n x z.output <;>
      simp [len,h,StateT.pure,pure,bind,StateT.bind]
    cases receive uxn.argument n x z (a.eval .readOnly (bits n) r.split.2 {tape := r.split.1}).2
    rfl

theorem failure (a : Forger) {n : Nat} (pos : 0 < n) :
    ∃ rule : Protocol.Rule n, ∀ c h, (interaction a n c h).1 = true →
      ¬ rule.Faithful (interaction a n c h).2.table := by
  classical
  obtain ⟨rule,invalid⟩ := interactive execution uxn.argument uxn.algebra n pos
  refine ⟨rule,?_⟩
  intro c h win clean
  let f := a.eval .readOnly (bits n) c h
  change (decideClaim a n f.1 f.2).1 = true at win
  change rule.Faithful (decideClaim a n f.1 f.2).2.table at clean
  unfold decideClaim at win clean
  cases eq : decode (PublicInput × Receipt) f.1 with
  | none => rw [eq] at win; contradiction
  | some pair =>
    obtain ⟨x,z⟩ := pair
    rw [eq] at win clean
    dsimp only at win clean
    split at win
    · next fit =>
      rw [if_pos fit] at clean
      obtain ⟨yes,no⟩ : (receive uxn.argument n x z f.2).1 = true ∧ ¬ ∃ w, Executes x w z.output :=
        of_decide_eq_true win
      have ok : check uxn.argument n x z f.2 = true := by simp [check,yes,fit.2]
      obtain ⟨_,t,_,verified⟩ := (check_accepts uxn.argument ..).mp ok
      have evidence := Protocol.accepted (show (Protocol.verify n (uxn.argument.tests n x z.output) t f.2).1 = true by rw [verified])
      rw [verified] at evidence
      obtain ⟨ms,log,reject⟩ := evidence
      exact reject rule (clean ms log).1 (clean ms log).2 (invalid x z.output no)
    · contradiction

open Protocol

/-- Each commit consumes a list marker, a field tag and the lengths
of all three fields. Even an empty sibling costs nine framing bits. -/
private theorem commit_price (n : Nat) (pos : 0 < n) (label : Bits) (cs : List Commit) :
    width n cs ≤ ((n+1)/2) * (cs.length +
      (cs.map fun c => ((Serial.commit label).put c).length).sum) := by
  induction cs with
  | nil => simp [width]
  | cons c cs ih =>
    have tag : 1 ≤ (Serial.compact label c.data).length := by
      dsimp only [Serial.compact]
      split <;> simp
    have step : c.extra ≤ ((n+1)/2)*c.extra := Nat.le_mul_of_pos_left _ (by omega)
    have cost : 3*n + c.extra ≤ ((n+1)/2)*(1+((Serial.commit label).put c).length) := by
      refine le_trans ?_ (Nat.mul_le_mul_left _ (show 6+c.extra ≤
          1+((Serial.commit label).put c).length by rw [Serial.length_commit]; omega))
      rw [Nat.mul_add]
      omega
    rw [width,Commit.width,List.length_cons,List.map_cons,List.sum_cons]
    rw [show cs.length + 1 + (((Serial.commit label).put c).length +
      (cs.map fun c => ((Serial.commit label).put c).length).sum) =
      (cs.length + (cs.map fun c => ((Serial.commit label).put c).length).sum) +
        (1+((Serial.commit label).put c).length) by omega, Nat.mul_add]
    omega

private theorem path_floor {h : Nat} (p : Merkle.Path h) :
    9*(h+1) ≤ ((Serial.path h).put p).length := by
  induction p with
  | leaf a =>
    change 9*(0+1) ≤ (Serial.Form.chunk.put a).length
    rw [Serial.Form.length_chunk,Serial.chunkCost]
    omega
  | @next h p s ih =>
    change 9*(h+1+1) ≤ (Serial.Form.chunk.put s ++ (Serial.path h).put p).length
    rw [List.length_append,Serial.Form.length_chunk,Serial.chunkCost]
    omega

private theorem path_price (n : Nat) (ps : List Packet) :
    (ps.map (Packet.calls n)).sum ≤ ((n+1)/2)*(ps.map fun p => (Serial.packet.put p).length).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    refine Nat.add_le_add ?_ ih
    rw [Serial.length_packet,Packet.calls]
    have le := path_floor p.path
    calc
      _ = (3*n)*(p.height+1) := by ring
      _ ≤ (((n+1)/2)*9)*(p.height+1) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)

theorem wire_bound (n : Nat) (pos : 0 < n) (label : Bits) (t : Transcript) :
    width n t.commits + (t.packets.map (Packet.calls n)).sum ≤
      ((n+1)/2)*(8*(Serial.encode label t).size) := by
  refine (Nat.add_le_add (commit_price n pos label t.commits) (path_price n t.packets)).trans ?_
  rw [← Nat.mul_add,Serial.size_encode,Serial.length_transcript]
  exact Nat.mul_le_mul_left _ (by omega)

theorem wire_reads (a : Forger) (n : Nat) (pos : 0 < n) (c : Coins) :
    Reads (ticks a n + ((n+1)/2)*limit a n) (interaction a n c) := by
  refine (Reads.ppt a _ _).bind ?_
  intro msg
  unfold decideClaim
  split
  · exact .result _ _
  · split
    · next x z _ ok =>
      refine Reads.bind (n := 0) ?_ (fun _ => .result _ _)
      unfold receive
      split
      · exact .result _ _
      · next t e =>
        rw [← Codec.decode_eq] at e
        obtain ⟨b,eq,rfl⟩ := Option.map_eq_some_iff.mp e
        have h := wire_bound n pos (statement (x,z.output)) b.expand
        rw [Codec.canonical eq] at h
        have len := ok.1
        change (bits x ++ (bits z.output ++ bits z.proofBytes)).length ≤ _ at len
        rw [List.length_append,List.length_append,Sources.array_size] at len
        refine Reads.weaken ?_ (h.trans (Nat.mul_le_mul_left _ (by omega)))
        exact (replay_reads _ _).bind fun _ => (checkAll_reads _ _ _).bind fun _ => .result _ 0
    · exact .result _ _
end Uxn.ZK.Proof.Accounting

namespace Uxn.ZK.Transparent
def forgeryQueries (n : Nat) (A : Forger) :=
  let steps := (n+3)^A.degree
  steps + ((n+1)/2)*(n+1+steps)

end Uxn.ZK.Transparent
