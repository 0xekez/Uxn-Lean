import ZKVM.Proof.Universal.PublicData.Arguments
import ZKVM.Proof.Universal.PublicData.Width
import ZKVM.Proof.TreeMachine.Open

/-! Compute the exact dimensions on a short tape with separate
streaming passes over the ROM and the retained argument cells. -/
namespace Uxn.ZK.Proof.Universal.PublicData
open Compiler Compute Sources AdjacentAir Uxn.ZK.Proof.Stream

variable {I : Type} {e : Source I} {n : I → Nat} {x : I → PublicInput}

theorem narrow (head : Header e n x) :
    Narrow e.toClock (fun i => Arguments.table (x i)) (fun i => key (x i).logSteps) := by
  refine ⟨_,((Poly.const 2).mul head.log.poly).add (.const 10),?_⟩
  intro i p _
  simp [key,ArgumentSlots.width_eq]

theorem cells (head : Header e n x) :
    Stream.Produces e (fun i => unary (Arguments.table (x i)).length) := by
  have data := Stream.Produces.emit (g := fun _ _ => [true]) (.empty e) (packets_stream head)
    (narrow head) (fun _ _ _ _ _ => Computes.const _ [true])
  refine data.congr fun i => ?_
  induction Arguments.table (x i) with
  | nil => rfl
  | cons a as ih => simp only [List.flatMap_cons,ih,List.length_cons,unary,List.replicate_succ]; rfl

theorem address (head : Header e n x) :
    Counter e (fun i => Parameters.bits (Arguments.table (x i)).length) := by
  obtain ⟨u,q,num⟩ := head.log.params
  have d := ((Count.const _ 2).mul num).succ
  have data := counted q d (cells head)
  obtain ⟨v,r,_,value⟩ := q.extend data (by simpa using q.size d.bound)
  refine r.counter (rounded value ?_)
  intro i
  apply (Arguments.size (x i)).trans_lt
  rw [PublicInput.steps,← pow_add]
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)

theorem length (head : Header e n x) : Stream.Produces e (fun i => unary (x i).rom.size) :=
  natural (Parses.nat.split (x := fun i => (x i).rom.size)
    (s := fun i => (x i).rom.data.toList.flatMap octet) head.rom).first

private theorem saturate {m : Nat} (pos : 0 < m) (k : Nat) :
    (min (2^k) m).log2+1 = min (m.log2+1) (k+1) := by
  have iff := Nat.log2_lt pos.ne' (k := k)
  rcases lt_or_ge m (2^k) with lo|hi
  · rw [min_eq_right lo.le,min_eq_left (Nat.succ_le_succ (iff.mpr lo).le)]
  · rw [min_eq_left hi,Nat.log2_two_pow,min_eq_right (by omega : k+1 ≤ m.log2+1)]

theorem clock (head : Header e n x) : Counter e (fun i => Parameters.clock (x i)) := by
  obtain ⟨u,q,num⟩ := head.log.params
  have bound := num.add (Count.const _ 4)
  have d := (Count.const _ 16).max bound
  let k := fun i => max 16 ((x i).logSteps+4)
  have fits (i : I) : 2^k i < 2^(k i+1) :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _)
  have data := offset q (Digits.power d.succ bound)
    (fun _ => Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right ..))
    (Digits.power d.succ d) fits (length head)
  obtain ⟨v,r,_,value⟩ := q.extend data (by simpa using q.size d.succ.bound)
  refine r.counter ((width value (fun i => (min_le_left ..).trans_lt (fits i))).congr ?_)
  intro i
  dsimp only
  rw [saturate (Nat.add_pos_left (Nat.two_pow_pos _) _),Nat.add_comm (2^((x i).logSteps+4))]
  rfl

theorem masking {u : Env I} (a : Count u n) : Count u (fun i => Parameters.masking (n i)) := by
  have openings := (Count.const _ 4).mul a
  have j := bits openings
  have upper := j.add (bits (((Count.const _ 2).mul j).add (.const _ 4)))
  exact bits (openings.mul (upper.add (.const _ 2)))

theorem depth (head : Header e n x) : Counter e (fun i => Limits.depth (n i) (x i)) := by
  obtain ⟨_,a,sec⟩ := head.security.params
  obtain ⟨_,b,f,boot⟩ := a.more (clock head)
  obtain ⟨_,r,g,cells⟩ := b.more (address head)
  exact r.counter (((boot.pull g).max (masking (sec.pull (f.trans g)))).max cells)

end Uxn.ZK.Proof.Universal.PublicData
