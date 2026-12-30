import ZKVM.Proof.OracleMachine.Iterate
import ZKVM.Proof.RO.Digest

/-! Exactly the batch digest used in the Merkle and Fiat–Shamir protocols. -/
namespace Uxn.ZK.Proof.Stream
open Compute
open private RO.Batch.ask_length RO.Batch.ask_append from ZKVM.Proof.RO.Machine

theorem word (d x : Nat) : List.ofFn (Routing.bits d x) = Code.wordBits (BitVec.ofNat d x) := by
  unfold Code.wordBits
  apply List.ext_getElem (by simp)
  intro i hi _
  have lt : i < d := by simpa using hi
  rw [List.getElem_ofFn,List.getElem_map,List.getElem_range,BitVec.getLsbD_ofNat,
    decide_eq_true lt,Bool.true_and]
  rfl

theorem digest_length (s : Bits) (n : Nat) (g : Oracle) :
    (RO.Block.digest n s g).1.length = n := by
  simp [RO.Block.digest,RO.Batch.requests,RO.Batch.ask_length]

theorem digest_succ (s : Bits) (n : Nat) (g : Oracle) :
    let prev := RO.Block.digest n s g
    let reply := prev.2.answer (RO.key s n) none
    RO.Block.digest (n+1) s g = (prev.1 ++ [reply.1],reply.2) := by
  simp only [RO.Block.digest,RO.Batch.requests,List.range_succ,List.map_append,
    List.map_singleton,Nat.zero_add,RO.Batch.ask_append]
  rfl

variable {I : Type} {e : Source I} {n : I → Nat} {s : I → Bits}

theorem Counter.compact (a : Counter e n) : Produces e (fun i => RO.compact (n i)) := by
  obtain ⟨u,p,c⟩ := a.params
  have bits := ((Count.const u 32).bits c).congr fun i => word 32 (n i)
  exact p.get (bits.append (c.shr (Count.const u 32)).code)

theorem Counter.key (a : Counter e n) (data : Produces e s) :
    Produces e (fun i => RO.key (s i) (n i)) := a.compact.append data

theorem Calls.digest (mode : Cost.Access) (g : I → Oracle) (num : Counter e n)
    (data : Produces e s) :
    Calls e mode g (fun i => (RO.Block.digest (n i) (s i) (g i)).1)
      (fun i => (RO.Block.digest (n i) (s i) (g i)).2) := by
  let batch := fun i t => RO.Block.digest t (s i) (g i)
  refine iterate num (fun i t => (batch i t).1) (fun i t => (batch i t).2)
    (Produces.const _ []) ⟨_,Fits.small num.poly,fun i t le => ?_⟩ ?_
  · exact (digest_length _ t _).le.trans le
  intro J a f t access idx _ prev
  let start := fun j => (batch (f j) (t j)).2
  let key := fun j => RO.key (s (f j)) (t j)
  have read := query (mode := mode) start (Or.inr rfl) (idx.key (data.pull access))
  have work := read.map (y := fun j => (batch (f j) (t j)).1 ++ [(start j |>.answer (key j) none).1])
    fun _ link b => (prev.pull link).append b
  exact work.congr (fun _ => (congrArg Prod.fst (digest_succ ..)).symm)
    (fun _ => (congrArg Prod.snd (digest_succ ..)).symm)

end Uxn.ZK.Proof.Stream
