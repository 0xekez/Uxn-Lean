import ZKVM.Proof.Openings.Finish

/-! Emit the length-prefixed packed byte string used by Code Receipt. -/
namespace Uxn.ZK.Proof.Openings
open Compute Uxn.ZK.Proof.Stream

theorem byte (b : UInt8) : Code.wordBits b.toBitVec = Serial.unpack b := by
  have h := word 8 b.toBitVec.toNat
  rw [BitVec.ofNat_toNat] at h
  exact h.symm

def chunks (n : Nat) (s : Bits) :=
  blocks fun j : Fin n => List.ofFn (Serial.digits (s.drop (j.val*8)))

theorem packed (n : Nat) (s : Bits) : (Serial.pack n s).flatMap Serial.unpack = chunks n s := by
  induction n generalizing s with
  | zero => simp [Serial.pack,chunks,blocks]
  | succ n ih =>
    rw [Serial.pack,List.flatMap_cons,Serial.unpack_octet,ih]
    simp only [chunks,blocks,List.ofFn_succ,Fin.val_zero,Nat.zero_mul,List.drop_zero,
      List.flatten_cons,Fin.val_succ,Nat.succ_mul,List.drop_drop,Nat.add_comm 8]

theorem encoded (label : Bits) (t : Protocol.Transcript) :
    let s := (Serial.transcript label).put t
    let n := (s.length+7)/8
    Code.bits (Serial.encode label t) = Code.bits n ++ chunks n s := by
  change Code.listBits (fun b : UInt8 => Code.wordBits b.toBitVec)
    (Serial.encode label t).data.toList = _
  simp only [Serial.encode,List.toList_toArray,Code.listBits,Serial.length_pack,byte,packed]

variable {I : Type} {u : Env I} {e : Source I} {n : I → Nat} {x label : I → Bits}
  {t : I → Protocol.Transcript}

theorem parts (count : Count u n) (data : Computes u x) :
    Computes u (fun i => chunks (n i) (x i)) := by
  refine build count (Poly.const 8) (fun _ _ => List.length_ofFn) ?_
  intro J a f j access idx
  have row := (data.pull access).drop (idx.mul (Count.const _ 8))
  refine ofFn (Count.const _ 8) _ ?_
  intro K z r q l pos
  exact (row.pull l).atBit pos

theorem bytes (data : Computes u (fun i => (Serial.transcript (label i)).put (t i))) :
    Computes u (fun i => Code.bits (Serial.encode (label i) (t i))) := by
  have count : Count u (fun i => (((Serial.transcript (label i)).put (t i)).length+7)/8) :=
    (data.length.add (Count.const _ 7)).half.half.half.congr
      (fun _ => by simp only [Nat.div_div_eq_div_mul])
  exact ((count.append (Computes.const _ [false])).append (parts count data)).congr fun _ =>
    (encoded ..).symm

theorem transmit {mode : Cost.Access} {g h : I → Oracle}
    (data : Calls e mode g (fun i => (Serial.transcript (label i)).put (t i)) h)
    (short : Poly e.scale (fun i => ((Serial.transcript (label i)).put (t i)).length)) :
    Calls e mode g (fun i => Code.bits (Serial.encode (label i) (t i))) h := by
  refine data.map ?_
  intro J a f l bits
  exact bits.localize (short.comp f l.scale)
    (bytes (label := fun j => label (f j)) (t := fun j => t (f j)) (Computes.data _))

end Uxn.ZK.Proof.Openings
