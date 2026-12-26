import ZKVM.Proof.Universal.Codec.Bundle
import ZKVM.Proof.Universal.Codec.Padding
import ZKVM.Proof.Universal.Codec.Encode

/-! Decode a receipt with bounded lookahead. Packet payloads remain
packed until explicitly requested. Canonicality is equivalent to
re-encoding even for malformed inputs, without a second full pass. -/
namespace Uxn.ZK.Proof.Universal.Codec

def decode (label : Bits) (bytes : ByteArray) : Option Bundle := do
  let (b,w) ← Cursor.bundle label ⟨bytes,0⟩
  if w.padded then return b else none

theorem canonical {label : Bits} {bytes : ByteArray} {b : Bundle}
    (ok : decode label bytes = some b) : Serial.encode label b.expand = bytes := by
  simp only [decode,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at ok
  obtain ⟨c,w,e,v⟩ := ok
  split at v
  · next good =>
    obtain rfl := Option.some.inj v
    exact Cursor.canonical bytes _ w ((Cursor.bundle_reads _).ok e) good
  · contradiction

theorem decode_encode (label : Bits) (t : Protocol.Transcript) :
    ∃ b, decode label (Serial.encode label t) = some b ∧ b.expand = t := by
  obtain ⟨n,small,end_eq⟩ := Cursor.complete ((Serial.transcript label).put t)
  let w : Cursor := ⟨Serial.encode label t,0⟩
  have eq : w.view = (Serial.transcript label).put t ++ List.replicate n false := by
    simp only [Cursor.view,w,Serial.encode,List.toList_toArray,List.drop_zero,end_eq]
  obtain ⟨b,v,e,x,y⟩ := (Cursor.bundle_reads label).read eq
  have ok := (Cursor.padded_iff v).mpr ⟨n,small,y⟩
  refine ⟨b,?_,x⟩
  unfold w at e
  rw [decode,e]
  simp only [Option.bind_eq_bind,Option.bind,ok,if_true,Option.pure_def]

theorem decode_eq (label : Bits) (bytes : ByteArray) :
    (decode label bytes).map Bundle.expand = Serial.decode label bytes := by
  cases eq : decode label bytes with
  | some b =>
    rw [← canonical eq,Serial.decode_encode]
    rfl
  | none =>
    cases e : Serial.decode label bytes with
    | none => rfl
    | some t =>
      simp only [Serial.decode,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at e
      obtain ⟨u,rest,_,e⟩ := e
      split at e
      · next same =>
        have same := ByteArray.ext (beq_iff_eq.mp same)
        obtain ⟨b,v,_⟩ := decode_encode label u
        rw [same,eq] at v
        contradiction
      · contradiction

end Uxn.ZK.Proof.Universal.Codec
