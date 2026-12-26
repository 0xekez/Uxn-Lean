import ZKVM.Proof.DecoderMachine.Path

/-! Keep the label tag in local storage. Only requests to the
oracle and the final public tests need expanded fields. -/
namespace Uxn.ZK.Proof.Decoding
open Compiler Compute Protocol

abbrev Raw := Nat × Bits × Bits
def raw : Parser Raw := nat.product (data.product data)

def restore (label : Bits) (c : Raw) : Commit :=
  ⟨Serial.expand label c.2.1,c.2.2,c.1⟩

def reduce (label : Bits) (c : Commit) : Raw :=
  (c.extra,Serial.compact label c.data,c.root)

def transcript := raw.many.product packet.many

abbrev ReceiptData := List Raw × List Packet

def expand (label : Bits) (r : ReceiptData) : Transcript := ⟨r.1.map (restore label),r.2⟩

def parse (b : ByteArray) := (transcript.get (b.data.toList.flatMap Serial.unpack)).1

theorem transcript_put (label : Bits) (t : Transcript) :
    (Serial.transcript label).put t = transcript.put (t.commits.map (reduce label),t.packets) := by
  have eq : (raw.put ∘ reduce label) = (Serial.commit label).put := by
    funext c
    change Code.bits c.extra ++ (sized _ ++ sized _) = (Code.bits c.extra ++ sized _) ++ sized _
    rw [List.append_assoc]; rfl
  change Code.listBits (Serial.commit label).put _ ++ _ =
    Code.listBits raw.put (t.commits.map (reduce label)) ++ _
  simp only [Code.listBits,List.length_map,List.flatMap_map,← Function.comp_def,eq]
  rfl

theorem parse_encode (label : Bits) (t : Transcript) :
    expand label (parse (Serial.encode label t)) = t := by
  let s := (Serial.transcript label).put t
  let w := (Serial.encode label t).data.toList.flatMap Serial.unpack
  have ok : w.take s.length = s := by
    simp only [w,Serial.encode,List.toList_toArray]
    exact Serial.unpack_pack _ s (by unfold s; omega)
  have split := List.take_append_drop s.length w
  rw [ok] at split
  have eq := transcript.read (t.commits.map (reduce label),t.packets) (w.drop s.length)
  rw [← transcript_put,show (Serial.transcript label).put t = s from rfl,split] at eq
  change expand label (transcript.get w).1 = t
  rw [eq]
  simp [expand,List.map_map,Function.comp_def,restore,reduce,Serial.expand_compact]

def canonical (label : Bits) (b : ByteArray) :=
  Code.bits (Serial.encode label (expand label (parse b))) == Code.bits b

theorem decoded (label : Bits) (b : ByteArray) :
    Serial.decode label b =
      if canonical label b then some (expand label (parse b)) else none := by
  split
  · next h =>
    have eq := Register.array_inj (beq_iff_eq.mp h)
    exact (congrArg (Serial.decode label) eq.symm).trans (Serial.decode_encode ..)
  · next h =>
    unfold Serial.decode
    cases r : (Serial.transcript label).get (b.data.toList.flatMap Serial.unpack) with
    | none => rfl
    | some v =>
      change (if (Serial.encode label v.1).data == b.data then some v.1 else none) = none
      split
      · next same =>
        have eq : Serial.encode label v.1 = b := by
          cases b
          exact congrArg ByteArray.mk (beq_iff_eq.mp same)
        rw [← eq,canonical,parse_encode] at h
        exact (h (beq_self_eq_true _)).elim
      · rfl

end Uxn.ZK.Proof.Decoding
