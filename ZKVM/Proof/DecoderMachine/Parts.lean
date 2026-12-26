import ZKVM.Proof.DecoderMachine.Candidate

/-! Only a polynomial prefix of a long stream is needed for short
comparisons. Stop extending the prefix when we reach the end. -/
namespace Uxn.ZK.Proof.Stream
open Compute

theorem Produces.take {I : Type} {e : Source I} {x : I → Bits} {n : I → Nat}
    (a : Produces e x) (num : Counter e n) : Produces e (fun i => (x i).take (n i)) := by
  refine num.iterate (fun i t => (x i).take t) (by simp; exact Produces.const _ _)
    ⟨_,Fits.small num.poly,fun i j le => (List.length_take_le ..).trans le⟩ ?_
  intro J d g t l idx _ prev
  have tail := (a.pull l).drop idx
  apply ((a.pull l).short idx).cases
  · refine (prev.on _).congr fun i => ?_
    have le := of_decide_eq_true i.property
    rw [List.take_of_length_le le,List.take_of_length_le (le.trans (Nat.le_succ _))]
  · refine ((prev.append (tail.head (fun o => o.getD false))).on _).congr fun i => ?_
    have lt := Nat.lt_of_not_ge (of_decide_eq_false i.property)
    dsimp only
    rw [List.take_succ_eq_append_getElem lt,List.head?_drop,List.getElem?_eq_getElem lt]
    rfl

end Uxn.ZK.Proof.Stream

namespace Uxn.ZK.Proof.Decoding
open Compiler Compute Uxn.ZK.Proof.Stream Protocol
variable {I A : Type} {u : Env I} {x : I → Bits} {p : I → Packet}

theorem sizedBits (h : Computes u x) : Computes u (fun i => sized (x i)) :=
  h.length.code.append h

theorem putList {xs : I → List A} {f g : A → Bits} (h : Catalog u f xs)
    (each : ∀ {J : Type} {v : Env J} (l : J → I) (j : (k : J) → Fin (xs (l k)).length),
      Access u v l → Computes v (fun k => f ((xs (l k)).get (j k))) →
      Computes v (fun k => g ((xs (l k)).get (j k)))) :
    Computes u (fun i => Code.listBits g (xs i)) :=
  h.length.code.append (h.concat g each)

structure Opened (u : Env I) (p : I → Packet) : Prop where
  position : Count u (fun i => (p i).position)
  tree : Count u (fun i => (p i).tree)
  height : Count u (fun i => (p i).height)
  index : Computes u (fun i => List.ofFn (p i).index)
  path : Catalog u id (fun i => parts (p i).path)

theorem opened (a : Computes u (fun i => packet.view (p i))) : Opened u p := by
  have h : Computes u (fun i => pair
      (pair (pair (unary (p i).position) (unary (p i).tree)) (unary (p i).height))
      (pair (List.ofFn (p i).index) (listView id (parts (p i).path)))) := a
  exact ⟨h.first.first.first,h.first.first.second,h.first.second,h.second.first,
    .ofView h.second.second⟩

theorem put_packet (a : Computes u (fun i => packet.view (p i))) :
    Computes u (fun i => Serial.packet.put (p i)) := by
  have h := opened a
  have r := h.path.concat Serial.Form.chunk.put (fun _ _ _ h => h.chunk)
  refine ((((h.position.code.append h.tree.code).append h.height.code).append h.index).append
    r).congr fun i => ?_
  simp only [Serial.packet,Openings.index_eq,← parts_put]
  rfl

theorem parsed {b : I → ByteArray} (a : Computes u (fun i => Code.bits (b i))) :
    Catalog u raw.view (fun i => (parse (b i)).1) ∧
    Catalog u packet.view (fun i => (parse (b i)).2) := by
  have input : Computes u (fun i => (b i).data.toList.flatMap Serial.unpack) := by
    have h := Sources.Parse.raw.read (x := fun i => (b i).data.toList) ((single_params u).get a)
    rw [show Serial.unpack = Sources.octet from funext fun b => (Openings.byte b).symm]
    exact h.local
  have h := (transcript.compute input).first
  exact ⟨Catalog.ofView h.first,Catalog.ofView h.second⟩

end Uxn.ZK.Proof.Decoding
