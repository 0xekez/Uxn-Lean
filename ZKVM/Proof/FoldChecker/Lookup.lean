import ZKVM.Proof.OracleChecker.Verifier

/-! Find the first exact round and address match, including when a
receipt has duplicate packets. Keep the presence bit separate from
the payload so an empty opening is distinguishable from a miss. -/
namespace Uxn.ZK.Proof.Checking
open Compiler Compute Decoding Protocol Proximity

def optional (x : Option Bits) := x.isSome :: x.getD []

variable {I : Type} {u : Env I} {ps : I → List Packet} {j h : I → Nat}
    {x : (i : I) → RO.Merkle.Index (h i)}

theorem lookup {pos : I → Nat} (packets : Catalog u packet.view ps)
    (idx : Count u pos) (address : Computes u (fun i => List.ofFn (x i))) :
    Computes u (fun i => optional (Proximity.lookup ((ps i).map Packet.answer) (pos i) (x i))) := by
  let left := fun i t => (ps i).drop ((ps i).length-t)
  let hit := fun i t => Proximity.lookup ((left i t).map Packet.answer) (pos i) (x i)
  have payload := packets.concat (fun p => p.path.data) (fun _ _ _ a => leaf (opened a))
  suffices done : Computes u (fun i => optional (hit i (ps i).length)) by
    simpa only [hit,left,Nat.sub_self,List.drop_zero] using done
  refine packets.length.iterate (fun i t => optional (hit i t)) ?_
    ⟨_,payload.small.add (Poly.const 1),?_⟩ ?_
  · exact (Computes.const _ [false]).congr fun _ => by
      simp only [hit,left,Nat.sub_zero,List.drop_length]; rfl
  · intro i t _
    dsimp only [hit,Proximity.lookup,optional]
    cases eq : List.find? (requestAt (pos i) (x i)) ((left i t).map Packet.answer) with
    | none => exact Nat.succ_le_succ (Nat.zero_le _)
    | some a =>
      obtain ⟨v,mem,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some eq)
      exact Nat.succ_le_succ (length_field (xs := ps i) (fun p : Packet => p.path.data) (List.mem_of_mem_drop mem))
  intro J v g t a stage lt prev
  let k := fun i => (ps (g i)).length-(t i+1)
  have ok (i : J) : k i < (ps (g i)).length := by unfold k; have := lt i; omega
  have p := opened (packets.read g (fun i => ⟨_,ok i⟩) a ((packets.length.pull a).sub stage.succ))
  have matchKey := (p.position.eq (idx.pull a)).binary (p.index.equal (address.pull a)) (· && ·)
  refine (matchKey.ite ((leaf p).cons true) prev).congr fun i => ?_
  have first : left (g i) (t i+1) = (ps (g i))[k i]'(ok i) :: left (g i) (t i) := by
    have eq : k i+1 = (ps (g i)).length-t i := by unfold k; have := lt i; omega
    exact (List.drop_eq_getElem_cons (ok i)).trans (by rw [eq])
  dsimp only [hit,Proximity.lookup]
  rw [first,List.map_cons,List.find?_cons]
  have same (a b : Nat) : decide (a = b) = (a == b) := Bool.eq_iff_iff.mpr (by simp)
  rw [same]
  let b := requestAt (pos (g i)) (x (g i)) ((ps (g i))[k i]'(ok i)).answer
  change (if b then _ else _) = optional (Option.map Answer.data (match b with
    | true => some ((ps (g i))[k i]'(ok i)).answer
    | false => List.find? (requestAt (pos (g i)) (x (g i))) _))
  cases b <;> rfl

end Uxn.ZK.Proof.Checking
