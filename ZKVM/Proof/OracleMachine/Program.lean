import ZKVM.Proof.OracleMachine.Digest
import ZKVM.Proof.Hiding.High

/-! Program the selected challenge. A prior entry always wins, even
when its value disagrees with the desired bit. -/
namespace Uxn.ZK.Proof.Stream
open Compute

theorem program_succ (s data : Bits) (g : Oracle) (t : Nat) (lt : t < data.length) :
    let prev := (Hiding.program s (data.take t) g).2
    (Hiding.program s (data.take (t+1)) g).2 =
      (prev.answer (RO.key s t) (some data[t])).2 := by
  rw [List.take_succ_eq_append_getElem lt]
  simp only [Hiding.program,List.zipIdx_append,List.length_take,Nat.min_eq_left lt.le,
    Nat.zero_add,List.foldl_append]
  rfl

variable {I : Type} {e : Source I} {u : Env I} {s data : I → Bits}

theorem Calls.challenge (g : I → Oracle) (params : Params e u) (input : Produces e s)
    (bits : Computes u data) :
    Calls e .simulation g (fun _ => []) (fun i => (Hiding.program (s i) (data i) (g i)).2) := by
  let session := fun i t => (Hiding.program (s i) ((data i).take t) (g i)).2
  suffices Calls e .simulation g (fun _ => []) (fun i => session i (data i).length) by
    simpa only [session,List.take_length] using this
  refine iterate (params.counter bits.length) (fun _ _ => []) session (Produces.const e [])
    ⟨_,Fits.const 0,fun _ _ _ => le_rfl⟩ ?_
  intro J a f t link idx lt _
  obtain ⟨d,sub,access,k⟩ := (params.pull link).extend idx.read (by simpa using idx.poly)
  have value := sub.get ((bits.pull ((Access.map u f).trans access)).index k lt)
  have ask := program (fun j => session (f j) (t j)) (idx.key (input.pull link)) value
  refine (ask.map (y := fun _ => []) (fun _ _ _ => Produces.const _ [])).congr
    (fun _ => rfl) (fun j => ?_)
  exact (program_succ _ _ _ _ (lt j)).symm

end Uxn.ZK.Proof.Stream
