import ZKVM.Proof.Openings.Pick

/-! Emit the transcript packet encoding used by the verifier. -/
namespace Uxn.ZK.Proof.Openings
open Compute Uxn.ZK.Proof.Stream Protocol Proximity

variable {I : Type} {u : Env I} {e : Source I} {mode : Cost.Access} {g : I → Oracle}
  {ls : I → List Layer} {k : I → Nat}

theorem Outputs.byIndex (params : Params e u) (num : Count u k)
    (v : (i : I) → Fin (k i) → List Address)
    (each : ∀ {J : Type} {a : Source J} {z : Env J} (f : J → I) (j : (x : J) → Fin (k (f x))),
      Link e a f → Params a z → Access u z f → Count z (fun x => (j x).val) →
      Outputs a mode (fun x => g (f x)) (fun x => ls (f x)) (fun x => v (f x) (j x))) :
    Outputs e mode g ls (fun i => (List.finRange (k i)).flatMap (v i)) := by
  refine groups (params.counter num) v ?_
  intro J a f j link idx
  obtain ⟨z,sub,l,c⟩ := (params.pull link).more idx
  exact each f j link sub ((Access.map u f).trans l) c

private theorem packet_bits {J : Type} {a : Source J} {ls : J → List Layer}
    {xs : J → List Address}
    (data : Stream.Produces a (fun i => series (packets (ls i) (xs i)))) :
    Stream.Produces a (fun i => Serial.packet.many.put
      (((xs i).filterMap (Address.pick (ls i))).map Pick.packet)) := by
  refine ((data.first.append (Stream.Produces.const _ [false])).append data.second).congr fun i => ?_
  change unary (packets _ _).length ++ [false] ++ (packets _ _).flatten =
    Code.listBits Serial.packet.put _
  simp only [packets,List.length_map,Code.listBits,List.flatMap_def,List.map_map,Function.comp_def]
  rfl

end Uxn.ZK.Proof.Openings
