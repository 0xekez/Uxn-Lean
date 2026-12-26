import ZKVM.Proof.Universal.Oracle

/-! Retain the index and tape cursor across all commitments, including
every FRI fold. The returned oracle is exactly the specified oracle. -/
namespace Uxn.ZK.Proof.Universal
open Protocol Proximity Geometry Circuit Uxn.ZK.Proof.Additive

variable {n p c h k l s : Nat} {f : Binary}

/-- Layer-by-layer agreement suffices for the entire adaptive FRI transcript. -/
theorem Fri.Plan.emit_refines {S : Type} {view : S → Oracle}
    {publish : List Layer → Draft → StateM S Layer} (a : Fri.Plan f n p h)
    (ok : ∀ ls d, Refines view (publish ls d) (Protocol.send n ls d))
    (j : Nat) (le : j ≤ h) (older : List Layer) (w : Fri.Point j → f.K) :
    Refines view (a.emitWith publish j le older w) (a.emit j le older w) := by
  unfold Fri.Plan.emit
  induction j generalizing older with
  | zero =>
    rw [Fri.Plan.emitWith, Fri.Plan.emitWith]
    exact (ok _ _).bind fun _ _ => rfl
  | succ j ih =>
    rw [Fri.Plan.emitWith, Fri.Plan.emitWith]
    exact (ok _ _).bind fun _ => ih _ _ _

namespace Stream

def close (a : Fri.Plan f n p h) (older : List Layer) (w : Fri.Point h → f.K) :
    Run Transcript := do
  let z ← a.emitWith (send n) h le_rfl older w
  return a.transcript z

theorem close_eq (a : Fri.Plan f n p h) (older : List Layer) (w : Fri.Point h → f.K) :
    Same (close a older w) (a.prove older w) :=
  (a.emit_refines (send_eq n) _ _ _ _).bind fun _ => pure_eq _

theorem next (n : Nat) (older : List Layer) (d : Draft) {fast : Layer → Run Transcript}
    {spec : Layer → RO.Read Transcript} (ok : ∀ m, Same (fast m) (spec m)) :
    Same (send n older d >>= fast) (commitThen n older d spec) :=
  (send_eq n older d).bind ok

variable (v : Circuit n c h k l s) (r : Circuit.Randomness c h k l s)

def finalRound (b a : Layer) (x : Storage c h k) (y : Storage c h l) : Run Transcript :=
  let f := FieldAt c h
  let cells := together x y
  let out := outputs (v.gates (f.read b.reply)) (f.read a.reply) cells r
  let all := outputsBoard cells out
  let blind := symbol out.blind
  send n [a,b] (draft 2 (mixExtra n c h (k+l) s) [] (pack all blind) (r.salt 2)) >>= fun q =>
    close v.plan [q,a,b] (compressedFast all blind q.reply).get

theorem final_eq (b a : Layer) (x : Storage c h k) (y : Storage c h l) :
    Same (finalRound v r b a x y) (v.fastStage r b a x y) := by
  unfold finalRound fastStage transmitFast
  apply next
  exact fun _ => close_eq _ _ _

def run (label : Bits) (t : Witness c h k l) : Run Transcript :=
  let x := prepare t.before r.base
  send n [] (draft 0 (scalarExtra n c h) label (board x) (r.salt 0)) >>= fun b =>
    let y := prepare (t.after ((FieldAt c h).read b.reply)) r.aux
    send n [b] (draft 1 (scalarExtra n c h) [] (board y) (r.salt 1)) >>= fun a =>
      finalRound v r b a x y

theorem run_eq (label : Bits) (t : Witness c h k l) :
    Same (run v r label t) (v.fast label t r) := by
  unfold run fast
  apply next
  intro b
  apply next
  exact fun _ => final_eq v r b _ _ _

def prove (label : Bits) (t : Witness c h k l) (r : Circuit.Randomness c h k l s) :
    RO.Read Transcript := fun g =>
  let result := run v r label t (start g)
  (result.1,result.2.oracle)

theorem prove_eq : @Stream.prove = @Circuit.prove := by
  rw [prove_fast]
  funext n c h k l s v label t r g
  exact run_eq v r label t (start g)

end Stream
end Uxn.ZK.Proof.Universal
