import ZKVM.Proof.Universal.Wide.Transform
import ZKVM.Proof.Universal.Wide.Fold
import ZKVM.Proof.Universal.Wide.Pieces
import ZKVM.Proof.Universal.Stripe
import ZKVM.Proof.Universal.Direct
import ZKVM.Proof.Universal.LazyRows

/-! One transform plan shared by all witness columns, two more for the
quotient pieces. Keep masks independent of plans and the challenge
schedule identical to the non-cached prover. -/
namespace Uxn.ZK.Proof.Universal.Engine
open Geometry Circuit Proximity Protocol
open Uxn.ZK.Proof.Additive (label board second third)
open Constraint (outside subspace)

variable {n c h k l s : Nat}

def plan (c h : Nat) : Transform.Mix (Scalar c h) (Constraint.dim 0 (h+1)) :=
  Transform.normalizedMix (subspace c 0 (h+1)) (outside c 0 (h+1)) 0 (label c 0 (h+1))

def encode (p : Transform.Mix (Scalar c h) (Constraint.dim 0 (h+1))) (t : PrivateRows c h k)
    (m : Fin k → Cells c h) : Storage c h k :=
  Stripe.generate fun j => Transform.wordFreeze p (materializeColumn (t j)) (m j)

theorem encode_eq (t : PrivateRows c h k) (m : Fin k → Cells c h) :
    encode (plan c h) t m = prepare t m := by
  simp only [encode,Stripe.generate_eq,column_eq,plan,Transform.wordFreeze_eq,Transform.normalized_freeze,Transform.freeze_eq]
  rfl

def outputs (p : Transform.Mix (Scalar c h) (Constraint.dim 0 (h+1))) {slots : Fin s → Row h}
    (g : Air (grid c slots) (Fin (k+l))) (z : Scalar c h) (x : Storage c h (k+l))
    (r : Circuit.Randomness c h k l s) : Outputs c h s :=
  let u := subspace c 0 (h+1)
  let t := label c 0 (h+1)
  let b := second c 0 (h+1)
  let left := Transform.normalizedMix u 0 b t
  let right := Transform.normalizedMix u b (third c 0 (h+1)) t
  let values := groups g z (atCosets x)
  ⟨Vector.ofFn (fun j => fastPieces left right values[j.val] (r.quotient j)),
    Transform.wordFreeze p r.left r.right⟩

theorem outputs_eq {slots : Fin s → Row h} (g : Air (grid c slots) (Fin (k+l)))
    (z : Scalar c h) (x : Storage c h (k+l)) (r : Circuit.Randomness c h k l s) :
    outputs (plan c h) g z x r = Circuit.outputs g z x r := by
  simp only [outputs,fastPieces_eq,pieces,groups_get,plan,Transform.wordFreeze_eq,Transform.normalized_freeze,Transform.freeze_eq]
  rfl

variable (v : Circuit n c h k l s) (r : Circuit.Randomness c h k l s)

def lastRound (p : Transform.Mix (Scalar c h) (Constraint.dim 0 (h+1))) (b a : Layer) (x : Storage c h k)
    (y : Storage c h l) : Stream.Run Transcript :=
  let f := FieldAt c h
  let cells := together x y
  let out := outputs p (v.gates (f.read b.reply)) (f.read a.reply) cells r
  let all := outputsBoard cells out
  Stream.sendBoard n [a,b] 2 (mixExtra n c h (k+l) s) [] (pack all (symbol out.blind)) (r.salt 2) >>= fun q =>
    Stream.close v.plan [q,a,b] (compressedTree cells out q.reply).get

theorem last_eq : lastRound v r (plan c h) = Stream.finalRound v r := by
  funext b a x y
  simp only [lastRound,Stream.finalRound,Stream.sendBoard_eq,compressedTree_eq,outputs_eq]

/-- Force one materialization per auxiliary challenge, even when the
matrix is represented by a curried function. -/
@[noinline, nospecialize] def withAfter {α β γ : Type}
    (f : α → β) (x : α) (k : β → γ) : γ := k (f x)

def run (tag : Bits) (t : Witness c h k l) : Stream.Run Transcript :=
  let p := plan c h
  let x := encode p t.before r.base
  Stream.sendBoard n [] 0 (scalarExtra n c h) tag (board x) (r.salt 0) >>= fun b =>
    let y := withAfter t.after ((FieldAt c h).read b.reply) (fun aux => encode p aux r.aux)
    Stream.sendBoard n [b] 1 (scalarExtra n c h) [] (board y) (r.salt 1) >>= fun a =>
      lastRound v r p b a x y

theorem run_eq : run v r = Stream.run v r := by
  funext tag t
  simp only [run,Stream.run,withAfter,Stream.sendBoard_eq,encode_eq,last_eq]

def prove (tag : Bits) (t : Witness c h k l) (r : Circuit.Randomness c h k l s) :
    RO.Read Transcript := fun g =>
  let out := run v r tag t (Stream.start g)
  (out.1,out.2.oracle)

theorem prove_eq : @Engine.prove = @Circuit.prove := by
  rw [← Stream.prove_eq]
  funext n c h k l s v tag t r g
  simp only [prove,Stream.prove,run_eq]

end Uxn.ZK.Proof.Universal.Engine
