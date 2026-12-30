import ZKVM.Proof.Segmented.Gates
import ZKVM.Proof.Universal.Scale.Entropy
import ZKVM.Proof.Universal.Scale.Finish
import ZKVM.Proof.Universal.Codec.Decode
import ZKVM.Proof.Universal.Scale.VerifyIndexed

/-!
Replay the oracle transcript sequentially. Only authenticated, independent
sample checks run in parallel. All rows share the gate circuit, the packed
field evaluator and the decoded column weights.
-/
namespace Uxn.ZK.Proof.Segmented
open Universal Protocol Codec

namespace Verify

open Geometry Proximity Circuit
open private Scale.Inspect.translated Scale.Inspect.check Scale.Inspect.prepare
  Scale.Inspect.Prepared.check from ZKVM.Proof.Universal.Scale.VerifySample
variable {n c h k l s : Nat} (v : Circuit n c h k l s)

@[noinline] private def check (gate : Air (grid c v.slots) (Fin (k+l)))
    (mix : List (Scalar c h) → Scalar c h) (weights : Key (k+l) s → Scalar c h)
    (i : Point h) (u : Scalar c h) (base aux proof : Bits) (data : List Bits) : Bool :=
  let f := FieldAt c h
  let d := grid c v.slots
  let x := d.publicPoint i
  let r := loadRow f k l base aux
  let q := proof.toArray
  let cols : Key (k+l) s → f.K := fun j => match j with
    | .inl t => r.get t
    | .inr (t,b) => f.encode fun y => q[(t.val*2+b.toNat)*f.width+y.val]?.getD false
  let ns := Scale.Inspect.translated f k l s data
  let dz := d.zero x
  let split := d.splitter x
  decide (blinder f s proof + ∑ j, weights j * cols j = u) &&
    (List.finRange s).all fun j =>
      decide (mix (gate.run j x r.get (ns.get j)) =
        dz * (cols (.inr (j,false)) - split * cols (.inr (j,true))))

private theorem check_eq (a z : Scalar c h) :
    check v (v.gates a) (Evaluation.prepare z).run = Scale.Inspect.check v a z := by
  rw [show (Evaluation.prepare z).run = fold z from funext (Evaluation.prepare z).correct]
  rfl

private structure Plan (c h : Nat) where
  sample : Point h → Scalar c h → List Bits → Bool

@[noinline] private def plan (ms : Prefix) : Plan c h :=
  match ms with
  | [proof,aux,base] =>
    let f := FieldAt c h
    let weights := Circuit.load f (k+l+s*2) proof.reply
    let gate := v.gates (f.read base.reply)
    let mix := Evaluation.prepare (f.read aux.reply)
    let ok := base.commit.extra == scalarExtra n c h && aux.commit.extra == scalarExtra n c h &&
      proof.commit.extra == mixExtra n c h (k+l) s
    ⟨fun i u items => match items with
      | b::t::q::rest =>
        ok && check v gate mix.run (fun j => weights.get (indexKey _ _ j)) i u b t q rest
      | _ => false⟩
  | _ => ⟨fun _ _ _ => false⟩

private theorem plan_eq (ms : Prefix) :
    (plan v ms).sample = Scale.Inspect.Prepared.check (Scale.Inspect.prepare v ms) := by
  rcases ms with _ | ⟨_,_|⟨_,_|⟨_,_|_⟩⟩⟩ <;>
    simp only [plan,Scale.Inspect.prepare,check_eq]
  rfl

/-- Verifier queries share their read-only plan and use no transform scratch. -/
private def parallel {m : Nat} (f : Fin m → Bool) : Bool :=
  (Stripe.generate f).toList.all id

private theorem parallel_eq {m : Nat} (f : Fin m → Bool) :
    parallel f = (List.finRange m).all f := by
  simp only [parallel,Stripe.generate_eq,Vector.toList_ofFn,List.ofFn_eq_map,List.all_map,Function.id_comp]

private def samples (m : Message) (ms : Prefix) (get : Fri.Fetch) : Bool :=
  let older := ms.drop (h+1)
  let e := plan v older
  let z := Fri.cached (FieldAt c h) ms
  let draw := FriSupport.draw n 0 (h+1) m.reply
  parallel fun k =>
    let i := draw k
    match v.plan.descend m.commit z get (h+1) (le_refl _) i,
        (v.plan.ask older i).mapM (get ∘ Fri.shift (h+1+1)) with
    | some u, some ds => e.sample i u ds
    | _,_ => false

private theorem samples_eq (m : Message) (ms : Prefix) (get : Fri.Fetch) :
    samples v m ms get = Scale.Inspect.samples v m ms get := by
  simp only [samples,parallel_eq,plan_eq,Scale.Inspect.samples]
  rfl

open private Scale.Inspect.cache Scale.Inspect.Cached.run
  from ZKVM.Proof.Universal.Scale.VerifyIndexed
open private Fri.shaped from ZKVM.Proof.Universal.Fri.Test

private def test (label : Bits) (ms : Prefix) (ps : List Pkt) : Bool :=
  (ms.getLast?.map (fun m => m.commit.data)) == some label &&
    match ms with
    | [] => false
    | m::tail => m.commit.extra == FriSupport.extra n 0 (h+1) && Fri.shaped n 3 (h+1) tail &&
        samples v m tail (Scale.Inspect.Cached.run (Scale.Inspect.cache ps))

private theorem test_eq (label : Bits) (ms : Prefix) (ps : List Pkt) :
    test v label ms ps = Scale.Inspect.test v label ms ps := by
  cases ms <;> simp only [test,Scale.Inspect.test,samples_eq]

end Verify

end Uxn.ZK.Proof.Segmented
