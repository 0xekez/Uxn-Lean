import ZKVM.Proof.Universal.Issue.Draft

/-! The proving machine commits the two masked assignments, the
quotient pieces and the blinder. It then uses the fresh matrix reply
to compute the interleaved word and runs the shared FRI tower. -/
namespace Uxn.ZK.Proof.Universal.Producer
open Compute Uxn.ZK.Proof.Stream Protocol Geometry
open Uxn.ZK.Proof.Additive (board)

variable {I : Type} {e : Source I} {u : Env I} {n c h k l s : I → Nat}
    {tag : I → Bits} {v : Circuits n c h k l s} {t : Witness c h k l}
    {r : Randomness c h k l s}

theorem issue (g : I → Oracle) (p : Shape e u n c h k l s)
    (label : Stream.Produces e tag) (m : Material e u c h k l s r)
    (small : ∀ i j x, ((r i).salt j x).length ≤ 3*n i)
    (slots : Locations e u v) (tables : Private e u v t r) :
    Drawing.Issued e .readOnly g tag (fun i => (v i).prove (tag i) (t i) (r i) (g i)) := by
  let job := fun i => Issue.Job.mk (n i) (c i) (h i) (k i) (l i) (s i) (v i) (tag i)
  have start : Issue.Inputs e u job := ⟨p,label,slots⟩
  let x := fun i => prepare (t i).before (r i).base
  let next := fun i b => (v i).secondStage (t i) (r i) b (x i)
  refine Issue.bind .readOnly g start (start.base tables.base (m.salt 0))
    (by simp [Issue.Job.Valid]) (fun i => (job i).baseFits _ (small i 0)) next ?_
  intro J e₁ u₁ f b g₁ l₁ q₁ a₁ ok₁ log₁ bits₁
  have args : Issue.Inputs e₁ u₁ (job ∘ f) :=
    ⟨p.pull l₁ q₁ a₁,label.pull l₁,slots.pull l₁ a₁⟩
  let alpha := fun i => (job (f i)).f.read (b i).reply
  have pa := Arithmetic.Value.read args.shape.ready.width bits₁
  have cols := tables.aux f alpha l₁ q₁ a₁ pa
  let y := fun i => prepare ((t (f i)).after (alpha i)) (r (f i)).aux
  let send := fun i a => (v (f i)).lastStage (r (f i)) (b i) a (x (f i)) (y i)
  refine Issue.bind .readOnly g₁ args (args.aux cols ((m.salt 1).pull l₁) log₁)
    ok₁ (fun i => (job (f i)).auxFits _ (small (f i) 1)) send ?_
  intro K e₂ u₂ f₂ a g₂ l₂ q₂ a₂ ok₂ log₂ bits₂
  have link := l₁.trans l₂
  have key := a₁.trans a₂
  let j := f ∘ f₂
  have phase : Issue.Inputs e₂ u₂ (job ∘ j) :=
    ⟨p.pull link q₂ key,label.pull link,slots.pull link key⟩
  let z := fun i => (job (j i)).f.read (a i).reply
  have pz := Arithmetic.Value.read phase.shape.ready.width bits₂
  have pieces := tables.pieces j (fun i => alpha (f₂ i)) z link q₂ key (pa.pull a₂) pz
  let top := fun i (q : Layer) => (v (j i)).plan.prove [q,a i,b (f₂ i)]
    (Fri.buffer (Circuit.compressed (actual (v (j i)) (t (j i)) (r (j i))
      (alpha (f₂ i)) (z i)) (Circuit.blindWord (r (j i))) q.reply))
  refine Issue.bind .readOnly g₂ phase (phase.pieces pieces ((m.salt 2).pull link) log₂)
    ok₂ (fun i => (job (j i)).piecesFit _ (small (j i) 2)) top ?_
  intro L e₃ u₃ f₃ q g₃ l₃ q₃ a₃ ok₃ log₃ bits₃
  have all := link.trans l₃
  have more := key.trans a₃
  have final : Issue.Inputs e₃ u₃ (job ∘ j ∘ f₃) :=
    ⟨p.pull all q₃ more,label.pull all,slots.pull all more⟩
  have word := tables.top (j ∘ f₃) (fun i => alpha (f₂ (f₃ i))) (fun i => z (f₃ i))
    (fun i => (q i).reply) all q₃ more (pa.pull (a₂.trans a₃)) (pz.pull a₃) bits₃
  exact Issue.prove .readOnly g₃ final ok₃ (fun _ => rfl) log₃ word

end Uxn.ZK.Proof.Universal.Producer
