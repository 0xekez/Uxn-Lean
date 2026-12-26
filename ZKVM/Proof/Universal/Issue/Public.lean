import ZKVM.Proof.Universal.Issue.Private

/-! Simulation uses the same read-only first two commitment steps.
After constructing fake columns it programs only the mixing reply.
The following scalar FRI proof is the same machine as for the prover. -/
namespace Uxn.ZK.Proof.Universal.Producer
open Compute Uxn.ZK.Proof.Stream Protocol Geometry

variable {I : Type} {e : Source I} {u : Env I} {n c h k l s : I → Nat}
    {tag d : I → Bits} {v : Circuits n c h k l s} {r : Randomness c h k l s}

theorem imitate (g : I → Oracle) (p : Shape e u n c h k l s)
    (label : Stream.Produces e tag) (m : Material e u c h k l s r)
    (small : ∀ i j x, ((r i).salt j x).length ≤ 3*n i)
    (slots : Locations e u v) (tables : Public e u v r d) (bits : Computes u d)
    (len : ∀ i, (d i).length = Privacy.mixBits (n i) (c i) (h i) (k i+l i) (s i)) :
    Drawing.Issued e .simulation g tag (fun i =>
      Privacy.simulateWith (v i) (r i) (tag i) (d i) (g i)) := by
  let job := fun i => Issue.Job.mk (n i) (c i) (h i) (k i) (l i) (s i) (v i) (tag i)
  have start : Issue.Inputs e u job := ⟨p,label,slots⟩
  let y := fun i => Privacy.second (Privacy.blanks (r i))
  let send := fun i (b a : Layer) => Privacy.final (v i) ((r i).salt 2) b a (d i)
    (fake (v i) (r i) ((job i).f.read b.reply) ((job i).f.read a.reply) (d i))
  let next := fun i b => Circuit.commitThen (n i) [b] ((job i).aux (y i) ((r i).salt 1)) (send i b)
  refine Issue.bind .simulation g start (start.base tables.base (m.salt 0))
    (by simp [Issue.Job.Valid]) (fun i => (job i).baseFits _ (small i 0)) next ?_
  intro J e₁ u₁ f b g₁ l₁ q₁ a₁ ok₁ log₁ bits₁
  have args : Issue.Inputs e₁ u₁ (job ∘ f) :=
    ⟨p.pull l₁ q₁ a₁,label.pull l₁,slots.pull l₁ a₁⟩
  let alpha := fun i => (job (f i)).f.read (b i).reply
  have pa := Arithmetic.Value.read args.shape.ready.width bits₁
  refine Issue.bind .simulation g₁ args (args.aux (tables.aux.pull l₁) ((m.salt 1).pull l₁) log₁)
    ok₁ (fun i => (job (f i)).auxFits _ (small (f i) 1)) (fun i => send (f i) (b i)) ?_
  intro K e₂ u₂ f₂ a g₂ l₂ q₂ a₂ ok₂ log₂ bits₂
  have link := l₁.trans l₂
  have key := a₁.trans a₂
  let j := f ∘ f₂
  have phase : Issue.Inputs e₂ u₂ (job ∘ j) :=
    ⟨p.pull link q₂ key,label.pull link,slots.pull link key⟩
  let z := fun i => (job (j i)).f.read (a i).reply
  have pz := Arithmetic.Value.read phase.shape.ready.width bits₂
  have pieces := tables.pieces j (fun i => alpha (f₂ i)) z link q₂ key (pa.pull a₂) pz
  let top := fun i q => (v (j i)).plan.prove [q,a i,b (f₂ i)]
    (fake (v (j i)) (r (j i)) (alpha (f₂ i)) (z i) (d (j i))).top
  refine Issue.program g₂ phase (phase.pieces pieces ((m.salt 2).pull link) log₂)
    ok₂ (fun i => (job (j i)).piecesFit _ (small (j i) 2))
    (bits.pull key) (fun i => len (j i)) top ?_
  intro L e₃ u₃ f₃ q g₃ l₃ q₃ a₃ ok₃ log₃ _
  have all := link.trans l₃
  have more := key.trans a₃
  have final : Issue.Inputs e₃ u₃ (job ∘ j ∘ f₃) :=
    ⟨p.pull all q₃ more,label.pull all,slots.pull all more⟩
  have word := tables.top (j ∘ f₃) (fun i => alpha (f₂ (f₃ i))) (fun i => z (f₃ i))
    all q₃ more (pa.pull (a₂.trans a₃)) (pz.pull a₃)
  exact Issue.prove .simulation g₃ final ok₃ (fun _ => rfl) log₃ word

end Uxn.ZK.Proof.Universal.Producer
