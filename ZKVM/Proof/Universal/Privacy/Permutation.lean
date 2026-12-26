import ZKVM.Proof.Universal.Privacy.Outside

/-!
First permute the masks with the oracle tape held fixed. Then exchange
the oracle's weighting challenge with the simulator's independent tape
block. This is one permutation of the actual two finite tapes.
-/
namespace Uxn.ZK.Proof.Universal.Privacy
open Geometry Proximity
open Uniform (Tapes oracle tape interval)

variable {n c h k l s a b : Nat}
    (room : Room n c h k l s a b) (t : RO.History) (label : Bits)

noncomputable def exchange : Equiv.Perm (Tapes a b) :=
  (interval (mixAt n c h) (mixBits n c h (k+l) s) room.first).exchange
    (interval (Circuit.tapeLength n c h k l s) (mixBits n c h (k+l) s) room.second)

def challenge (n c h k s : Nat) (g : Oracle) :=
  readReply n h (thirdAt n c h) (mixExtra n c h k s) g.tape

theorem exchange_reply (x : Tapes a b) :
    choose n c h k l s (tape (exchange room x).2) =
      challenge n c h (k+l) s (oracle t x) := by
  let p := interval (mixAt n c h) (mixBits n c h (k+l) s) (m := a) room.first
  let q := interval (Circuit.tapeLength n c h k l s) (mixBits n c h (k+l) s) (m := b) room.second
  exact congrArg List.ofFn (q.get_put x.2 (p.get x.1))

theorem exchange_stage (x : Tapes a b) :
    Outside h (setup n c h (k+l) s label (oracle t x) none)
      (setup n c h (k+l) s label (oracle t (exchange room x))
        (some (challenge n c h (k+l) s (oracle t x)))) := by
  let z := (interval (Circuit.tapeLength n c h k l s) (mixBits n c h (k+l) s)
    (m := b) room.second).get x.2
  have eq (j) (free : j < mixAt n c h ∨ extent n c h (k+l) s ≤ j) :
      tape (exchange room x).1 j = tape x.1 j :=
    Uniform.outside (a := mixAt n c h) (d := mixBits n c h (k+l) s) room.first free x.1 z
  exact outside label rfl (fun i lt => (eq i (.inl lt)).symm) (fun i le => (eq i (.inr le)).symm)

theorem exchange_draw (x : Tapes a b) :
    Circuit.random n c h k l s (tape (exchange room x).2) =
      Circuit.random n c h k l s (tape x.2) := by
  have eq (j) (lt : j < Circuit.tapeLength n c h k l s) :
      tape (exchange room x).2 j = tape x.2 j :=
    Uniform.outside (a := Circuit.tapeLength n c h k l s) (d := mixBits n c h (k+l) s)
      room.second (.inl lt) x.2
      ((interval (mixAt n c h) (mixBits n c h (k+l) s) room.first).get x.1)
  apply coins.injective
  apply Prod.ext
  · rw [← masks_read n room.masks,← masks_read n room.masks]
    apply congrArg ((codec c h (k+l) s).trans blocks.symm)
    funext i
    exact eq _ ((address_lt i).trans_le (Nat.le_add_right ..))
  · funext id i
    apply congrArg List.ofFn
    funext p
    exact eq _ (saltBit_lt (id,i) p)

variable (v : Circuit n c h k l s) (w : Circuit.Witness c h k l)

def aligned (g : Oracle) (x : VectorBits b) (y : VectorBits b) :=
  let stage := setup n c h (k+l) s label g none
  let r := Circuit.random n c h k l s (tape x)
  let r' := Circuit.random n c h k l s (tape y)
  r'.salt = r.salt ∧ Same v.slots (sampled (stage.schedule v (realView v w r stage).top))
    (fakeView v r' stage) (realView v w r stage)

include room in
theorem couple (space : 4*n*(s+1) ≤ 2^h) (ok : v.Honest w) :
    ∃ e : Equiv.Perm (Tapes a b), ∀ x,
      let g := oracle t x
      let y := e x
      let d := challenge n c h (k+l) s g
      Outside h (setup n c h (k+l) s label g none)
        (setup n c h (k+l) s label (oracle t y) (some d)) ∧
      choose n c h k l s (tape y.2) = d ∧ aligned label v w g x.2 y.2 := by
  have one (g : Oracle) : ∃ e : Equiv.Perm (VectorBits b), ∀ x, aligned label v w g x (e x) := by
    let stage := setup n c h (k+l) s label g none
    let f := FieldAt c h
    obtain ⟨e,eq⟩ := scheduled v (f.read stage.first.reply) (f.read stage.second.reply)
      stage.third.reply (stage.schedule v) space ok room.masks
    exact ⟨e,fun x => (eq x).2⟩
  choose e eq using one
  let f := fun u : VectorBits a => e ⟨tape u,t⟩
  let p := (Equiv.refl (VectorBits a)).prodShear f
  refine ⟨p.trans (exchange room),?_⟩
  intro x g y d
  refine ⟨exchange_stage room t label (p x),exchange_reply room t (p x),?_⟩
  unfold aligned
  dsimp only [y,Equiv.trans_apply]
  rw [exchange_draw]
  exact eq g _

end Uxn.ZK.Proof.Universal.Privacy
