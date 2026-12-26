import ZKVM.Proof.Universal.Privacy.Permutation

/-!
For each pair of tapes use the observer's actual adaptive key list
on the common comparison state. Neither endpoint can diverge unless
that single list contains a guess of a hidden salt.
-/
namespace Uxn.ZK.Proof.Universal.Privacy
open Geometry Proximity
open Uniform (Tapes tape oracle)
open Uxn.ZK.Proof.View (Watch suffix)

variable {n c h k l s m a b : Nat} (v : Circuit n c h k l s)
    (w : Circuit.Witness c h k l) (label : Bits) (watch : Watch m)

def Safe (z : Stage) (x : View c h (k+l) s) (salt : Salts h) :=
  ∀ i : Leaf h, ¬ Seen v (z.schedule v x.top) i.1 i.2 →
    ∀ key ∈ watch.keys (z.visible v x salt), suffix (3*n) (RO.frameOf key) ≠ salt i.1 i.2

theorem safe_verdict (z : Stage) (x : View c h (k+l) s) (salt : Salts h)
    (len : ∀ id i, (salt id i).length = 3*n) (ok : Safe v watch z x salt) :
    watch.verdict (z.genuine v x salt) = watch.verdict (z.visible v x salt) := by
  obtain ⟨eq,agree⟩ := z.comparison v x salt len
  apply watch.follow eq agree
  rintro key mem ⟨i,hidden,eq⟩
  exact ok i hidden key mem eq

theorem compare_views (z : Stage) (x y : View c h (k+l) s) (salt : Salts h)
    (len : ∀ id i, (salt id i).length = 3*n) (ok : Safe v watch z x salt)
    (same : Same v.slots (sampled (z.schedule v x.top)) y x) :
    watch.verdict (z.genuine v x salt) = watch.verdict (z.genuine v y salt) := by
  have view := z.matched v x y salt same.symm
  rw [safe_verdict v watch z x salt len ok,view]
  apply Eq.symm
  apply safe_verdict v watch z y salt len
  unfold Safe
  rw [same.top,← view]
  exact ok

theorem agreement (g g' : Oracle) (x y : VectorBits b)
    (out : Outside h (setup n c h (k+l) s label g none)
      (setup n c h (k+l) s label g' (some (challenge n c h (k+l) s g))))
    (chosen : choose n c h k l s (tape y) = challenge n c h (k+l) s g)
    (matchView : aligned label v w g x y)
    (fresh : Ready n g.table (setup n c h (k+l) s label g none)
      (Circuit.random n c h k l s (tape x)).salt)
    (prev : g.table = g'.table)
    (ok : let z := setup n c h (k+l) s label g none
          let r := Circuit.random n c h k l s (tape x)
          Safe v watch z (realView v w r z) r.salt) :
    watch.verdict (v.prove label w (Circuit.random n c h k l s (tape x)) g) =
      watch.verdict (v.simulate label (tape y) g') := by
  let z := setup n c h (k+l) s label g none
  let r := Circuit.random n c h k l s (tape x)
  let r' := Circuit.random n c h k l s (tape y)
  let d := challenge n c h (k+l) s g
  have len : d.length = mixBits n c h (k+l) s := List.length_ofFn
  have salt : r'.salt = r.salt := matchView.1
  have other : Ready n g'.table (setup n c h (k+l) s label g' (some d)) r'.salt := by
    rw [salt,← prev]
    exact out.ready fresh
  rw [real_eq v w r label g fresh,Circuit.simulate,chosen,fake_eq v r' label g' d len other]
  rw [out.ideal v r',salt]
  exact compare_views v watch z _ _ r.salt fresh.size ok matchView.2

variable (t : RO.History)

noncomputable def visible (x : Tapes a b) :=
  let z := setup n c h (k+l) s label (oracle t x) none
  let r := Circuit.random n c h k l s (tape x.2)
  z.visible v (realView v w r z) r.salt

def closed (x : Tapes a b) (i : Leaf h) :=
  let z := setup n c h (k+l) s label (oracle t x) none
  let r := Circuit.random n c h k l s (tape x.2)
  ¬ Seen v (z.schedule v (realView v w r z).top) i.1 i.2

theorem stable (cap : Circuit.tapeLength n c h k l s ≤ b)
    (x : Tapes a b) (i : Leaf h) (hidden : closed v w label t x i) (u : VectorBits (3*n)) :
    Hidden cap (visible v w label t) x i u := by
  let z := setup n c h (k+l) s label (oracle t x) none
  let r := Circuit.random n c h k l s (tape x.2)
  let r' := Circuit.random n c h k l s (tape ((salt cap i).put x.2 u))
  have same : realView v w r' z = realView v w r z := by
    have keep : (coins r').1 = (coins r).1 := salt_keep cap i _ _
    simp only [realView,actual_eq,keep]
  change z.visible v (realView v w r' z) r'.salt = z.visible v (realView v w r z) r.salt
  rw [same,Stage.visible,Stage.visible]
  apply congrArg (z.output v _)
  apply disclose_eq
  intro id p seen
  have ne : i ≠ (id,p) := by rintro rfl; exact hidden seen
  exact congrArg List.ofFn (salt_others cap i (id,p) ne x.2 u)

end Uxn.ZK.Proof.Universal.Privacy
