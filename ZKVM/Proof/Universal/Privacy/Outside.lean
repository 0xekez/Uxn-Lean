import ZKVM.Proof.Universal.Privacy.Count

/-!
Changing the oracle interval consumed by a programmed reply does not
alter any digest in the prefix, any earlier reply, or any continuation
read. Only finitely many coordinates of each postorder tag function
are used.
-/
namespace Uxn.ZK.Proof.Universal.Privacy
open Geometry Protocol Proximity
open Uxn.ZK.Proof.View (last_le skip)
open private replace from ZKVM.Proof.View.Tapes

variable {n c h k l s : Nat} {r r' : Round} {a b : Stage}

structure Identical (h : Nat) (r r' : Round) : Prop where
  data : r.data = r'.data
  extra : r.extra = r'.extra
  reply : r.reply = r'.reply
  tags : ∀ i, i < RO.Merkle.nodeCount (h+4) → r.tags i = r'.tags i

namespace Identical
variable (same : Identical h r r')
include same

theorem message : r.msg h = r'.msg h := by
  have lt := (last_le 0 (h+4)).2
  rw [Nat.zero_add] at lt
  simp only [Round.msg,same.data,same.extra,same.reply,same.tags _ lt]

theorem preserve {salt : Point h → Bits} {t : RO.History} (ok : Fresh n h t r salt) :
    Fresh n h t r' salt := by
  have eq : (fun i : Nodes h => r.tags i.val) = fun i : Nodes h => r'.tags i.val :=
    funext fun i => same.tags i.val i.isLt
  exact ⟨eq ▸ ok.tags,ok.salts⟩

theorem layer (id : Nat) (u : PartialRows h) :
    r.layer id u = r'.layer id u := by
  have trees := (replace (h+4) 0 (fun i _ lt => same.tags i (by omega))
    (fun i => (u i).getD []) u 0 id).1
  simp only [Round.layer,trees,same.data,same.extra,same.reply]

theorem history (n id : Nat) (ms : Prefix) (u : PartialRows h) (t : RO.History) :
    r.history n id ms u t = r'.history n id ms u t := by
  have log := (replace (h+4) 0 (fun i _ lt => same.tags i (by omega))
    (fun i => (u i).getD []) u (3*n) id).2
  simp only [Round.history,same.message,same.reply,log]

end Identical

structure Outside (h : Nat) (a b : Stage) : Prop where
  base : Identical h a.first b.first
  aux : Identical h a.second b.second
  proof : Identical h a.third b.third
  state : a.state = b.state

namespace Outside
variable (same : Outside h a b)
include same

theorem ready {salt : Salts h} {t : RO.History} (ok : Ready n t a salt) : Ready n t b salt :=
  ⟨same.base.preserve ok.base,same.aux.preserve ok.aux,same.proof.preserve ok.proof,ok.size⟩

theorem run (v : Circuit n c h k l s) (top : Point h → Scalar c h) (u : Banks h) :
    a.run v top u = b.run v top u := by
  simp only [Stage.run,Stage.older,Stage.initial,same.base.layer,same.aux.layer,same.proof.layer,
    same.base.history,same.aux.history,same.proof.history,same.base.message,same.aux.message,same.state]

theorem ideal (v : Circuit n c h k l s) (r : Circuit.Randomness c h k l s) :
    b.genuine v (fakeView v r b) r.salt = a.genuine v (fakeView v r a) r.salt := by
  have view : fakeView v r a = fakeView v r b := by
    simp only [fakeView,same.base.reply,same.aux.reply,same.proof.reply]
  simp only [Stage.genuine,Stage.output,same.run,view]

end Outside

theorem identical_round {start extra : Nat} {u v : Coins} {d e : Option Bits}
    (label : Bits)
    (pre : ∀ i, i < start + cost n h → u i = v i)
    (reply : d.getD (readReply n h start extra u) = e.getD (readReply n h start extra v)) :
    Identical h (round n h start extra label u d) (round n h start extra label v e) := by
  refine ⟨rfl,rfl,reply,?_⟩
  intro i lt
  apply congrArg List.ofFn
  funext j
  exact pre _ (Nat.add_lt_add_left (Uxn.ZK.Proof.Additive.Entropy.digit_lt lt j) _)

theorem outside {g g' : Oracle} (label : Bits)
    (table : g.table = g'.table)
    (before : ∀ i, i < mixAt n c h → g.tape i = g'.tape i)
    (after : ∀ i, extent n c h k s ≤ i → g.tape i = g'.tape i) :
    Outside h (setup n c h k s label g none)
      (setup n c h k s label g' (some (readReply n h (thirdAt n c h) (mixExtra n c h k s) g.tape))) := by
  have pre (start : Nat) (le : step n h start (scalarExtra n c h) ≤ mixAt n c h)
      (data : Bits) :
      Identical h (round n h start (scalarExtra n c h) data g.tape none)
        (round n h start (scalarExtra n c h) data g'.tape none) := by
    apply identical_round
    · intro i lt
      exact before i (lt.trans_le ((Nat.le_add_right ..).trans le))
    · simp only [Option.getD,readReply]
      apply congrArg List.ofFn
      funext j
      exact before _ ((Nat.add_lt_add_left j.isLt _).trans_le le)
  refine ⟨pre 0 ?_ label,pre (secondAt n c h) (Nat.le_add_right ..) [],
    identical_round [] before rfl,?_⟩
  · exact ((Nat.le_add_right ..).trans (Nat.le_add_right ..)).trans (Nat.le_add_right ..)
  · have eq : skip (extent n c h k s) g.tape = skip (extent n c h k s) g'.tape :=
      funext fun _ => after _ (Nat.le_add_right ..)
    simp only [setup,cursor,eq,table]

end Uxn.ZK.Proof.Universal.Privacy
