import ZKVM.Proof.Universal.Privacy.Later
import ZKVM.Proof.Universal.Privacy.Observer

/-!
Three independent postorder digest tapes and three explicit challenges.
The comparison state records each tree's internal nodes and just the
disclosed leaves. Its scalar continuation is the actual FRI prover.
-/
namespace Uxn.ZK.Proof.Universal.Privacy
open Geometry Proximity Protocol RO
open Uxn.ZK.Proof.View (Agree ExceptLeaves Paired lookup_records records tree)

structure Round where
  tags : Nat → Bits
  data : Bits
  extra : Nat
  reply : Bits

abbrev PartialRows (h : Nat) := Point h → Option Bits
abbrev Banks (h : Nat) := Fin 3 → PartialRows h

variable {n c h k l s : Nat} {P : Bits → Prop}

namespace Round
variable (r : Round) (id : Nat)

def layer (rows : PartialRows h) : Layer :=
  ⟨h+4,id,tree r.tags _ 0 (fun i => (rows i).getD []),r.data,r.extra,r.reply⟩

def msg (h : Nat) : Message :=
  ⟨⟨r.data,r.tags (Uxn.ZK.Proof.View.last 0 (h+4)),r.extra⟩,r.reply⟩

theorem common (rows : PartialRows h) : (r.layer id rows).message = r.msg h := by
  simp only [layer,Layer.message,Layer.commit,Uxn.ZK.Proof.View.root,msg]

def history (n id : Nat) (ms : Prefix) (rows : PartialRows h) (t : History) :=
  Uxn.ZK.Proof.View.store (Protocol.frame n (r.msg h).commit ms) 0 r.reply ++
    (records (3*n) id r.tags _ 0 rows ++ t)

theorem agree {u v : PartialRows h} {t t' : History} (ms : Prefix)
    (diff : ExceptLeaves P (3*n) id u v)
    (older : ∀ a, ¬ P (frameOf a) → t.lookup a = t'.lookup a) :
    ∀ a, ¬ P (frameOf a) →
      (r.history n id ms u t).lookup a = (r.history n id ms v t').lookup a := by
  intro a out
  simp only [history,List.lookup_append,lookup_records _ _ diff _ out,older a out]

end Round

structure Stage where
  first : Round
  second : Round
  third : Round
  state : Oracle

namespace Stage
variable (b : Stage) (v : Circuit n c h k l s) (top : Point h → Scalar c h)
    {u w : Banks h}

def older (u : Banks h) := [b.third.layer 2 (u 2),b.second.layer 1 (u 1),b.first.layer 0 (u 0)]

def initial (n : Nat) (u : Banks h) : Oracle :=
  ⟨b.state.tape,
   b.third.history n 2 [b.second.msg h,b.first.msg h] (u 2)
     (b.second.history n 1 [b.first.msg h] (u 1)
       (b.first.history n 0 [] (u 0) b.state.table))⟩

def run (u : Banks h) :=
  v.plan.emit (h+1) le_rfl (b.older u) top (b.initial n u)

def output (u : Banks h) := (v.plan.transcript (b.run v top u).1,(b.run v top u).2)

def Diff (n : Nat) (P : Bits → Prop) (u w : Banks h) :=
  ∀ i : Fin 3, ExceptLeaves P (3*n) i.val (u i) (w i)

theorem relate (avoid : Earlier P) (diff : Diff n P u w) :
    Paired P (h+1) (b.older u) (b.older w) (b.run v top u) (b.run v top w) := by
  apply paired v.plan avoid le_rfl
  · exact ⟨rfl,b.third.agree 2 [b.second.msg h,b.first.msg h] (diff 2)
      (b.second.agree 1 [b.first.msg h] (diff 1)
      (b.first.agree 0 (t := b.state.table) (t' := b.state.table) [] (diff 0) (fun _ _ => rfl)))⟩
  · exact le_rfl
  · simp only [older,List.map_cons,List.map_nil,Round.common]

def finalReply := (b.run v top (fun _ _ => none)).1.final.reply

theorem reply (u : Banks h) : (b.run v top u).1.final.reply = b.finalReply v top := by
  let L := fun f => ∃ n id row, id < 3 ∧ f = Merkle.frame n id (.leaf row)
  have diff : Diff n L u (fun _ _ => none) :=
    fun i _ => .inr ⟨fun _ _ => ⟨_,_,_,i.isLt,rfl⟩,fun _ bad => by contradiction⟩
  exact congrArg Layer.reply (b.relate v top (fun _ hit => hit) diff).2.1

def schedule : Schedule n c h :=
  fun y => FriSupport.draw n 0 (h+1) (b.finalReply v y)

end Stage
end Uxn.ZK.Proof.Universal.Privacy
