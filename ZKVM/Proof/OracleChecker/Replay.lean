import ZKVM.Proof.OracleChecker.Capacity

/-! Replay commitments from oldest to newest, preserving the complete
request history and retaining the replies for algebraic verification. -/
namespace Uxn.ZK.Proof.Checking
open Compiler Compute Decoding Uxn.ZK.Proof.Stream Protocol

variable {I : Type} {u : Env I} {e : Source I} {xs : I → List Raw}
    {n : I → Nat} {label : I → Bits}

theorem field {x : I → Bits} (l : Stream.Produces e label) (s : Stream.Produces e x) :
    Stream.Produces e (fun i => Serial.expand (label i) (x i)) := by
  refine ((s.head (fun o => o.getD false)).ite (s.tail.append l) s.tail).congr fun i => ?_
  cases x i with
  | nil => rfl
  | cons b s => cases b <;> rfl

theorem written {c : I → Raw} (q : Params e u) (l : Stream.Produces e label)
    (d : Computes u (fun i => raw.view (c i))) :
    Written e (fun i => restore (label i) (c i)) :=
  ⟨field l (q.get d.second.first),q.get d.second.second,q.counter d.first⟩

theorem step (g : I → Oracle) {ms : I → Prefix} {c : I → Commit}
    (num : Counter e n) (a : Written e c) (old : Stream.Produces e (fun i => state (ms i))) :
    Calls e .readOnly g
      (fun i => state (⟨c i,(request (n i) (c i) (ms i) (g i)).1⟩::ms i))
      (fun i => (request (n i) (c i) (ms i) (g i)).2) := by
  have prev : Stream.Produces e (fun i => history (ms i)) := old.second
  refine (Calls.request .readOnly g num a prev).map ?_
  intro J d f l data
  have written := (a.pull l).extend data (prev.pull l)
  exact (data.frame.append (old.first.pull l)).pair written

theorem play_nil (n : Nat) (label : Bits) (g : Oracle) :
    play n label [] g = ([],g) := rfl

theorem challenges (g : I → Oracle) (q : Params e u) (num : Counter e n)
    (l : Stream.Produces e label) (cs : Catalog u raw.view xs) :
    Calls e .readOnly g (fun i => replies (play (n i) (label i) (xs i) (g i)).1)
      (fun i => (play (n i) (label i) (xs i) (g i)).2) := by
  let current := fun i j => play (n i) (label i) ((xs i).drop j) (g i)
  have run : Calls e .readOnly (fun i => (current i (xs i).length).2)
      (fun i => state (current i 0).1) (fun i => (current i 0).2) := by
    obtain ⟨_,fits,size⟩ := state_space g q num l cs
    refine Calls.down (q.counter cs.length) (fun i j _ => state (current i j).1)
      (fun i j _ => (current i j).2) ?_ ⟨_,fits,fun i j _ => size i j⟩ ?_
    · exact (Stream.Produces.const _ (state [])).congr fun i => by
        simp only [current,List.drop_length,play_nil]
    intro J d f j link idx lt prev
    obtain ⟨v,a,k,b⟩ := (q.pull link).more idx
    have data := cs.read f (fun i => ⟨_,lt i⟩) ((Access.map u f).trans k) b
    have w := written a (l.pull link) data
    have work := step (fun i => (current (f i) (j i+1)).2)
      (ms := fun i => (current (f i) (j i+1)).1) (num.pull link) w prev
    refine work.congr (fun i => ?_) (fun i => ?_) <;>
      simp only [current,List.drop_eq_getElem_cons (lt i),cons_play] <;> rfl
  have out := run.map (y := fun i => replies (current i 0).1) (fun _ _ data => data.first)
  simpa only [current,List.drop_length,play_nil,List.drop_zero] using out

end Uxn.ZK.Proof.Checking
