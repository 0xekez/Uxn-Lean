import ZKVM.Proof.FixedMachine.Local

/-! A separator's last-argument flag requires one event of lookahead.
Hold the separator until another event arrives or the stream ends. -/
namespace Uxn.ZK.Proof.Sources
open Uxn.ZK.Interpreter.Stream

namespace Pending
variable {Q : Type} (d : Reader Q)

def clear (s : Q × Bool) (last : Bool) : Emit Q :=
  if s.2 then d.sep s.1 last else (s.1,[])

def consume (q : Q) : Option UInt8 → Emit (Q × Bool)
  | none => ((q,true),[])
  | some b => (((d.arg q b).1,false),(d.arg q b).2)

def step (s : Q × Bool) (b : Option UInt8) :=
  feed (clear d s false) (fun q => consume d q b)

def run (s : Q × Bool) (xs : List (Option UInt8)) :=
  feed (Stream.walk (step d) s xs) (fun q => clear d q true)

theorem cons (s : Q × Bool) (x : Option UInt8) (xs : List (Option UInt8)) :
    run d s (x::xs) = feed (step d s x) (fun t => run d t xs) := by
  simp [run,Stream.walk,feed,List.append_assoc]

theorem pending (q : Q) (xs : List (Option UInt8)) :
    run d (q,true) xs = feed (d.sep q xs.isEmpty) (fun t => run d (t,false) xs) := by
  cases xs with
  | nil => simp [run,Stream.walk,feed,clear]
  | cons x xs => simp [cons,step,clear,feed,List.append_assoc]

theorem bytes (q : Q) (bs : List UInt8) (xs : List (Option UInt8)) :
    run d (q,false) (bs.map some ++ xs) =
      feed (scan d.arg q bs) (fun t => run d (t,false) xs) := by
  induction bs generalizing q with
  | nil => simp [scan,feed]
  | cons b bs ih =>
    simp only [List.map_cons,List.cons_append,cons,step,clear,Bool.false_eq_true,
      if_false,feed,consume,ih,scan,List.nil_append,List.append_assoc]

theorem empty (xs : List String) : (events xs).isEmpty = xs.isEmpty := by
  cases xs <;> simp [events,symbols]

theorem correct (q : Q) (xs : List String) :
    run d (q,false) (events xs) = d.args q xs := by
  induction xs generalizing q with
  | nil => simp [events,run,Stream.walk,feed,clear,Reader.args]
  | cons a xs ih =>
    rw [show events (a::xs) = a.toUTF8.data.toList.map some ++ none :: events xs by
        simp [events,symbols],bytes,Reader.args]
    have sep (t : Q) : run d (t,false) (none :: events xs) =
        feed (d.sep t xs.isEmpty) (fun v => d.args v xs) := by
      rw [cons]
      change (let v := run d (t,true) (events xs); (v.1,[] ++ v.2)) = _
      simp only [pending,empty,ih,List.nil_append]
    simp only [sep]

end Pending
end Uxn.ZK.Proof.Sources
