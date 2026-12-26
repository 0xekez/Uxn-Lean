import ZKVM.Proof.DrawMachine.Boundary
import ZKVM.Proof.OracleMachine.Read

/-! Sample before any oracle effects, then run a deterministic oracle routine. -/
namespace Uxn.ZK.Proof.Drawing
open Compiler Compiler.Routine Uxn.ZK.Proof.Stream Compute

def start (p : Routine Unit) := ((wrap.seq p).seq separate).run

def startTime (x : Bits) (p : Plan) (t : Nat) := 7*x.length+7+t+(10*(code p).length+8)

theorem started {p : Routine Unit} {x : Bits} {template : Plan} {t : Nat}
    (make : p.Carries (frame x) t (frame (pair (code template) x)))
    (m : Cost.Access) (r : Coins) (g : Oracle) :
    (start p).Runs m (initial x r g) (startTime x template t) ()
      ⟨⟨frame (code template) ++ frame x,[],[]⟩,advance (startTime x template t) r,g⟩ := by
  have build := make [] [] []
  have split := separate_pair [] [] [] (code template) x
  simp only [List.append_nil] at build split
  exact (((wrapped x).seq build).seq split).runs m r g

def program (p q : Routine Unit) := (((start p).seq draw).seq join.run).seq (q.seq unwrap).run

def time (x : Bits) (p : Plan) (t u : Nat) (y : Bits) :=
  startTime x p t + (11*p.length+8) + (10*p.length+9) + (u+(7*y.length+7))

theorem implemented {p q : Routine Unit} {x : Bits} {template : Plan} {t u : Nat}
    {m : Cost.Access} {r s : Coins} {g h : Oracle} {y : Bits}
    (make : p.Carries (frame x) t (frame (pair (code template) x)))
    (same : ∀ j, j < need template → r (startTime x template t+(1+tick template j)) = s j)
    (run : Sends (.oracle m) q (pair (read s template 0) x) g u y h) :
    Returns (program p q) m x r g (time x template t u y) (some y,h) := by
  let a := startTime x template t
  let b := 11*template.length+8
  have fill := draws m (frame x) [] [] g template s (advance a r) same
  have link := joined [] [] [] (read s template 0) x
  simp only [List.append_nil,read_length] at link
  have setup := ((started make m r g).seq fill).seq (link.runs m (advance b (advance a r)) g)
  exact ⟨_,_,setup.seq (run.unframe _),le_rfl,rfl⟩

variable {I : Type} {e : Source I} {p : I → Plan}

def Written (e : Source I) (p : I → Plan) := Stream.Produces e (fun i => code (p i))

abbrev Trial (I : Type) := I × Coins × Oracle

namespace Written

theorem length (a : Written e p) : Fits e.toClock (fun i => (p i).length) :=
  Stream.Produces.fits a |>.mono (by intro i; rw [code_length]; omega)

def source (a : Written e p) : Source (Trial I) where
  toClock := e.toClock.map Prod.fst
  data j := pair (read j.2.1 (p j.1) 0) (e.data j.1)
  fits := by
    simp only [pair_length,read_length]
    exact (((Fits.left (Poly.const 2) a.length).add (Fits.const 1)).add e.fits).map _

theorem link (a : Written e p) : Link e a.source Prod.fst :=
  ⟨(Stream.Produces.data a.source).second,Poly.base,Fits.span _⟩

theorem result (a : Written e p) :
    Stream.Produces a.source (fun j => read j.2.1 (p j.1) 0) :=
  (Stream.Produces.data a.source).first

theorem samples (a : Written e p) {m : Cost.Access} {y : Trial I → Bits} {h : Trial I → Oracle}
    (run : Calls a.source m (fun j => j.2.2) y h) :
    ∃ q d, ∀ i, Samples q m (e.data i) (e.span i * (e.scale i+2)^d)
      (fun s g => (some (y (i,s,g)),h (i,s,g))) := by
  have output := run.fits
  obtain ⟨v,t,clock,build⟩ := Stream.Produces.pair a (Stream.Produces.data e)
  obtain ⟨w,u,cost,pass⟩ := run
  have elapsed : Fits a.source.toClock fun j =>
      time (e.data j.1) (p j.1) (t j.1) (u j) (y j) := by
    have input : Fits a.source.toClock (fun j => (e.data j.1).length) := e.fits.map _
    have sizes : Fits a.source.toClock (fun j => (p j.1).length) := a.length.map _
    have make : Fits a.source.toClock (fun j => t j.1) := clock.map _
    simp only [time,startTime,code_length]
    with_reducible
      repeat' first | assumption | apply Fits.const | apply Fits.add | apply Fits.left (Poly.const _)
  obtain ⟨d,bound⟩ := elapsed.degree
  refine ⟨program v w,d,fun i => ⟨need (p i),fun j =>
    startTime (e.data i) (p i) (t i)+(1+tick (p i) j.val),?_,?_⟩⟩
  · exact fun _ _ eq => Fin.ext (distinct _ (Nat.add_left_cancel (Nat.add_left_cancel eq)))
  intro r s same g
  exact (implemented (r := r) (s := s) (build i) (fun j lt => same ⟨j,lt⟩)
    (pass (i,s,g))).weaken (bound (i,s,g))

end Written
end Uxn.ZK.Proof.Drawing
