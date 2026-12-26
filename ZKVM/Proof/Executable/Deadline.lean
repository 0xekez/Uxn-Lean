import ZKVM.Proof.TraceMachine.Run
import ZKVM.Interpreter.Execution

/-!
A first pass over the supplied stdin distinguishes a completed run
from a timeout. In particular, the reverse implication below preserves
the actual stdin, including the first observation of EOF.
-/
namespace Uxn.ZK.Proof.Executable
open Global Tracing Compute Uxn.ZK.Proof.Stream

def halted : Global.State → Bool
  | .live .. => false
  | .stopped _ => true

def consistent : Global.State → Stdin → Prop
  | .live _ eof, w => eof = true → w = []
  | .stopped _, _ => True

private theorem next {q : Global.State} {w : Stdin} (ok : consistent q w) (n : Nat) :
    let m := Global.step q w.head?
    consistent m.next (suffix m w) ∧
    ((∃ y, Meets (n+1) q w y) ↔ ∃ y, Meets n m.next (suffix m w) y) := by
  have forward : (∃ y, Meets (n+1) q w y) →
      ∃ y, Meets n (Global.step q w.head?).next (suffix (Global.step q w.head?) w) y := by
    rintro ⟨y,h⟩
    obtain ⟨z,_,more⟩ := Global.advance h
    exact ⟨z,more⟩
  refine ⟨?_,forward,?_⟩
  · cases q with
    | stopped => trivial
    | live s eof =>
      rw [Global.step]
      split
      · trivial
      · exact ok
      · cases eof with
        | true => rw [show w = [] from ok rfl]; exact fun _ => rfl
        | false => cases w <;> simp [consistent,suffix]
      · exact ok
      · exact ok
  · rintro ⟨y,rest⟩
    refine ⟨emit (Global.step q w.head?).write y,?_⟩
    cases q with
    | stopped => exact rest
    | live s eof =>
      refine ⟨ok,?_⟩
      rw [Finishes]
      rw [Global.step] at rest ⊢
      split at rest
      · next eq => simp only [eq]; exact rest
      · next t eq => simp only [eq]; exact rest.2
      · next k eq =>
        simp only [eq]
        cases eof
        · exact rest.2
        · rw [show w = [] from ok rfl] at rest ⊢
          exact rest.2
      · next b t eq => simp only [eq]; exact ⟨y.writes,rfl,rest.2⟩
      · next a b c k eq => simp only [eq]; exact rest.2

theorem endpoint (n : Nat) (q : Global.State) (w : Stdin) (ok : consistent q w) :
    ∃ r, Linked q (record n q w) r ∧ (halted r = true ↔ ∃ y, Meets n q w y) := by
  induction n generalizing q w with
  | zero =>
    refine ⟨q,.nil,?_⟩
    cases q with
    | stopped c => exact ⟨fun _ => ⟨⟨[],c⟩,rfl,rfl⟩,fun _ => rfl⟩
    | live => simp [halted,Meets,Finishes]
  | succ n ih =>
    obtain ⟨more,eq⟩ := next ok n
    obtain ⟨r,path,last⟩ := ih _ _ more
    rw [record,eq]
    refine ⟨r,.cons (Row.ofInput q w) ?_,last⟩
    rw [Row.move_ofInput]
    exact path

def detect : Writer where
  row _ := []
  last q := [halted q]
  width := 1
  small _ := Nat.zero_le _
  stop _ := le_rfl

theorem deadline {I : Type} {e : Source I} {n : I → Nat} {x : I → PublicInput} {w : I → Stdin}
    (a : Sources.Header e n x) (total : Fits e.toClock (fun i => (x i).steps))
    (stdin : Stream.Produces e (fun i => Code.bits (w i))) :
    Flag e (fun i => (Interpreter.execute (x i) (w i)).isSome) := by
  have steps := a.unarySteps total
  apply (a.starts steps).cases
  · let J := {i // (start (x i)).isSome = true}
    let f := fun i : J => i.val
    have l := Link.map e f
    choose p made using fun i : J => Option.isSome_iff_exists.mp i.property
    let q := fun i => Global.State.live (p i).host false
    choose r path last using fun i => endpoint (p i).ticks (q i) (w (f i)) (by nofun)
    have time := (a.pull l).remaining made (steps.pull l)
    have state := ((a.pull l).started made).state
    have bytes := supply (w := w ∘ f) (stdin.pull l)
    refine (detect.emit (q := q) (w := w ∘ f) (r := r) time state bytes path).congr ?_
    intro i
    have empty (xs : List Row) : xs.flatMap (fun _ => ([] : Bits)) = [] := by
      induction xs with
      | nil => rfl
      | cons _ _ ih => exact ih
    simp only [Writer.data,detect,empty,List.nil_append,List.cons.injEq,and_true]
    apply Bool.eq_iff_iff.mpr
    rw [last,Option.isSome_iff_exists]
    constructor
    · rintro ⟨y,_,run⟩
      exact ⟨⟨(p i).writes ++ y.writes,y.exitCode⟩,(Interpreter.execute_iff ..).mpr
        ((start_iff ..).mpr ⟨p i,y.writes,made i,rfl,run⟩)⟩
    · rintro ⟨y,run⟩
      obtain ⟨s,ws,eq,_,done⟩ := (start_iff ..).mp ((Interpreter.execute_iff ..).mp run)
      have same : s = p i := Option.some.inj (eq.symm.trans (made i))
      subst s
      exact ⟨⟨ws,y.exitCode⟩,by nofun,done⟩
  · refine (Stream.Produces.const _ [false]).congr ?_
    intro i
    congr 1
    symm
    apply Bool.eq_false_iff.mpr
    intro ok
    obtain ⟨y,run⟩ := Option.isSome_iff_exists.mp ok
    obtain ⟨s,_,eq,_⟩ := (start_iff ..).mp ((Interpreter.execute_iff ..).mp run)
    exact Bool.eq_false_iff.mp i.property (Option.isSome_iff_exists.mpr ⟨s,eq⟩)

end Uxn.ZK.Proof.Executable
