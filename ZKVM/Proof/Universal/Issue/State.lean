import ZKVM.Proof.Universal.Checker.Layout
import ZKVM.Proof.Universal.Producer.Shape

/-!
A scalar FRI machine state stores the current column, the commitment
log and the oracle. The sum of remaining rounds and issued layers stays
constant. The bound includes all three application matrices.
-/
namespace Uxn.ZK.Proof.Universal.Issue
open Compiler Protocol Proximity Traversal Geometry Rounds

structure Job where
  n : Nat
  c : Nat
  h : Nat
  k : Nat
  l : Nat
  s : Nat
  circuit : Circuit n c h k l s
  label : Bits

namespace Job
variable (p : Job)

abbrev f := FieldAt p.c p.h

def cap : Size.Cap :=
  ⟨p.h+4,p.h+4,((p.k+p.l)+(p.s*2+1))*p.f.width+3*p.n,p.f.width+1,
    p.f.width+mixExtra p.n p.c p.h (p.k+p.l) p.s+
      FriSupport.foldExtra p.n 0 (p.h+1)+FriSupport.extra p.n 0 (p.h+1)⟩

def limit := 2*capacity p.cap p.n p.label (p.h+4)+1+gridSize p.cap

def Valid (ls : List Layer) (g : Oracle) :=
  ∀ l ∈ ls, Bounded p.cap p.n p.label l ∧ Rebuild p.n g l

theorem extend {ls : List Layer} {g : Oracle} (ok : p.Valid ls g) (d : Draft)
    (bound : p.cap.Fits p.n p.label (send p.n ls d g).1) :
    p.Valid ((send p.n ls d g).1 :: ls) (send p.n ls d g).2 := by
  have s := Traversal.sent p.n g ls d
  intro l mem
  rcases List.mem_cons.mp mem with rfl|old
  · exact ⟨Bounded.sent bound,s.2.1⟩
  exact ⟨(ok _ old).1,(ok _ old).2.extend s.1⟩

theorem leaf : p.f.width ≤ p.cap.leaf := by
  have := Nat.mul_le_mul_right p.f.width (show 1 ≤ (p.k+p.l)+(p.s*2+1) by omega)
  rw [one_mul] at this
  exact this.trans (Nat.le_add_right ..)

end Job

structure State (p : Job) (j : Nat) where
  ls : List Layer
  g : Oracle
  w : Fri.Point j → p.f.K
  ok : p.Valid ls g
  le : j ≤ p.h+1
  count : j+ls.length = p.h+4

namespace State
variable {p : Job} {j : Nat}

def bits (x : State p j) :=
  pair (Rounds.log p.label x.ls) (Batch.encode (fun i => p.f.write (x.w i)))

theorem size (x : State p j) : x.bits.length ≤ p.limit := by
  have count := x.count
  have ls := log_size (ls := x.ls) (fun l h => (x.ok l h).1)
    (k := p.h+4) (by omega)
  have board : (Batch.encode (fun i => p.f.write (x.w i))).length ≤ gridSize p.cap := by
    apply Rounds.grid
    · exact Nat.add_le_add_right x.le 3
    · exact fun _ => (p.f.write_length _).le.trans p.leaf
  rw [bits,pair_length,Job.limit]
  omega

def done (x : State p j) := p.circuit.plan.emit j x.le x.ls x.w x.g
def draft (x : State p (j+1)) := Fri.draft p.f p.n (p.h+1) x.ls.length (j+1) x.w
def sent (x : State p (j+1)) := send p.n x.ls x.draft x.g

theorem fit (x : State p (j+1)) : p.cap.Fits p.n p.label x.sent.1 := by
  apply Size.Cap.fits_send
  · have := x.count
    change x.ls.length ≤ p.h+4
    omega
  · exact Nat.add_le_add_right x.le 3
  · exact fun _ => (p.f.write_length _).le.trans p.leaf
  · exact (Serial.length_compact _ []).trans (Nat.succ_le_succ (Nat.zero_le _))
  · simp only [draft,Fri.draft,Job.cap]
    omega

def next (x : State p (j+1)) : State p j where
  ls := x.sent.1 :: x.ls
  g := x.sent.2
  w := Fri.buffer ((p.circuit.plan.domain.project j x.le).reduce x.w (Fri.read p.f x.sent.1.reply))
  ok := p.extend x.ok x.draft x.fit
  le := Nat.le_of_succ_le x.le
  count := by rw [List.length_cons]; have := x.count; omega

open private Fri.Plan.nextState from ZKVM.Proof.Universal.Fri.Sent in
theorem same (x : State p (j+1)) : x.next.done = x.done := by
  conv_rhs => rw [done,Fri.Plan.emit,Fri.Plan.emitWith,Fri.Plan.nextState]
  simp only [next,done,sent,draft,Fri.buffer,Job.f]

def last (x : State p 0) := Fri.terminalWord p.f p.n (p.h+1) x.ls.length x.w

theorem finalFit (x : State p 0) :
    p.cap.Fits p.n p.label (send p.n x.ls x.last x.g).1 := by
  apply Size.Cap.fits_send
  · have := x.count
    change x.ls.length ≤ p.h+4
    omega
  · exact Nat.zero_le _
  · exact fun _ => Nat.zero_le _
  · exact (Serial.length_compact ..).trans (Nat.succ_le_succ (p.f.write_length _).le)
  · exact Nat.le_add_left ..

theorem valid (x : State p j) : p.Valid x.done.1.all x.done.2 ∧
    x.done.1.all.length = p.h+5 := by
  induction j with
  | zero =>
    refine ⟨p.extend x.ok x.last x.finalFit,?_⟩
    change x.ls.length+1 = _
    have := x.count
    omega
  | succ j ih =>
    rw [← same x]
    exact ih x.next

def atLevel (x : State p j) (k : Nat) (le : k ≤ j) : State p k :=
  Nat.decreasingInduction (motive := fun k _ => State p k) (fun _ _ z => z.next) x le

theorem start (x : State p j) : x.atLevel j le_rfl = x :=
  Nat.decreasingInduction_self _ _

theorem step (x : State p j) {k : Nat} (lt : k < j) :
    x.atLevel k lt.le = (x.atLevel (k+1) lt).next :=
  Nat.decreasingInduction_succ_left _ _ lt _

theorem invariant (x : State p j) (k : Nat) (le : k ≤ j) : (x.atLevel k le).done = x.done := by
  induction le using Nat.decreasingInduction with
  | self => rw [start]
  | of_succ k lt ih => rw [step x lt,same,ih]

end State
end Uxn.ZK.Proof.Universal.Issue
