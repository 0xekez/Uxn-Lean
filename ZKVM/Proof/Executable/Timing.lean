import ZKVM.Proof.DrawMachine.Program

/-!
A schedule records the exact ticks at which a machine uses its coin
tape. Extending a schedule at the end preserves all earlier reads.
This lets the executable prover address a coin without knowing which
polynomial bound was chosen in the efficiency proof.
-/
namespace Uxn.ZK.Proof.Executable
open Compiler

structure Timing where
  count : Nat
  ticks : Nat
  slot : Nat → Nat

namespace Timing

def wait (t : Nat) : Timing := ⟨0,t,id⟩

def thenDo (a b : Timing) : Timing :=
  ⟨a.count+b.count,a.ticks+b.ticks,fun j =>
    if j < a.count then a.slot j else a.ticks + b.slot (j-a.count)⟩

def read (a : Timing) (r : Coins) := List.ofFn fun i : Fin a.count => r (a.slot i)

@[simp] theorem length (a : Timing) (r : Coins) : (a.read r).length = a.count :=
  List.length_ofFn

@[simp] theorem pause (t : Nat) (r : Coins) : (wait t).read r = [] := rfl

theorem append (a b : Timing) (r : Coins) :
    (a.thenDo b).read r = a.read r ++ b.read (advance a.ticks r) := by
  apply List.ext_getElem
  · simp [thenDo]
  intro i hi hj
  by_cases h : i < a.count
  · rw [List.getElem_append_left (by simpa)]
    simp [read,thenDo,h]
  · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt h)]
    simp [read,thenDo,h,advance]

structure Valid (a : Timing) : Prop where
  small : ∀ i, i < a.count → a.slot i < a.ticks
  distinct : ∀ i j, i < a.count → j < a.count → a.slot i = a.slot j → i = j

theorem delay (t : Nat) : Valid (wait t) := ⟨by simp [wait],by simp [wait]⟩

theorem Valid.seq {a b : Timing} (ha : Valid a) (hb : Valid b) : Valid (a.thenDo b) := by
  constructor
  · intro i hi
    simp only [thenDo] at *
    split
    · exact (ha.small i (by assumption)).trans_le (Nat.le_add_right ..)
    · exact Nat.add_lt_add_left (hb.small _ (by omega)) _
  · intro i j hi hj eq
    simp only [thenDo] at hi hj eq
    split at eq <;> split at eq
    · exact ha.distinct i j (by assumption) (by assumption) eq
    · have := ha.small i (by assumption)
      omega
    · have := ha.small j (by assumption)
      omega
    · have := hb.distinct _ _ (by omega) (by omega) (Nat.add_left_cancel eq)
      omega

/-- Copy a framed string and draw once for each bit of the copy. -/
def scan (l : Nat) : Timing := ⟨l,5*l+3,fun i => 5*i+2⟩

def batch (l : Nat) := (wait (14*l+12)).thenDo (scan l)

/-- Two ticks read a counter bit before each repetition. Address a
bit by division and remainder, without building a list of repetitions.
Past the last bit, the index continues from the final end-marker test. -/
def reps (a : Timing) (k : Nat) : Timing where
  count := a.count*k
  ticks := (2+a.ticks)*k+3
  slot j :=
    if j < a.count*k then
      (2+a.ticks)*(j/a.count) + (2+a.slot (j%a.count))
    else (2+a.ticks)*k+(j-a.count*k)

theorem reps_zero (a : Timing) : reps a 0 = wait 3 := by
  simp [reps,wait]
  rfl

theorem reps_succ (a : Timing) (k : Nat) :
    reps a (k+1) = ((wait 2).thenDo a).thenDo (reps a k) := by
  simp only [reps,thenDo,wait,Nat.mul_succ,Nat.zero_add,Nat.not_lt_zero,if_false,Nat.sub_zero,
    Timing.mk.injEq]
  refine ⟨by omega,by omega,?_⟩
  funext j
  by_cases first : j < a.count
  · rw [if_pos (by omega),if_pos first,Nat.div_eq_of_lt first,Nat.mod_eq_of_lt first]
    simp
  · rw [if_neg first]
    by_cases later : j - a.count < a.count*k
    · have pos : 0 < a.count := Nat.pos_of_ne_zero fun h => by simp [h] at later
      rw [if_pos (by omega),if_pos later,Nat.div_eq_sub_div pos (by omega : a.count ≤ j),
        Nat.mod_eq_sub_mod (by omega : j ≥ a.count),Nat.mul_succ]
      omega
    · rw [if_neg (by omega),if_neg later]
      omega

theorem reps_valid {a : Timing} (ok : Valid a) (k : Nat) : Valid (reps a k) := by
  induction k with
  | zero => rw [reps_zero]; exact delay _
  | succ _ ih => rw [reps_succ]; exact ((delay 2).seq ok).seq ih

theorem reps_count (a : Timing) (k : Nat) : (reps a k).count = a.count*k := rfl

theorem reps_ticks (a : Timing) (k : Nat) : (reps a k).ticks = (2+a.ticks)*k+3 := rfl

/-- The header has length b, and the original bit-machine input has
length m. Keep one copy of each intact below all temporary storage. -/
def width (b m : Nat) := 2*b+1+m

def setup (b m : Nat) :=
  14*width b m+12 + (10*b+8+(8*b+8)+(3*m+3)+(8*b+8)) + (4*b+4)

def blocks (b m : Nat) : Nat → Timing
  | 0 => batch (width b m)
  | d+1 =>
    let a := blocks b m d
    a.thenDo ((wait (setup b m)).thenDo (reps a b))

theorem valid (b m d : Nat) : Valid (blocks b m d) := by
  induction d with
  | zero =>
    refine (delay _).seq ?_
    constructor <;> simp only [scan] <;> intros <;> omega
  | succ _ ih => exact ih.seq ((delay _).seq (reps_valid ih _))

theorem amount (b m d : Nat) : (blocks b m d).count = width b m*(b+1)^d := by
  induction d with
  | zero => simp [blocks,batch,thenDo,wait,scan]
  | succ d ih =>
    simp only [blocks,thenDo,wait,reps_count,ih,pow_succ,Nat.mul_succ,Nat.mul_add,Nat.mul_assoc]
    omega

private theorem stable (b m j d e : Nat) (le : d ≤ e) (lt : j < (blocks b m d).count) :
    (blocks b m e).slot j = (blocks b m d).slot j := by
  induction e,le using Nat.le_induction with
  | base => rfl
  | succ e le ih =>
    have bound : j < (blocks b m e).count := by
      rw [amount] at lt ⊢
      exact lt.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) le))
    simp only [blocks,thenDo,if_pos bound,ih]

def position (b m j : Nat) := (blocks b m (j.log2+1)).slot j

theorem agrees {b m j d : Nat} (pos : 1 ≤ b) (lt : j < (blocks b m d).count) :
    position b m j = (blocks b m d).slot j := by
  rcases le_total d (j.log2+1) with le | le
  · exact stable _ _ _ _ _ le lt
  · apply (stable _ _ _ _ _ le _).symm
    rw [amount]
    exact Nat.lt_log2_self.trans_le ((Nat.pow_le_pow_left (show 2 ≤ b+1 by omega) _).trans
      (Nat.le_mul_of_pos_left _ (show 0 < width b m by unfold width; omega)))

end Timing
end Uxn.ZK.Proof.Executable
