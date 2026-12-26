import ZKVM.Proof.Universal.Local
import ZKVM.Proof.Universal.Cpu.Program

/-! Supplying just the bytes seen before each access fixes a unique
transaction. This interpretation is used to prove correctness of the
fixed-width local layout. The prover obtains its bytes from the bus. -/
namespace Uxn.ZK.Proof.Universal.Cpu
abbrev Window := Nat → Byte

def window (xs : List Access) : Window := fun i => (xs[i]?.map Access.old).getD 0

def prefixRead (a : Loc) (b c : Byte) (p : List Access × Retire) : List Access × Retire :=
  (⟨a,b,c⟩ :: p.1,p.2)

def follow (b : Window) : Code → Nat → List Access × Retire
  | .done t,_ => ([],t)
  | .read a k,i => prefixRead a (b i) (b i) (follow b (k (b i)) (i+1))
  | .write a x p,i => prefixRead a (b i) x (follow b p (i+1))

theorem follow_matches (b : Window) (p : Code) (i : Nat) :
    Bus.Matches p (follow b p i).1 (follow b p i).2 := by
  induction p generalizing i with
  | done => exact .done
  | read _ _ ih => exact .read (ih _ _)
  | write _ _ _ ih => exact .write (ih _)

theorem follow_of_matches {p : Code} {xs : List Access} {t : Retire}
    (h : Bus.Matches p xs t) (b : Window) (i : Nat)
    (ok : ∀ k < xs.length, b (i+k) = window xs k) :
    follow b p i = (xs,t) := by
  induction h generalizing i with
  | done => rfl
  | @read f xs t a v _ ih =>
    have old : b i = v := ok 0 (Nat.succ_pos _)
    rw [follow,old,ih]
    · rfl
    · intro k hk
      rw [show i+1+k = i+(k+1) by omega,ok _ (Nat.succ_lt_succ hk)]
      rfl
  | @write p xs t a v c _ ih =>
    have old : b i = c := ok 0 (Nat.succ_pos _)
    rw [follow,old,ih]
    · rfl
    · intro k hk
      rw [show i+1+k = i+(k+1) by omega,ok _ (Nat.succ_lt_succ hk)]
      rfl

theorem matches_iff (p : Code) (xs : List Access) (t : Retire) :
    Bus.Matches p xs t ↔ follow (window xs) p 0 = (xs,t) := by
  constructor
  · exact fun h => follow_of_matches h _ _ (by simp)
  · intro h
    have ok := follow_matches (window xs) p 0
    rw [h] at ok
    exact ok

end Uxn.ZK.Proof.Universal.Cpu
