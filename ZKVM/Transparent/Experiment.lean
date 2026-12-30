import ZKVM.Transparent.Refinement
import ZKVM.Transparent.Session

/-! One finite query tree for the entire adaptive session. Turns are
numbered from the end, exactly as in distinguish.play. Decoding failure,
timeout and a negative guess all count as losses. -/
namespace Uxn.ZK.Transparent
open Proof.Oracles
open Proof.Oracles.Simulation (Memo)
open Proof.Seed (read)
open Code (bits decode)
noncomputable section

def bound (A : Cost.PPT) (n : Nat) := (n+2)^A.degree

def column (B t : Nat) (c : Coins) := Coins.split (fun i => c (i*B+t))

inductive Action (B : Nat) where
  | stop (answer : Option Bool)
  | ask (r : Run) (saved : ByteArray) (small : (bits (r,saved)).length ≤ B)

def request (B : Nat) : Option Bits → Action B
  | none => .stop none
  | some [g] => .stop (some g)
  | some x =>
    if h : x.length ≤ B then
      match e : decode (Run × ByteArray) (some x) with
      | none => .stop none
      | some (r,s) => .ask r s (by rw [show bits (r,s) = x from
          Option.some.inj (Proof.Protocol.decoded e).symm]; exact h)
    else .stop none

def respond {B : Nat} (F : Run → Coins → Client (Option Bits)) (p : Coins)
    (next : Bits → Client (Option Bool)) : Action B → Client (Option Bool)
  | .stop g => .done g
  | .ask r s _ => (F r p).bind fun
    | none => .done none
    | some msg => next (bits s ++ msg)

def play (A : Cost.PPT) (B : Nat) (F : Run → Coins → Client (Option Bits))
    (c : Coins) : Nat → Bits → Client (Option Bool)
  | 0, _ => .done none
  | t+1, x =>
    (exec (adversary A.machine) .readOnly B x (column B t c).1).bind fun msg =>
      respond F (column B t c).2 (play A B F c t) (request B msg)

def trial (A : Cost.PPT) (F : Party) (n : Nat) (c : Coins) : Client Bool :=
  (play A (bound A n) (F n) c (bound A n) (bits n)).bind fun ans => .done (ans == some true)

def game (o : Service) (A : Cost.PPT) (F : Party) : Game :=
  fun n c => (trial A F n c.split.2).eval o c.split.1

variable (A : Cost.PPT) (F : Party)

open private Limited.machine from ZKVM.Proof.Oracles.Range in
theorem limited_play (finite : FiniteParty F) (n B t : Nat) (x : Bits) :
    Limited (fun c => play A B (F n) c t x) := by
  induction t generalizing x with
  | zero => exact Limited.const _
  | succ t ih =>
    simp only [play,exec]
    apply Limited.bind (Limited.machine _ _ _ _ _ (fun c => (column B t c).1))
    intro msg
    cases request B msg with
    | stop => exact Limited.const _
    | ask r saved small =>
      unfold respond
      apply Limited.bind (show Limited (fun c => F n r (column B t c).2) from
        fun w => (finite n r w).imp fun _ h c => h _)
      rintro (_|data)
      · exact Limited.const _
      · exact ih _

theorem limited_trial (finite : FiniteParty F) (n : Nat) : Limited (trial A F n) :=
  (limited_play A F finite n _ _ _).map (fun t => t.bind fun ans => .done (ans == some true))

open private uniform from ZKVM.Proof.Oracles.Transfer in
theorem counts (finite : FiniteParty F) :
    EqualCounts (game (overlay indexed) A F) (game reference A F) := by
  intro n
  obtain ⟨k,eq⟩ := uniform (limited_trial A F finite n)
    (test := fun _ => True) (fun _ => trivial) (o := overlay indexed)
    (fun t _ => overlay_exact indexed_readExact t)
  refine ⟨2*k,fun m hm => ?_⟩
  unfold game
  rw [Proof.RO.wins_split m (fun r c => (trial A F n c).eval (overlay indexed) r),
    Proof.RO.wins_split m (fun r c => (trial A F n c).eval reference r)]
  exact Finset.sum_congr rfl (fun _ _ => eq _ (by omega) _)

theorem actual_readonly (P : Protocol) (n B t : Nat) (x : Bits) (c : Coins) :
    (play A B (actual P n) c t x).ReadOnly := by
  induction t generalizing x with
  | zero => exact .done _
  | succ t ih =>
    rw [play]
    apply Tree.ReadOnly.bind (steps_read ..)
    intro msg
    cases request B msg with
    | stop => exact .done _
    | ask r saved small =>
      apply Tree.ReadOnly.bind ((P.prove_read ..).bind fun _ => .done _)
      rintro (_|data)
      · exact .done _
      · exact ih _

end
end Uxn.ZK.Transparent
