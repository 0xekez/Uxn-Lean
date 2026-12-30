import ZKVM.Proof.Oracles.Simulation
import ZKVM.Proof.RO.Risk

/-! A read-only random function with one ideal tape coordinate per key.
The tape is the entire state and stays unchanged. The model assumes
an infinite source of randomness and ignores programming requests. -/
namespace Uxn.ZK.Proof.Oracles

/-- Number the nodes of the binary tree, with the empty key at zero. -/
def keyIndex : Bits → Nat
  | [] => 0
  | false::xs => 2 * keyIndex xs + 1
  | true::xs => 2 * keyIndex xs + 2

theorem keyIndex_injective : Function.Injective keyIndex := by
  intro xs ys eq
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b ys => cases b <;> simp [keyIndex] at eq
  | cons b xs ih =>
    cases ys with
    | nil => cases b <;> simp [keyIndex] at eq
    | cons c ys =>
      cases b <;> cases c <;> simp only [keyIndex] at eq <;>
        first | omega | exact congrArg _ (ih (by omega))

def indexed : Service where
  State := Coins
  start := id
  answer k _ r := (r (keyIndex k),r)

theorem indexed_supported : Supported indexed :=
  supported_of_fixed (o := indexed) (fun r k => r (keyIndex k)) (fun _ _ => rfl)

namespace Indexed

/-- Removing coordinate i slides only the higher coordinates down. -/
private def slide (i j : Nat) : Nat := if j < i then j else j-1

private def insert (i : Nat) (b : Bool) (r : Coins) : Coins :=
  fun j => if j = i then b else r (slide i j)

private theorem exchange (i : Nat) (b c : Bool) (r : Coins) :
    insert (i+1) b (insert 0 c r) = insert 0 c (insert i b r) := by
  funext j
  cases j with
  | zero => simp [insert,slide]
  | succ j =>
    simp only [insert,slide,Nat.succ_inj,Nat.succ_lt_succ_iff,Nat.succ_ne_zero,
      Nat.not_lt_zero,if_false,Nat.succ_sub_one]
    split
    · rfl
    · split
      · simp
      · rw [if_neg (by omega)]

open private RO.halves from ZKVM.Proof.RO.Risk in
private theorem first (m : Nat) (g : Coins → Bool) :
    Game.wins (m+1) g = Game.wins m (fun r => g (insert 0 false r)) +
      Game.wins m (fun r => g (insert 0 true r)) := by
  have e (r : Coins) : insert 0 (r 0) (r ∘ Nat.succ) = r := by
    funext j
    cases j <;> simp [insert,slide]
  simpa only [e] using RO.halves m (fun b r => g (insert 0 b r))

/-- Condition on any one coordinate in the finite part of the tape. -/
private theorem splitAt (i m : Nat) (le : i ≤ m) (g : Coins → Bool) :
    Game.wins (m+1) g = Game.wins m (fun r => g (insert i false r)) +
      Game.wins m (fun r => g (insert i true r)) := by
  induction i generalizing m g with
  | zero => exact first m g
  | succ i ih =>
    cases m with
    | zero => omega
    | succ m =>
      have fit := Nat.le_of_succ_le_succ le
      rw [first (m+1),ih m fit,ih m fit,
        first m (fun r => g (insert (i+1) false r)),
        first m (fun r => g (insert (i+1) true r))]
      simp only [exchange]
      omega

private def respond (v : Bits → Bool) : Tree Bool → Bool
  | .done x => x
  | .ask k _ f => respond v (f (v k))

private theorem eval_eq (t : Tree Bool) (r : Coins) :
    t.eval indexed r = respond (r ∘ keyIndex) t := by
  induction t with
  | done => rfl
  | ask k p f ih => exact ih (r (keyIndex k))

/-- Conditioned keys are answered from the table. The remaining keys
still index different coordinates on the shortened tape. -/
private def sample (t : RO.History) (u : Bits → Nat) (r : Coins) (k : Bits) :=
  (t.lookup k).getD (r (u k))

private def Distinct (t : RO.History) (u : Bits → Nat) :=
  ∀ k j, t.lookup k = none → t.lookup j = none → u k = u j → k = j

private theorem narrower {t : RO.History} {u : Bits → Nat} (ok : Distinct t u)
    {k : Bits} (free : t.lookup k = none) (b : Bool) :
    Distinct ((k,b)::t) (slide (u k) ∘ u) := by
  intro i j hi hj eq
  have ne (x : Bits) (e : ((k,b)::t).lookup x = none) : x ≠ k ∧ t.lookup x = none := by
    by_cases h : x = k
    · simp [h] at e
    · exact ⟨h,by simpa [List.lookup_cons,beq_eq_false_iff_ne.mpr h] using e⟩
  obtain ⟨ik,ix⟩ := ne i hi
  obtain ⟨jk,jx⟩ := ne j hj
  have ni := mt (ok i k ix free) ik
  have nj := mt (ok j k jx free) jk
  apply ok i j ix jx
  simp only [Function.comp_apply,slide] at eq
  split at eq <;> split at eq <;> omega

private theorem conditioned {t : RO.History} {u : Bits → Nat} (ok : Distinct t u)
    {k : Bits} (free : t.lookup k = none) (b : Bool) (r : Coins) :
    sample t u (insert (u k) b r) = sample ((k,b)::t) (slide (u k) ∘ u) r := by
  funext j
  by_cases eq : j = k
  · subst j
    simp [sample,free,insert]
  · simp only [sample,List.lookup_cons,beq_eq_false_iff_ne.mpr eq]
    cases hj : t.lookup j with
    | some => rfl
    | none => simp [insert,mt (ok j k hj free) eq]

private def play (t : RO.History) (a : Tree Bool) (r : Coins) :=
  (a.run reference ⟨r,t⟩).1

private theorem hit {t : RO.History} {k : Bits} {b : Bool} (known : t.lookup k = some b)
    (f : Bool → Tree Bool) :
    play t (.ask k none f) = play t (f b) := by
  funext r
  simp only [play,Tree.run,reference,Oracle.answer,known]

open private RO.halves from ZKVM.Proof.RO.Risk in
private theorem miss {t : RO.History} {k : Bits} (free : t.lookup k = none)
    (f : Bool → Tree Bool) (m : Nat) :
    Game.wins (m+1) (play t (.ask k none f)) =
      Game.wins m (play ((k,false)::t) (f false)) +
      Game.wins m (play ((k,true)::t) (f true)) := by
  have e : play t (.ask k none f) =
      fun r => play ((k,r 0)::t) (f (r 0)) (r ∘ Nat.succ) := by
    funext r
    simp only [play,Tree.run,reference,Oracle.answer,free,Option.getD_none]
  rw [e]
  exact RO.halves m (fun b => play ((k,b)::t) (f b))

private theorem agreement (a : Tree Bool) (ro : a.ReadOnly)
    (t : RO.History) (u : Bits → Nat) (ok : Distinct t u) :
    ∃ m₀, ∀ m ≥ m₀, Game.wins m (fun r => respond (sample t u r) a) =
      Game.wins m (play t a) := by
  induction ro generalizing t u with
  | done x => exact ⟨0,fun _ _ => rfl⟩
  | @ask k f _ ih =>
    cases e : t.lookup k with
    | some b =>
      have fixed (r : Coins) : sample t u r k = b := by simp [sample,e]
      simp only [respond,fixed,hit e]
      exact ih b t u ok
    | none =>
      obtain ⟨l,hl⟩ := ih false _ _ (narrower ok e false)
      obtain ⟨r,hr⟩ := ih true _ _ (narrower ok e true)
      refine ⟨max (u k) (max l r)+1,fun m enough => ?_⟩
      cases m with
      | zero => omega
      | succ m =>
        have branch (b : Bool) (s : Coins) :
            respond (sample t u (insert (u k) b s)) (.ask k none f) =
              respond (sample ((k,b)::t) (slide (u k) ∘ u) s) (f b) := by
          rw [conditioned ok e,respond]
          simp [sample]
        rw [splitAt (u k) m (by omega),miss e]
        simp only [branch,hl m (by omega),hr m (by omega)]

end Indexed

/-- A finite adaptive reader sees exactly the reference distribution
once the finite tape reaches every coordinate it might use. -/
theorem indexed_readExact : ReadExact indexed := by
  intro t ro
  have same : t.eval indexed = fun r => Indexed.respond (Indexed.sample [] keyIndex r) t :=
    funext (Indexed.eval_eq t)
  rw [same]
  exact Indexed.agreement t ro [] keyIndex (fun _ _ _ _ e => keyIndex_injective e)

end Uxn.ZK.Proof.Oracles
