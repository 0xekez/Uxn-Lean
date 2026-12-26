import ZKVM.Proof.Universal.Console

/-! Each active tick has a finite controller state, a transaction,
and optionally one oracle-independent private input byte. The local
certificate carries no machine memory or list-valued continuation. -/
namespace Uxn.ZK.Proof.Universal

namespace Bus
def supply : Bus α → List Access → α
  | .done x, _ => x
  | .read _ f, xs => (f ((xs.head?.map Access.old).getD 0)).supply xs.tail
  | .write _ _ p, xs => p.supply xs.tail

theorem Matches.supply_eq {p : Bus α} {xs : List Access} {x : α}
    (h : Matches p xs x) : p.supply xs = x := by
  induction h with
  | done => rfl
  | read _ ih | write _ ih => exact ih

theorem Matches.map {p : Bus α} {xs : List Access} {x : α} (h : Matches p xs x) (f : α → β) :
    Matches (p.bind (fun u => .done (f u))) xs (f x) := by
  induction h with
  | done => exact .done
  | read _ ih => exact .read ih
  | write _ ih => exact .write ih

theorem matches_map (p : Bus α) (f : α → β) (xs : List Access) (y : β) :
    Matches (p.bind (fun u => .done (f u))) xs y ↔
      ∃ x, Matches p xs x ∧ f x = y := by
  refine ⟨?_,fun ⟨x,match_,eq⟩ => eq ▸ match_.map f⟩
  induction p generalizing xs with
  | done x => intro m; cases m; exact ⟨x,.done,rfl⟩
  | read a k ih =>
    intro m
    cases m with
    | read h =>
      obtain ⟨x,hit,eq⟩ := ih _ _ h
      exact ⟨x,.read hit,eq⟩
  | write a b p ih =>
    intro m
    cases m with
    | write h =>
      obtain ⟨x,hit,eq⟩ := ih _ h
      exact ⟨x,.write hit,eq⟩

end Bus

namespace Console
open Host

def action (args : List String) (s : State) := step cpu args.isEmpty (lookup args) s

inductive Path (args : List String) : Nat → State → Bool → List Sample → PublicOutput → Prop
  | stop : Bus.Matches (action args s) a (.stop c) →
      Path args (n+1) s eof [⟨a,none⟩] ⟨[],c⟩
  | move : Bus.Matches (action args s) a (.move next ws) →
      Path args n next eof xs ⟨rest,c⟩ →
      Path args (n+1) s eof (⟨a,none⟩ :: xs) ⟨ws ++ rest,c⟩
  | input : Bus.Matches (action args s) a (.input r) →
      (eof = true → t = none) →
      Path args n (read r t) t.isNone xs y →
      Path args (n+1) s eof (⟨a,t⟩ :: xs) y

variable {args : List String} {n : Nat} {s : State} {eof : Bool}
  {xs : List Sample} {y : PublicOutput}

theorem matched (s : State) (xs : List Access) (e : Effect) :
    Bus.Matches (host cpu (s.expand args)) xs e ↔
      ∃ t, Bus.Matches (action args s) xs t ∧ t.expand args = e := by
  rw [← step_eq, Bus.matches_map]
  rfl

theorem Path.links (p : Path args n s eof xs y) :
    Links cpu n (s.expand args) eof xs y := by
  induction p with
  | stop h => exact .stop ((matched ..).mpr ⟨_,h,rfl⟩)
  | move h _ ih => exact .move ((matched ..).mpr ⟨_,h,rfl⟩) ih
  | input h end_ _ ih =>
    rw [read_eq] at ih
    exact .input ((matched ..).mpr ⟨_,h,rfl⟩) end_ ih

theorem of_links (p : Links cpu n (s.expand args) eof xs y) : Path args n s eof xs y := by
  induction n generalizing s eof xs y with
  | zero => cases p
  | succ n ih =>
    cases p with
    | stop m =>
      obtain ⟨e,hit,eq⟩ := (matched ..).mp m
      cases e <;> cases eq
      exact .stop hit
    | move m tail =>
      obtain ⟨e,hit,eq⟩ := (matched ..).mp m
      cases e <;> cases eq
      exact .move hit (ih tail)
    | input m end_ tail =>
      obtain ⟨e,hit,eq⟩ := (matched ..).mp m
      cases e <;> cases eq
      apply Path.input hit end_
      apply ih
      rwa [read_eq]

theorem path_iff (x : PublicInput) :
    Path x.args x.steps (initial x) false xs y ↔ Links cpu x.steps (start x) false xs y :=
  ⟨Path.links,of_links (args := x.args) (s := initial x)⟩

end Console
end Uxn.ZK.Proof.Universal
