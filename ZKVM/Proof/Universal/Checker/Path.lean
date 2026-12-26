import ZKVM.Proof.Universal.Checker.Controller

/-!
Normalize recursive scalar FRI checks into a conjunction indexed
by level. Each level reads the pair and its image directly. This
equivalence holds for arbitrary openings, including missing ones.
-/
namespace Uxn.ZK.Proof.Universal.Checker
open Proximity Protocol Uxn.ZK.Proof.Universal.Fri
variable {f : Binary} {n p h j m : Nat}

def down (le : j ≤ m) (x : Fri.Point m) : Fri.Point j :=
  fun i => x ⟨m-j+i.val,by omega⟩

private theorem down_next (le : j ≤ m) (x : Fri.Point (m+1)) :
    down (Nat.le_succ_of_le le) x = down le (Fin.tail x) := by
  funext i
  unfold down Fin.tail
  apply congrArg x
  apply Fin.ext
  simp only [Fin.val_succ]
  omega

private theorem down_self (x : Fri.Point m) : down le_rfl x = x := by
  funext i
  simp [down]

def cell (f : Binary) (c : Commit) (get : Fetch) (j : Nat) (x : Fri.Point j) :=
  if j = 0 then some (Fri.read f c.data) else (get (address j x)).map (Fri.read f)

def atLevel (a : Fri.Plan f n p h) (c : Commit) (get : Fetch)
    (lt : j < h) (x : Fri.Point j) (z : f.K) :=
  let s := a.domain.project j lt
  let l := cell f c get (j+1) (s.slot x false)
  let r := cell f c get (j+1) (s.slot x true)
  let v := cell f c get j x
  l.isSome && r.isSome && v.isSome &&
    decide (s.interpolate x (l.getD 0) (r.getD 0) z = v.getD 0)

def Follows (a : Fri.Plan f n p h) :=
  ∀ j (lt : j < h) (x : Fri.Point (j+1)), ((a.domain.project j lt).slots x).1 = Fin.tail x

theorem descend (a : Fri.Plan f n p h) (follows : Follows a)
    (c : Commit) (z : Nat → f.K) (get : Fetch) (le : m ≤ h) (x : Fri.Point m) (v : f.K) :
    a.descend c z get m le x = some v ↔
      cell f c get m x = some v ∧
      ∀ j (lt : j < m), atLevel a c get (lt.trans_le le) (down lt.le x) (z j) = true := by
  induction m generalizing v with
  | zero => simp [Fri.Plan.descend,cell]
  | succ m ih =>
    let s := a.domain.project m le
    let k := (s.slots x).1
    have eq : k = Fin.tail x := follows _ le x
    have all : (∀ j (lt : j < m+1),
        atLevel a c get (lt.trans_le le) (down lt.le x) (z j) = true) ↔
        atLevel a c get le k (z m) = true ∧
        ∀ j (lt : j < m),
          atLevel a c get (lt.trans_le (Nat.le_of_succ_le le)) (down lt.le k) (z j) = true := by
      rw [eq]
      constructor
      · intro yes
        exact ⟨by simpa only [down_next le_rfl,down_self] using yes m (Nat.lt_succ_self _),
          fun j lt => by rw [← down_next]; exact yes j (Nat.lt_succ_of_lt lt)⟩
      · rintro ⟨top,rest⟩ j lt
        rcases (Nat.le_of_lt_succ lt).eq_or_lt with rfl|low
        · rwa [down_next le_rfl,down_self]
        · rw [down_next low.le]
          exact rest j low
    rw [all,Fri.Plan.descend,atLevel]
    let l := get (address (m+1) (s.slot k false))
    let r := get (address (m+1) (s.slot k true))
    have choose : (if (s.slots x).2 then r else l) = get (address (m+1) x) :=
      by
        have pick : s.slot k (s.slots x).2 = x := s.slots.symm_apply_apply _
        cases b : (s.slots x).2 <;> rw [b] at pick <;> simp only [l,r,pick] <;> rfl
    cases low : get (address (m+1) (s.slot k false)) with
    | none => simp only [s,k] at low; simp [s,k,cell,low]
    | some lo =>
      cases high : get (address (m+1) (s.slot k true)) with
      | none => simp only [s,k] at high; simp [s,k,cell,high]
      | some hi =>
        simp only [s,k] at low high
        have cell_succ (i : Fri.Point (m+1)) :
            cell f c get (m+1) i = (get (address (m+1) i)).map (Fri.read f) := rfl
        simp only [cell_succ,← choose,l,r,s,k,low,high,Option.bind_eq_bind,Option.bind_some,
          Option.map_some,Option.isSome_some,Option.getD_some,Option.bind_eq_some_iff,ih]
        have last (P Q : Prop) [Decidable Q] (a : f.K) :
            (P ∧ (if Q then some a else none) = some v) ↔ a = v ∧ Q ∧ P := by
          by_cases ok : Q <;> simp [ok,and_comm]
        cases (a.domain.project m le).slots x |>.snd <;>
          cases cell f c get m ((a.domain.project m le).slots x).1 <;>
          simp only [Bool.false_eq_true,↓reduceIte,Option.map_some,Option.isSome_none,
            Option.isSome_some,Option.getD_some,Bool.and_eq_true,decide_eq_true_eq,
            Option.some.injEq,reduceCtorEq,Option.pure_def,
            and_false,false_and,true_and,exists_false,exists_eq_left',and_assoc] <;>
          exact last _ _ _

def checkLocal (a : Fri.Plan f n p h) (older : Prefix) (get : Fetch)
    (x : Fri.Point h) (v : f.K) :=
  match (a.ask older x).mapM (get ∘ shift (h+1)) with
  | some ds => a.eval older x v ds
  | none => false

theorem probe_eq (a : Fri.Plan f n p h) (follows : Follows a)
    (c : Commit) (z : Nat → f.K) (older : Prefix) (get : Fetch) (x : Fri.Point h) :
    let value := cell f c get h x
    (((List.finRange h).all fun j =>
      atLevel a c get j.isLt (down j.isLt.le x) (z j.val)) &&
      value.isSome && checkLocal a older get x (value.getD 0)) =
        a.probe c z older get x := by
  intro v
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,List.all_eq_true,List.mem_finRange,forall_const]
  unfold Fri.Plan.probe
  constructor
  · rintro ⟨⟨all,present⟩,yes⟩
    obtain ⟨u,got⟩ := Option.isSome_iff_exists.mp present
    rw [(descend a follows c z get le_rfl x u).mpr ⟨got,fun j lt => all ⟨j,lt⟩⟩]
    rw [got] at yes
    unfold checkLocal at yes
    cases gotData : (a.ask older x).mapM (get ∘ shift (h+1)) <;> rw [gotData] at yes <;> exact yes
  · intro ok
    split at ok
    · next u ds hit data =>
      obtain ⟨present,all⟩ := (descend a follows _ _ _ _ _ _).mp hit
      dsimp only [v,checkLocal]
      rw [present,data]
      exact ⟨⟨fun j => all _ j.isLt,rfl⟩,ok⟩
    · contradiction

end Uxn.ZK.Proof.Universal.Checker
