import ZKVM.Proof.Universal.Fri.Plan

/-!
A rule can use any earlier protocol for the first p rounds. The length
of the history then identifies each FRI commitment unambiguously.
No previous reply or row is replaced when moving between the rules.
-/
namespace Uxn.ZK.Proof.Universal.Fri
open Proximity Protocol

def Layout (n p h : Nat) (ms : Prefix) :=
  ms.length = p+h ∧ ∀ j < h, ∃ m, ms[j]? = some m ∧ m.commit.extra = FriSupport.foldExtra n 0 h

namespace Plan
variable {f : Binary} {n p h : Nat} (a : Plan f n p h)

def Step (xs : Entries) (c : Commit) (rows : Rows) (d : Bits) :=
  (xs.length = p+h → c.extra = FriSupport.extra n 0 h →
    (∀ i, a.Good xs c (FriSupport.draw n 0 h d i)) →
      (FriSupport.failures (a.Good xs c)).card ≤ FriSupport.quarter 0 h) ∧
  (∀ j (lt : j < h), xs.length + j + 1 = p+h → c.extra = FriSupport.foldExtra n 0 h →
    (a.domain.project j lt).Supports (word f rows (j+1)) (FriSupport.quarter 0 j)
      (degree 0 j) (read f d))

theorem few (xs : Entries) (c : Commit) (rows : Rows) :
    ∃ bad : List Bits, bad.length ≤ 2^(2*n+c.extra) ∧
      ∀ d : Bits, d.length = c.width n → d ∉ bad → a.Step xs c rows d := by
  by_cases last : xs.length = p+h ∧ c.extra = FriSupport.extra n 0 h
  · obtain ⟨bad,size,ok⟩ := FriSupport.replies n (a.Good xs c)
    refine ⟨bad,by rw [last.2]; exact size,?_⟩
    intro d len out
    rw [Commit.width,last.2,FriSupport.width] at len
    exact ⟨fun _ _ => ok d len out,fun j _ pos => by omega⟩
  by_cases fold : ∃ j < h, xs.length + j + 1 = p+h ∧ c.extra = FriSupport.foldExtra n 0 h
  · obtain ⟨j,lt,pos,width⟩ := fold
    obtain ⟨bad,size,ok⟩ := FriSupport.fold_replies a.domain n lt (word f rows (j+1))
      (read := read f) (fun _ _ => f.read_injective a.fits)
    refine ⟨bad,by rw [width]; exact size,?_⟩
    intro d len out
    rw [Commit.width,width] at len
    refine ⟨fun eq => by omega,?_⟩
    intro k _ whereAt _
    obtain rfl : k = j := by omega
    exact ok d len out
  exact ⟨[],Nat.zero_le _,fun _ _ _ =>
    ⟨fun eq width => (last ⟨eq,width⟩).elim,
     fun j lt eq width => (fold ⟨j,lt,eq,width⟩).elim⟩⟩

def Stages : Entries → Prop
  | [] => True
  | e::xs => a.Step xs e.message.commit e.rows e.message.reply ∧ Stages xs

def Safe (prior : Rule n) (xs : Entries) :=
  prior.safe (xs.drop (xs.length-p)) ∧ a.Stages xs

def rule (prior : Rule n) : Rule n where
  safe := a.Safe prior
  init := ⟨by simpa using prior.init,trivial⟩
  step xs c rows := by
    by_cases early : xs.length < p
    · obtain ⟨bad,size,ok⟩ := prior.step xs c rows
      refine ⟨bad,size,?_⟩
      intro d len safe out
      obtain ⟨before,rest⟩ := safe
      rw [Nat.sub_eq_zero_of_le early.le,List.drop_zero] at before
      refine ⟨?_,⟨fun eq => by omega,fun j lt eq => by omega⟩,rest⟩
      rw [List.length_cons,Nat.sub_eq_zero_of_le early,List.drop_zero]
      exact ok d len before out
    · obtain ⟨bad,size,ok⟩ := a.few xs c rows
      refine ⟨bad,size,?_⟩
      intro d len safe out
      exact ⟨by rw [List.length_cons,Nat.succ_sub (Nat.le_of_not_gt early),List.drop_succ_cons]
                exact safe.1,
        ok d len out,safe.2⟩

variable {a} {xs : Entries} {e : Protocol.Entry} {prior : Rule n}

theorem Stages.drop (s : a.Stages xs) (j : Nat) : a.Stages (xs.drop j) := by
  induction j generalizing xs with
  | zero => exact s
  | succ j ih =>
    cases xs with
    | nil => trivial
    | cons _ _ => exact ih s.2

theorem Stages.safe (s : a.Stages xs) (shape : Layout n p h (xs.map Protocol.Entry.message))
    (c : Commit) :
    FriSupport.Safe a.domain (words f xs c) (scalars f (xs.map Protocol.Entry.message)) := by
  intro j lt
  obtain ⟨m,hit,width⟩ := shape.2 j lt
  rw [List.getElem?_map] at hit
  obtain ⟨l,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  simp only [words,scalars,List.getElem?_map,found,Option.map_some,Option.getD_some]
  obtain ⟨inside,rfl⟩ := List.getElem?_eq_some_iff.mp found
  have lower := s.drop j
  rw [List.drop_eq_getElem_cons inside] at lower
  apply lower.1.2 j lt _ width
  have size := shape.1
  rw [List.length_map] at size
  rw [List.length_drop]
  omega

theorem prior_safe (s : (a.rule prior).safe (e::xs))
    (shape : Layout n p h (xs.map Protocol.Entry.message)) :
    prior.safe (xs.drop h) := by
  have size := shape.1
  rw [List.length_map] at size
  have before := s.1
  rw [List.length_cons,show xs.length + 1 - p = h+1 by omega,List.drop_succ_cons] at before
  exact before

theorem sampled (s : (a.rule prior).safe (e::xs))
    (shape : Layout n p h (xs.map Protocol.Entry.message))
    (width : e.message.commit.extra = FriSupport.extra n 0 h)
    (pass : ∀ i, a.Good xs e.message.commit (FriSupport.draw n 0 h e.message.reply i)) :
    a.Supports xs e.message.commit :=
  a.recover (s.2.2.safe shape _) (s.2.1.1 (by simpa using shape.1) width pass)

end Plan
end Uxn.ZK.Proof.Universal.Fri
