import ZKVM.Proof.Universal.Codec.Octets

/-! A successful parser consumes exactly a canonical prefix. Completeness
allows any suffix, even when the boundary is in the middle of a byte. -/
namespace Uxn.ZK.Proof.Universal.Codec
open Serial

abbrev Parse (A : Type) := Cursor → Option (A × Cursor)

structure Reads {X A : Type} (form : Form X) (expand : A → X) (parse : Parse A) : Prop where
  ok : ∀ {w a v}, parse w = some (a,v) → w.view = form.put (expand a) ++ v.view
  read : ∀ {w x rest}, w.view = form.put x ++ rest →
    ∃ a v, parse w = some (a,v) ∧ expand a = x ∧ v.view = rest

namespace Cursor

private def scan : Nat → Cursor → Nat → Option (Nat × Cursor)
  | 0, _, _ => none
  | d+1, w, n =>
    if w.bit 0 then scan d (w.skip 1) (n+1)
    else some (n,w.skip 1)

private theorem scan_ok {d w n k v} (le : d ≤ w.remaining)
    (eq : scan d w n = some (k,v)) : n ≤ k ∧ w.view = Form.nat.put (k-n) ++ v.view := by
  induction d generalizing w n with
  | zero => simp [scan] at eq
  | succ d ih =>
    have more : 0 < w.remaining := by omega
    have drop : (w.skip 1).view = w.view.drop 1 := view_skip ..
    rw [scan,bit_eq _ _ more] at eq
    rw [← length_view] at more
    cases xs : w.view with
    | nil => simp [xs] at more
    | cons b rest =>
      rw [xs] at drop eq
      change (w.skip 1).view = rest at drop
      cases b with
      | false =>
        simp only [List.getElem?_cons_zero,Option.getD_some,Bool.false_eq_true,if_false,
          Option.some.injEq,Prod.mk.injEq] at eq
        rcases eq with ⟨rfl,rfl⟩
        rw [Nat.sub_self,drop]
        exact ⟨le_rfl,rfl⟩
      | true =>
        have step := ih (w := w.skip 1) (n := n+1) (by rw [remaining_skip]; omega) eq
        rw [drop] at step
        rw [step.2,show k-n = k-(n+1)+1 by omega]
        exact ⟨by omega,rfl⟩

private theorem scan_read (x n : Nat) {w : Cursor} {rest : Bits}
    (eq : w.view = Form.nat.put x ++ rest) :
    ∃ v, scan w.remaining w n = some (n+x,v) ∧ v.view = rest := by
  induction x generalizing w n with
  | zero =>
    change w.view = false :: rest at eq
    have len := congrArg List.length eq
    rw [length_view,List.length_cons] at len
    exact ⟨w.skip 1,by rw [len,scan,bit_eq _ _ (by omega),eq]; rfl,by rw [view_skip,eq]; rfl⟩
  | succ x ih =>
    change w.view = true :: (Form.nat.put x ++ rest) at eq
    have len := congrArg List.length eq
    rw [length_view,List.length_cons] at len
    obtain ⟨v,a,b⟩ := ih (n+1) (w := w.skip 1) (by rw [view_skip,eq]; rfl)
    rw [remaining_skip,len,Nat.add_sub_cancel] at a
    refine ⟨v,?_,b⟩
    rw [len,scan,bit_eq _ _ (by omega),eq,show n+x.succ = n+1+x by omega]
    exact a

def unary : Parse Nat := fun w => scan w.remaining w 0

theorem unary_reads : Reads Form.nat id unary := by
  constructor
  · intro w x v eq
    exact (scan_ok (le_refl _) eq).2
  · intro w x rest eq
    obtain ⟨v,a,b⟩ := scan_read x 0 eq
    rw [Nat.zero_add] at a
    exact ⟨x,v,a,rfl,b⟩

def data : Parse Bits := fun w => do
  let (n,v) ← w.unary
  if n ≤ v.remaining then some (v.slice n,v.skip n) else none

theorem data_reads : Reads Form.data id data := by
  constructor
  · intro w x v eq
    unfold data at eq
    cases e : w.unary with
    | none => simp [e] at eq
    | some a =>
      obtain ⟨n,u⟩ := a
      rw [e] at eq
      change (if n ≤ u.remaining then some (u.slice n,u.skip n) else none) = _ at eq
      split at eq
      · next le =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
        change w.view = (Form.nat.put (u.slice n).length ++ u.slice n) ++ _
        rw [unary_reads.ok e,List.append_assoc,show (u.slice n).length = n from List.length_ofFn,
          ← split u n le]
        rfl
      · contradiction
  · intro w x rest eq
    change w.view = (Form.nat.put x.length ++ x) ++ rest at eq
    rw [List.append_assoc] at eq
    obtain ⟨n,u,a,rfl,b⟩ := unary_reads.read eq
    obtain ⟨le,s,t⟩ := consume u x rest b
    refine ⟨x,u.skip x.length,?_,rfl,t⟩
    simp [data,a,le,s]

end Cursor
end Uxn.ZK.Proof.Universal.Codec
