import ZKVM.Transparent.Prune

/-! All rows of a power-of-two band share their high bits. Above those
bits take both outputs of each transform butterfly. At the remaining
levels evaluate only the shared suffix, once for each low-bit choice. -/
namespace Uxn.ZK.Transparent.Subcube
open Proof.Universal Proof.Universal.Transform Proof.Universal.Wide
open Proof.Additive (Table)
open Proof.Proximity (VectorBits)
open Prune (Field)
open private Prune.merge Prune.tail Prune.merge_eq from ZKVM.Transparent.Prune
open private WideColumn.Column WideColumn.Column.one WideColumn.Column.pair
  WideColumn.read WideColumn.write WideColumn.mix WideColumn.inverse WideColumn.inverse_eq WideColumn.butterfly
  WideColumn.butterfly_eq WideColumn.forward WideColumn.forward_eq WideColumn.write_read
  from ZKVM.Proof.Universal.Wide.Transform
open private both both_get combine from ZKVM.Proof.Universal.Normalized

variable {m d : Nat}

inductive Cut : Nat → Nat → Type where
  | fix {d : Nat} (x : VectorBits d) : Cut 0 d
  | vary {m d : Nat} (u : Cut m d) : Cut (m+1) (d+1)

def index : {m d : Nat} → Cut m d → VectorBits m → VectorBits d
  | _, _, .fix x, _ => x
  | _, _, .vary u, i => Proof.Proximity.Cube.push (i 0) (index u (Prune.tail i))

def choose (q : Nat) : (m d : Nat) → m ≤ d → Cut m d
  | 0, _, _ => .fix (fun j => q.testBit j.val)
  | _+1, 0, lt => False.elim (by omega)
  | m+1, d+1, lt => .vary (choose q m d (by omega))

theorem aligned (q m d : Nat) (lt : m ≤ d) (i : Nat) (hi : i < 2^m) :
    index (choose q m d lt) (fun j => i.testBit j.val) =
      fun j => (2^m*q+i).testBit j.val := by
  induction m generalizing d i with
  | zero =>
    have h : i = 0 := by simp at hi; omega
    simp only [choose,index,h,pow_zero,one_mul,Nat.add_zero]
  | succ m ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [choose,index]
      have t : Prune.tail (fun j : Fin (m+1) => i.testBit j.val) =
          fun j => (i/2).testBit j.val := by
        funext j
        exact (Nat.testBit_div_two _ _).symm
      rw [t,ih d (by omega) _ (by rw [pow_succ] at hi; omega),pow_succ',Nat.mul_assoc]
      funext j
      cases j using Fin.cases with
      | zero =>
        change i.testBit 0 = _
        simp [Nat.testBit_zero]
      | succ j =>
        change (2^m*q+i/2).testBit j.val = (2*(2^m*q)+i).testBit (j.val+1)
        rw [Nat.testBit_succ,Nat.mul_add_div (by decide)]

private inductive Trace : Nat → Type where
  | done : Trace 0
  | step {d : Nat} (pair : Field 9 × Bool) (rest : Trace d) : Trace (d+1)

private def trace : {d : Nat} → Plan (Field 9) d → VectorBits d → Trace d
  | _, .point, _ => .done
  | _, .step x _ _ p, i => .step (x.get (Prune.tail i),i 0) (trace p (Prune.tail i))

variable (r : Field 9)

private def last : {d : Nat} → Trace d → WideColumn.Column d → WideColumn.Column d → W512
  | _, .done, WideColumn.Column.one a, WideColumn.Column.one b => WideColumn.mix r a (b.xor a)
  | _, .step x rest, WideColumn.Column.pair a b, WideColumn.Column.pair u v => Prune.merge x (last rest a u) (last rest b v)

private theorem last_eq (p : Plan (Field 9) d) (i : VectorBits d)
    (a b : WideColumn.Column d) :
    (last r (trace p i) a b).bits =
      (normalizedInverse r p (WideColumn.write a) (WideColumn.write b)).get i := by
  induction p with
  | point =>
    rw [← WideColumn.inverse_eq]
    cases a
    cases b
    rfl
  | step x _ _ p ih =>
    cases a with
    | pair a b =>
      cases ‹WideColumn.Column (_+1)› with
      | pair u v =>
        simp only [trace,last,WideColumn.write,normalizedInverse]
        exact Prune.merge_eq _ _ _ i _ _ (ih _ a u) (ih _ b v)

/-- Follow variable bits by matching the physical tree. In particular
there is no chain of function-valued bit selections in this hot loop. -/
private def projectTree {K : Type} : {m d : Nat} → Cut m d → Tree K d → Tree K m
  | _, _, .fix i, x => .one (x.get i)
  | _, _, .vary u, .pair a b => .pair (projectTree u a) (projectTree u b)

private theorem projectTree_eq {K : Type} (u : Cut m d) (x : Tree K d) :
    projectTree u x = Table.build (x.get ∘ index u) := by
  apply Transform.ext
  intro i
  rw [Table.get_build,Function.comp_apply]
  induction u with
  | fix j => rfl
  | vary u ih =>
    cases x with
    | pair a b =>
      simp only [projectTree,Table.get,index,Proof.Proximity.Cube.push,Fin.cons_zero]
      cases i 0
      · exact ih a _
      · exact ih b _

private inductive Sweep : Nat → Nat → Type where
  | fixed {d : Nat} (t : Trace d) : Sweep 0 d
  | step {m d : Nat} (x : Tree (Field 9) m) (s : Sweep m d) : Sweep (m+1) (d+1)

private def trim : {m d : Nat} → Cut m d → Plan (Field 9) d → Sweep m d
  | _, _, .fix i, p => .fixed (trace p i)
  | _, _, .vary u, .step x _ _ p => .step (projectTree u x) (trim u p)

private def sweep : {m d : Nat} → Sweep m d → WideColumn.Column d →
    WideColumn.Column d → WideColumn.Column m
  | _, _, .fixed t, a, b => WideColumn.Column.one (last r t a b)
  | _, _, .step x s, WideColumn.Column.pair a b, WideColumn.Column.pair u v =>
    let w := WideColumn.butterfly true x (sweep s a u) (sweep s b v)
    WideColumn.Column.pair w.1 w.2

private theorem project (u : Cut m d) (x a b : Tree (Field 9) d) (l h : Tree (Field 9) m)
    (il : ∀ i, l.get i = a.get (index u i)) (ih : ∀ i, h.get i = b.get (index u i))
    (i : VectorBits (m+1)) :
    let p := both combine (Table.build (x.get ∘ index u)) l h
    let q := both combine x a b
    (Table.pair p.1 p.2).get i = (Table.pair q.1 q.2).get (index (.vary u) i) := by
  have left := both_get combine (Table.build (x.get ∘ index u)) l h (Prune.tail i)
  have right := both_get combine x a b (index u (Prune.tail i))
  simp only [Table.get_build,Function.comp_apply,il,ih] at left
  simp only [index,Table.get,Proof.Proximity.Cube.push,Fin.cons_zero]
  cases i 0
  · exact left.1.trans right.1.symm
  · exact left.2.trans right.2.symm

private theorem sweep_eq (u : Cut m d) (p : Plan (Field 9) d)
    (a b : WideColumn.Column d) (i : VectorBits m) :
    (WideColumn.write (sweep r (trim u p) a b)).get i =
      (normalizedInverse r p (WideColumn.write a) (WideColumn.write b)).get (index u i) := by
  induction u with
  | fix j =>
    simp only [trim,sweep,WideColumn.write,Table.get,index,last_eq]
  | vary u ih =>
    cases p with
    | step x _ _ p =>
      cases a with
      | pair a b =>
        cases ‹WideColumn.Column (_+1)› with
        | pair l h =>
          have same := WideColumn.butterfly_eq true (Table.build (x.get ∘ index u))
            (sweep r (trim u p) a l) (sweep r (trim u p) b h)
          simp only [if_true] at same
          simp only [trim,sweep,WideColumn.write,normalizedInverse,projectTree_eq]
          have goal := project u x _ _ _ _ (ih p a l) (ih p b h) i
          dsimp only at goal
          rw [← same] at goal
          exact goal

open Proof.Additive (Label)

open private Proof.Segmented.Rows.vector Proof.Segmented.Rows.vector_get
  from ZKVM.Proof.Segmented.Rows

/-- Reuse the witness transform across different shifts and bands. -/
@[noinline] def transformed (p : Mix (Field 9) d) (l : Label) (q m : Nat) (le : m ≤ d)
    (x b : WideColumn.Column d) :=
  let t := p.targets.get l
  let work := trim (choose q m d le) t.1
  let y := WideColumn.forward p.right b
  Proof.Segmented.Rows.vector (WideColumn.write (sweep t.2 work x y))

@[noinline] def nativeRegion (p : Mix (Field 9) d) (l : Label) (q m : Nat) (le : m ≤ d)
    (a : Tree (Field 9) d) (b : WideColumn.Column d) :=
  transformed p l q m le (WideColumn.forward p.left (WideColumn.read a)) b

private def region (p : Mix (Field 9) d) (l : Label) (q m : Nat) (le : m ≤ d)
    (a b : Tree (Field 9) d) :=
  nativeRegion p l q m le a (WideColumn.read b)

private theorem region_eq (p : Mix (Field 9) d) (l : Label) (q m : Nat) (le : m ≤ d)
    (a b : Tree (Field 9) d) (i : Nat) (hi : i < 2^m) :
    (region p l q m le a b)[i] =
      ((normalizedFreeze p a b).get l).get (fun j => (2^m*q+i).testBit j.val) := by
  rw [region,nativeRegion,transformed]
  erw [Proof.Segmented.Rows.vector_get _ ⟨i,hi⟩,sweep_eq,WideColumn.forward_eq,WideColumn.forward_eq,
    WideColumn.write_read,WideColumn.write_read]
  simp only [normalizedFreeze,Table.get_build]
  apply congrArg
  exact aligned q m d le i hi

variable (t : Nat) (p : Mix (Field t) d) (l : Label) (a b : Tree (Field t) d)
  (start len : Nat)

@[noinline] private def full :=
  let u := p.targets.get l
  let data := normalizedInverse u.2 u.1 (normalizedForward p.left a) (normalizedForward p.right b)
  Vector.ofFn fun i : Fin len => data.get (fun j => (start+i.val).testBit j.val)

private theorem full_eq (i : Fin len) :
    (full t p l a b start len)[i.val] =
      ((normalizedFreeze p a b).get l).get (fun j => (start+i.val).testBit j.val) := by
  simp only [full,Vector.getElem_ofFn,normalizedFreeze,Table.get_build]

/-- This interface is total even on empty, unaligned and partial bands. -/
def band : Vector (Field t) len :=
  if ht : t = 9 then by
    subst t
    exact if h : len.log2 ≤ d ∧ 2^len.log2 = len ∧ 2^len.log2*(start/len) = start then
      (region p l (start/len) len.log2 h.1 a b).cast h.2.1
    else full 9 p l a b start len
  else full t p l a b start len

theorem band_eq (i : Fin len) :
    (band t p l a b start len)[i.val] =
      ((normalizedFreeze p a b).get l).get (fun j => (start+i.val).testBit j.val) := by
  unfold band
  split
  · subst t
    dsimp only
    split
    · next h => rw [Vector.getElem_cast,region_eq,h.2.2]
    · exact full_eq ..
  · exact full_eq ..

end Uxn.ZK.Transparent.Subcube
