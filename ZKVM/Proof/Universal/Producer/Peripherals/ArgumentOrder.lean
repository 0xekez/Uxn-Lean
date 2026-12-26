import ZKVM.Proof.Universal.Producer.Peripherals.Radix
import ZKVM.Proof.FixedMachine.Walk

/-! Match requests against the public argument table by stable radix
sorting. A matched cell produces two adjacent records, request first.
Every unmatched public cell contributes exactly one leftover packet. -/
namespace Uxn.ZK.Proof.Universal.Producer.Peripherals.Argument
open Uxn.ZK.Proof.Stream Arguments AdjacentAir.ArgumentSlots

abbrev Item := Packet × Bool

def rank (d : Nat) (p : Packet) := 2^d*p.index + p.offset
def address (d : Nat) (v : Item) := rank d v.1
def tagged (xs ys : List Packet) : List Item :=
  ys.map (fun p => (p,true)) ++ xs.map (fun p => (p,false))

def step (prev : Bool) (x : Item) : Bool × List Packet :=
  (x.2,if prev || x.2 then [] else [x.1])

def Before (d : Nat) (x y : Item) :=
  address d x ≤ address d y ∧ (address d x = address d y → x.2 = true ∧ y.2 = false)

theorem rank_bound {x : PublicInput} {p : Packet} (m : p ∈ table x) :
    rank x.logSteps p < 2^(x.logSteps+x.logSteps) := by
  obtain ⟨idx,off⟩ := bounds m
  rw [rank,pow_add]
  have lt := Nat.mul_le_mul_left (2^x.logSteps) (show p.index+1 ≤ 2^x.logSteps from idx)
  rw [Nat.mul_succ] at lt
  unfold PublicInput.steps at off
  omega

theorem rank_ordered (x : PublicInput) :
    (table x).Pairwise (fun p q => rank x.logSteps p < rank x.logSteps q) := by
  refine List.pairwise_flatten.mpr ⟨?_,?_⟩
  · intro xs m
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m
    exact List.pairwise_ofFn.mpr fun _ _ lt => Nat.add_lt_add_left lt _
  · apply List.pairwise_ofFn.mpr
    intro i j lt p hp q hq
    obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hp
    obtain ⟨b,rfl⟩ := List.mem_ofFn.mp hq
    have ij := Nat.mul_le_mul_left (2^x.logSteps) (show i.val+1 ≤ j.val from lt)
    rw [Nat.mul_succ] at ij
    have small : a.val < 2^x.logSteps := a.isLt.trans_le (min_le_left ..)
    simp only [rank]
    omega

theorem tagged_mem {xs ys : List Packet} (sub : ys.Sublist xs) {v : Item}
    (hv : v ∈ tagged xs ys) : v.1 ∈ xs := by
  rcases List.mem_append.mp hv with left|right
  · obtain ⟨a,m,rfl⟩ := List.mem_map.mp left
    exact sub.subset m
  · obtain ⟨a,m,rfl⟩ := List.mem_map.mp right
    exact m

theorem matched {d : Nat} {xs ys : List Packet} (sub : ys.Sublist xs)
    (sorted : xs.Pairwise (fun p q => rank d p < rank d q)) :
    ∃ zs, zs.Perm (tagged xs ys) ∧ zs.Pairwise (Before d) ∧
      (walk step false zs).2 = leftover xs ys := by
  induction xs generalizing ys with
  | nil =>
    obtain rfl := List.sublist_nil.mp sub
    exact ⟨[],.rfl,.nil,rfl⟩
  | cons x xs ih =>
    obtain ⟨lt,tail⟩ := List.pairwise_cons.mp sorted
    rcases List.sublist_cons_iff.mp sub with more|⟨ys,rfl,more⟩
    · obtain ⟨zs,perm,ord,eq⟩ := ih more tail
      have miss : x ∉ ys := fun m => lt_irrefl _ (lt x (more.subset m))
      refine ⟨(x,false)::zs,(perm.cons _).trans List.perm_middle.symm,
        List.pairwise_cons.mpr ⟨?_,ord⟩,?_⟩
      · intro q m
        have a := lt _ (tagged_mem more (perm.mem_iff.mp m))
        exact ⟨a.le,fun e => False.elim (a.ne e)⟩
      · change x :: (walk step false zs).2 = _
        rw [eq]
        cases ys with
        | nil => cases xs <;> rfl
        | cons y ys =>
          have ne : x ≠ y := fun eq => miss (by simp [eq])
          rw [leftover,if_neg ne]
    · obtain ⟨zs,perm,ord,eq⟩ := ih more tail
      have first (b : Bool) (q : Item) (m : q ∈ zs) : Before d (x,b) q := by
        have a := lt _ (tagged_mem more (perm.mem_iff.mp m))
        exact ⟨a.le,fun e => False.elim (a.ne e)⟩
      refine ⟨(x,true)::(x,false)::zs,((perm.cons _).trans List.perm_middle.symm).cons _,
        List.pairwise_cons.mpr ⟨?_,List.pairwise_cons.mpr ⟨first _,ord⟩⟩,?_⟩
      · rw [List.forall_mem_cons]
        exact ⟨⟨le_rfl,fun _ => ⟨rfl,rfl⟩⟩,first _⟩
      · rw [leftover,if_pos rfl]
        exact eq

theorem sorted_leftover {x : PublicInput} {ys : List Packet} (sub : ys.Sublist (table x)) :
    (walk step false (Radix.order (address x.logSteps) (tagged (table x) ys)
      (x.logSteps+x.logSteps))).2 = leftover (table x) ys := by
  let d := x.logSteps
  let xs := tagged (table x) ys
  have tableOrder := rank_ordered x
  have stable : xs.Pairwise (fun a b => address d a = address d b → a.2 = true ∧ b.2 = false) := by
    unfold xs tagged
    rw [List.pairwise_append,List.pairwise_map,List.pairwise_map]
    refine ⟨?_,?_,?_⟩
    · apply (tableOrder.sublist sub).imp
      intro a b lt eq
      exact False.elim (lt.ne eq)
    · apply tableOrder.imp
      intro a b lt eq
      exact False.elim (lt.ne eq)
    · intro a ha b hb _
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
      exact ⟨rfl,rfl⟩
  have perm := Radix.perm (address d) xs (d+d)
  have ord : (Radix.order (address d) xs (d+d)).Pairwise (Before d) := by
    apply (Radix.stable (address d) xs (d+d) stable).imp_of_mem
    intro a b ha hb
    have bound (p : Item) (m : p ∈ Radix.order (address d) xs (d+d)) :
        address d p < 2^(d+d) := rank_bound (tagged_mem sub (perm.mem_iff.mp m))
    rw [Nat.mod_eq_of_lt (bound _ ha),Nat.mod_eq_of_lt (bound _ hb)]
    exact id
  obtain ⟨zs,perm',ord',eq⟩ := matched sub tableOrder
  have same := List.Perm.eq_of_pairwise (le := Before d) (by
    intro a b _ _ ab ba
    have equal := le_antisymm ab.1 ba.1
    exact False.elim (Bool.noConfusion ((ab.2 equal).1.symm.trans (ba.2 equal.symm).2)))
    ord ord' (perm.trans perm'.symm)
  exact (congrArg (fun s => (walk step false s).2) same).trans eq

end Uxn.ZK.Proof.Universal.Producer.Peripherals.Argument
