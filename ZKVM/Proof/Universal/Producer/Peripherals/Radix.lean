import ZKVM.Proof.Universal.Producer.Peripherals.BusBits

/-! Stable partitions preserve the strict chronological order within an
address. Exactly 17 bit positions suffice for the entire UXN bus. -/
namespace Uxn.ZK.Proof.Universal.Producer.Peripherals
open Compute Uxn.ZK.Proof.Stream Geometry Arithmetic AdjacentAir Adjacent

namespace Radix
variable {A : Type} (key : A → Nat) (xs : List A)

def bit (k : Nat) (x : A) := (key x).testBit k

def order : Nat → List A
  | 0 => xs
  | k+1 => (order k).filter (fun x => !(bit key k x)) ++ (order k).filter (bit key k)

theorem perm (k : Nat) : (order key xs k).Perm xs := by
  induction k with
  | zero => exact .rfl
  | succ k ih =>
    have eq := List.filter_append_perm (fun x => !(bit key k x)) (order key xs k)
    simp only [Bool.not_not] at eq
    exact eq.trans ih

private theorem digit (k : Nat) (x : A) :
    key x % 2^(k+1) = key x % 2^k + if bit key k x then 2^k else 0 := by
  rw [Nat.pow_succ,Nat.mod_mul,bit,Nat.testBit_eq_decide_div_mod_eq]
  simp only [decide_eq_true_eq]
  split
  · next h => rw [h,Nat.mul_one]
  · rw [show key x / 2^k % 2 = 0 by omega,Nat.mul_zero]

theorem stable {R : A → A → Prop} (k : Nat)
    (sorted : xs.Pairwise (fun x y => key x = key y → R x y)) :
    (order key xs k).Pairwise (fun x y =>
      key x % 2^k ≤ key y % 2^k ∧ (key x = key y → R x y)) := by
  induction k with
  | zero =>
    simpa [order,Nat.mod_one] using sorted
  | succ k ih =>
    have same (p : A → Bool) (b : Bool) (ok : ∀ x, p x = true → bit key k x = b) :
        ((order key xs k).filter p).Pairwise (fun x y =>
          key x % 2^(k+1) ≤ key y % 2^(k+1) ∧ (key x = key y → R x y)) := by
      apply (ih.filter p).imp_of_mem
      intro x y hx hy le
      rw [digit,digit,ok x (List.mem_filter.mp hx).2,ok y (List.mem_filter.mp hy).2]
      exact ⟨Nat.add_le_add_right le.1 _,le.2⟩
    rw [order,List.pairwise_append]
    refine ⟨same _ false (by simp),same _ true (by simp),?_⟩
    intro x hx y hy
    have lo := (List.mem_filter.mp hx).2
    have hi := (List.mem_filter.mp hy).2
    simp only [Bool.not_eq_true'] at lo
    rw [digit,digit,lo,hi,if_pos rfl,if_neg (by decide)]
    refine ⟨by have := Nat.mod_lt (key x) (Nat.two_pow_pos k); omega,?_⟩
    intro eq
    simp only [bit,eq] at lo
    exact False.elim (Bool.noConfusion (lo.symm.trans hi))

variable {I : Type} {e : Uxn.ZK.Proof.Stream.Source I} {u : Env I} {n : I → Nat}
    {xs : I → List A} {key : I → A → Nat} {val : I → A → Bits}

theorem stream (params : Params e u) (width : Count u n)
    (source : Stream.Produces e (fun i => pack (xs i) (val i)))
    (small : Narrow e.toClock xs val)
    (digit : ∀ {J : Type} {a : Env J} (g : J → I) (t : J → Nat) (x : J → A),
      Compute.Access u a g → Count a t → (∀ i, t i < n (g i)) → (∀ i, x i ∈ xs (g i)) →
      Computes a (fun i => val (g i) (x i)) → Bit a (fun i => (key (g i) (x i)).testBit (t i))) :
    Stream.Produces e (fun i => pack (order (key i) (xs i) (n i)) (val i)) := by
  let state := fun i k => pack (order (key i) (xs i) k) (val i)
  have size : Stream.Bounded e.toClock n state := by
    refine ⟨_,source.fits,fun i k _ => ?_⟩
    exact ((perm (key i) (xs i) k).flatMap_right (fun x => Compiler.frame (val i x))).length_eq.le
  refine (params.counter width).iterate state source size ?_
  intro J d f t link num lt data
  obtain ⟨w,p,access,idx⟩ := (params.pull link).extend num.read (by simpa using num.poly)
  let ys := fun i => order (key (f i)) (xs (f i)) (t i)
  have narrow : Narrow d.toClock ys (fun i => val (f i)) := by
    obtain ⟨_,poly,le⟩ := small
    exact ⟨_,poly.comp f link.scale,fun _ _ mem => le _ _ ((perm ..).mem_iff.mp mem)⟩
  have cut {K : Type} {z : Env K} (g : K → J) (x : K → A)
      (l : Compute.Access w z g) (mem : ∀ i, x i ∈ ys (g i))
      (bits : Computes z (fun i => val (f (g i)) (x i))) :
      Bit z (fun i => bit (key (f (g i))) (t (g i)) (x i)) :=
    digit (f ∘ g) (t ∘ g) x ((Compute.Access.map u f).trans (access.trans l))
      (idx.pull l) (fun _ => lt _) (fun i => (perm ..).mem_iff.mp (mem i)) bits
  have lhs := Stream.Produces.filter (p := fun i x => !(bit (key (f i)) (t i) x)) p data narrow
    (fun g x l m b => (cut g x l m b).unary (!·))
  have rhs := Stream.Produces.filter (p := fun i => bit (key (f i)) (t i)) p data narrow cut
  exact (lhs.append rhs).congr fun i => by simp only [state,order,pack,List.flatMap_append]

end Radix

def address (x : Entry) := x.1.addr.code

open private chronological Before from ZKVM.Proof.Universal.Memory in
theorem radix_eq (xs : List Universal.Access) :
    Radix.order address xs.zipIdx 17 = sort xs := by
  have bound (x : Entry) : address x < 2^17 := by
    unfold address
    cases x.1.addr <;> simp only [Loc.code] <;> omega
  have sorted := Radix.stable (R := fun x y : Entry => x.2 < y.2) address xs.zipIdx 17
    (by apply (chronological xs 0).imp; intro x y h _; exact h)
  have ord : (Radix.order address xs.zipIdx 17).Pairwise Earlier := by
    refine sorted.imp ?_
    intro x y t
    rw [Nat.mod_eq_of_lt (bound x),Nat.mod_eq_of_lt (bound y)] at t
    rcases t.1.eq_or_lt with same|lt
    · exact .inr ⟨Loc.code_injective same,t.2 same⟩
    · exact .inl lt
  refine List.Perm.eq_of_pairwise ?_ ord (sort_ordered xs) ((Radix.perm ..).trans (sort_perm xs).symm)
  rintro x y _ _ (a|⟨a,b⟩) (c|⟨c,d⟩)
  · omega
  · rw [c] at a; omega
  · rw [a] at c; omega
  · omega

end Uxn.ZK.Proof.Universal.Producer.Peripherals
