import ZKVM.Proof.Universal.Cpu.Layout
import ZKVM.Proof.Universal.Cpu.Prefix

namespace Uxn.ZK.Proof.Universal.Cpu.Air.Tree
open Polynomial
variable {R S : Type}

def width : Nat → Nat
  | 0 => 0
  | n+1 => 2^(n+1) + width n

def level (n : Nat) : Layout R (2^n) (BitVec n → R) where
  toFun x i := x i.toFin
  invFun x i := x (.ofFin i)
  left_inv _ := rfl
  right_inv _ := rfl

def layout : (n : Nat) → Layout R (width n) (Tree R n)
  | 0 => ⟨fun _ i => Fin.elim0 i,fun _ i => Fin.elim0 i,
      fun _ => funext fun i => Fin.elim0 i,fun _ => funext fun i => Fin.elim0 i⟩
  | n+1 => (Layout.pair (level (n+1)) (layout n)).trans
      (Fin.snocEquiv fun i : Fin (n+1) => BitVec (i.val+1) → R)

private theorem last (n : Nat) (p : Lane R (width (n+1))) :
    layout (n+1) p (Fin.last n) = level (n+1) (fun i => p (Fin.castAdd (width n) i)) := by
  exact Fin.snoc_last (α := fun i : Fin (n+1) => BitVec (i.val+1) → R)
    (level (n+1) (fun i => p (Fin.castAdd (width n) i)))
    (layout n (fun i => p (Fin.natAdd (2^(n+1)) i)))

private theorem cast (n : Nat) (p : Lane R (width (n+1))) (i : Fin n) :
    layout (n+1) p i.castSucc = layout n (fun i => p (Fin.natAdd (2^(n+1)) i)) i := by
  exact Fin.snoc_castSucc (α := fun i : Fin (n+1) => BitVec (i.val+1) → R)
    (level (n+1) (fun i => p (Fin.castAdd (width n) i)))
    (layout n (fun i => p (Fin.natAdd (2^(n+1)) i))) i

theorem layout_map (g : R → S) (n : Nat) (p : Lane R (width n)) :
    layout n (g ∘ p) = map g (layout n p) := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext i
    cases i using Fin.lastCases with
    | last => funext t; unfold map; rw [last,last]; rfl
    | cast j =>
      funext t
      unfold map
      rw [cast,cast]
      exact congrFun (congrFun (ih (fun k => p (Fin.natAdd _ k))) j) t

theorem layout_degree [CommRing R] {d n : Nat} {p : Lane R[X] (width n)}
    (h : Air.Bounded d p) : Bounded d (layout n p) := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    intro i
    cases i using Fin.lastCases with
    | last =>
      rw [last]
      exact fun _ => h _
    | cast j =>
      rw [cast]
      exact ih (p := fun k => p (Fin.natAdd _ k)) (fun _ => h _) j

end Uxn.ZK.Proof.Universal.Cpu.Air.Tree
