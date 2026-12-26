import ZKVM.Proof.Universal.Cpu.Prefix
import ZKVM.Proof.Universal.Cpu.Word

/-! A four-bit barrel shifter. Select one of sixteen fixed wirings by
the four-bit prefix tree. Each output equation has degree two. -/
namespace Uxn.ZK.Proof.Universal.Cpu.Air.Shift
open Polynomial
variable {R : Type} {n d : Nat}

structure Columns (R : Type) (n : Nat) where
  selectors : Tree R 4
  output : Lane R n

def Columns.map {S : Type} (g : R → S) (w : Columns R n) : Columns S n :=
  ⟨Tree.map g w.selectors,g ∘ w.output⟩

def Small [CommRing R] (d : Nat) (w : Columns R[X] n) :=
  Tree.Bounded d w.selectors ∧ Bounded d w.output

def wire [Zero R] (left : Bool) (j : Nat) (x : Lane R n) (i : Fin n) :=
  if left then
    if _ : j ≤ i.val then x ⟨i.val - j,by omega⟩ else 0
  else
    if h : j + i.val < n then x ⟨j+i.val,h⟩ else 0

def shift (left : Bool) (j : Nat) (x : BitVec n) := if left then x <<< j else x >>> j

theorem wire_bits [Zero R] [One R] (left : Bool) (j : Nat) (x : BitVec n) (i : Fin n) :
    wire left j (bits R x) i = bits R (shift left j x) i := by
  cases left
  · by_cases lt : j + i.val < n
    · simp only [wire,bits,shift,Bool.false_eq_true,if_false,dif_pos lt,BitVec.getLsbD_ushiftRight]
    · simp [wire,bits,shift,liftBit,lt,BitVec.getLsbD_of_ge x _ (le_of_not_gt lt)]
  · simp only [wire,bits,shift,if_true,BitVec.getLsbD_shiftLeft,decide_eq_true i.isLt,Bool.true_and]
    by_cases lt : i.val < j
    · simp [lt,not_le.mpr lt,liftBit]
    · simp [lt,le_of_not_gt lt]

def evaluate [CommRing R] (left : Bool) (x : Lane R n) (w : Tree R 4) (i : Fin n) :=
  ∑ j : Fin 16, w 3 (BitVec.ofFin j) * wire left j.val x i

def residuals [CommRing R] (left : Bool) (x : Lane R n) (s : Lane R 4) (w : Columns R n) :=
  Tree.residuals 1 s w.selectors ++ equal w.output (evaluate left x w.selectors)

def honest (R : Type) [Zero R] [One R] (left : Bool) (x : BitVec n) (s : BitVec 4) :
    Columns R n := ⟨Tree.honest 1 s,bits R (shift left s.toNat x)⟩

theorem evaluate_honest [CommRing R] (left : Bool) (x : BitVec n) (s : BitVec 4) :
    evaluate left (bits R x) (Tree.honest 1 s) = bits R (shift left s.toNat x) := by
  funext i
  unfold evaluate
  rw [Finset.sum_eq_single (s.toFin : Fin 16)]
  · change (if s.setWidth 4 = BitVec.ofFin s.toFin then (1:R) else 0) *
      wire left s.toNat (bits R x) i = _
    rw [BitVec.setWidth_eq,BitVec.ofFin_toFin,if_pos rfl,one_mul,wire_bits]
  · intro j _ ne
    have neq : s ≠ BitVec.ofFin j := fun e => ne (congrArg BitVec.toFin e.symm)
    change (if s.setWidth 4 = BitVec.ofFin j then (1:R) else 0) * _ = 0
    rw [BitVec.setWidth_eq,if_neg neq,zero_mul]
  · simp

theorem correct [CommRing R] (left : Bool) (x : BitVec n) (s : BitVec 4) (w : Columns R n) :
    Vanish (residuals left (bits R x) (bits R s) w) ↔ w = honest R left x s := by
  obtain ⟨t,y⟩ := w
  simp only [residuals,vanish_append,Tree.correct,equal_iff,honest,Columns.mk.injEq]
  constructor
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,evaluate_honest left x s⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,(evaluate_honest left x s).symm⟩

theorem degree [CommRing R] (left : Bool) {x : Lane R[X] n} {s : Lane R[X] 4}
    {w : Columns R[X] n} (hx : Bounded d x) (hs : Bounded d s) (hw : Small d w) :
    Quadratic d (residuals left x s w) := by
  rw [residuals,quadratic_append]
  refine ⟨Tree.degree (by simp) hs hw.1,?_⟩
  intro p hp
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
  apply degree_sub ((hw.2 i).trans (Nat.le_add_right d d))
  apply natDegree_sum_le_of_forall_le
  intro j _
  refine natDegree_mul_le.trans (Nat.add_le_add (hw.1 _ _) ?_)
  unfold wire
  split <;> split <;> first | exact hx _ | simp

theorem eval_residuals [CommRing R] (t : R) (left : Bool) (x : Lane R[X] n)
    (s : Lane R[X] 4) (w : Columns R[X] n) :
    (residuals left x s w).map (eval t) =
      residuals left (eval t ∘ x) (eval t ∘ s) (w.map (eval t)) := by
  have ev (j : Nat) (i : Fin n) : eval t (wire left j x i) = wire left j (eval t ∘ x) i := by
    unfold wire
    split <;> split <;> simp
  simp only [residuals,Columns.map,List.map_append,Tree.eval_residuals,eval_one,equal,
    List.map_ofFn,Function.comp_def,eval_sub,evaluate,eval_finsetSum,eval_mul,ev,Tree.map]

end Uxn.ZK.Proof.Universal.Cpu.Air.Shift
