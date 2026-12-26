import ZKVM.Proof.Universal.Cpu.StackDegree

/-! Clock-independent local arithmetic for the host controller.
Both increments wrap at the lane width. The zero flags are the final
wires of four prefix products. Inputs are constrained to bits by the
calling controller. -/
namespace Uxn.ZK.Proof.Universal.Controller
open Cpu.Air Proximity Polynomial

structure Advice (R : Type) (d : Nat) where
  index : Lane R d
  offset : Lane R d
  vector : Lane R 16
  newVector : Lane R 16
  status : Lane R 8
  payload : Lane R 8

namespace Advice
open Cpu.Layout
variable {R S : Type} {d n : Nat}

def layout : Cpu.Layout R (2*d+48) (Advice R d) :=
  (Equiv.arrowCongr (finCongr (show 2*d+48 = d+d+48 by omega)) (Equiv.refl R)).trans
    ((pair (pair (word d) (word d)) (pair (word 16) (pair (word 16) (pair (word 8) (word 8))))).trans
    ⟨fun ⟨⟨i,j⟩,v,u,s,p⟩ => ⟨i,j,v,u,s,p⟩,fun a =>
      ((a.index,a.offset),a.vector,a.newVector,a.status,a.payload),fun _ => rfl,fun _ => rfl⟩)

def map (g : R → S) (a : Advice R d) : Advice S d :=
  ⟨g ∘ a.index,g ∘ a.offset,g ∘ a.vector,g ∘ a.newVector,g ∘ a.status,g ∘ a.payload⟩

theorem layout_map (g : R → S) (v : Lane R (2*d+48)) : layout (g ∘ v) = (layout v).map g := rfl

def honest (f : Binary) (index offset : BitVec d) (vector newVector : Word)
    (status payload : Byte) : Advice f.K d :=
  ⟨Add.honest f index 1 false,Add.honest f offset 1 false,
    ZeroTest.honest f.K vector,ZeroTest.honest f.K newVector,
    ZeroTest.honest f.K status,ZeroTest.honest f.K payload⟩

def residuals [CommRing R] (index offset : Lane R d) (vector newVector : Lane R 16)
    (status payload : Lane R 8) (w : Advice R d) :=
  Add.residuals index (bits R (1 : BitVec d)) 0 w.index ++
  Add.residuals offset (bits R (1 : BitVec d)) 0 w.offset ++
  ZeroTest.residuals vector w.vector ++ ZeroTest.residuals newVector w.newVector ++
  ZeroTest.residuals status w.status ++ ZeroTest.residuals payload w.payload

def nextIndex [CommRing R] (w : Advice R d) (i : Lane R d) :=
  Add.output i (bits R (1 : BitVec d)) 0 w.index

def nextOffset [CommRing R] (w : Advice R d) (i : Lane R d) :=
  Add.output i (bits R (1 : BitVec d)) 0 w.offset

def vectorZero (w : Advice R d) := w.vector 15
def newVectorZero (w : Advice R d) := w.newVector 15
def statusZero (w : Advice R d) := w.status 7
def payloadZero (w : Advice R d) := w.payload 7

theorem count [CommRing R] (i j : Lane R d) (a b : Lane R 16) (x y : Lane R 8) (w : Advice R d) :
    (residuals i j a b x y w).length = 2*d+48 := by
  simp only [residuals,Add.residuals,ZeroTest.residuals,Scan.residuals,List.length_append,
    List.length_ofFn]
  omega

section
variable (f : Binary) (i j : BitVec d) (a b : Word) (x y : Byte) (w : Advice f.K d)

theorem correct : Vanish (residuals (bits f.K i) (bits f.K j) (bits f.K a) (bits f.K b)
    (bits f.K x) (bits f.K y) w) ↔ w = honest f i j a b x y := by
  have inc (z : BitVec d) (v : Lane f.K d) :
      Vanish (Add.residuals (bits f.K z) (bits f.K (1 : BitVec d)) 0 v) ↔
        v = Add.honest f z 1 false := Add.correct f z 1 false v
  cases w
  simp only [residuals,vanish_append,inc,ZeroTest.correct,honest,mk.injEq,and_assoc]

theorem results (h : Vanish (residuals (bits f.K i) (bits f.K j) (bits f.K a) (bits f.K b)
    (bits f.K x) (bits f.K y) w)) :
    w.nextIndex (bits f.K i) = bits f.K (i+1) ∧
    w.nextOffset (bits f.K j) = bits f.K (j+1) ∧
    w.vectorZero = liftBit (decide (a = 0)) ∧ w.newVectorZero = liftBit (decide (b = 0)) ∧
    w.statusZero = liftBit (decide (x = 0)) ∧ w.payloadZero = liftBit (decide (y = 0)) := by
  simp only [residuals,vanish_append,and_assoc] at h
  obtain ⟨hi,hj,ha,hb,hx,hy⟩ := h
  exact ⟨Add.sum f _ _ _ hi,Add.sum f _ _ _ hj,ZeroTest.result a _ ha,
    ZeroTest.result b _ hb,ZeroTest.result x _ hx,ZeroTest.result y _ hy⟩

end

section
variable [CommRing R]

structure Small (n : Nat) (w : Advice R[X] d) : Prop where
  index : Bounded n w.index
  offset : Bounded n w.offset
  vector : Bounded n w.vector
  newVector : Bounded n w.newVector
  status : Bounded n w.status
  payload : Bounded n w.payload

theorem layout_small {p : Lane R[X] (2*d+48)} (h : Bounded n p) : Small n (layout p) :=
  ⟨fun _ => h _,fun _ => h _,fun _ => h _,fun _ => h _,fun _ => h _,fun _ => h _⟩

theorem degree {i j : Lane R[X] d} {a b : Lane R[X] 16} {x y : Lane R[X] 8} {w : Advice R[X] d}
    (hi : Bounded n i) (hj : Bounded n j) (ha : Bounded n a) (hb : Bounded n b)
    (hx : Bounded n x) (hy : Bounded n y) (hw : Small n w) :
    Quadratic n (residuals i j a b x y w) := by
  simp only [residuals,quadratic_append,and_assoc]
  exact ⟨Add.degree hi (Cpu.bits_degree _) (by simp) hw.index,
    Add.degree hj (Cpu.bits_degree _) (by simp) hw.offset,
    ZeroTest.degree ha hw.vector,ZeroTest.degree hb hw.newVector,
    ZeroTest.degree hx hw.status,ZeroTest.degree hy hw.payload⟩

theorem nextIndex_degree {w : Advice R[X] d} {i : Lane R[X] d} (hw : Small n w)
    (hi : Bounded n i) : Bounded n (nextIndex w i) :=
  Add.output_degree hi (Cpu.bits_degree _) (by simp) hw.index

theorem nextOffset_degree {w : Advice R[X] d} {i : Lane R[X] d} (hw : Small n w)
    (hi : Bounded n i) : Bounded n (nextOffset w i) :=
  Add.output_degree hi (Cpu.bits_degree _) (by simp) hw.offset

theorem eval_residuals (t : R) (i j : Lane R[X] d) (a b : Lane R[X] 16)
    (x y : Lane R[X] 8) (w : Advice R[X] d) :
    (residuals i j a b x y w).map (eval t) =
      residuals (eval t ∘ i) (eval t ∘ j) (eval t ∘ a) (eval t ∘ b) (eval t ∘ x)
        (eval t ∘ y) (w.map (eval t)) := by
  simp only [residuals,List.map_append,Add.eval_residuals,Cpu.eval_bits,eval_zero,
    ZeroTest.eval_residuals,map]

theorem eval_nextIndex (t : R) (w : Advice R[X] d) (i : Lane R[X] d) :
    eval t ∘ nextIndex w i = nextIndex (w.map (eval t)) (eval t ∘ i) := by
  simp only [nextIndex,Add.eval_output,Cpu.eval_bits,eval_zero,map]

theorem eval_nextOffset (t : R) (w : Advice R[X] d) (i : Lane R[X] d) :
    eval t ∘ nextOffset w i = nextOffset (w.map (eval t)) (eval t ∘ i) := by
  simp only [nextOffset,Add.eval_output,Cpu.eval_bits,eval_zero,map]

end
end Advice
end Uxn.ZK.Proof.Universal.Controller
