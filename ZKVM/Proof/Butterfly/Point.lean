import ZKVM.Proof.Batch.Iterate

/-!
At stage r each row meets the row differing in bit r. The local
evaluation point has gone through r projections. All preceding
address bits have disappeared from that point.
-/
namespace Uxn.ZK.Proof.Butterfly
open Proximity Domain Uxn.ZK.Proof.Additive
variable {d : Nat} {f : Binary}

def mask (d r : Nat) : VectorBits d := fun i => decide (r = i.val)

def flag (i : VectorBits d) (r : Nat) := (List.ofFn i)[r]?.getD false

def mate (i : VectorBits d) (r : Nat) := xorBits i (mask d r)

def delta (s : Cube f d) (r : Nat) := ((cut f)^[r] (axes s)).headD 0

def point (s : Cube f d) (c : f.K) (i : VectorBits d) (r : Nat) :=
  ((cut f)^[r] (axes s ++ [values s c i]))[d-r]?.getD 0

variable (b : Bool) (i : VectorBits d) (s : Cube f (d+1)) (c : f.K) (r : Nat)

@[simp] theorem flag_zero : flag (Cube.push b i) 0 = b := by rw [flag,Batch.push]; rfl

@[simp] theorem flag_succ : flag (Cube.push b i) (r+1) = flag i r := by rw [flag,Batch.push]; rfl

@[simp] theorem mate_zero : mate (Cube.push b i) 0 = Cube.push (!b) i := by
  funext k
  cases k using Fin.cases <;> simp [mate,mask,xorBits,Cube.push]

@[simp] theorem mate_succ : mate (Cube.push b i) (r+1) = Cube.push b (mate i r) := by
  funext k
  cases k using Fin.cases <;> simp [mate,mask,xorBits,Cube.push]

@[simp] theorem delta_zero : delta s 0 = s.delta := by simp [delta,axes_cons]

@[simp] theorem delta_succ : delta s (r+1) = delta s.drop r := by
  rw [delta,Function.iterate_succ_apply,delta,axes_drop]

@[simp] theorem point_zero (x : VectorBits (d+1)) : point s c x 0 = values s c x := by
  simp only [point,Function.iterate_zero_apply,Nat.sub_zero]
  rw [List.getElem?_append_right (axes_length s).le]
  simp

@[simp] theorem point_succ :
    point s c (Cube.push b i) (r+1) = point s.drop (project s c) i r := by
  have h : cut f (axes s ++ [values s c (Cube.push b i)]) =
      axes s.drop ++ [values s.drop (project s c) i] := by
    rw [axes_drop,axes_cons,← collapse s c i b]
    simp [cut,project]
  rw [point,Function.iterate_succ_apply,h,point,Nat.succ_sub_succ]

end Uxn.ZK.Proof.Butterfly
