import ZKVM.Proof.Butterfly.Point

/-!
The forward pass replaces a low/high pair by intercept and slope.
The reverse pass evaluates the linear expression at each point of
the destination coset.
-/
namespace Uxn.ZK.Proof.Butterfly
open Proximity Uxn.ZK.Proof.Additive
variable {d : Nat} {f : Binary}

def step (expand : Bool) (s : Cube f d) (c : f.K) (r : Nat)
    (v : VectorBits d → f.K) (i : VectorBits d) :=
  let a := v i
  let b := v (mate i r)
  let x := point s c i r
  if expand then
    if flag i r then b+x*a else a+x*b
  else
    if flag i r then (a-b)/delta s r else a-x*((b-a)/delta s r)

def down (s : Cube f d) (c : f.K) (v : VectorBits d → f.K) : Nat → VectorBits d → f.K
  | 0 => v
  | t+1 => step false s c t (down s c v t)

def up (s : Cube f d) (c : f.K) (v : VectorBits d → f.K) : Nat → VectorBits d → f.K
  | 0 => v
  | t+1 => step true s c (d-(t+1)) (up s c v t)

variable (s : Cube f (d+1)) (c : f.K) (lo hi : Additive.Table f.K d)
  (v : VectorBits (d+1) → f.K) (b : Bool) (i : VectorBits d)

theorem reduce (dir : Bool) (r : Nat) :
    step dir s c (r+1) v (Cube.push b i) =
      step dir s.drop (project s c) r (fun j => v (Cube.push b j)) i := by
  simp only [step,mate_succ,point_succ,flag_succ,delta_succ]

theorem first :
    step false s c 0 (Table.pair lo hi).get (Cube.push b i) =
      (if b then slope s lo hi else base s c lo (slope s lo hi)).get i := by
  cases b <;> simp [step,Table.get_pair,base,slope]

theorem last :
    step true s c 0 (Table.pair lo hi).get (Cube.push b i) =
      (expand s c lo hi b).get i := by
  cases b <;> simp [step,Table.get_pair,expand]

theorem descending (r : Nat) :
    down s c (Table.pair lo hi).get (r+1) (Cube.push b i) =
    down s.drop (project s c) (if b then slope s lo hi else base s c lo (slope s lo hi)).get r i := by
  induction r generalizing i with
  | zero => exact first s c lo hi b i
  | succ r ih =>
    rw [down,reduce,show (fun j => down s c (Table.pair lo hi).get (r+1) (Cube.push b j)) =
      _ from funext ih,down]

theorem ascending (r : Nat) (le : r ≤ d) :
    up s c v r (Cube.push b i) =
    up s.drop (project s c) (fun j => v (Cube.push b j)) r i := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih =>
    rw [up,show d+1-(r+1) = d-(r+1)+1 by omega,reduce,
      show (fun j => up s c v r (Cube.push b j)) = _ from funext (fun j => ih j (by omega)),up]

end Uxn.ZK.Proof.Butterfly
