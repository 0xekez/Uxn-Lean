import ZKVM.Proof.Universal.Fri.SizeProfile
import ZKVM.Proof.Universal.Wire

/-!
For each of the 4n paths, sum the two scalar siblings at each decreasing
depth. Count full base rows only at the current point, plus
auxiliary rows at the current and each translated point. The quotient and blinder row is read only once.
-/
namespace Uxn.ZK.Proof.Universal.Fri.Budget
open Proximity Protocol Size

def rowCap (n H w id cols extra : Nat) : Cap :=
  layer id (H+3) (cols*w+3*n) extra

def earlier (n H w k l s : Nat) : Nat → Cap
  | 0 => rowCap n H w 2 (s*2+1) (w*((k+l)+s*2)-3*n)
  | 1 => rowCap n H w 1 l (w-3*n)
  | _ => rowCap n H w 0 k (w-3*n)

def fixed (H leaf : Nat) := H+3+4+Serial.chunkCost leaf
def perDepth (n : Nat) := Serial.chunkCost (3*n)+2
def folds (n H w j : Nat) := j * (2*fixed H w + (j+7)*perDepth n)
def rowCost (n H w cols : Nat) := fixed H (cols*w+3*n) + (H+3)*perDepth n

def pointCost (n H w k l s : Nat) :=
  folds n H w H + (rowCost n H w k + (s+1)*rowCost n H w l) + rowCost n H w (s*2+1)

variable {n c h k l s H j : Nat} {f : Binary}

private theorem scalar_charge (before : Nat → Cap) (le : j+1 ≤ H)
    (i : Point (j+1)) :
    charge n (profile n H f.width before) (address (j+1) i) =
      fixed H f.width + (j+1+3)*perDepth n := by
  change 1 + (profile n H f.width before (j+1)).opening n (j+1) = _
  rw [profile,if_neg (Nat.succ_ne_zero _),if_pos le]
  simp only [foldCap,layer,Cap.opening,fixed,perDepth,Nat.mul_add,Nat.mul_one]
  omega

private theorem siblings_cost {p : Nat} (a : Plan f n p H) (before : Nat → Cap)
    (j : Nat) (le : j ≤ H) (i : Point j) :
    ((a.siblings j le i).map (charge n (profile n H f.width before))).sum =
      folds n H f.width j := by
  induction j with
  | zero => simp [Plan.siblings,folds]
  | succ j ih =>
    simp only [Plan.siblings,List.map_cons,List.sum_cons,scalar_charge before le,ih]
    unfold folds
    ring

def charges (n h w k l s : Nat) :=
  charge n (profile n (h+1) w (earlier n (h+1) w k l s))

private theorem base (i : Geometry.Point h) (w : Nat) :
    charges n h w k l s (shift (h+1+1) (Circuit.addr 2 i)) = rowCost n (h+1) w k := by
  simp only [charges,charge,shift,Circuit.addr,profile,if_neg (show h+1+1+2 ≠ 0 by omega),
    if_neg (show ¬ h+1+1+2 ≤ h+1 by omega),Nat.add_sub_cancel_left,earlier,rowCap,layer,
    Cap.opening,rowCost,fixed,perDepth]
  ring

private theorem aux (i : Geometry.Point h) (w : Nat) :
    charges n h w k l s (shift (h+1+1) (Circuit.addr 1 i)) = rowCost n (h+1) w l := by
  simp only [charges,charge,shift,Circuit.addr,profile,if_neg (show h+1+1+1 ≠ 0 by omega),
    if_neg (show ¬ h+1+1+1 ≤ h+1 by omega),Nat.add_sub_cancel_left,earlier,rowCap,layer,
    Cap.opening,rowCost,fixed,perDepth]
  ring

private theorem mix (i : Geometry.Point h) (w : Nat) :
    charges n h w k l s (shift (h+1+1) (Circuit.addr 0 i)) = rowCost n (h+1) w (s*2+1) := by
  simp only [charges,charge,shift,Circuit.addr,profile,if_neg (show h+1+1+0 ≠ 0 by omega),
    if_neg (show ¬ h+1+1+0 ≤ h+1 by omega),Nat.add_sub_cancel_left,earlier,rowCap,layer,
    Cap.opening,rowCost,fixed,perDepth]
  ring

theorem point (v : Circuit n c h k l s) (ms : Prefix) (i : Geometry.Point h) :
    let w := (Geometry.FieldAt c h).width
    ((v.plan.query ms i).map (charges n h w k l s)).sum = pointCost n (h+1) w k l s := by
  intro w
  rw [Plan.query,List.map_append,List.sum_append]
  have scalar : ((v.plan.siblings _ (le_refl _) i).map (charges n h w k l s)).sum =
      folds n (h+1) w (h+1) := siblings_cost v.plan _ _ (le_refl _) i
  rw [scalar]
  change _ + (((v.ask i).map (shift (h+1+1))).map _).sum = _
  rw [Circuit.ask]
  simp only [List.map_cons,List.sum_cons,base,aux,mix,
    List.map_ofFn,Function.comp_def]
  simp only [List.ofFn_const,List.sum_replicate_nat]
  unfold pointCost
  ring

theorem requests (v : Circuit n c h k l s) (ms : Prefix) (d : Bits) :
    let w := (Geometry.FieldAt c h).width
    ((v.plan.requests ms d).map (charges n h w k l s)).sum =
      4*n * pointCost n (h+1) w k l s := by
  intro w
  let qs (i : Fin (4*n)) := v.plan.query (ms.drop (h+1)) (FriSupport.draw n 0 (h+1) d i)
  change (((List.finRange (4*n)).flatMap qs).map _).sum = _
  suffices ∀ is : List (Fin (4*n)), ((is.flatMap qs).map (charges n h w k l s)).sum =
      is.length * pointCost n (h+1) w k l s from by simpa using this (List.finRange (4*n))
  intro is
  induction is with
  | nil => simp
  | cons i is ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.length_cons,Nat.succ_mul is.length,
      Nat.add_comm]
    exact congrArg (_ + ·) (point v (ms.drop (h+1)) (FriSupport.draw n 0 (h+1) d i))

end Uxn.ZK.Proof.Universal.Fri.Budget
