import ZKVM.Proof.Universal.Issue.Last

/-! Requests are emitted in their exact wire order. The scalar path
runs from the highest fold down to the lowest and includes both
siblings at every level, including repeated positions. -/
namespace Uxn.ZK.Proof.Universal.Issue
open Compute Uxn.ZK.Proof.Stream Protocol Proximity Geometry Openings
open private Checker.down_next Checker.down_self from ZKVM.Proof.Universal.Checker.Path

def pairAt (p : Job) {j : Nat} (lt : j < p.h+1) (x : Fri.Point j) :=
  let r := Checker.projection p.c lt
  [address (j+1) (r.slot x false),address (j+1) (r.slot x true)]

def pathAt (p : Job) {m : Nat} (le : m ≤ p.h+1) (x : Fri.Point m) (t : Fin m) :=
  (fun j : Fin m => pairAt p (j.isLt.trans_le le) (Checker.down j.isLt.le x)) t.rev

theorem path_eq (p : Job) {m : Nat} (le : m ≤ p.h+1) (x : Fri.Point m) :
    (List.finRange m).flatMap (pathAt p le x) = p.circuit.plan.siblings m le x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map,Fri.Plan.siblings,
      Checker.follows p.circuit m le x]
    have eq : (fun a : Fin m => pathAt p le x a.succ) =
        pathAt p (Nat.le_of_succ_le le) (Fin.tail x) := by
      funext t
      unfold pathAt
      rw [Fin.rev_succ]
      exact congrArg (pairAt p (t.rev.isLt.trans_le (Nat.le_of_succ_le le)))
        (Checker.down_next t.rev.isLt.le x)
    have first : pathAt p le x 0 = pairAt p le (Fin.tail x) := by
      unfold pathAt
      rw [Fin.rev_zero]
      exact congrArg (pairAt p le) (by rw [Checker.down_next le_rfl,Checker.down_self])
    rw [eq,ih,first]
    rfl

variable {I : Type} {e : Source I} {u : Env I} {p : I → Job} {g : I → Oracle}
    {ls : I → List Layer} {x : (i : I) → Point (p i).h}

theorem paths (mode : Cost.Access) (d : Inputs e u p)
    (book : Archive e (fun i => (p i).n) g ls)
    (addr : Computes u (fun i => List.ofFn (x i))) :
    Outputs e mode g ls (fun i => (p i).circuit.plan.siblings ((p i).h+1) le_rfl (x i)) := by
  refine Outputs.congr (Outputs.byIndex d.shape.params d.shape.height.succ
    (fun i => pathAt (p i) le_rfl (x i)) ?_) (fun _ => path_eq ..)
  intro J a z f j link sub access idx
  have height := d.shape.height.pull access
  have level : Count z (fun i => (j i).rev.val) :=
    (height.succ.sub idx.succ).congr (fun i => by simp only [Fin.val_rev])
  have pos := Checker.below height level (fun i => (j i).rev.isLt.le) (addr.pull access)
  let request := fun b i => address ((j i).rev.val+1)
    ((Checker.projection (p (f i)).c (j i).rev.isLt).slot
      (Checker.down (j i).rev.isLt.le (x (f i))) b)
  have one (b : Bool) : Outputs a mode (g ∘ f) (ls ∘ f) (fun i => [request b i]) :=
    Openings.pick mode (book.pull link) (request b) (sub.counter level.succ)
      (sub.size (level.succ.add (Count.const _ 3)).bound)
      (sub.get (Checker.address (fun i => (p (f i)).c) (fun i => (j i).rev.isLt) pos b))
  exact (one false).append (one true)

end Uxn.ZK.Proof.Universal.Issue
