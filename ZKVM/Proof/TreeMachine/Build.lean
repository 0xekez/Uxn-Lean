import ZKVM.Proof.TreeMachine.Action
import ZKVM.Proof.TreeMachine.Schedule
import ZKVM.Proof.TreeMachine.Space

/-! Construct a commitment and one opening, with the exact oracle
effects of the recursive merkle builder. -/
namespace Uxn.ZK.Proof.Traversal
open Compiler Compute Uxn.ZK.Proof.Stream RO.Merkle

private def scan {h : Nat} (n id : Nat) (v : Index h → Bits) (t : Index h)
    (g : Oracle) (k : Nat) :=
  ((events v t).take k).foldl (step n id) ([],g)

private theorem next {h : Nat} (n id : Nat) (v : Index h → Bits) (t : Index h)
    (g : Oracle) (j : Fin (events v t).length) :
    scan n id v t g (j.val+1) = step n id (scan n id v t g j.val) ((events v t).get j) := by
  rw [scan,List.take_succ_eq_append_getElem j.isLt,List.foldl_append]
  rfl

private theorem finish {h : Nat} (n id : Nat) (v : Index h → Bits) (t : Index h)
    (g : Oracle) :
    scan n id v t g (events v t).length = keep t (build n id h v g) [] := by
  rw [scan,List.take_length,run]

variable {I : Type} {e : Source I} {u : Env I} {n id h : I → Nat}
  {v : (i : I) → Index (h i) → Bits} {t : (i : I) → Index (h i)}

theorem commit (mode : Cost.Access) (g : I → Oracle) (params : Params e u)
    (width : Count u n) (label : Count u id) (rows : Batch.Table e v)
    (target : Computes u (fun i => List.ofFn (t i))) :
    Calls e mode g (fun i =>
      let tree := (build (n i) (id i) (h i) (v i) (g i)).1
      pair tree.root ((Serial.path (h i)).put (tree.path (t i))))
      (fun i => (build (n i) (id i) (h i) (v i) (g i)).2) := by
  let xs := fun i => events (v i) (t i)
  let len := fun i => (xs i).length
  let state := fun i => scan (n i) (id i) (v i) (t i) (g i)
  have data := schedule rows params target
  have count : Fits e.toClock len :=
    data.fits.mono fun i => length_le_pack (xs i) (fun x => x)
  obtain ⟨d,p,small⟩ := rows.small
  have short : Small e.toClock len (fun i k => dump (state i k).1) := by
    have a := (params.counter width).poly
    have b := rows.dim.poly
    refine ⟨fun i => (h i+1)*cell (n i) (d i) (h i),?_,?_⟩
    · unfold cell
      with_reducible
        repeat' first | assumption | apply Poly.const | apply Poly.add | apply Poly.mul
    intro i k _
    exact space (n i) (id i) [] (g i) (t i) (small i) k
  have cells : PerRow e.toClock len (fun i j => ((xs i).get j).length) :=
    ((p.add (Poly.const 2)).map (fun j : Row len => j.1)).mono fun j =>
      events_small _ _ _ (small j.1) _ (List.get_mem (xs j.1) j.2)
  have work : Calls e mode g (fun i => pair (blocks (fun _ : Fin (len i) => []))
      (dump (state i (len i)).1)) (fun i => (state i (len i)).2) := by
    refine Calls.pass (x := fun i => (xs i).get) (s := fun i k => dump (state i k).1)
      params (fun i k => (state i k).2) (Stream.Produces.const e [])
      (data.congr fun i => by rw [List.ofFn_get]) count short cells ?_
    intro J d a j access prev row
    have one := action (s := fun k => (state (a k) (j k).val).1)
      mode (fun k => (state (a k) (j k).val).2) (width.pull access)
      (label.pull access) prev row
    have pack := one.map (y := fun k => pair [] (dump (step (n (a k)) (id (a k))
      (state (a k) (j k).val) ((xs (a k)).get (j k))).1))
      (fun _ _ r => (Stream.Produces.const _ []).pair r)
    exact pack.congr (fun _ => by unfold state; rw [next]) (fun _ => by unfold state; rw [next])
  have done : Calls e mode g (fun i => dump (keep (t i)
      (build (n i) (id i) (h i) (v i) (g i)) []).1)
      (fun i => (build (n i) (id i) (h i) (v i) (g i)).2) := by
    refine (work.map (y := fun i => dump (state i (len i)).1)
      (fun _ _ r => r.second)).congr ?_ ?_ <;> intro i <;>
      (unfold state len xs; rw [finish])
    rfl
  exact done.map fun _ _ r => r.first

end Uxn.ZK.Proof.Traversal
