import ZKVM.Proof.TreeMachine.Build

/-!
Commit before the target is known. After sampling the target, a
second pass computes its path. Stability guarantees that the second
pass changes neither the oracle table nor its tape position.
-/
namespace Uxn.ZK.Proof.Stream
open Compute

theorem Params.more {I : Type} {e : Source I} {u : Env I} {n : I → Nat}
    (p : Params e u) (q : Counter e n) :
    ∃ z, Params e z ∧ Access u z id ∧ Count z n :=
  p.extend q.read (by simpa using q.poly)

end Uxn.ZK.Proof.Stream

namespace Uxn.ZK.Proof.Traversal
open Compute Uxn.ZK.Proof.Stream RO.Merkle Protocol
variable {I : Type} {e : Source I} {n id h : I → Nat}
  {v : (i : I) → Index (h i) → Bits}

theorem root (mode : Cost.Access) (g : I → Oracle) (width : Counter e n)
    (label : Counter e id) (rows : Batch.Table e v) :
    Calls e mode g (fun i => (build (n i) (id i) (h i) (v i) (g i)).1.root)
      (fun i => (build (n i) (id i) (h i) (v i) (g i)).2) := by
  obtain ⟨_,params,d⟩ := rows.dim.params
  obtain ⟨_,p,a,b⟩ := params.more label
  obtain ⟨_,q,l,m⟩ := p.more width
  have target := ((d.pull a).pull l).bits (Count.const _ 0)
  exact (commit (t := fun i => Routing.bits (h i) 0)
    mode g q m (b.pull l) rows target).map fun _ _ z => z.first

def leavesOf (l : Layer) (x : Index l.height) := (l.tree.path x).data

def Rebuild (n : Nat) (g : Oracle) (l : Layer) :=
  build (3*n) l.id l.height (leavesOf l) g = (l.tree,g)

theorem Rebuild.extend {n : Nat} {g k : Oracle} {l : Layer}
    (p : Rebuild n g l) (ext : RO.Extends g k) : Rebuild n k l := by
  have stable := ((build_reads (3*n) l.id l.height (leavesOf l)).stable g).2 k
  rw [show build (3*n) _ _ _ g = (l.tree,g) from p] at stable
  exact stable ext

theorem rebuild {n id h : Nat} {v : Index h → Bits} {g k : Oracle}
    (data : Bits) (extra : Nat) (reply : Bits)
    (ext : RO.Extends (build (3*n) id h v g).2 k) :
    Rebuild n k ⟨h,id,(build (3*n) id h v g).1,data,extra,reply⟩ := by
  have same : leavesOf ⟨h,id,(build (3*n) id h v g).1,data,extra,reply⟩ = v :=
    funext (build_data (3*n) id h v g)
  unfold Rebuild
  rw [same]
  exact ((build_reads _ _ _ _).stable g).2 k ext

theorem reopen {l : I → Layer} {g : I → Oracle}
    {t : (i : I) → Index (l i).height} (mode : Cost.Access) (width : Counter e n)
    (label : Counter e (fun i => (l i).id)) (rows : Batch.Table e (fun i => leavesOf (l i)))
    (target : Stream.Produces e (fun i => List.ofFn (t i)))
    (stable : ∀ i, Rebuild (n i) (g i) (l i)) :
    Calls e mode g (fun i => (Serial.path (l i).height).put ((l i).tree.path (t i))) g := by
  obtain ⟨_,params,num⟩ := ((Counter.const e 3).mul width).params
  obtain ⟨_,p,a,b⟩ := params.more label
  obtain ⟨_,q,c,d⟩ := p.extend target (by simpa using rows.dim.poly)
  have work := commit mode g q ((num.pull a).pull c) (b.pull c) rows d
  unfold Rebuild at stable
  refine (work.map (y := fun i => (Serial.path (l i).height).put
    ((build (3*n i) (l i).id (l i).height (leavesOf (l i)) (g i)).1.path (t i)))
      (fun _ _ r => r.second)).congr ?_ ?_ <;> intro i <;> simp only [id_eq,stable]

end Uxn.ZK.Proof.Traversal
