import ZKVM.Proof.Universal.Issue.Paths

/-! Open the three matrix rows at the sampled position, followed by
one sequence of auxiliary rows at their
translated positions. -/
namespace Uxn.ZK.Proof.Universal.Issue
open Compute Uxn.ZK.Proof.Stream Protocol Proximity Geometry Openings

variable {I : Type} {e : Source I} {u : Env I} {p : I → Job} {g : I → Oracle}
    {ls : I → List Layer} {x : (i : I) → Point (p i).h}

def rowAt (pos : Nat) {h : Nat} (x : Point h) := Fri.shift (h+1+1) (Circuit.addr pos x)

theorem cell (mode : Cost.Access) (d : Inputs e u p)
    (book : Archive e (fun i => (p i).n) g ls)
    (addr : Computes u (fun i => List.ofFn (x i))) (pos : Nat) :
    Outputs e mode g ls (fun i => [rowAt pos (x i)]) :=
  Openings.pick mode book (fun i => rowAt pos (x i))
    (d.shape.params.counter (d.shape.height.succ.succ.add (Count.const _ pos)))
    (d.shape.params.size d.shape.dim.bound) (d.shape.params.get addr)

def move (p : Job) (x : Point p.h) (j : Fin p.s) := (grid p.c p.circuit.slots).shift j x

theorem translations (mode : Cost.Access) (d : Inputs e u p)
    (book : Archive e (fun i => (p i).n) g ls)
    (addr : Computes u (fun i => List.ofFn (x i))) (pos : Nat) :
    Outputs e mode g ls (fun i => List.ofFn
      (fun j => rowAt pos (move (p i) (x i) j))) := by
  simp only [List.ofFn_eq_map,List.map_eq_flatMap]
  refine Outputs.byIndex d.shape.params d.shape.shifts _ ?_
  intro J a w f j link q key idx
  have slot := d.places.slot f j link q key idx
  obtain ⟨_,r,z,raw⟩ := q.extend slot ((q.size (d.shape.height.pull key).bound).mono
    fun i => by rw [List.length_ofFn]; exact le_rfl)
  have more := key.trans z
  have other := Checker.translate (fun i => (p (f i)).c) (d.shape.height.pull more)
    (fun i => (p (f i)).circuit.slots) j raw (addr.pull more)
  have input : Inputs a _ (fun i => p (f i)) :=
    ⟨d.shape.pull link r more,d.label.pull link,d.places.pull link more⟩
  exact cell mode input (book.pull link) other pos

theorem query (mode : Cost.Access) (d : Inputs e u p)
    (book : Archive e (fun i => (p i).n) g ls)
    (addr : Computes u (fun i => List.ofFn (x i))) (ms : I → Prefix) :
    Outputs e mode g ls (fun i => (p i).circuit.plan.query (ms i) (x i)) := by
  have current := (cell mode d book addr 2).append
    ((cell mode d book addr 1).append (cell mode d book addr 0))
  have shifted := translations mode d book addr 1
  refine ((paths mode d book addr).append (current.append shifted)).congr fun i => ?_
  simp only [Fri.Plan.query,Circuit.plan,Circuit.ask,List.map_cons,List.map_ofFn]
  rfl

theorem requests (mode : Cost.Access) (d : Inputs e u p)
    (book : Archive e (fun i => (p i).n) g ls) (ms : I → Prefix)
    {reply : I → Bits} (bits : Computes u reply) :
    Outputs e mode g ls (fun i => (p i).circuit.plan.requests (ms i) (reply i)) := by
  refine Outputs.byIndex d.shape.params d.samples _ ?_
  intro J a w f j link q key idx
  have addr := Checker.draw (n := fun i => (p (f i)).n) (d.shape.height.pull key) (bits.pull key) j idx
  have input : Inputs a w (fun i => p (f i)) :=
    ⟨d.shape.pull link q key,d.label.pull link,d.places.pull link key⟩
  exact query mode input (book.pull link) addr (fun i => (ms (f i)).drop ((p (f i)).h+1))

end Uxn.ZK.Proof.Universal.Issue
