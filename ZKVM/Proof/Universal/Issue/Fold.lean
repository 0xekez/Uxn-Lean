import ZKVM.Proof.Universal.Issue.Commit

/-! Each scalar round pairs successive entries of one column and
interpolates at the challenge. Only a single bit per address changes
between siblings. -/
namespace Uxn.ZK.Proof.Universal.Issue
open Compute Uxn.ZK.Proof.Stream Protocol Proximity Geometry Arithmetic

variable {I : Type} {e : Source I} {u : Env I} {p : I → Job} {j : I → Nat}

theorem column (d : Inputs e u p) {x : (i : I) → State (p i) (j i)} (idx : Counter e j)
    (input : Stream.Produces e (fun i => (x i).bits)) :
    Batch.Column e (fun i => (p i).f) (fun i => (x i).w) :=
  ⟨idx.add (Counter.const _ 3),
    ⟨_,d.shape.params.size d.shape.ready.width.bound,fun _ _ => (Binary.write_length ..).le⟩,
    input.second⟩

theorem reduce (d : Inputs e u p) (idx : Count u j) (le : ∀ i, j i < (p i).h+1)
    {v : (i : I) → Fri.Point (j i+1) → (p i).f.K} {r : I → Bits}
    (w : Batch.Column e (fun i => (p i).f) v) (reply : Computes u r) :
    Batch.Column e (fun i => (p i).f) (fun i => Fri.buffer
      ((Checker.projection (p i).c (le i)).reduce (v i) (Fri.read (p i).f (r i)))) := by
  simp only [Fri.buffer_eq]
  have pair := Folding.adjacent (pick := fun i => (Checker.projection (p i).c (le i)).slot)
    (fun i => Checker.slot (p i).c (le i)) w
  refine pair.map d.shape.params ?_
  intro J a g x access addr data
  have z := Value.read d.shape.ready.width reply
  exact Checker.interpolate (d.shape.capacity.pull access) (d.shape.height.pull access)
    (idx.pull access) (fun i => le (g i)) addr data.first data.second (z.pull access)

theorem layerId (x : (i : I) → State (p i) (j i)) (d : Inputs e u p) (idx : Counter e j) :
    Counter e (fun i => (x i).ls.length) := by
  have eq : (fun i => (x i).ls.length) = fun i => (p i).h + 4 - j i := by
    funext i
    have := (x i).count
    omega
  rw [eq]
  exact (d.shape.params.counter d.shape.dim).sub idx

theorem empty (tag : I → Bits) (input : Stream.Produces e tag) :
    Stream.Produces e (fun i => Serial.compact (tag i) []) :=
  input.compact (Stream.Produces.const _ []) (Poly.const 0)

theorem fold (x : (i : I) → State (p i) (j i+1)) (mode : Cost.Access) (d : Inputs e u p)
    (idx : Counter e j) (input : Stream.Produces e (fun i => (x i).bits)) :
    Calls e mode (fun i => (x i).g) (fun i => (x i).next.bits) (fun i => (x i).next.g) := by
  have w := column (x := x) d idx.succ input
  have p₀ : Prepared e (fun i => (p i).label) (fun i => (x i).ls) (fun i => (x i).draft) :=
    ⟨layerId x d idx.succ,w,Stream.Produces.const _ [],d.shape.params.counter d.fold,
      empty _ d.label,input.first⟩
  have width := d.shape.params.counter d.shape.security
  have small : Poly e.scale (fun i =>
      (send (p i).n (x i).ls (x i).draft (x i).g).1.reply.length) :=
    (width.add (((Counter.const _ 2).mul width).add p₀.extra)).poly.mono
      (fun i => (Rounds.reply_length (p i).n (x i).ls (x i).draft (x i).g).le)
  simp only [State.next,State.sent,State.bits]
  refine (p₀.commit mode (fun i => (x i).g) width).map ?_
  intro J a f link result
  obtain ⟨_,r₁,key₁,k⟩ := (d.shape.params.pull link).more (idx.pull link)
  obtain ⟨_,r₂,key₂,bits⟩ := r₁.extend result.first (small.comp f link.scale)
  have r := (d.pull link).change r₂ (key₁.trans key₂)
  have next := reduce r (k.pull key₂) (fun i => (x (f i)).le) (w.pull link) bits
  exact result.second.pair next.data

end Uxn.ZK.Proof.Universal.Issue
