import ZKVM.Proof.FixedMachine.Walk

/-! Read a bounded field from a large stream into a local register. -/
namespace Uxn.ZK.Proof.Register
open Compute Uxn.ZK.Proof.Stream
variable {A B I : Type} {e : Source I} {u : Env I} {x : I → A} {y : I → B}

theorem size (r : Register A) (x : I → A) :
    Poly e.scale (fun i => (r.put (x i)).length) :=
  (Poly.const r.width).mono fun _ => r.short _

theorem extend (r : Register A) (p : Params e u)
    (a : Stream.Produces e (fun i => r.put (x i))) :
    ∃ v, Params e v ∧ Access u v id ∧ Fixed v x := by
  obtain ⟨v,q,l,h⟩ := p.extend a (r.size x)
  exact ⟨v,q,l,Fixed.get r h⟩

theorem compute (r : Register A) (a : Stream.Produces e (fun i => r.put (x i)))
    (f : A → Bits) : Stream.Produces e (fun i => f (x i)) :=
  a.localize (r.size x) ((Fixed.get r (Computes.data _)).compute f)

theorem combine (r : Register A) (t : Register B)
    (a : Stream.Produces e (fun i => r.put (x i)))
    (b : Stream.Produces e (fun i => t.put (y i)))
    (f : A → B → Bits) : Stream.Produces e (fun i => f (x i) (y i)) :=
  (r.pair t).compute (x := fun i => (x i,y i)) (a.pair b) (fun z => f z.1 z.2)

theorem flat (r : Register A) {xs : I → List A}
    (a : Stream.Produces e (fun i => pack (xs i) r.put)) (f : A → Bits) :
    Stream.Produces e (fun i => (xs i).flatMap f) := by
  refine Stream.Produces.emit (Params.empty e) a
    ⟨_,Poly.const r.width,fun _ _ _ => r.short _⟩ ?_
  intro J z g b _ _ entry
  exact (Fixed.get r entry).compute f

end Uxn.ZK.Proof.Register
