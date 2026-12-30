import ZKVM.Proof.Compiler.Block
import Mathlib.Data.Finite.Sum

/-!
Sequence and iterate blocks by rewiring edges. Branch selection
and loop re-entry have no hidden tick or random-bit cost.
-/
namespace Uxn.ZK.Proof.Compiler.Block
open Uxn.ZK.Proof.Cost
variable {A B : Type} {mode : Access} {c d e : Config} {n m : Nat} {a : A} {b : B}

section Map
variable (p : Block A) (f : A → B)

def map : Block B where
  State := p.State
  finite := p.finite
  entry := p.entry
  step s t x := (p.step s t x).map (Sum.map id f)

theorem Runs.map {p : Block A} (x : p.Runs mode c n a d) (f : A → B) :
    (p.map f).Runs mode c n (f a) d :=
  Walk.map (p := p) (q := p.map f) (fun i => i) (Sum.map id f) (fun _ => rfl)
    (fun _ _ _ => rfl) x

end Map

section Bind
variable [Finite A] (p : Block A) (q : A → Block B)

private abbrev Chain := p.State ⊕ (Σ i, (q i).State)

private def left : p.State ⊕ A → Chain p q ⊕ B
  | .inl i => .inl (.inl i)
  | .inr i => .inl (.inr ⟨i,(q i).entry⟩)

private def right (i : A) : (q i).State ⊕ B → Chain p q ⊕ B
  | .inl s => .inl (.inr ⟨i,s⟩)
  | .inr z => .inr z

def bind : Block B where
  State := Chain p q
  finite := inferInstance
  entry := .inl p.entry
  step s t x :=
    match s with
    | .inl i => (p.step i t x).map (left p q)
    | .inr ⟨i,j⟩ => ((q i).step j t x).map (right p q i)

theorem Runs.bind {p : Block A} {q : A → Block B}
    (x : p.Runs mode c n a d) (y : (q a).Runs mode d m b e) :
    (p.bind q).Runs mode c (n+m) b e :=
  (Walk.map (q := p.bind q) (fun i => Sum.inl i) (left p q)
    (fun _ => rfl) (fun _ _ _ => rfl) x).append
    (Walk.map (q := p.bind q) (fun j => Sum.inr ⟨a,j⟩) (right p q a)
      (fun _ => rfl) (fun _ _ _ => rfl) y)

end Bind

def seq (p : Block Unit) (q : Block B) := p.bind fun _ => q

theorem Runs.seq {p : Block Unit} {q : Block B}
    (x : p.Runs mode c n () d) (y : q.Runs mode d m b e) :
    (p.seq q).Runs mode c (n+m) b e :=
  x.bind (q := fun _ => q) y

section Loop
variable [Finite A] (body : A → Block (A ⊕ B))

private abbrev States := Σ a, (body a).State

private def jump (a : A) : (body a).State ⊕ (A ⊕ B) → States body ⊕ B
  | .inl i => .inl ⟨a,i⟩
  | .inr (.inl x) => .inl ⟨x,(body x).entry⟩
  | .inr (.inr y) => .inr y

def loop (a : A) : Block B where
  State := States body
  finite := inferInstance
  entry := ⟨a,(body a).entry⟩
  step s t x := ((body s.1).step s.2 t x).map (jump body s.1)

variable {body}

theorem Runs.stop (x : (body a).Runs mode c n (.inr b) d) :
    (loop body a).Runs mode c n b d :=
  Walk.map (q := loop body a) (fun i => ⟨a,i⟩) (jump body a)
    (fun _ => rfl) (fun _ _ _ => rfl) x

theorem Runs.again {u : A} (x : (body a).Runs mode c n (.inl u) d)
    (y : (loop body u).Runs mode d m b e) : (loop body a).Runs mode c (n+m) b e :=
  (Walk.map (q := loop body a) (fun i => ⟨a,i⟩) (jump body a)
    (fun _ => rfl) (fun _ _ _ => rfl) x).append
    (Walk.map (p := loop body u) (q := loop body a) (fun i => i) (fun i => i)
      (fun _ => rfl) (by
        intro s t x
        change ((loop body u).step s t x) = Action.map id ((loop body u).step s t x)
        cases (loop body u).step s t x <;> rfl) y)

end Loop
end Uxn.ZK.Proof.Compiler.Block
