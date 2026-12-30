import ZKVM.Proof.Compiler.Effect

/-!
Stack routines can be placed on any permutation of the three
physical stacks. They leave the oracle unchanged and pay for
all the random bits skipped while moving data.
-/
namespace Uxn.ZK.Proof.Compiler
open Uxn.ZK.Proof.Cost

abbrev Placement := Equiv.Perm Cost.Stack

namespace Store

def pack (s : Cost.Stack → Bits) : Store := ⟨s .io,s .key,s .work⟩

@[simp] theorem read_pack (s : Cost.Stack → Bits) : (pack s).read = s := by
  funext i
  cases i <;> rfl

theorem ext {x y : Store} (eq : x.read = y.read) : x = y :=
  congrArg pack eq

def place (s : Store) (π : Placement) := pack (s.read ∘ π.symm)

@[simp] theorem place_id (s : Store) : s.place (Equiv.refl _) = s := rfl

theorem place_place (s : Store) (π τ : Placement) :
    (s.place π).place τ = s.place (π.trans τ) := by
  simp only [place,read_pack]
  rfl

theorem placed (s : Store) (π : Placement) (e : Edits) :
    (s.place π).change (e ∘ π.symm) = (s.change e).place π := by
  apply ext
  simp only [place,read_pack,changed]
  rfl

theorem peek (s : Store) (π : Placement) :
    (s.place π).tops ∘ π = s.tops := by
  funext i
  simp [place,tops]

end Store

def Routine (A : Type) := Placement → Block A

namespace Routine
variable {A B : Type} {p : Routine A} {s t u : Store} {n m : Nat} {a : A} {b : B}

def Acts (p : Routine A) (s : Store) (n : Nat) (a : A) (t : Store) :=
  ∀ (π : Placement) mode r g, (p π).Runs mode ⟨s.place π,r,g⟩ n a ⟨t.place π,advance n r,g⟩

def run (p : Routine A) := p (Equiv.refl _)

theorem Acts.runs (h : p.Acts s n a t) (mode : Access) (r : Coins) (g : Oracle) :
    p.run.Runs mode ⟨s,r,g⟩ n a ⟨t,advance n r,g⟩ :=
  h (Equiv.refl _) mode r g

def move (f : Heads → A × Edits) : Routine A := fun π =>
  Block.move fun tops _ =>
    let (a,e) := f (tops ∘ π)
    (a,e ∘ π.symm)

theorem moved (f : Heads → A × Edits) (s : Store) :
    (move f).Acts s 1 (f s.tops).1 (s.change (f s.tops).2) := by
  intro π mode r g
  have h := Block.moved mode (s.place π) r g
    (fun tops _ => ((f (tops ∘ π)).1,(f (tops ∘ π)).2 ∘ π.symm))
  simp only [Store.peek,Store.placed] at h
  exact h

def onStacks (p : Routine A) (τ : Placement) : Routine A :=
  fun π => p (τ.trans π)

theorem Acts.onStacks (h : p.Acts s n a t) (τ : Placement) :
    (p.onStacks τ).Acts (s.place τ) n a (t.place τ) := by
  intro π mode r g
  rw [Store.place_place,Store.place_place]
  exact h _ _ _ _

def map (p : Routine A) (f : A → B) : Routine B := fun π => (p π).map f

theorem Acts.map (h : p.Acts s n a t) (f : A → B) :
    (p.map f).Acts s n (f a) t := fun π mode r g => (h π mode r g).map f

def bind [Finite A] (p : Routine A) (q : A → Routine B) : Routine B :=
  fun π => (p π).bind (fun x => q x π)

theorem Acts.bind [Finite A] {q : A → Routine B} (h : p.Acts s n a t)
    (k : (q a).Acts t m b u) : (p.bind q).Acts s (n+m) b u := by
  intro π mode r g
  rw [advance_add]
  exact (h π mode r g).bind (k π mode _ g)

def seq (p : Routine Unit) (q : Routine B) : Routine B := p.bind fun _ => q

theorem Acts.seq {p : Routine Unit} {q : Routine B} (h : p.Acts s n () t)
    (k : q.Acts t m b u) : (p.seq q).Acts s (n+m) b u :=
  h.bind (q := fun _ => q) k

def loop [Finite A] (body : A → Routine (A ⊕ B)) (a : A) : Routine B :=
  fun π => Block.loop (fun x => body x π) a

variable [Finite A] {body : A → Routine (A ⊕ B)}

theorem Acts.stop (h : (body a).Acts s n (.inr b) t) : (loop body a).Acts s n b t :=
  fun π mode r g => Block.Runs.stop (body := fun x => body x π) (h π mode r g)

theorem Acts.again {x : A} (h : (body a).Acts s n (.inl x) t)
    (k : (loop body x).Acts t m b u) : (loop body a).Acts s (n+m) b u := by
  intro π mode r g
  rw [advance_add]
  exact Block.Runs.again (body := fun y => body y π) (h π mode r g) (k π mode _ g)

end Routine
end Uxn.ZK.Proof.Compiler
