import ZKVM.Proof.Compute.Loop

/-!
Carry the original input alongside polynomial-size loop state.
A subcomputation can use any input value computed earlier, provided
the original scale stays polynomial in its new scale.
-/
namespace Uxn.ZK.Proof.Compute
open Compiler

variable {I J K : Type} {e : Env I} {d : Env J} {c : Env K} {f : J → I} {g : K → J}

structure Access (e : Env I) (d : Env J) (f : J → I) : Prop where
  read : Computes d (fun j => e.data (f j))
  scale : Poly d.scale (fun j => e.scale (f j))

theorem Computes.pull {x : I → Bits} (h : Computes e x) (a : Access e d f) :
    Computes d (fun j => x (f j)) := h.comp f a.read a.scale

theorem Access.id (e : Env I) : Access e e fun i => i := ⟨Computes.data e,Poly.base⟩

theorem Access.map (e : Env I) (f : J → I) : Access e (e.map f) f :=
  ⟨Computes.data _,Poly.base⟩

theorem Access.trans (a : Access e d f) (b : Access d c g) : Access e c (fun k => f (g k)) :=
  ⟨a.read.pull b,a.scale.comp g b.scale⟩

theorem Access.on (a : Access e d f) (p : J → Prop) :
    Access e (d.on p) (fun j => f j.val) := a.trans (.map _ _)

variable {n : I → Nat} {state : I → Nat → Bits} {out : I → Bits}

/-- The state has polynomial size uniformly across a run. -/
def Short (e : Env I) (n : I → Nat) (state : I → Nat → Bits) :=
  ∃ t, Poly e.scale t ∧ ∀ i j, j ≤ n i → (state i j).length ≤ t i

def Next (n : I → Nat) (state : I → Nat → Bits) (out : I → Bits) (i : I) (j : Nat) :=
  if j < n i then true :: state i (j+1) else false :: out i

theorem carry (count : Poly e.scale n) (start : Computes e (fun i => state i 0))
    (size : Short e n state)
    (step : ∀ {J : Type} {d : Env J} (f : J → I) (t : J → Nat), Access e d f →
      (∀ j, t j ≤ n (f j)) → Computes d (fun j => state (f j) (t j)) →
      Computes d (fun j => Next n state out (f j) (t j))) :
    Computes e out := by
  let packed := fun i j => pair (e.data i) (state i j)
  have fit : Poly (fun a : Round n => e.scale a.index)
      (fun a => (packed a.index a.pos).length) := by
    obtain ⟨t,p,bound⟩ := size
    refine (((Poly.const 2).mul e.small).add (Poly.const 1) |>.add p).map Round.index |>.mono ?_
    intro a
    rw [show packed _ _ = pair (e.data a.index) (state a.index a.pos) from rfl,pair_length]
    exact Nat.add_le_add_left (bound _ _ a.le) _
  let r := rounds e n packed fit
  have both : Computes r (fun a => pair (e.data a.index) (state a.index a.pos)) := Computes.data r
  have origin : Access e r Round.index := ⟨both.first,Poly.base⟩
  have next := step Round.index Round.pos origin (fun a => a.le) both.second
  have bit := next.head (fun b => b.getD false)
  refine loop (state := packed) count ((Computes.data e).pair start) fit ?_
  apply bit.cases
  · exact (((Computes.data e).pull (origin.on _)).pair (next.tail.on _)).cons true
      |>.congr fun a => by
        have h := a.property
        dsimp only [Next] at h
        change true :: pair _ (Next n state out _ _).tail = transition _ _ _ _
        unfold Next transition packed
        split
        · rfl
        · next he => rw [if_neg he] at h; cases h
  · refine ((next.tail.on _).cons false).congr fun a => ?_
    have h := a.property
    dsimp only [Next] at h
    change false :: (Next n state out _ _).tail = transition _ _ _ _
    unfold Next transition
    split
    · next he => rw [if_pos he] at h; cases h
    · rfl

end Uxn.ZK.Proof.Compute
