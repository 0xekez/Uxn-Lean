import ZKVM.Proof.Board.Recover

/-! Transport a column bank and its cache to a new source. -/
namespace Uxn.ZK.Proof.Cosets
open Compute Uxn.ZK.Proof.Stream Proximity Arithmetic Constraint
open Uxn.ZK.Proof.Additive

variable {I J : Type} {e : Source I} {a : Source J} {u : Env I} {z : Env J}
  {n b h k : I → Nat}

abbrev base (n b h : I → Nat) := fun i => field (n i) (b i) (h i+1)

def Bank (e : Source I) (u : Env I) {n b h k : I → Nat}
    (v : (i : I) → Fin (k i) → RowTable (n i) (b i) (h i)) :=
  ∀ ⦃J : Type⦄ ⦃a : Source J⦄ ⦃z : Env J⦄ (f : J → I) (j : (x : J) → Fin (k (f x))),
    Link e a f → Params a z → Access u z f → Count z (fun x => (j x).val) →
    Batch.Stored a (fun x => base n b h (f x)) (fun x => v (f x) (j x))

def Cache (e : Source I) (u : Env I) {n b h k : I → Nat}
    (v : (i : I) → Fin (k i) → Additive.Column (n i) (b i) (h i)) :=
  ∀ ⦃J : Type⦄ ⦃a : Source J⦄ ⦃z : Env J⦄ (f : J → I) (j : (x : J) → Fin (k (f x))),
    Link e a f → Params a z → Access u z f → Count z (fun x => (j x).val) → ∀ t : Label,
    Batch.Stored a (fun x => base n b h (f x))
      (fun x => v (f x) (j x) (label (n (f x)) (b (f x)) (h (f x)) t))

variable {v : (i : I) → Fin (k i) → RowTable (n i) (b i) (h i)}
  {c : (i : I) → Fin (k i) → Additive.Column (n i) (b i) (h i)}

theorem Bank.pull (p : Bank e u v) {f : J → I} (l : Link e a f) (access : Access u z f) :
    Bank a z (fun j => v (f j)) := by
  intro K y r g j link sub keys idx
  exact p _ j (l.trans link) sub (access.trans keys) idx

theorem Cache.pull (p : Cache e u c) {f : J → I} (l : Link e a f) (access : Access u z f) :
    Cache a z (fun j => c (f j)) := by
  intro K y r g j link sub keys idx
  exact p _ j (l.trans link) sub (access.trans keys) idx

end Uxn.ZK.Proof.Cosets
