import ZKVM.Proof.Butterfly.Local

/-! A column represented by a stream of indexed field elements. -/
namespace Uxn.ZK.Proof.Batch
open Proximity Compute Arithmetic Uxn.ZK.Proof.Stream
variable {I J : Type} {e : Source I} {a : Source J} {u : Env I}
  {f : I → Binary} {d : I → Nat} {v w : (i : I) → VectorBits (d i) → (f i).K}

def Column (e : Source I) (f : I → Binary) {d : I → Nat}
    (v : (i : I) → VectorBits (d i) → (f i).K) :=
  Table e (fun i x => (f i).write (v i x))

namespace Column

theorem pull (p : Column e f v) {g : J → I} (l : Link e a g) :
    Column a (fun j => f (g j)) (fun j => v (g j)) := Table.pull p l

theorem eq (p : Column e f v) (same : ∀ i, v i = w i) : Column e f w :=
  (funext same : v = w) ▸ p

theorem map (p : Column e f v) (params : Params e u)
    (step : ∀ {J : Type} {a : Env J} (g : J → I) (x : (j : J) → VectorBits (d (g j))),
      Access u a g → Computes a (fun j => List.ofFn (x j)) →
      Value a (fun j => f (g j)) (fun j => v (g j) (x j)) →
      Value a (fun j => f (g j)) (fun j => w (g j) (x j))) : Column e f w :=
  Table.map p params step

theorem combine {z : (i : I) → VectorBits (d i) → (f i).K}
    (p : Column e f v) (q : Column e f w) (params : Params e u)
    (step : ∀ {J : Type} {a : Env J} (g : J → I) (x : (j : J) → VectorBits (d (g j))),
      Access u a g → Computes a (fun j => List.ofFn (x j)) →
      Value a (fun j => f (g j)) (fun j => v (g j) (x j)) →
      Value a (fun j => f (g j)) (fun j => w (g j) (x j)) →
      Value a (fun j => f (g j)) (fun j => z (g j) (x j))) : Column e f z :=
  (Table.zip p q).map params fun g x access addr both => step g x access addr both.first both.second

theorem shift (p : Column e f v) (params : Params e u)
    {mask : (i : I) → VectorBits (d i)} (known : Computes u (fun i => List.ofFn (mask i))) :
    Column e f (fun i x => v i (xorBits x (mask i))) :=
  Table.shift p params known

theorem iterate {n : I → Nat} (params : Params e u) (width : Width u f) (num : Count u n)
    (v : (i : I) → Nat → VectorBits (d i) → (f i).K) (start : Column e f (fun i => v i 0))
    (step : ∀ {J : Type} {a : Source J} {z : Env J} (g : J → I) (t : J → Nat),
      Link e a g → Params a z → Access u z g → Count z t → (∀ j, t j < n (g j)) →
      Column a (fun j => f (g j)) (fun j => v (g j) (t j)) →
      Column a (fun j => f (g j)) (fun j => v (g j) (t j+1))) :
    Column e f (fun i => v i (n i)) := by
  refine Table.iterate (params.counter num) (fun i t x => (f i).write (v i t x))
    start ⟨_,params.size width.bound,fun i _ _ _ => ((f i).write_length _).le⟩ ?_
  intro J a g t l idx lt prev
  obtain ⟨z,sub,access,k⟩ := (params.pull l).extend idx.read (by simpa using idx.poly)
  exact step g t l sub ((Access.map u g).trans access) k lt prev

end Column
end Uxn.ZK.Proof.Batch
