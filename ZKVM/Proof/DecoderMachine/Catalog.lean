import ZKVM.Proof.DecoderMachine.Scalar

/-! A polynomial length list with uniform indexed access. -/
namespace Uxn.ZK.Proof.Decoding
open Compiler Compute Uxn.ZK.Proof.Stream

def listView {A : Type} (f : A → Bits) (xs : List A) := pair (unary xs.length) (pack xs f)

structure Catalog {I A : Type} (u : Env I) (f : A → Bits) (xs : I → List A) : Prop where
  length : Count u (fun i => (xs i).length)
  read : ∀ ⦃J : Type⦄ ⦃z : Env J⦄ (g : J → I) (j : (x : J) → Fin (xs (g x)).length),
    Access u z g → Count z (fun x => (j x).val) → Computes z (fun x => f ((xs (g x)).get (j x)))

variable {I J A B : Type} {u : Env I} {z : Env J}
    {f : A → Bits} {xs : I → List A}

theorem gather {n : I → Nat} {v : (i : I) → Fin (n i) → Bits} (num : Count u n)
    (each : ∀ {J : Type} {z : Env J} (g : J → I) (j : (x : J) → Fin (n (g x))),
      Access u z g → Count z (fun x => (j x).val) → Computes z (fun x => v (g x) (j x))) :
    Computes u (fun i => blocks (v i)) :=
  (Compute.gather num v each).congr fun _ => by rw [blocks,List.ofFn_eq_map,List.flatMap_def]

namespace Catalog

theorem pull (a : Catalog u f xs) {l : J → I} (h : Access u z l) :
    Catalog z f (fun j => xs (l j)) :=
  ⟨a.length.pull h,fun _ _ g j access idx => a.read (l ∘ g) j (h.trans access) idx⟩

theorem atIndex (a : Catalog u f xs) (j : (i : I) → Fin (xs i).length)
    (idx : Count u (fun i => (j i).val)) :
    Computes u (fun i => f ((xs i).get (j i))) := a.read id j (Access.id _) idx

theorem ofView (h : Computes u (fun i => listView f (xs i))) : Catalog u f xs := by
  refine ⟨h.first,?_⟩
  intro K v g j l idx
  refine Stream.Produces.local ?_
  exact Stream.Produces.get (xs := fun k => xs (g k)) (enc := fun _ => f)
    ((single_params v).get (h.second.pull l)) j ((single_params v).counter idx)

theorem concat (a : Catalog u f xs) (g : A → Bits)
    (each : ∀ {J : Type} {v : Env J} (l : J → I) (j : (k : J) → Fin (xs (l k)).length),
      Access u v l → Computes v (fun k => f ((xs (l k)).get (j k))) →
      Computes v (fun k => g ((xs (l k)).get (j k)))) :
    Computes u (fun i => (xs i).flatMap g) := by
  refine (Decoding.gather (v := fun i j => g ((xs i).get j)) a.length
    (fun l j h t => each l j h (a.read l j h t))).congr ?_
  intro i
  rw [blocks,show (fun j => g ((xs i).get j)) = g ∘ (xs i).get by rfl,
    ← List.map_ofFn,List.ofFn_get,List.flatMap_def]

theorem view (a : Catalog u f xs) : Computes u (fun i => listView f (xs i)) :=
  a.length.pair (a.concat (fun x => frame (f x)) (fun _ _ _ h => framed h))

end Catalog
end Uxn.ZK.Proof.Decoding
