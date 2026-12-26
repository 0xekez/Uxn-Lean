import ZKVM.Proof.Universal.GateMachine.Layout

/-! Streaming scalar reductions over arbitrarily long lists.
Only the current item and accumulator need a small representation. -/
namespace Uxn.ZK.Proof.Universal.GateMachine
open Compiler Compute Arithmetic Proximity Uxn.ZK.Proof.Stream
variable {I : Type} {e : Source I} {u : Env I} {f : I → Binary}
    {A : I → Type} {xs : (i : I) → List (A i)} {enc : (i : I) → A i → Bits}

theorem scan (q : Params e u) (data : Stream.Produces e (fun i => pack (xs i) (enc i)))
    (small : Narrow e.toClock xs enc) (s : I → Nat → Bits)
    (len : Small e.toClock (fun i => (xs i).length) s) (zero : Computes u (fun i => s i 0))
    (step : ∀ {J : Type} {a : Env J} (g : J → I) (j : (i : J) → Fin (xs (g i)).length),
      Compute.Access u a g → Computes a (fun i => s (g i) (j i).val) →
      Computes a (fun i => enc (g i) ((xs (g i)).get (j i))) →
      Computes a (fun i => s (g i) ((j i).val+1))) :
    Stream.Produces e (fun i => s i (xs i).length) := by
  let row := fun i j => enc i ((xs i).get j)
  have input : Stream.Produces e (fun i => records (List.ofFn (row i))) := by
    refine data.congr fun i => ?_
    rw [show row i = enc i ∘ (xs i).get from rfl,← List.map_ofFn,List.ofFn_get]
    simp only [pack,records,List.flatMap_map]
  have size : PerRow e.toClock (fun i => (xs i).length) (fun i j => (row i j).length) := by
    obtain ⟨_,poly,le⟩ := small
    exact (poly.map Sigma.fst).mono fun _ => le _ _ (List.get_mem ..)
  have work : Stream.Produces e (fun i =>
      pair (blocks (fun _ : Fin (xs i).length => [])) (s i (xs i).length)) := by
    refine Stream.Produces.pass q.data q.scale (q.get zero) input data.rows len size ?_
    intro J a g j access h d
    exact (Computes.const _ []).pair (step g j access h d)
  exact work.second

theorem aggregate (q : Params e u) (data : Stream.Produces e (fun i => pack (xs i) (enc i)))
    (small : Narrow e.toClock xs enc) {z : (i : I) → (f i).K} (start : Value u f z)
    (op : (i : I) → (f i).K → A i → (f i).K)
    (step : ∀ {J : Type} {a : Env J} (g : J → I) (j : (i : J) → A (g i))
      (acc : (i : J) → (f (g i)).K), Compute.Access u a g → Value a (f ∘ g) acc →
      Computes a (fun i => enc (g i) (j i)) → Value a (f ∘ g) (fun i => op (g i) (acc i) (j i))) :
    Stream.Produces e (fun i => (f i).write ((xs i).foldl (op i) (z i))) := by
  let acc := fun i j => ((xs i).take j).foldl (op i) (z i)
  let s := fun i j => (f i).write (acc i j)
  have len : Small e.toClock (fun i => (xs i).length) s :=
    ⟨_,q.size start.width.bound,fun _ _ _ => (Binary.write_length ..).le⟩
  have out : Stream.Produces e (fun i => s i (xs i).length) := by
    refine scan q data small s len start ?_
    intro J a g j access prev byte
    refine (step g (fun i => (xs (g i)).get (j i)) (fun i => acc (g i) (j i).val)
      access prev byte).congr ?_
    intro i
    simp only [s,acc,List.take_succ_eq_append_getElem (j i).isLt,List.foldl_append,
      List.foldl_cons,List.foldl_nil,Function.comp_apply,List.get_eq_getElem]
  exact out.congr fun _ => by simp [s,acc]

end Uxn.ZK.Proof.Universal.GateMachine
