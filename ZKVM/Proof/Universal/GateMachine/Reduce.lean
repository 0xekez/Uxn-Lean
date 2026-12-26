import ZKVM.Proof.Universal.GateMachine.Core

/-! Polynomial-length symbol lists. Fold from the last position
so that composition uses exactly Horner's recurrence. -/
namespace Uxn.ZK.Proof.Domain.Known
open Arithmetic Proximity Compute Universal
variable {I : Type} {u : Env I} {f : I → Binary} {xs : (i : I) → List (f i).K}
    {q : (i : I) → (f i).K}

theorem none (u : Env I) (f : I → Binary) : Known u f (fun _ => []) :=
  ⟨Count.const _ 0,Computes.const _ []⟩

theorem reduce (v : Known u f xs) (w : Width u f) (z : Value u f q)
    (op : (i : I) → (f i).K → (f i).K → (f i).K)
    (act : ∀ {J : Type} {d : Env J} (a : J → I) (x y : (i : J) → (f (a i)).K),
      Compute.Access u d a → Value d (fun i => f (a i)) x → Value d (fun i => f (a i)) y →
      Value d (fun i => f (a i)) (fun i => op (a i) (x i) (y i))) :
    Value u f (fun i => (xs i).foldr (op i) (q i)) := by
  let val := fun i t => ((xs i).drop ((xs i).length-t)).foldr (op i) (q i)
  let state := fun i t => (f i).write (val i t)
  have work : Computes u (fun i => state i (xs i).length) := by
    refine v.count.iterate state (z.congr fun _ => by simp [state,val])
      ⟨_,w.bound,fun _ _ _ => (Binary.write_length ..).le⟩ ?_
    intro J d a t g idx le prev
    have pos (i : J) : (xs (a i)).length-(t i+1) < (xs (a i)).length := by
      have := le i
      omega
    have next := (v.pull g).get (w.pull g) (fun i => ⟨_,pos i⟩) ((v.count.pull g).sub idx.succ)
    refine (act a _ (fun i => val (a i) (t i)) g next prev).eq ?_
    intro i
    simp only [val]
    rw [List.drop_eq_getElem_cons (pos i),List.foldr_cons,
      show (xs (a i)).length-(t i+1)+1 = (xs (a i)).length-t i from by have := le i; omega]
    rfl
  exact work.congr fun _ => by simp [state,val]

theorem multiply (v : Known u f xs) (r : Ready u f) :
    Value u f (fun i => (xs i).prod) := by
  simp only [List.prod_eq_foldr]
  exact v.reduce r.width r.one _ (fun _ _ _ a x y => (r.pull a).mul x y)

theorem horner (v : Known u f xs) (r : Ready u f) (z : Value u f q) :
    Value u f (fun i => Universal.fold (q i) (xs i)) := by
  have hv := v.reduce r.width r.zero (fun i x y => x + q i * y)
    (fun _ _ _ a x y => x.add ((r.pull a).mul (z.pull a) y))
  refine hv.eq fun i => ?_
  induction xs i with
  | nil => rfl
  | cons x xs ih => rw [Universal.fold,List.foldr_cons,ih]

theorem scale (v : Known u f xs) (r : Ready u f) (z : Value u f q) :
    Known u f (fun i => (xs i).map (q i * ·)) := by
  refine make r.width (v.count.congr fun _ => by simp) ?_
  intro J d a j g idx
  have data := (v.pull g).get (r.pull g).width
    (fun i => ⟨(j i).val,by simpa using (j i).isLt⟩) idx
  exact ((r.pull g).mul (z.pull g) data).eq fun _ => by simp

theorem cases {b : I → Bool} (p : Bit u b)
    (yes : Known (u.on fun i => b i = true) (fun i => f i.val) (fun i => xs i.val))
    (no : Known (u.on fun i => b i = false) (fun i => f i.val) (fun i => xs i.val)) :
    Known u f xs := ⟨p.cases yes.count no.count,p.cases yes.data no.data⟩

end Uxn.ZK.Proof.Domain.Known
