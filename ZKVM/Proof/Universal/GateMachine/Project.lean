import ZKVM.Proof.Universal.GateMachine.Reduce

/-! A selector is a product of at most h factors. At the j-th
projection the first symbol is the eliminated axis and the last
is the image of the point being tested. -/
namespace Uxn.ZK.Proof.Universal.GateMachine
open Proximity Compute Arithmetic Uxn.ZK.Proof.Domain
open private project reversed from ZKVM.Proof.Universal.Adjacent.Select

private def factor (f : Binary) (k : Nat) (xs : List f.K) :=
  if xs.length-2 < k then 1-xs.getLastD 0/xs.headD 0 else 1

private theorem factors {f : Binary} {h : Nat} (s : Cube f h) (k : Nat) (x : f.K) :
    project s k x =
      (List.ofFn (fun j : Fin h => factor f k ((cut f)^[j.val] (axes s ++ [x])))).prod := by
  induction h generalizing x with
  | zero => simp [project]
  | succ h ih =>
    rw [project,List.ofFn_succ,List.prod_cons,ih]
    congr 1
    · simp only [factor,Fin.val_zero,Function.iterate_zero_apply,List.getLastD_concat]
      simp [axes_cons]
    apply congrArg List.prod
    apply congrArg List.ofFn
    funext i
    rw [Fin.val_succ,Function.iterate_succ_apply,axes_drop,axes_cons]
    simp [cut]

variable {I : Type} {u : Env I} {f : I → Binary} {h k : I → Nat}
    {s : (i : I) → Cube (f i) (h i)} {z x : (i : I) → (f i).K}

private theorem term {xs : (i : I) → List (f i).K} (r : Ready u f)
    (v : Known u f xs) (pos : ∀ i, 0 < (xs i).length) (n : Count u k) :
    Value u f (fun i => factor (f i) (k i) (xs i)) := by
  have den := v.head r.width pos
  have num : Value u f (fun i => (xs i).getLastD 0) := by
    refine (v.get r.width (fun i => ⟨(xs i).length-1,by have := pos i; omega⟩) v.count.pred).eq ?_
    intro i
    have h : (xs i).length-1 < (xs i).length := by have := pos i; omega
    have eq (l : List (f i).K) : l.getLastD 0 = l.getLast?.getD 0 := by cases l <;> rfl
    rw [eq,List.getLast?_eq_getElem?,List.getElem?_eq_getElem h]
    rfl
  exact (Value.select (v.count.pred.pred.lt n) (r.one.sub (r.div num den)) r.one).eq
    fun _ => by simp [factor,Nat.sub_sub]

theorem projectValue (r : Ready u f) (v : Space u f s) (n : Count u k)
    (a : Value u f x) : Value u f (fun i => project (s i) (k i) (x i)) := by
  simp only [factors]
  refine Known.multiply (Known.ofFn r.width v.dim _ ?_) r
  intro J d g j b idx
  have rows := (Known.append v (Known.singleton a)).pull b
  have slice := rows.many (r.pull b) idx (fun i => by
    simp only [List.length_append,axes_length,List.length_cons,List.length_nil]
    exact (j i).isLt.le.trans (Nat.le_succ _))
  refine term (r.pull b) slice ?_ (n.pull b)
  intro i
  rw [many_length,List.length_append,axes_length,List.length_cons,List.length_nil]
  have := (j i).isLt
  omega

theorem reverse (w : Width u f) (v : Space u f s) :
    Space u f (fun i => reversed (s i)) := by
  refine Known.ofFn w v.dim (fun i j => (reversed (s i)).point (axis j)) ?_
  intro J d g j b idx
  refine (v.pull b).point (w.pull b) (x := fun i => axis (j i) ∘ Fin.rev) ?_
  refine Compute.ofFn (v.dim.pull b) _ ?_
  intro L z m l a p
  exact ((idx.pull a).eq (((v.dim.pull b).pull a).sub p.succ)).congr fun _ =>
    by simp [axis,Fin.val_rev]

theorem selector (r : Ready u f) (v : Space u f s) (o : Value u f z) (n : Count u k)
    {target : (i : I) → VectorBits (h i)} (y : Computes u (fun i => List.ofFn (target i)))
    (a : Value u f x) :
    Value u f (fun i => Adjacent.prefixValue (s i) (z i) (k i) (target i) (x i)) :=
  projectValue r (reverse r.width v) n (a.sub ((v.point r.width y).add o))

end Uxn.ZK.Proof.Universal.GateMachine
