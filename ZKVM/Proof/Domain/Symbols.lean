import ZKVM.Proof.Arithmetic.Compare

/-!
A polynomial-size list of field symbols on the bit machine. The
length and data may be computed separately, which is useful for
the varying dimensions of the additive domains.
-/
namespace Uxn.ZK.Proof.Domain
open Arithmetic Proximity Compute

def symbols (f : Binary) (x : List f.K) := x.flatMap f.write

theorem as_blocks (f : Binary) (x : List f.K) :
    symbols f x = blocks (fun i : Fin x.length => f.write (x.get i)) := by
  unfold blocks symbols
  rw [show (fun i => f.write (x.get i)) = f.write ∘ x.get from rfl,
    ← List.map_ofFn,List.ofFn_get,List.flatMap_def]

theorem length (f : Binary) (x : List f.K) : (symbols f x).length = x.length*f.width := by
  rw [as_blocks]
  exact blocks_length fun _ => f.write_length _

variable {I J : Type} {e : Env I} {d : Env J} {f : I → Binary}
  {x y : (i : I) → List (f i).K}

structure Known (e : Env I) (f : I → Binary) (x : (i : I) → List (f i).K) : Prop where
  count : Count e (fun i => (x i).length)
  data : Computes e (fun i => symbols (f i) (x i))

namespace Known

theorem pull (v : Known e f x) {a : J → I} (g : Access e d a) :
    Known d (fun j => f (a j)) (fun j => x (a j)) :=
  ⟨v.count.pull g,v.data.pull g⟩

theorem eq (v : Known e f x) (same : ∀ i, x i = y i) : Known e f y :=
  (funext same : x = y) ▸ v

theorem make (w : Width e f) (n : Count e (fun i => (x i).length))
    (entry : ∀ {J : Type} {d : Env J} (a : J → I) (j : (u : J) → Fin (x (a u)).length),
      Access e d a → Count d (fun u => (j u).val) →
      Value d (fun u => f (a u)) (fun u => (x (a u)).get (j u))) :
    Known e f x := by
  refine ⟨n,?_⟩
  simp only [as_blocks]
  exact Compute.build n w.bound (fun i _ => (f i).write_length _) entry

theorem get (v : Known e f x) (w : Width e f) (j : (i : I) → Fin (x i).length)
    (index : Count e (fun i => (j i).val)) :
    Value e f (fun i => (x i).get (j i)) := by
  have data := v.data
  simp only [as_blocks] at data
  exact data.block w (fun i _ => (f i).write_length _) j index

theorem singleton {a : (i : I) → (f i).K} (v : Value e f a) :
    Known e f (fun i => [a i]) :=
  ⟨Count.const _ 1,v.congr fun _ => by simp [symbols]⟩

theorem only {a : (i : I) → (f i).K} (v : Known e f (fun i => [a i])) : Value e f a :=
  v.data.congr fun _ => by simp [symbols]

theorem append (v : Known e f x) (w : Known e f y) :
    Known e f (fun i => x i ++ y i) :=
  ⟨(v.count.add w.count).congr fun _ => by simp,
   (v.data.append w.data).congr fun _ => by simp [symbols]⟩

theorem tail (v : Known e f x) (w : Width e f) :
    Known e f (fun i => (x i).tail) := by
  refine ⟨v.count.pred.congr (fun _ => by simp), (v.data.drop w).congr ?_⟩
  intro i
  change (symbols (f i) (x i)).drop (f i).width = symbols (f i) (x i).tail
  cases x i with
  | nil => simp [symbols]
  | cons a z =>
    rw [symbols,List.flatMap_cons,← (f i).write_length a,List.drop_left]
    rfl

end Known
end Uxn.ZK.Proof.Domain
