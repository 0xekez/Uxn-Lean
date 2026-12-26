import ZKVM.Proof.DrawMachine.Gather

/-!
Under a frame the same generator uses a longer code for each token.
The depth of nested frames in the tape layout is a fixed constant.
-/
namespace Uxn.ZK.Proof.Drawing
open Compute Compiler Uxn.ZK.Proof.Stream

structure Alphabet where
  token : Option Bool → Bits
  width : Nat
  length : ∀ x, (token x).length = width

namespace Alphabet
variable (a : Alphabet)

def inside : Alphabet where
  token x := a.token (some true) ++ a.token x
  width := a.width+a.width
  length _ := by simp only [List.length_append,a.length]

theorem protected_code (p : Plan) :
    (protect p).flatMap a.token = p.flatMap a.inside.token ++ a.token (some false) := by
  simp [protect,mark,List.flatMap_assoc,inside]

variable {I : Type} {u : Env I} {n : I → Nat}

theorem random_code (size : Count u n) :
    Computes u (fun i => (random (n i)).flatMap a.token) := by
  have h := build (f := fun i (_ : Fin (n i)) => a.token none) size
    (Poly.const a.width) (fun _ _ => a.length none) (fun _ _ _ _ => Computes.const _ _)
  exact h.congr fun _ => by simp [random,blocks,List.flatMap_def,List.map_replicate]

theorem literal_code {v : (i : I) → Fin (n i) → Bool}
    (addr : Computes u (fun i => List.ofFn (v i))) :
    Computes u (fun i => (literal (List.ofFn (v i))).flatMap a.token) := by
  have size : Count u n := by simpa using addr.length
  simp only [literal,List.flatMap_def,List.map_ofFn,Function.comp_def]
  refine build size (Poly.const a.width) (fun _ _ => a.length _) ?_
  intro J z f j access idx
  have bit := (addr.pull access).lookup j idx
  refine (bit.ite (Computes.const _ (a.token (some true)))
    (Computes.const _ (a.token (some false)))).congr fun x => ?_
  cases v (f x) (j x) <;> rfl

theorem table_code {e : Source I} {d : I → Nat}
    (dim : Counter e d) (rows : Fits e.toClock (fun i => 2^d i)) (width : Counter e n) :
    Stream.Produces e (fun i => (table (d i) (n i)).flatMap a.token) := by
  obtain ⟨u,params,len⟩ := width.params
  simp only [table,List.flatMap_assoc]
  refine (Batch.Table.empty dim rows).emit params ?_
  intro J z f x access addr _
  simp only [protected_code,tuple,List.flatMap_append]
  exact ((((a.inside.inside.literal_code addr).append (Computes.const _ _)).append
    (a.inside.random_code (len.pull access))).append (Computes.const _ _))

end Alphabet

variable {I : Type} {e : Source I} {p q : I → Plan} {n : I → Nat}

def Generate (e : Source I) (p : I → Plan) :=
  ∀ a : Alphabet, Stream.Produces e (fun i => (p i).flatMap a.token)

namespace Generate

theorem written (gen : Generate e p) : Written e p :=
  gen ⟨fun x => [x.isSome,x.getD false],2,fun _ => rfl⟩

theorem pair (left : Generate e p) (right : Generate e q) :
    Generate e (fun i => tuple (p i) (q i)) := by
  intro a
  simp only [tuple,List.flatMap_append,Alphabet.protected_code]
  exact ((left a.inside).append (Stream.Produces.const _ _)).append (right a)

theorem bits (size : Counter e n) : Generate e (fun i => random (n i)) := by
  obtain ⟨_,params,h⟩ := size.params
  exact fun a => params.get (a.random_code h)

theorem many (num : Counter e n) (v : (i : I) → Fin (n i) → Plan)
    (each : ∀ {J : Type} {a : Source J} (f : J → I) (j : (x : J) → Fin (n (f x))),
      Link e a f → Counter a (fun x => (j x).val) → Generate a (fun x => v (f x) (j x))) :
    Generate e (fun i => Drawing.many (v i)) := by
  intro a
  simp only [Drawing.many,List.flatMap_assoc]
  refine Stream.Produces.gather num _ ?_
  intro J z f j link idx
  simp only [Alphabet.protected_code]
  exact (each f j link idx a.inside).append (Stream.Produces.const _ _)

end Generate
end Uxn.ZK.Proof.Drawing
