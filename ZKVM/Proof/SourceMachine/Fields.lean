import ZKVM.Proof.SourceMachine.List

/-! Parsers for the specification's primitive fields. The same byte
parser can preserve the original byte string or emit framed records. -/
namespace Uxn.ZK.Proof.Compiler.Parses
open Routine Compute Uxn.ZK.Proof.Stream
variable {A I : Type} {f g l r : A → Bits} {e : Source I} {x : I → A} {s : I → Bits}

theorem congr (h : Parses f g) (left : ∀ x, f x = l x) (right : ∀ x, g x = r x) : Parses l r :=
  (funext left : f = l) ▸ (funext right : g = r) ▸ h

theorem after (h : Parses f g) (s : Bits) : Parses f (fun x => g x ++ s) :=
  (h.seq (emit A s)).congr (fun _ => List.append_nil _) (fun _ => rfl)

theorem fixed (n : Nat) (f : A → Bits) (len : ∀ x, (f x).length = n) : Parses f f := by
  refine ⟨Routine.field (fun b => [b]) n,6,fun x => ?_⟩
  have eq := readField (fun b => [b]) (f x)
  have id (l : Bits) : l.flatMap (fun b => [b]) = l := by
    induction l with
    | nil => rfl
    | cons _ _ ih => rw [List.flatMap_cons,ih]; rfl
  rw [id,len] at eq
  exact ⟨3*n+2*n+1,by rw [len]; omega,eq⟩

private theorem framed_eq (x : Bits) : x.flatMap (fun b => [true,b]) ++ [false] = frame x := by
  induction x with
  | nil => rfl
  | cons b x ih => simp only [List.flatMap_cons,List.append_assoc,ih]; rfl

theorem framed (n : Nat) (f : A → Bits) (len : ∀ x, (f x).length = n) :
    Parses f (fun x => frame (f x)) := by
  have h : Parses f (fun x => (f x).flatMap fun b => [true,b]) := by
    refine ⟨Routine.field (fun b => [true,b]) n,9,fun x => ?_⟩
    have eq := readField (fun b => [true,b]) (f x)
    rw [len] at eq
    refine ⟨_,?_,eq⟩
    simp only [List.length_flatMap,List.map_const',List.sum_replicate_nat,len,
      List.length_cons,List.length_nil]
    omega
  exact (h.after [false]).congr (fun _ => rfl) (fun _ => framed_eq _)

theorem nat : Parses (fun n : Nat => Code.bits n) (fun n => Code.bits n) := by
  have h := (emit Unit []).copyList.pull (fun n => List.replicate n ())
  have eq (n : Nat) : Code.listBits (fun _ => []) (List.replicate n ()) = Code.bits n := by
    simp [Code.listBits]
  exact h.congr eq eq

theorem split (h : Parses f g) (data : Stream.Produces e (fun i => f (x i) ++ s i)) :
    Stream.Produces e (fun i => pair (g (x i)) (s i)) := by
  obtain ⟨p,a,run⟩ := h
  choose t cost part using fun i => run (x i)
  have bound := Fits.left (Poly.const a) (data.fits.add (Fits.const 1))
  have fit : Fits e.toClock t := bound.mono fun i => by
    have c := cost i
    simp only [List.length_append,Nat.mul_add] at c ⊢
    omega
  have size : Fits e.toClock (fun i => (g (x i)).length) := bound.mono fun i => by
    have c := cost i
    simp only [List.length_append,Nat.mul_add] at c ⊢
    omega
  refine data.apply p.splitAtEnd ?_ (fun i => (part i).split _)
  with_reducible
    repeat' first | assumption | apply Fits.const | apply Fits.add | apply Fits.left (Poly.const _)

theorem read (h : Parses f g) (data : Stream.Produces e (fun i => f (x i))) :
    Stream.Produces e (fun i => g (x i)) :=
  (h.split (s := fun _ => []) (data.congr fun _ => (List.append_nil _).symm)).first

end Uxn.ZK.Proof.Compiler.Parses
