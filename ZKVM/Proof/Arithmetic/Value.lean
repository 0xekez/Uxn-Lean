import ZKVM.Proof.Arithmetic.Blocks
import ZKVM.Proof.Arithmetic.Basis

/-! Polynomial-time operations on the bit representation of a field. -/
namespace Uxn.ZK.Proof.Arithmetic
open Proximity Compute
variable {I J : Type} {e : Env I} {d : Env J} {f : I → Binary}
  {x y : (i : I) → (f i).K} {a : J → I}

abbrev Value (e : Env I) (f : I → Binary) (x : (i : I) → (f i).K) :=
  Computes e (fun i => (f i).write (x i))

abbrev Width (e : Env I) (f : I → Binary) := Count e (fun i => (f i).width)

theorem Width.pull (h : Width e f) (access : Access e d a) :
    Width d (fun j => f (a j)) := Count.pull h access

namespace Value

theorem pull (h : Value e f x) (access : Access e d a) :
    Value d (fun j => f (a j)) (fun j => x (a j)) := Computes.pull (f := a) h access

theorem eq (h : Value e f x) (same : ∀ i, x i = y i) : Value e f y :=
  (funext same : x = y) ▸ h

theorem width (h : Value e f x) : Width e f :=
  h.length.congr fun _ => by simp [Binary.write_length]

theorem coord (h : Value e f x) (k : (i : I) → Fin (f i).width)
    (idx : Count e (fun i => (k i).val)) :
    Bit e (fun i => (f i).encode.symm (x i) (k i)) :=
  Computes.lookup (v := fun i => (f i).encode.symm (x i)) h k idx

theorem bits (w : Width e f)
    (each : ∀ {J : Type} {d : Env J} (a : J → I) (j : (u : J) → Fin (f (a u)).width),
      Access e d a → Count d (fun u => (j u).val) →
        Bit d (fun u => (f (a u)).encode.symm (x (a u)) (j u))) :
    Value e f x := Compute.ofFn w (fun i => (f i).encode.symm (x i)) each

theorem zero (w : Width e f) : Value e f (fun _ => 0) := by
  apply bits w
  intro J d a j _ _
  simp only [zero_bits]
  exact Bit.const d false

theorem add (h : Value e f x) (k : Value e f y) :
    Value e f (fun i => x i + y i) := by
  apply bits h.width
  intro J d a j access idx
  simp only [add_bits,xorBits]
  exact ((h.pull access).coord j idx).binary ((k.pull access).coord j idx) xor

theorem select {b : I → Bool} (c : Bit e b) (h : Value e f x) (k : Value e f y) :
    Value e f (fun i => if b i then x i else y i) :=
  (c.ite h k).congr fun i => by dsimp only; cases b i <;> rfl

theorem basis (w : Width e f) (j : (i : I) → Fin (f i).width)
    (idx : Count e (fun i => (j i).val)) :
    Value e f (fun i => unit (f i) (j i)) := by
  apply bits w
  intro J d a t access it
  simp only [unit,Equiv.symm_apply_apply]
  exact (idx.pull access).eq it

theorem read (w : Width e f) {s : I → Bits} (h : Computes e s) :
    Value e f (fun i => (f i).read (s i)) := by
  apply bits w
  intro J d a t access it
  simp only [Binary.read,Equiv.symm_apply_apply]
  exact (h.pull access).atBit it

end Value
end Uxn.ZK.Proof.Arithmetic
