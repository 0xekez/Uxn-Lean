import ZKVM.Proof.Compute.Vector

/-!
A pass can read a long input and pay a polynomial cost per entry.
The factor for the length of the input may be used only once.
-/
namespace Uxn.ZK.Proof.Stream
open Compute
variable {I J : Type}

structure Clock (I : Type) where
  scale : I → Nat
  span : I → Nat
  positive : ∀ i, 0 < span i

def Clock.map (c : Clock I) (a : J → I) : Clock J :=
  ⟨fun j => c.scale (a j),fun j => c.span (a j),fun j => c.positive (a j)⟩

def Fits (c : Clock I) (f : I → Nat) :=
  ∃ p, Poly c.scale p ∧ ∀ i, f i ≤ c.span i * p i

namespace Fits
variable {c : Clock I} {d : Clock J} {f g : I → Nat}

theorem mono (u : Fits c f) (le : ∀ i, g i ≤ f i) : Fits c g := by
  obtain ⟨p,h,k⟩ := u
  exact ⟨p,h,fun i => (le i).trans (k i)⟩

theorem small (u : Poly c.scale f) : Fits c f :=
  ⟨_,u,fun i => Nat.le_mul_of_pos_left _ (c.positive i)⟩

theorem span (c : Clock I) : Fits c c.span :=
  ⟨_,Poly.const 1,fun i => by rw [Nat.mul_one]⟩

theorem const (a : Nat) : Fits c (fun _ => a) := small (Poly.const a)

theorem add (u : Fits c f) (v : Fits c g) : Fits c (fun i => f i+g i) := by
  obtain ⟨p,h,k⟩ := u
  obtain ⟨q,a,b⟩ := v
  exact ⟨_,h.add a,fun i => by rw [Nat.mul_add]; exact Nat.add_le_add (k i) (b i)⟩

theorem mul (u : Fits c f) (v : Poly c.scale g) : Fits c (fun i => f i*g i) := by
  obtain ⟨p,h,k⟩ := u
  exact ⟨_,h.mul v,fun i => by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (k i)⟩

theorem left (u : Poly c.scale f) (v : Fits c g) : Fits c (fun i => f i*g i) :=
  (v.mul u).mono fun _ => (Nat.mul_comm ..).le

theorem map (u : Fits c f) (a : J → I) : Fits (c.map a) (fun j => f (a j)) := by
  obtain ⟨p,h,k⟩ := u
  exact ⟨_,h.map a,fun j => k (a j)⟩

theorem comp (u : Fits c f) (a : J → I)
    (s : Poly d.scale (fun j => c.scale (a j))) (w : Fits d (fun j => c.span (a j))) :
    Fits d (fun j => f (a j)) := by
  obtain ⟨p,h,k⟩ := u
  exact (w.mul (h.comp a s)).mono fun j => k (a j)

theorem degree (u : Fits c f) : ∃ d, ∀ i, f i ≤ c.span i * (c.scale i + 2)^d := by
  obtain ⟨p,⟨d,h⟩,k⟩ := u
  exact ⟨d,fun i => (k i).trans (Nat.mul_le_mul_left _ (h i))⟩

end Fits

structure Source (I : Type) extends Clock I where
  data : I → Bits
  fits : Fits toClock (fun i => (data i).length)

def Source.map (e : Source I) (a : J → I) : Source J :=
  ⟨e.toClock.map a,fun j => e.data (a j),e.fits.map a⟩

def Source.on (e : Source I) (p : I → Prop) := e.map (fun i : Subtype p => i.val)

end Uxn.ZK.Proof.Stream
