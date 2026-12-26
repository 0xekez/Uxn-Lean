import ZKVM.Proof.Universal.Privacy.Salt
import ZKVM.Proof.Uniform.Rare
import ZKVM.Proof.Uniform.Tags

/-!
The observer sees a transcript together with the post-prover oracle.
It may make adaptive reads and use all previous chooser history. To
bound guesses for leaf i we run it with that salt zeroed. The resulting
query list is independent of the original salt, and equals the actual
list whenever the leaf was hidden from the comparison view.
-/
namespace Uxn.ZK.Proof.Universal.Privacy
open Geometry Proximity
open Uniform (Lens Rare Tapes tape)
open Uxn.ZK.Proof.View (Watch suffix Agree)

variable {n c h k l s m u v : Nat}

theorem guess_unseen {X I Y : Type} [Fintype X] [Fintype I]
    (p : I → Lens X (VectorBits n)) (see : X → Y) (guesses : Y → List Bits)
    (size : ∀ y, (guesses y).length ≤ m) :
    Rare n (Fintype.card I * m) (fun x => ∃ i,
      see ((p i).put x (fun _ => false)) = see x ∧
      List.ofFn ((p i).get x) ∈ guesses (see x)) := by
  let tries (i : I) (x : X) := guesses (see ((p i).put x (fun _ => false)))
  have one (i : I) := Rare.guess (p i) (tries i) (fun _ => size _)
    (fun x a => by simp only [tries,Lens.put_put])
  apply (Rare.any (fun i x => List.ofFn ((p i).get x) ∈ tries i x) one).cover
  rintro x ⟨i,eq,hit⟩
  exact ⟨i,by simpa only [tries,eq] using hit⟩

abbrev Output := Protocol.Transcript × Oracle

variable (cap : Circuit.tapeLength n c h k l s ≤ v) (w : Watch m)
    (visible : Tapes u v → Output) (closed : Tapes u v → Leaf h → Prop)

def Hidden (x : Tapes u v) (i : Leaf h) (a : VectorBits (3*n)) :=
  visible (x.1,(salt cap i).put x.2 a) = visible x

def Missed (x : Tapes u v) :=
  ∀ i, closed x i → ∀ key ∈ w.keys (visible x),
    suffix (3*n) (RO.frameOf key) ≠
      (Circuit.random n c h k l s (tape x.2)).salt i.1 i.2

include cap in
theorem observer (stable : ∀ x i, closed x i → Hidden cap visible x i (fun _ => false)) :
    Rare (3*n) (3*2^(h+4)*m) (fun x => ¬ Missed (n := n) (c := c) (k := k) (l := l) (s := s)
      w visible closed x) := by
  let guesses (out : Output) := (w.keys out).map (suffix (3*n) ∘ RO.frameOf)
  have size (out) : (guesses out).length ≤ m := by
    simp only [guesses,List.length_map]
    exact w.size _
  have small := guess_unseen (fun i => (salt cap i).second (VectorBits u)) visible guesses size
  rw [show Fintype.card (Leaf h) = 3*2^(h+4) by
    rw [Fintype.card_prod,Fintype.card_fin]; exact congrArg (3*·) (Cube.card_bits _)] at small
  apply small.cover
  intro x bad
  unfold Missed at bad
  push Not at bad
  obtain ⟨i,hidden,key,mem,eq⟩ := bad
  exact ⟨i,stable x i hidden,List.mem_map.mpr ⟨key,mem,eq⟩⟩

end Uxn.ZK.Proof.Universal.Privacy
