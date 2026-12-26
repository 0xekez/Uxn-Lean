import ZKVM.Proof.Universal.Privacy.Endpoints
import ZKVM.Proof.Uniform.Exchange

/-!
Freshness for each private tree, conditioned on arbitrary chooser
history. The node digests in that tree occupy a consecutive interval
of the remaining oracle tape. The salt coordinates are independent.
-/
namespace Uxn.ZK.Proof.Universal.Privacy
open Geometry Proximity
open Uniform (Lens Tapes Rare oracle tape distinct coordinates unchanged)
open Uxn.ZK.Proof.View (guesses endings guesses_length endings_length)
open Uxn.ZK.Proof.Additive.Entropy (digit digit_lt digit_inj)

def coinsNeeded (n c h k l s : Nat) :=
  Circuit.tapeLength n c h k l s + mixBits n c h (k+l) s

structure Room (n c h k l s a b : Nat) : Prop where
  first : extent n c h (k+l) s ≤ a
  second : coinsNeeded n c h k l s ≤ b

variable {n c h k l s a b start : Nat}

namespace Room
variable (room : Room n c h k l s a b)
include room

theorem full : Circuit.tapeLength n c h k l s ≤ b :=
  (Nat.le_add_right ..).trans room.second

theorem masks : maskBits c h (k+l) s ≤ b := (Nat.le_add_right ..).trans room.full

theorem third : thirdAt n c h + cost n h ≤ a := (Nat.le_add_right ..).trans room.first

theorem aux : secondAt n c h + cost n h ≤ a :=
  ((Nat.le_add_right ..).trans (Nat.le_add_right ..)).trans room.third

theorem base : 0 + cost n h ≤ a :=
  ((Nat.le_add_right ..).trans (Nat.le_add_right ..)).trans room.aux

end Room

def nodeBit (n start : Nat) (i : Nodes h) (p : Fin (3*n)) :=
  start + digit i.val (3*n) p

variable (limit : start + cost n h ≤ a)

include limit in
theorem bound (i : Nodes h) (p : Fin (3*n)) : nodeBit n start i p < a :=
  (Nat.add_lt_add_left (digit_lt i.isLt p) _).trans_le limit

noncomputable def node (i : Nodes h) : Lens (VectorBits a) (VectorBits (3*n)) :=
  coordinates (nodeBit n start i) (fun _ _ eq => (digit_inj (Nat.add_left_cancel eq)).2)
    (bound limit i)

theorem independent (i j : Nodes h) (ne : i ≠ j) (x : VectorBits a) (z : VectorBits (3*n)) :
    (node limit j).get ((node limit i).put x z) = (node limit j).get x := by
  funext p
  exact unchanged _ _ (bound limit i) x z (j := nodeBit n start j p)
    fun _ eq => ne (Fin.ext (digit_inj (Nat.add_left_cancel eq)).1)

def freshFee (h len : Nat) :=
  let z := RO.Merkle.nodeCount (h+4)
  z*(2*len+z) + 2^(h+4)*(len+2^(h+4))

variable (room : Room n c h k l s a b) (t : RO.History)

include limit room in
theorem fresh (extra : Nat) (label : Bits) (id : Fin 3) :
    Rare (3*n) (freshFee h t.length) (fun x : Tapes a b =>
      ¬ Fresh n h t (round n h start extra label (tape x.1) none)
        ((Circuit.random n c h k l s (tape x.2)).salt id)) := by
  have tags := distinct (fun i => (node limit i).first (VectorBits b)) (guesses n t)
    (fun i j ne x z => independent limit i j ne x.1 z)
  have salts := distinct (fun i => (salt room.full (id,i)).second (VectorBits a)) (endings n t)
    (fun i j ne x z => salt_others room.full (id,i) (id,j)
      (fun eq => ne (congrArg Prod.snd eq)) x.2 z)
  rw [guesses_length,show Fintype.card (Nodes h) = RO.Merkle.nodeCount (h+4)
      from Fintype.card_fin _] at tags
  rw [endings_length,show Fintype.card (Point h) = 2^(h+4) from Cube.card_bits _] at salts
  apply (tags.union salts).cover
  intro x bad
  by_contra no
  have both := not_or.mp no
  exact bad ⟨not_not.mp both.1,not_not.mp both.2⟩

include room in
theorem ready (label : Bits) :
    Rare (3*n) (3*freshFee h t.length) (fun x : Tapes a b =>
      ¬ Ready n t (setup n c h (k+l) s label (oracle t x) none)
        (Circuit.random n c h k l s (tape x.2)).salt) := by
  have first := fresh room.base room t (scalarExtra n c h) label 0
  have aux := fresh room.aux room t (scalarExtra n c h) [] 1
  have proof := fresh room.third room t (mixExtra n c h (k+l) s) [] 2
  apply ((first.union aux).union proof).weaken (by omega) |>.cover
  intro x bad
  by_contra no
  have a := not_or.mp no
  have b := not_or.mp a.1
  exact bad ⟨not_not.mp b.1,not_not.mp b.2,not_not.mp a.2,fun _ _ => List.length_ofFn⟩

end Uxn.ZK.Proof.Universal.Privacy
