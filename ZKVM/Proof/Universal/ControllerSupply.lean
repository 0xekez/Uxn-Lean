import ZKVM.Proof.Universal.ControllerMachine
import ZKVM.Proof.Universal.Cpu.PageStream
import ZKVM.Proof.Duration.Fields

/-! Expand one pair of short words per actual tick to the full
power-of-two table. Inactive prefix pages hold the first state,
and exhausted suffix pages hold the absorbing stopped state. -/
namespace Uxn.ZK.Proof.Universal.Controller.Compact
open Cpu.PageUnit Compute Arithmetic AdjacentAir Geometry Compiler
open Uxn.ZK.Proof.Stream
variable {h : Nat} {x : PublicInput} {ts : List Sample} {y : PublicOutput}

def pageWord (x : PublicInput) (t : Frame) :=
  pair (record x t false) (record x t true)

def firstWord (x : PublicInput) (ts : List Sample) :=
  record x (Film x ts)[0]? false

def holdWord (x : PublicInput) (ts : List Sample) :=
  pair (firstWord x ts) (firstWord x ts)

def live (x : PublicInput) (ts : List Sample) :=
  (Film x ts).map (fun t => pageWord x (some t))

def padded (h : Nat) (x : PublicInput) (ts : List Sample) :=
  List.replicate (2^(h-4)-x.steps) (holdWord x ts) ++ live x ts

theorem page_width (x : PublicInput) (t : Frame) : (pageWord x t).length = 1576 := by
  simp only [pageWord,pair_length,record_width]

theorem hold_width (x : PublicInput) (ts : List Sample) : (holdWord x ts).length = 1576 := by
  simp only [holdWord,firstWord,pair_length,record_width]

theorem room (height : bootClockBits x ≤ h) : x.steps ≤ 2^(h-4) := by
  rw [← page_count (tall height)]
  have := Padding.capacity height
  omega

theorem padded_size (height : bootClockBits x ≤ h)
    (path : Console.Path x.args x.steps (Console.initial x) false ts y) :
    (padded h x ts).length ≤ 2^(h-4) := by
  simp only [padded,live,List.length_append,List.length_replicate,List.length_map]
  have := room height
  have := Film.bound path
  omega

theorem padded_width (w : Bits) (hw : w ∈ padded h x ts) : w.length = 1576 := by
  rcases List.mem_append.mp hw with hw|hw
  · exact (List.mem_replicate.mp hw).2.symm ▸ hold_width x ts
  · obtain ⟨t,_,rfl⟩ := List.mem_map.mp hw
    exact page_width ..

def pagePair (x : PublicInput) (ts : List Sample) (i : Fin (2^h)) :=
  pair (record x (frameAt x ts h i.val) false)
    (record x (frameAt x ts h i.val) (decide (Padding.base x h ≤ i.val)))

theorem lookup (height : bootClockBits x ≤ h) (i : Fin (2^h)) :
    ((padded h x ts)[i.val/16]?).getD (pageWord x none) = pagePair x ts i := by
  have a := aligned height
  rw [page_count (tall height)] at a
  unfold padded
  by_cases lo : i.val < Padding.base x h
  · have lt : i.val/16 < (List.replicate (2^(h-4)-x.steps) (holdWord x ts)).length := by
      rw [List.length_replicate]; omega
    rw [List.getElem?_append_left lt,List.getElem?_eq_getElem lt,List.getElem_replicate]
    simp only [pagePair,decide_eq_false (Nat.not_le.mpr lo),frameAt,
      Nat.sub_eq_zero_of_le lo.le,Nat.zero_div]
    rfl
  · have hi : Padding.base x h ≤ i.val := by omega
    rw [List.getElem?_append_right (by rw [List.length_replicate]; omega),List.length_replicate,
      show i.val/16 - (2^(h-4)-x.steps) = (i.val - Padding.base x h)/16 by omega,
      pagePair,decide_eq_true hi,frameAt,live,List.getElem?_map]
    cases (Film x ts)[(i.val-Padding.base x h)/16]? <;> rfl

theorem suffixPair (height : bootClockBits x ≤ h) (a : Proximity.VectorBits (h-4))
    (s : Proximity.VectorBits 4) :
    Batch.pad (h-4) (padded h x ts) (pageWord x none) a =
      pagePair x ts (Adjacent.index (merge (tall height) (a,s))) := by
  let j := Adjacent.index (merge (tall height) (a,s))
  have num : Additive.Entropy.number a = (Adjacent.index a).val := by
    calc
      _ = Additive.Entropy.number (Adjacent.row (h-4) (Adjacent.index a)) :=
        congrArg Additive.Entropy.number (Adjacent.row_index _).symm
      _ = _ := Routing.number_bits (Adjacent.index a).isLt
  have hi : j.val/16 = (Adjacent.index a).val := congrArg Fin.val (merge_page (tall height) a s)
  rw [Batch.pad,num,← hi]
  exact lookup height j

end Uxn.ZK.Proof.Universal.Controller.Compact
