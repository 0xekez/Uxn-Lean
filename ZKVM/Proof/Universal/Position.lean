import ZKVM.Proof.Universal.Transition
import ZKVM.Proof.Universal.ControllerGates

namespace Uxn.ZK.Proof.Universal.Controller
open Cpu Cpu.Air Cpu.PageUnit Cpu.SlotRouter AdjacentAir

open Slots
variable {x : PublicInput} {h : Nat}

def enabled (x : PublicInput) (i : Fin (2^h)) : Bool :=
  decide (Padding.base x h ≤ i.val ∧ (Slots.slot i).val = 15)

def tick (x : PublicInput) (i : Fin (2^h)) : Nat :=
  (i.val - Padding.base x h) / 16

def startAt (x : PublicInput) (h n : Nat) := Padding.base x h + 16*n

theorem tall (height : bootClockBits x ≤ h) : 4 ≤ h := by
  have a := Padding.capacity height
  have b : 0 < x.steps := Nat.two_pow_pos _
  by_contra! lt
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (show h ≤ 3 by omega)
  omega

theorem aligned (height : bootClockBits x ≤ h) :
    Padding.base x h = 16*(2^h/16-x.steps) := by
  have := Padding.capacity height
  have := Slots.size (tall height)
  unfold Padding.base
  omega

def pageAt (height : bootClockBits x ≤ h) (n : Fin x.steps) : Page h :=
  ⟨2^h/16-x.steps+n.val,by have := Padding.capacity height; omega⟩

theorem at_slot (height : bootClockBits x ≤ h) (n : Fin x.steps) (j : Fin 16) :
    BootSlots.index height n j = position (pageAt height n) j := by
  apply Fin.ext
  simp only [BootSlots.index,position,pageAt,aligned height]
  omega

theorem enabled_at (height : bootClockBits x ≤ h) (n : Fin x.steps) (j : Fin 16) :
    enabled x (BootSlots.index height n j) = decide (j.val = 15) := by
  have ge : Padding.base x h ≤ (BootSlots.index height n j).val := Nat.le_add_right _ _
  simp only [enabled,ge,true_and]
  rw [at_slot,slot_position]

theorem tick_at (height : bootClockBits x ≤ h) (n : Fin x.steps) (j : Fin 16) :
    tick x (BootSlots.index height n j) = n.val := by
  simp only [tick,BootSlots.index]
  omega

theorem end_at (height : bootClockBits x ≤ h) : startAt x h x.steps = 2^h := by
  have := Padding.capacity height
  unfold startAt Padding.base
  omega

theorem tick_limit (height : bootClockBits x ≤ h) (i : Fin (2^h)) : tick x i < x.steps := by
  have := Padding.capacity height
  have : 0 < x.steps := Nat.two_pow_pos _
  unfold tick Padding.base
  omega

theorem in_suffix (height : bootClockBits x ≤ h) {i : Fin (2^h)}
    (le : Padding.base x h ≤ i.val) :
    i = BootSlots.index height ⟨tick x i,tick_limit height i⟩ (Slots.slot i) := by
  apply Fin.ext
  have := aligned height
  simp only [BootSlots.index,tick,Slots.slot]
  omega

theorem tick_next (height : bootClockBits x ≤ h) (i j : Fin (2^h)) (adj : i.val+1 = j.val) :
    tick x j = tick x i + (if enabled x i then 1 else 0) := by
  have := aligned height
  unfold tick enabled Slots.slot
  simp only [decide_eq_true_eq]
  split <;> omega

theorem tick_last (height : bootClockBits x ≤ h) (i : Fin (2^h)) (last : i.val+1 = 2^h) :
    tick x i+1 = x.steps ∧ enabled x i = true := by
  have := Padding.capacity height
  have := Slots.size (tall height)
  have : 0 < x.steps := Nat.two_pow_pos _
  constructor
  · unfold tick Padding.base
    omega
  · apply decide_eq_true
    simp only [Slots.slot,Padding.base]
    omega

def scatter {α : Type} (x : PublicInput) (h : Nat) (g : Nat → Option α)
    (i : Fin (2^h)) := if enabled x i then g (tick x i) else none

theorem scatter_at {α : Type} (height : bootClockBits x ≤ h) (g : Nat → Option α)
    (n : Fin x.steps) :
    scatter x h g (BootSlots.index height n 15) = g n.val := by
  simp [scatter,enabled_at,tick_at]


variable {α : Type}

theorem ofFn_filter (n : Nat) (f : Nat → Option α) :
    (List.ofFn (fun i : Fin n => f i.val)).filterMap id = (List.range n).filterMap f := by
  have eq : (List.ofFn (fun i : Fin n => f i.val)) = (List.range n).map f := by
    apply List.ext_getElem <;> simp
  rw [eq,List.filterMap_map]
  rfl

theorem scatter_order (height : bootClockBits x ≤ h) (f : Nat → Option α) :
    (List.ofFn (scatter x h f)).filterMap id = (List.range x.steps).filterMap f := by
  let seq (i : Nat) :=
    if Padding.base x h ≤ i ∧ i % 16 = 15 then f ((i-Padding.base x h)/16) else none
  have same : scatter x h f = fun i => seq i.val := by
    funext i
    simp only [scatter,enabled,tick,Slots.slot,seq]
    apply if_congr _ rfl rfl
    exact decide_eq_true_iff
  have prefixEq (m : Nat) : (List.range m).filterMap seq =
      (List.range ((m-Padding.base x h)/16)).filterMap f := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ,List.filterMap_append,ih]
      have := aligned height
      by_cases mark : Padding.base x h ≤ m ∧ m%16 = 15
      · have eq : (m+1-Padding.base x h)/16 = (m-Padding.base x h)/16+1 := by omega
        rw [eq,List.range_succ,List.filterMap_append]
        simp only [List.filterMap_cons,seq,if_pos mark,List.filterMap_nil]
      · have eq : (m+1-Padding.base x h)/16 = (m-Padding.base x h)/16 := by omega
        simp [eq,seq,mark]
  rw [same,ofFn_filter,prefixEq]
  have := Padding.capacity height
  rw [show (2^h-Padding.base x h)/16 = x.steps by unfold Padding.base; omega]

theorem ordered {β : Type} (xs : List β) (f : β → Option α) {t : Nat} (le : xs.length ≤ t) :
    (List.range t).filterMap (fun i => xs[i]?.bind f) = xs.filterMap f := by
  induction t, le using Nat.le_induction with
  | base =>
    have eq : (List.range xs.length).map (fun i => xs[i]?) = xs.map some := by
      apply List.ext_getElem
      · simp
      · intro i a b
        simp at a
        simp [a]
    have hit := congrArg (List.filterMap (fun v => Option.bind v f)) eq
    rw [List.filterMap_map,List.filterMap_map] at hit
    exact hit
  | succ t le ih => simp [List.range_succ,List.filterMap_append,ih,List.getElem?_eq_none le]

end Uxn.ZK.Proof.Universal.Controller
