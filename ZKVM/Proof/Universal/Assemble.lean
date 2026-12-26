import ZKVM.Proof.Universal.Table
import ZKVM.Proof.Universal.ControllerGrid

namespace Uxn.ZK.Proof.Universal.Controller
open Cpu Cpu.Air Cpu.PageUnit Cpu.SlotRouter AdjacentAir

open Geometry Slots
variable {x : PublicInput} {c h : Nat} {rs : List Sample} {y : PublicOutput}
  (height : bootClockBits x ≤ h)

include height

theorem sound (c : Nat) (y : PublicOutput) : (Grid.core c h x y).Sound height y := by
  intro m valid args writes
  obtain ⟨u,w,rfl⟩ := Grid.matrix_split x m
  have ok := (Grid.valid_iff (tall height) x y u w).mp valid
  obtain ⟨pages,pValid,pHit⟩ := PageUnit.extract (tall height) _ ok.cpuOK
  let v : Board c h x := ⟨Grid.atHost w,fun i => pages (page (tall height) i)⟩
  have checked : v.Checked y := by
    constructor
    · rw [Board.link,dif_pos (Nat.two_pow_pos _)]
      exact ok.entry
    · rw [Board.link,dif_neg (lt_irrefl _)]
      exact ok.exit
    · intro i
      rw [Board.link]
      split
      · exact (ok.link i ‹_›).symm
      · rename_i endRow
        rw [show (⟨2^h-1,_⟩ : Fin (2^h)) = i from Fin.ext (by simp; omega)]
    · intro i; exact pValid _
    · intro i
      have hit := pHit (page (tall height) i) (Slots.slot i)
      rw [position_slot] at hit
      have gates := ok.localAt i
      rw [hit.cpu,hit.controls] at gates
      exact gates
    · exact ok.enabledAt
    · intro i p hit
      apply args i p
      rw [Grid.args_eq]
      exact hit
    · intro events linked
      apply writes events
      intro i
      rw [Grid.writes_eq]
      exact linked i
  obtain ⟨rs,path,fit,traffic⟩ := Board.finish checked height
  refine ⟨rs,path,fit,?_⟩
  intro n j
  rw [Grid.slot_eq,← traffic n j,at_slot,at_slot]
  simp only [v,page_position]
  exact (pHit _ j).output

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1200000 in
theorem honest (c : Nat) (path : Console.Path x.args x.steps (Console.initial x) false rs y) :
    (Grid.core c h x y).Honest height y rs (source c h x rs) := by
  let ts := Film x rs
  let f := fun i : Nat => ts[i]?
  change (Grid.core c h x y).Honest height y rs (sourceAt c h x f)
  constructor
  · change (Grid.core c h x y).layout.Valid (Grid.matrix (processorRows c h x f) (hostRows c h x f))
    rw [Grid.valid_iff (tall height)]
    exact table_valid height path c
  · intro n j
    simp only [sourceAt,rows,Grid.slot_eq,processor_read,PageUnit.witness_slot,
      tick_at]
    rw [at_slot height n j,slot_position]
    exact congrArg (Slot.encode _) (Film.traffic path n.val j)
  · exact List.length_ofFn
  · intro i
    simp only [sourceAt,rows,Grid.args_eq,host_read,List.getElem?_ofFn,dif_pos i.isLt,
      Option.getD_some]
    exact (fills c h (Film.step path _).1 (tick_limit height i) (enabled x i)).2.2.2
  · simp only [sourceAt,scatter_order height]
    unfold f
    rw [ordered ts _ (Film.bound path)]
    exact Console.requests path
  · intro i
    simp only [sourceAt,rows,Grid.writes_eq,host_read]
    exact (fills c h (Film.step path _).1 (tick_limit height i) (enabled x i)).2.2.1
  · simp only [sourceAt,Writes.writes,scatter_order height]
    unfold f
    rw [ordered ts _ (Film.bound path)]
    exact path.writes

end Uxn.ZK.Proof.Universal.Controller
