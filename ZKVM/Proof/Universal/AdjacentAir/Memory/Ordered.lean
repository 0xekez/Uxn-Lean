import ZKVM.Proof.Universal.AdjacentAir.Memory.Layout

/-! The physical previous-packet columns are exactly the preceding
sorted row, except at the first row, whose boundary is checked separately. -/
namespace Uxn.ZK.Proof.Universal.AdjacentAir.Memory
open Geometry Cpu.Air MemoryAir Adjacent
variable {R : Type} {c h n : Nat}

def prior (init : Option (Packet R h)) (v : Fin n → BootRow R h) (i : Fin n) :=
  if eq : i.val = 0 then init else some (v ⟨i.val-1,by omega⟩).packet

private theorem prior_succ (init : Option (Packet R h)) (v : Fin (n+1) → BootRow R h)
    (i : Fin n) :
    prior (some (v 0).packet) (fun j => v j.succ) i = prior init v i.succ := by
  simp only [prior,Fin.val_succ,Nat.succ_ne_zero]
  split
  · exact congrArg (fun j => some (v j).packet) (show (0 : Fin (n+1)) = ⟨i.val,by omega⟩ from
      Fin.ext (by simp; omega))
  · apply congrArg (fun j => some (v j).packet)
    apply Fin.ext
    simp
    omega

theorem ordered_iff [Field R] (init : Option (Packet R h)) (v : Fin n → BootRow R h) :
    Vanish (checks init ((List.ofFn v).map BootRow.expand)) ↔
      ∀ i, Vanish (MemoryAir.Row.residuals (prior init v i) (v i).expand) := by
  induction n generalizing init with
  | zero => simp [checks,Vanish]
  | succ n ih =>
    rw [List.ofFn_succ,List.map_cons,checks,vanish_append,ih,Fin.forall_fin_succ]
    apply and_congr
    · simp [prior]
    · apply forall_congr'
      intro i
      rw [show (v 0).expand.packet = (v 0).packet from rfl,prior_succ]

def table (m : Full c h) := List.ofFn fun i => (data m i).sorted

theorem ordered {m : Full c h} (ok : Ready m) :
    Vanish (checks none ((table m).map BootRow.expand)) := by
  apply (ordered_iff none _).mpr
  intro i
  have test := ok.2.1 i
  by_cases eq : i = Adjacent.start h
  · subst i
    rw [if_pos rfl] at test
    exact first_sound _ _ test ok.2.2.1
  · rw [if_neg eq,transition_regular] at test
    have ne : i.val ≠ 0 := fun e => eq (Fin.ext e)
    have connected : (data m ⟨i.val-1,by omega⟩).sorted.packet = (data m i).prev := by
      have step := ok.2.2.2 ⟨i.val-1,by omega⟩ (by simp; omega)
      have same : (⟨i.val-1+1,by omega⟩ : Fin (2^h)) = i := Fin.ext (by simp; omega)
      simpa only [same] using step
    simp only [prior,dif_neg ne,connected]
    exact test

/-- The public first-row seed is only an implementation choice. All
other predecessors follow uniquely from the translated lane equations. -/
def previous (v : Fin n → BootRow R h) (i : Fin n) : Packet R h :=
  (prior none v i).getD (seed (v i).packet)

theorem previous_succ (v : Fin n → BootRow R h) (i : Fin n) (lt : i.val+1 < n) :
    previous v ⟨i.val+1,lt⟩ = (v i).packet := by
  simp [previous,prior]

theorem ordered_complete (v : Fin (2^h) → BootRow (Scalar c h) h)
    (good : Vanish (checks none ((List.ofFn v).map BootRow.expand)))
    (empty : (v (Adjacent.start h)).link = ⟨fun _ => 0,fun _ => 0⟩) :
    (∀ i, Vanish (transition (if i = Adjacent.start h then 1 else 0) (previous v i) (v i))) ∧
    Vanish (List.ofFn (v (Adjacent.start h)).packet.old) := by
  have ok := (ordered_iff none v).mp good
  have fst := first_complete (FieldAt c h) (v (Adjacent.start h)) (ok _) empty
  refine ⟨fun i => ?_,fst.2⟩
  by_cases eq : i = Adjacent.start h
  · subst i
    rw [if_pos rfl]
    exact fst.1
  · have ne : i.val ≠ 0 := fun e => eq (Fin.ext e)
    rw [if_neg eq,transition_regular]
    simpa only [previous,prior,dif_neg ne,Option.getD_some] using ok i

end Uxn.ZK.Proof.Universal.AdjacentAir.Memory
