import ZKVM.Proof.Universal.AdjacentAir.Memory
import ZKVM.Proof.Universal.Execution

/-! The padded table accommodates every host step. A valid table
and linked rows determine an execution on the recorded input bytes. -/
namespace Uxn.ZK.Proof.Universal.AdjacentAir.Padding
open Geometry Proximity Cpu.Air MemoryAir

theorem record_shape (n : Nat) (q : Control) (m : Store) (w : Stdin) :
    (record cpu n q m w).length ≤ n ∧
      ∀ r ∈ record cpu n q m w, r.accesses.length ≤ 13 := by
  induction n generalizing q m w with
  | zero => simp [record]
  | succ n ih =>
    have head := host_access q m
    rw [record]
    split
    · simp [head]
    · simp only [List.length_cons,Nat.succ_le_succ_iff,List.forall_mem_cons]
      exact ⟨(ih ..).1,head,(ih ..).2⟩
    · simp only [List.length_cons,Nat.succ_le_succ_iff,List.forall_mem_cons]
      exact ⟨(ih ..).1,head,(ih ..).2⟩

theorem trace_fits (x : PublicInput) (w : Stdin) : Fits x (trace cpu x w).rows :=
  record_shape _ _ _ _

theorem executes {c h k : Nat} (a : Adapter k h) (w : Scan.Wiring k h) (m : Matrix c h k)
    {x : PublicInput} {y : PublicOutput} {rs : List Sample}
    (height : bootClockBits x ≤ h) (wide : 33+h ≤ (FieldAt c h).width)
    (rom : x.rom.size ≤ 0xff00) (ticks : Links cpu x.steps (start x) false rs y)
    (limit : ∀ r ∈ rs, r.accesses.length ≤ 13)
    (typed : Linked a m x rs) (ok : ∀ n, Vanish ((a.block c).run (point c h n) (read m n)))
    (wire : (w 0).packet = a.packet)
    (table : List (BootRow (Scalar c h) h))
    (packets : List.ofFn (fun n => (w 1).get (read m n)) =
      (table.map BootRow.expand).map MemoryAir.Row.packet)
    (ordered : Vanish (checks none (table.map BootRow.expand)))
    {z : Scalar c h} (valid : (Scan.layout w c h z).air.Valid m)
    (safe : (test w m).SoundAt z) : ∃ input, Executes x input y := by
  have mem := memory_sound a w m height wide ⟨ticks.bounded,limit⟩ rom typed ok wire
    table packets ordered valid safe
  exact ⟨_, ticks.executes cpu_correct rom mem⟩

end Uxn.ZK.Proof.Universal.AdjacentAir.Padding
