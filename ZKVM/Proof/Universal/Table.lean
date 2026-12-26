import ZKVM.Proof.Universal.CacheTable

namespace Uxn.ZK.Proof.Universal.Controller
open Cpu Cpu.Air Cpu.PageUnit Cpu.SlotRouter AdjacentAir

open Geometry Slots
variable {x : PublicInput} {c h : Nat} {rs : List Sample} {y : PublicOutput}

def processorRows (c h : Nat) (x : PublicInput) (ts : Nat → Frame) :
    Matrix c h PageUnit.width :=
  fun j a =>
    let i := Adjacent.index a
    PageUnit.witness (FieldAt c h) (device (ts (tick x i))) (Slots.slot i) j

def hostRows (c h : Nat) (x : PublicInput) (ts : Nat → Frame) :=
  Grid.pack (fun i => fill c h x (ts (tick x i)) (enabled x i))

def rows (c h : Nat) (x : PublicInput) (ts : Nat → Frame) : Matrix c h (Grid.width x) :=
  Grid.matrix (processorRows c h x ts) (hostRows c h x ts)

def table (c h : Nat) (x : PublicInput) (rs : List Sample) :=
  rows c h x (fun i => (Film x rs)[i]?)

def sourceAt (c h : Nat) (x : PublicInput) (ts : Nat → Frame) :
    Peripherals.Source c h (Grid.width x) :=
  ⟨rows c h x ts,
   List.ofFn (scatter x h fun i => (ts i).bind (fun t => t.request x.args)),
   scatter x h fun i => (ts i).bind Console.Tick.event⟩

def source (c h : Nat) (x : PublicInput) (rs : List Sample) :=
  sourceAt c h x (fun i => (Film x rs)[i]?)

@[noinline] def indexed (c h : Nat) (x : PublicInput) (rs : List Sample) :
    Peripherals.Source c h (Grid.width x) :=
  let dir := CacheTable.directory x.args
  let ts := CacheTable.frames x (CacheTable.lookup dir) rs
  let pages := CacheTable.collect c h x (CacheTable.lookup dir) ts
  ⟨CacheTable.rows x pages,
   List.ofFn (scatter x h fun i => ts[i]?.bind (CacheTable.request (CacheTable.lookup dir))),
   scatter x h fun i => ts[i]?.bind Console.Tick.event⟩

@[csimp] theorem indexed_eq : source = indexed := by
  funext c h x rs
  simp only [source,sourceAt,indexed,CacheTable.lookup_eq,CacheTable.frames_eq,
    CacheTable.rows_eq,CacheTable.request_eq,List.getElem?_toArray]
  rfl

theorem processor_read (ts : Nat → Frame) (i : Fin (2^h)) :
    read (processorRows c h x ts) i =
      PageUnit.witness (FieldAt c h) (device (ts (tick x i))) (Slots.slot i) := by
  funext j
  simp only [AdjacentAir.read,processorRows,Adjacent.index_row]

theorem host_read (ts : Nat → Frame) (i : Fin (2^h)) :
    Grid.atHost (hostRows c h x ts) i = fill c h x (ts (tick x i)) (enabled x i) :=
  Grid.atHost_pack _ i

theorem same_page (height : bootClockBits x ≤ h) (p : Page h) (j : Fin 16) :
    tick x (position p j) = tick x (position p 0) := by
  have := aligned height
  simp only [tick,position,Fin.val_zero]
  omega

variable (height : bootClockBits x ≤ h)
  (path : Console.Path x.args x.steps (Console.initial x) false rs y)
include height path

theorem matrix_valid (c : Nat) :
    (PageUnit.air c h).Valid (processorRows c h x (fun i => (Film x rs)[i]?)) := by
  rw [PageUnit.air_iff (tall height)]
  intro p
  simp only [processor_read,slot_position,same_page height p]
  exact PageUnit.complete (FieldAt c h) _ (Film.valid path _)

theorem table_valid (c : Nat) :
    Grid.Valid x y (processorRows c h x (fun i => (Film x rs)[i]?))
      (hostRows c h x (fun i => (Film x rs)[i]?)) where
  cpuOK := matrix_valid height path c
  enabledAt i := by rw [host_read,fill_enabled]; rfl
  localAt i := by
    rw [host_read,processor_read,PageUnit.witness_row,PageUnit.witness_ctrl]
    exact (fills c h (Film.step path _).1 (tick_limit height i) _).1
  entry := by
    rw [host_read,fill_input]
    have z : tick x (Adjacent.start h) = 0 := by simp [tick,Adjacent.start]
    rw [z,Film.starts path]
    rfl
  exit := by
    let i := Adjacent.stop h
    have endIx : i.val+1 = 2^h := by simp [i,Adjacent.stop]; have := Nat.two_pow_pos h; omega
    obtain ⟨time,mark⟩ := tick_last height i endIx
    rw [host_read,(fills c h (Film.step path _).1 (tick_limit height i) (enabled x i)).2.1,
      mark,if_pos rfl,(Film.step path _).2,time,Film.stopped path]
    rfl
  link i next := by
    let j : Fin (2^h) := ⟨i.val+1,next⟩
    rw [host_read,host_read,fill_input,
      (fills c h (Film.step path _).1 (tick_limit height i) (enabled x i)).2.1,
      tick_next height i j rfl,(Film.step path _).2]
    cases enabled x i <;> rfl

end Uxn.ZK.Proof.Universal.Controller
