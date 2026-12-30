import ZKVM.Proof.Universal.AdjacentAir.Memory.Binding
import ZKVM.Proof.Universal.Witness

/-!
The two witness stages share dense arrays of padded accesses and their
address-sorted, time-stamped permutation. Only the latter needs sorting.
The two running products are computed after receiving the challenge.
-/
namespace Uxn.ZK.Proof.Universal.AdjacentAir.Memory
open Geometry Cpu.Air MemoryAir
variable {α : Type} {c h k n : Nat}

/-- Capture the array separately from its indexer to avoid repeated list traversals. -/
def load (n : Nat) (d : α) (a : Array α) : Lane α n :=
  fun i => a[i.val]?.getD d

theorem load_ok (d : α) {xs : List α} (len : xs.length = n) :
    List.ofFn (load n d xs.toArray) = xs := by
  apply List.ext_getElem (by simp [len])
  intro i _ hi
  simp [load,List.getElem?_eq_getElem hi]

structure Prepared (h : Nat) where
  slots : Lane (Option Access) (2^h)
  time : Lane Access (2^h)
  ordered : Lane Entry (2^h)

def prepare (h : Nat) (x : PublicInput) (rs : List Sample) : Prepared h :=
  let slots := Padding.schedule x h rs
  let xs := Padding.fill 0 slots
  let ys := sort xs
  let d := Padding.idle 0
  ⟨load _ none slots.toArray,load _ d xs.toArray,load _ (d,0) ys.toArray⟩

namespace Prepared

variable (p : Prepared h)

structure Correct (x : PublicInput) (rs : List Sample) : Prop where
  slots : List.ofFn p.slots = Padding.schedule x h rs
  time : List.ofFn p.time = Padding.events x h rs
  ordered : List.ofFn p.ordered = sort (List.ofFn p.time)

theorem correct {x : PublicInput} {rs : List Sample} (height : bootClockBits x ≤ h)
    (fits : Padding.Fits x rs) : (prepare h x rs).Correct x rs := by
  have size := Padding.events_length height fits
  have time : List.ofFn (prepare h x rs).time = Padding.events x h rs := load_ok _ size
  refine ⟨load_ok _ (Padding.length height fits),time,?_⟩
  rw [time]
  exact load_ok _ ((sort_perm _).length_eq.trans (by rw [List.length_zipIdx]; exact size))

def events (j : Fin 2) : Lane Entry (2^h) :=
  if j = 0 then fun i => (p.time i,i.val) else p.ordered

theorem chronological :
    List.ofFn (p.events 0) = (List.ofFn p.time).zipIdx := by
  apply List.ext_getElem (by simp)
  intro i ha hb
  simp [events]

theorem permutation {x : PublicInput} {rs : List Sample} (ok : p.Correct x rs) :
    (List.ofFn (p.events 0)).Perm (List.ofFn (p.events 1)) := by
  rw [chronological,show p.events 1 = p.ordered from rfl,ok.ordered]
  exact (sort_perm _).symm

theorem clocks {x : PublicInput} {rs : List Sample} (ok : p.Correct x rs)
    (j : Fin 2) (i : Fin (2^h)) : (p.events j i).2 < 2^h := by
  have mem : p.events j i ∈ (List.ofFn p.time).zipIdx := by
    rw [← chronological]
    have split : j = 0 ∨ j = 1 := by omega
    rcases split with rfl | rfl
    · exact List.mem_ofFn.mpr ⟨_,rfl⟩
    · exact (p.permutation ok).mem_iff.mpr (List.mem_ofFn.mpr ⟨_,rfl⟩)
  simpa using List.snd_lt_of_mem_zipIdx mem

/-- One random access suffices to recover a predecessor from the sorted array. -/
def preceding (init : Option Entry) (v : Lane Entry n) (i : Fin n) :=
  if eq : i.val = 0 then init else some (v ⟨i.val-1,by omega⟩)

private theorem preceding_succ (init : Option Entry) (v : Lane Entry (n+1)) (i : Fin n) :
    preceding (some (v 0)) (fun j => v j.succ) i = preceding init v i.succ := by
  simp only [preceding,Fin.val_succ,Nat.succ_ne_zero]
  split
  · exact congrArg (fun j => some (v j))
      (show (0 : Fin (n+1)) = ⟨i.val,by omega⟩ from Fin.ext (by simp; omega))
  · apply congrArg (fun j => some (v j))
    apply Fin.ext
    simp
    omega

def sortedRows (c h : Nat) (init : Option Entry) (v : Lane Entry n) (i : Fin n) :
    BootRow (Scalar c h) h :=
  BootRow.project (MemoryAir.Row.honest _ h blank (preceding init v i) (v i))

theorem sortedRows_eq (c h : Nat) (init : Option Entry) (v : Lane Entry n) :
    List.ofFn (sortedRows c h init v) =
      (MemoryAir.witness (FieldAt c h) h blank init (List.ofFn v)).map BootRow.project := by
  induction n generalizing init with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,MemoryAir.witness,List.map_cons,← ih]
    congr 1
    apply congrArg List.ofFn
    funext i
    simp only [sortedRows,preceding_succ init v]

def rows (c : Nat) := sortedRows c h none p.ordered

def row (c : Nat) (i : Fin (2^h)) : Base (Scalar c h) h where
  slot := Cpu.Slot.encode _ (p.slots i)
  pad := bits _ (Padding.padByte (p.slots i) (p.time i))
  source := Packet.honest _ h (p.events 0 i)
  sorted := p.rows c i
  prev := previous (p.rows c) i

def matrix (f : Fin (2^h) → Lane (Scalar c h) k) : Matrix c h k :=
  fun j v => f (Adjacent.index v) j

theorem read_matrix (f : Fin (2^h) → Lane (Scalar c h) k) (i : Fin (2^h)) :
    read (matrix f) i = f i := by
  funext j
  simp [read,matrix,Adjacent.index_row]

def unroll (a : Vector (Base (Scalar c h) h) (2^h)) : Before c h :=
  matrix fun i => (base _ h).symm a[i.val]

def before (c : Nat) : Before c h := unroll (Vector.ofFn (p.row c))

theorem fields_before (c : Nat) (i : Fin (2^h)) :
    fields (p.before c) i = p.row c i := by
  rw [fields,before,unroll,read_matrix,Equiv.apply_symm_apply,Vector.getElem_ofFn]

theorem linked (c : Nat) (x : PublicInput) (rs : List Sample) :
    Linked ((prepare h x rs).before c) x rs := by
  intro i
  rw [fields_before]
  simp only [row,prepare,load,List.getElem?_toArray]

def accumulate (z : Scalar c h) (j : Fin 2) : Array (Scalar c h) :=
  (scan z ((List.ofFn (p.events j)).map (MemoryPackets.encode (FieldAt c h)))).toArray

def running (z : Scalar c h) (j : Fin 2) : Lane (Scalar c h) (2^h) :=
  load _ 0 (p.accumulate z j)

theorem running_eq (z : Scalar c h) (j : Fin 2) :
    List.ofFn (p.running z j) =
      scan z ((List.ofFn (p.events j)).map (MemoryPackets.encode (FieldAt c h))) := by
  apply load_ok
  simp [scan]

def priorProduct (v : Lane (Scalar c h) (2^h)) (i : Fin (2^h)) : Scalar c h :=
  if eq : i.val = 0 then 1 else v ⟨i.val-1,by omega⟩

def both (z : Scalar c h) := (p.accumulate z 0,p.accumulate z 1)

def unrollProducts (v : Array (Scalar c h) × Array (Scalar c h)) : After c h :=
  let a := load (2^h) 0 v.1
  let b := load (2^h) 0 v.2
  matrix fun i => ![priorProduct a i,priorProduct b i,a i,b i]

def after (z : Scalar c h) : After c h := unrollProducts (p.both z)

/-- Keep the challenge computation separate from subsequent cell reads.
Without a polymorphic result the compiler can eta-expand this closure
to recompute both prefix scans for each pair of indices. -/
@[noinline, nospecialize] def stage {β γ : Type} (compute : α → β) (expose : β → γ)
    (z : α) : γ := expose (compute z)

def assignment (c : Nat) : Circuit.Witness c h (width h) 4 :=
  ⟨unroll (Vector.ofFn (p.row c)),stage p.both unrollProducts⟩

end Prepared

def witness (c h : Nat) (x : PublicInput) (rs : List Sample) : Circuit.Witness c h (width h) 4 :=
  (prepare h x rs).assignment c

theorem linked (c h : Nat) (x : PublicInput) (rs : List Sample) :
    Linked (witness c h x rs).before x rs := Prepared.linked c x rs

end Uxn.ZK.Proof.Universal.AdjacentAir.Memory
