import ZKVM.Proof.Universal.Cpu.Prefix

/-! A 5-bit opcode decoder and a 3-bit escape decoder, activated only
by a zero opcode. Eight bit checks and 76 shared selector equations.
All 31 ordinary operations share the three mode wires. -/
namespace Uxn.ZK.Proof.Universal.Cpu.Decode
open Air Polynomial

structure Columns (R : Type) where
  opcode : Tree R 5
  escape : Tree R 3

variable {R : Type}

def lower (a : Lane R 8) : Lane R 5 := fun i => a ⟨i.val,by omega⟩
def upper (a : Lane R 8) : Lane R 3 := fun i => a ⟨5+i.val,by omega⟩
def low (b : Byte) := b.setWidth 5
def high (b : Byte) := (b >>> 5).setWidth 3

def primary (w : Columns R) := w.opcode 4
def secondary (w : Columns R) := w.escape 2

def honest (R : Type) [Zero R] [One R] (b : Byte) : Columns R :=
  ⟨Tree.honest 1 (low b), Tree.honest (if low b = 0 then 1 else 0) (high b)⟩

def residuals [CommRing R] (a : Lane R 8) (w : Columns R) : List R :=
  bitChecks a ++ Tree.residuals 1 (lower a) w.opcode ++
    Tree.residuals (primary w 0) (upper a) w.escape

theorem count [CommRing R] (a : Lane R 8) (w : Columns R) :
    (residuals a w).length = 84 := by
  simp only [residuals,bitChecks,Tree.residuals,List.length_append,List.length_ofFn,
    List.length_flatMap]
  rfl

theorem lower_bits [Zero R] [One R] (b : Byte) :
    lower (bits R b) = bits R (low b) := by
  funext i
  simp only [lower,bits,low,BitVec.getLsbD_setWidth,decide_eq_true i.isLt,Bool.true_and]

theorem upper_bits [Zero R] [One R] (b : Byte) :
    upper (bits R b) = bits R (high b) := by
  funext i
  simp only [upper,bits,high,BitVec.getLsbD_setWidth,decide_eq_true i.isLt,Bool.true_and,
    BitVec.getLsbD_ushiftRight]

theorem primary_honest [Zero R] [One R] (b : Byte) (i : BitVec 5) :
    primary (honest R b) i = if low b = i then 1 else 0 := by
  change (if (low b).setWidth 5 = i then _ else _) = _
  rw [BitVec.setWidth_eq]

theorem secondary_honest [Zero R] [One R] (b : Byte) (i : BitVec 3) :
    secondary (honest R b) i = if low b = 0 ∧ high b = i then 1 else 0 := by
  change (if (high b).setWidth 3 = i then _ else _) = _
  rw [BitVec.setWidth_eq]
  split <;> simp_all

theorem correct [Field R] (b : Byte) (w : Columns R) :
    Vanish (residuals (bits R b) w) ↔ w = honest R b := by
  rw [residuals,vanish_append,vanish_append,bitChecks_correct,lower_bits,
    upper_bits,Tree.correct,Tree.correct]
  constructor
  · rintro ⟨⟨_,hop⟩,hes⟩
    obtain ⟨op,es⟩ := w
    change op = _ at hop
    subst op
    change es = Tree.honest (primary (honest R b) 0) (high b) at hes
    rw [primary_honest] at hes
    subst es
    rfl
  · rintro rfl
    rw [primary_honest]
    exact ⟨⟨⟨b,rfl⟩,rfl⟩,rfl⟩

theorem extract [Field R] (a : Lane R 8) (w : Columns R) :
    Vanish (residuals a w) ↔ ∃ b, a = bits R b ∧ w = honest R b := by
  constructor
  · intro h
    obtain ⟨b,rfl⟩ := (bitChecks_correct a).mp (vanish_append.mp (vanish_append.mp h).1).1
    exact ⟨b,rfl,(correct b w).mp h⟩
  · rintro ⟨b,rfl,rfl⟩
    exact (correct b _).mpr rfl

def Columns.Bounded [CommRing R] (d : Nat) (w : Columns R[X]) :=
  Tree.Bounded d w.opcode ∧ Tree.Bounded d w.escape

theorem degree [CommRing R] {d : Nat} {a : Lane R[X] 8} {w : Columns R[X]}
    (ha : Bounded d a) (hw : Columns.Bounded d w) : Quadratic d (residuals a w) := by
  rw [residuals,quadratic_append,quadratic_append]
  exact ⟨⟨bitChecks_degree ha,Tree.degree (by simp) (fun i => ha _) hw.1⟩,
    Tree.degree (hw.1 _ _) (fun i => ha _) hw.2⟩

def Columns.map {S : Type} (g : R → S) (w : Columns R) : Columns S :=
  ⟨Air.Tree.map g w.opcode,Air.Tree.map g w.escape⟩

theorem eval_residuals [CommRing R] (t : R) (a : Lane R[X] 8) (w : Columns R[X]) :
    (residuals a w).map (eval t) = residuals (eval t ∘ a) (w.map (eval t)) := by
  simp only [residuals,List.map_append,bitChecks_eval,Tree.eval_residuals,eval_one]
  rfl

end Uxn.ZK.Proof.Universal.Cpu.Decode
