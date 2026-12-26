import ZKVM.Proof.Universal.Cpu.Lanes
import ZKVM.Proof.Universal.Cpu.Tests

/-! PC and memory addressing. The port and zero-page successor share
an eight-bit addition. Absolute and relative second bytes use sixteen-bit
addition. Every computed address is a linear expression in carry wires. -/
namespace Uxn.ZK.Proof.Universal.Cpu.Address
open Air Proximity Lanes Layout
variable {R S : Type}

structure Columns (R : Type) where
  carry : Fin 8 → Lane R 16
  byte : Lane R 8

def layout : Layout R 136 (Columns R) :=
  (pair (block 8 (word 16)) (word 8)).trans
    ⟨fun ⟨x,y⟩ => ⟨x,y⟩,fun w => (w.carry,w.byte),fun _ => rfl,fun _ => rfl⟩

def Columns.map (g : R → S) (w : Columns R) : Columns S :=
  ⟨fun i => g ∘ w.carry i,g ∘ w.byte⟩

def terms (v : Input) : Fin 8 → Word × Word
  | 0 => (v.r.pc,1)
  | 1 => (v.r.pc,2)
  | 2 => (v.r.pc,3)
  | 3 => (v.r.pc+1,(v.old 1).signExtend 16)
  | 4 => (v.r.pc+1+(v.old 1).signExtend 16,1)
  | 5 => (v.old 2 ++ v.old 1,1)
  | 6 => (v.r.pc+3,v.old 1 ++ v.old 2)
  | 7 => (v.r.pc+3,v.old 2 ++ v.old 3)

def honest (f : Binary) (v : Input) : Columns f.K where
  carry i := Add.honest f (terms v i).1 (terms v i).2 false
  byte := Add.honest f (v.old 1) 1 false

def args [CommRing R] (pc : Lane R 16) (b : Tests.Bytes R) (w : Columns R) :
    Fin 8 → Lane R 16 × Lane R 16
  | 0 => (pc,bits R (1:Word))
  | 1 => (pc,bits R (2:Word))
  | 2 => (pc,bits R (3:Word))
  | 3 => (Add.output pc (bits R (1:Word)) 0 (w.carry 0),signed (b 1))
  | 4 => (Add.output (Add.output pc (bits R (1:Word)) 0 (w.carry 0))
      (signed (b 1)) 0 (w.carry 3),bits R (1:Word))
  | 5 => (cat (b 2) (b 1),bits R (1:Word))
  | 6 => (Add.output pc (bits R (3:Word)) 0 (w.carry 2),cat (b 1) (b 2))
  | 7 => (Add.output pc (bits R (3:Word)) 0 (w.carry 2),cat (b 2) (b 3))

def value [CommRing R] (pc : Lane R 16) (b : Tests.Bytes R) (w : Columns R) (i : Fin 8) :=
  let p := args pc b w i
  Add.output p.1 p.2 0 (w.carry i)

def next [CommRing R] (b : Tests.Bytes R) (w : Columns R) :=
  Add.output (b 1) (bits R 1#8) 0 w.byte

def residuals [CommRing R] (pc : Lane R 16) (b : Tests.Bytes R) (w : Columns R) :=
  Add.residuals (b 1) (bits R 1#8) 0 w.byte ++ (List.finRange 8).flatMap fun i =>
    let p := args pc b w i
    Add.residuals p.1 p.2 0 (w.carry i)

private theorem plus (f : Binary) (x y : BitVec n) :
    Add.output (bits f.K x) (bits f.K y) 0 (Add.honest f x y false) = bits f.K (x+y) :=
  Add.sum f _ _ _ ((Add.correct f _ _ false _).mpr rfl)

private theorem args_honest (f : Binary) (v : Input) (w : Columns f.K) (i : Fin 8)
    (h : ∀ j : Fin 8, j < i → w.carry j = (honest f v).carry j) :
    args (bits f.K v.r.pc) (Tests.lift f.K v.old) w i =
      (bits f.K (terms v i).1,bits f.K (terms v i).2) := by
  fin_cases i <;> first | rfl | skip
  all_goals
    simp only [args,Tests.lift,signed_bits,cat_bits,terms]
    try rw [h 0 (by decide)]
    try rw [h 2 (by decide)]
    try rw [h 3 (by decide)]
    try simp only [honest,terms,plus]

theorem correct (f : Binary) (v : Input) (w : Columns f.K) :
    Vanish (residuals (bits f.K v.r.pc) (Tests.lift f.K v.old) w) ↔ w = honest f v := by
  rw [residuals,vanish_append]
  constructor
  · rintro ⟨hb,h⟩
    have eq (i : Fin 8) : w.carry i = (honest f v).carry i := by
      induction i using WellFounded.induction (show WellFounded (α := Fin 8) (· < ·) from wellFounded_lt) with
      | h i ih =>
        let p := args (bits f.K v.r.pc) (Tests.lift f.K v.old) w i
        have r : Vanish (Add.residuals p.1 p.2 0 (w.carry i)) :=
          fun _ m => h _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,m⟩)
        unfold p at r
        rw [args_honest f v w i ih] at r
        exact (Add.correct f _ _ false _).mp r
    cases w
    exact congrArg₂ Columns.mk (funext eq) ((Add.correct f _ _ false _).mp hb)
  · rintro rfl
    refine ⟨(Add.correct f _ _ false _).mpr rfl,?_⟩
    intro x hx
    obtain ⟨i,_,h⟩ := List.mem_flatMap.mp hx
    simp only [args_honest f v (honest f v) i (fun _ _ => rfl)] at h
    exact (Add.correct f _ _ false _).mpr rfl _ h

theorem value_honest (f : Binary) (v : Input) (i : Fin 8) :
    value (bits f.K v.r.pc) (Tests.lift f.K v.old) (honest f v) i =
      bits f.K ((terms v i).1 + (terms v i).2) := by
  rw [value,args_honest f v _ _ (fun _ _ => rfl)]
  exact plus f _ _

theorem next_honest (f : Binary) (v : Input) :
    next (Tests.lift f.K v.old) (honest f v) = bits f.K (v.old 1+1) := plus f _ _

end Uxn.ZK.Proof.Universal.Cpu.Address
