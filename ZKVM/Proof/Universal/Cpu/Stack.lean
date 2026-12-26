import ZKVM.Proof.Universal.Cpu.Render
import ZKVM.Proof.Universal.Cpu.Layout

/-! Pointer routing. The source bank is selected once by the return
bit. Both offset directions share a 13-entry table. Keeping the stack
changes the effective push address from source − pops + i to source + i.
Multiplying the entries by keep once makes every address a linear form. -/
namespace Uxn.ZK.Proof.Universal.Cpu.Stack
open Air Proximity Input
variable {R : Type}

def offset (p i : Nat) : Fin 13 := ⟨(idx i).val + 6 - (idx p).val,by omega⟩
def displacement (j : Fin 13) : Byte := BitVec.ofNat 8 j.val - 6
def distance (i : Fin 7) : Byte := BitVec.ofNat 8 i.val

theorem advance_eq (x : Byte) (j : Nat) : advance x j = x + BitVec.ofNat 8 j := by
  induction j with
  | zero => simp [advance]
  | succ j ih => rw [advance,ih,BitVec.ofNat_add,BitVec.add_assoc]; rfl

theorem retreat_eq (x : Byte) (j : Nat) : retreat x j = x - BitVec.ofNat 8 j := by
  induction j with
  | zero => simp [retreat]
  | succ j ih => rw [retreat,ih,BitVec.ofNat_add,BitVec.sub_sub]; rfl

theorem address_eq (x : Byte) (p i : Nat) :
    x + displacement (offset p i) = plus (minus x p) i := by
  rw [plus,minus,advance_eq,retreat_eq]
  apply BitVec.eq_of_toNat_eq
  simp only [displacement,offset,BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
  have hp := (idx p).isLt
  have hi := (idx i).isLt
  rw [show (6:Byte).toNat = 6 by rfl,
    Nat.mod_eq_of_lt (show (idx i).val + 6 - (idx p).val < 2^8 by omega),
    Nat.mod_eq_of_lt (show (idx p).val < 2^8 by omega),
    Nat.mod_eq_of_lt (show (idx i).val < 2^8 by omega)]
  omega

structure Columns (R : Type) where
  source : Lane R 8
  carry : Fin 13 → Lane R 8
  weighted : Fin 13 → Lane R 8
  otherCarry : Fin 7 → Lane R 8

def mux [CommRing R] (r : R) (x y : Lane R 8) : Lane R 8 :=
  fun i => x i + r * (y i - x i)

def other [CommRing R] (r : Registers R) (w : Columns R) : Lane R 8 :=
  fun i => r.wsp i + r.rsp i - w.source i

def position [CommRing R] (w : Columns R) (j : Fin 13) : Lane R 8 :=
  Add.output w.source (bits R (displacement j)) 0 (w.carry j)

def push [CommRing R] (w : Columns R) (p i : Nat) : Lane R 8 := fun j =>
  position w (offset p i) j - w.weighted (offset p i) j + w.weighted (offset 0 i) j

def pop [CommRing R] (w : Columns R) (p : Nat) : Lane R 8 := position w (offset p 0)

def opposite [CommRing R] (r : Registers R) (w : Columns R) (i : Nat) : Lane R 8 :=
  Add.output (other r w) (bits R (distance (idx i))) 0 (w.otherCarry (idx i))

def honest (f : Binary) (v : Input) : Columns f.K where
  source := bits f.K v.src
  carry j := Add.honest f v.src (displacement j) false
  weighted j i := liftBit v.keep * bits f.K (v.src + displacement j) i
  otherCarry i := Add.honest f v.other (distance i) false

def residuals [CommRing R] (r : Registers R) (ret keep : R) (w : Columns R) : List R :=
  equal w.source (mux ret r.wsp r.rsp) ++
  (List.finRange 13).flatMap (fun j =>
    Add.residuals w.source (bits R (displacement j)) 0 (w.carry j) ++
    equal (w.weighted j) (fun i => keep * position w j i)) ++
  (List.finRange 7).flatMap (fun i =>
    Add.residuals (other r w) (bits R (distance i)) 0 (w.otherCarry i))

theorem mux_source [CommRing R] (v : Input) :
    mux (liftBit v.ret) (bits R v.r.wsp) (bits R v.r.rsp) = bits R v.src := by
  funext i
  unfold src pointer
  cases v.ret <;> simp [mux,liftBit]

theorem other_eq [CommRing R] (v : Input) (w : Columns R) (h : w.source = bits R v.src) :
    other (Registers.encode R v.r) w = bits R v.other := by
  funext i
  simp only [other,h,src,Input.other,pointer,Registers.encode]
  cases v.ret <;> simp

theorem position_eq (f : Binary) (v : Input) (w : Columns f.K)
    (h : w.source = bits f.K v.src) (j : Fin 13)
    (hc : w.carry j = Add.honest f v.src (displacement j) false) :
    position w j = bits f.K (v.src + displacement j) := by
  rw [position,h,hc]
  exact Add.sum f _ _ _ ((Add.correct f _ _ false _).mpr rfl)

theorem pop_honest (f : Binary) (v : Input) (i : Nat) :
    pop (honest f v) i = bits f.K (minus v.src i) := by
  rw [pop,position_eq f v _ rfl _ rfl,address_eq]
  rfl

theorem push_honest (f : Binary) (v : Input) (p : Plan) (i : Nat) :
    push (honest f v) p.pops i = bits f.K (plus (v.base p) i) := by
  funext j
  unfold push
  rw [position_eq f v _ rfl _ rfl]
  simp only [honest,address_eq,base]
  cases v.keep <;> simp [liftBit]
  rfl

theorem opposite_honest (f : Binary) (v : Input) (i : Nat) :
    opposite (Registers.encode f.K v.r) (honest f v) i = bits f.K (plus v.other i) := by
  rw [opposite,other_eq v _ rfl,plus,advance_eq]
  exact Add.sum f _ _ _ ((Add.correct f _ _ false _).mpr rfl)

theorem correct (f : Binary) (v : Input) (w : Columns f.K) :
    Vanish (residuals (Registers.encode f.K v.r) (liftBit v.ret) (liftBit v.keep) w) ↔
    w = honest f v := by
  have src_eq : mux (liftBit v.ret) (Registers.encode f.K v.r).wsp
      (Registers.encode f.K v.r).rsp = bits f.K v.src := mux_source v
  rw [residuals,vanish_append,vanish_append,equal_iff,src_eq]
  constructor
  · rintro ⟨⟨hs,hw⟩,ho⟩
    have row (j : Fin 13) := vanish_append.mp
      (show Vanish (Add.residuals w.source (bits f.K (displacement j)) 0 (w.carry j) ++
      equal (w.weighted j) (fun i => liftBit v.keep * position w j i)) from
        fun _ m => hw _ (List.mem_flatMap.mpr ⟨j,List.mem_finRange j,m⟩))
    have hc (j : Fin 13) : w.carry j = Add.honest f v.src (displacement j) false := by
      have t := (row j).1
      rw [hs] at t
      exact (Add.correct f _ _ false _).mp t
    have hp (j : Fin 13) : w.weighted j = (honest f v).weighted j := by
      rw [(equal_iff _ _).mp (row j).2,position_eq f v w hs _ (hc j)]
      rfl
    rw [other_eq v w hs] at ho
    have h2 (i : Fin 7) : w.otherCarry i = Add.honest f v.other (distance i) false :=
      (Add.correct f _ _ false _).mp fun _ m => ho _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,m⟩)
    cases w
    simp only [honest,Columns.mk.injEq]
    exact ⟨hs,funext hc,funext hp,funext h2⟩
  · rintro rfl
    refine ⟨⟨rfl,?_⟩,?_⟩
    · intro x hx
      obtain ⟨j,_,m⟩ := List.mem_flatMap.mp hx
      apply vanish_append.mpr _ _ m
      refine ⟨(Add.correct f _ _ false _).mpr rfl,(equal_iff _ _).mpr ?_⟩
      rw [position_eq f v _ rfl _ rfl]
      rfl
    · rw [other_eq v _ rfl]
      intro x hx
      obtain ⟨i,_,m⟩ := List.mem_flatMap.mp hx
      exact (Add.correct f _ _ false _).mpr rfl _ m

end Uxn.ZK.Proof.Universal.Cpu.Stack
