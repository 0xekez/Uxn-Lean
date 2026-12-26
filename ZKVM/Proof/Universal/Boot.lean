import ZKVM.Proof.Universal.Host
import ZKVM.Proof.Universal.MemoryAir
import ZKVM.Proof.Universal.BatchRule

/-!
Initialization belongs to the same memory permutation as program traffic.
The public prefix writes only the ROM and the argument-presence flag.
All address chains can therefore start with zero, including untouched
RAM, both stacks, and the other ports.
-/
namespace Uxn.ZK.Proof.Universal
open Host

def blank : Store := fun _ => 0

private def romByte (x : PublicInput) (i : Nat) := (x.rom[i]?.getD 0).toBitVec
private def load (x : PublicInput) (i : Nat) : Access :=
  ⟨.ram (BitVec.ofNat 16 (256+i)),0,romByte x i⟩
private def flag (x : PublicInput) : Access :=
  ⟨.port Port.Console.type,0,if x.args.isEmpty then 0 else 1⟩

def boot (x : PublicInput) : List Access :=
  (List.range x.rom.size).map (load x) ++ [flag x]

theorem boot_length (x : PublicInput) : (boot x).length = x.rom.size + 1 := by simp [boot]

private def loaded (x : PublicInput) (n : Nat) : Store
  | .ram i => if 256 ≤ i.toNat ∧ i.toNat < 256+n then romByte x (i.toNat-256) else 0
  | _ => 0

private theorem load_step (x : PublicInput) (i : Nat) (ok : i < 0xff00) :
    loaded x i (load x i).addr = (load x i).old ∧
      (load x i).apply (loaded x i) = loaded x (i+1) := by
  have val : (BitVec.ofNat 16 (256+i)).toNat = 256+i := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  constructor
  · simp [load,loaded,val]
  · funext a
    cases a with
    | ram j =>
      by_cases eq : j = BitVec.ofNat 16 (256+i)
      · subst j
        simp [load,Access.apply,loaded,val]
      · have ne : j.toNat ≠ 256+i := fun e => eq (BitVec.eq_of_toNat_eq (e.trans val.symm))
        simp only [load,Access.apply,Function.update_apply,Loc.ram.injEq,eq,if_false,loaded]
        split_ifs <;> first | rfl | omega
    | wst | rst | port => simp [load,Access.apply,loaded]

private theorem prefix_iff (x : PublicInput) (n : Nat) (fits : n ≤ 0xff00) (xs : List Access) :
    Consistent blank ((List.range n).map (load x) ++ xs) ↔ Consistent (loaded x n) xs := by
  induction n generalizing xs with
  | zero =>
    have empty : loaded x 0 = blank := by
      funext a
      cases a <;> simp [loaded,blank]
    simp [empty]
  | succ n ih =>
    obtain ⟨old,next⟩ := load_step x n fits
    rw [List.range_succ,List.map_append,List.append_assoc,ih (by omega)]
    simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append,Consistent,old,next,true_and]

private def zeros : ByteArray := ⟨Array.replicate 65536 0⟩

private theorem zero_size : zeros.size = 65536 := by
  simp [zeros,ByteArray.size]

private theorem zero_at (i : Nat) (h : i < zeros.size) : zeros[i] = 0 := by
  rw [ByteArray.getElem_eq_getElem_data]
  exact Array.getElem_replicate _

private theorem ram (x : PublicInput) (fits : x.rom.size ≤ 0xff00) (i : Word) :
    initial x (.ram i) = loaded x x.rom.size (.ram i) := by
  simp only [initial,store,Interpreter.Frame.capture,Host.initialState,Host.State.write]
  rw [show (⟨Array.replicate 65536 0⟩ : ByteArray) = zeros from rfl,
    show 65536-256 = 65280 from rfl]
  rw [ByteArray.copySlice_eq_append,ByteArray.size_data,ByteArray.size_data,zero_size,
    Nat.sub_zero,Nat.min_eq_right fits]
  have lo : (zeros.extract 0 256).size = 256 := by rw [ByteArray.size_extract,zero_size]; decide
  have mid : (x.rom.extract 0 (0+65280)).size = x.rom.size := by
    rw [ByteArray.size_extract,Nat.zero_add,Nat.min_eq_right fits,Nat.sub_zero]
  have left : (zeros.extract 0 256 ++ x.rom.extract 0 (0+65280)).size = 256+x.rom.size := by
    rw [ByteArray.size_append,lo,mid]
  rw [getElem!_pos _ _ (by
    rw [ByteArray.size_append,left,ByteArray.size_extract,zero_size]
    omega)]
  rw [loaded]
  by_cases pre : i.toNat < 256
  · rw [ByteArray.getElem_append_left (by omega),ByteArray.getElem_append_left (by omega),
      ByteArray.getElem_extract,zero_at,if_neg (by omega)]
    rfl
  by_cases within : i.toNat < 256+x.rom.size
  · rw [ByteArray.getElem_append_left (by omega),ByteArray.getElem_append_right (by omega),
      ByteArray.getElem_extract,if_pos (by omega),romByte,getElem?_pos _ _ (by omega)]
    simp only [Nat.zero_add,lo,Option.getD_some]
  · rw [ByteArray.getElem_append_right (by omega),ByteArray.getElem_extract,zero_at,
      if_neg (by omega)]
    rfl

private theorem finish (x : PublicInput) (fits : x.rom.size ≤ 0xff00) :
    (flag x).apply (loaded x x.rom.size) = initial x := by
  funext a
  cases a with
  | ram i =>
    rw [ram x fits]
    simp [Access.apply,flag]
  | wst | rst =>
    simp [Access.apply,flag,loaded]
    rfl
  | port i =>
    change _ = ((Vector.replicate 256 (0 : Byte)).set Port.Console.type.toNat
      (if x.args.isEmpty then 0 else 1) Port.Console.type.isLt)[i.toNat]
    simp only [Access.apply,Function.update_apply,flag,Loc.port.injEq,loaded,Vector.getElem_set,
      Vector.getElem_replicate,BitVec.toNat_inj]
    by_cases h : i = Port.Console.type
    · rw [if_pos h,if_pos h.symm]
    · rw [if_neg h,if_neg (Ne.symm h)]

theorem boot_iff (x : PublicInput) (fits : x.rom.size ≤ 0xff00) (xs : List Access) :
    Consistent blank (boot x ++ xs) ↔ Consistent (initial x) xs := by
  rw [boot,List.append_assoc,prefix_iff x _ fits,List.cons_append,List.nil_append,Consistent,
    finish x fits]
  exact and_iff_right rfl

/-- The extra bit accounts for the console write at a power-of-two boundary.
The timestamp of the final possible event is strictly below the capacity. -/
def bootClockBits (x : PublicInput) := (x.rom.size + 2^(x.logSteps+4)).log2 + 1

theorem boot_clock_cap (x : PublicInput) (fits : x.rom.size ≤ 0xff00) :
    bootClockBits x ≤ max 16 (x.logSteps+4) + 1 := by
  have pos := Nat.two_pow_pos (x.logSteps+4)
  have rom := Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left 16 (x.logSteps+4))
  have steps := Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right 16 (x.logSteps+4))
  unfold bootClockBits
  apply (Nat.log2_lt (by omega)).mpr
  rw [Nat.pow_succ 2 (max 16 (x.logSteps+4))]
  omega

open MemoryAir Proximity Cpu.Air Polynomial

/-- All 70 + 2h cells, with no columns or lookups for initial values. -/
structure BootRow (R : Type) (h : Nat) where
  packet : Packet R h
  range : Lane R 18
  link : Link R h

namespace BootRow
variable {R : Type} {h : Nat}

def project (r : Row R h) : BootRow R h := ⟨r.packet,r.range,r.link⟩

def expand [Zero R] (r : BootRow R h) : Row R h :=
  ⟨r.packet,r.range,fun _ => 0,r.link⟩

theorem small [CommRing R] {d : Nat} {r : BootRow R[X] h}
    (p : r.packet.Small d) (a : Bounded d r.range) (l : r.link.Small d) :
    r.expand.Small d := ⟨p,a,fun _ => by simp [expand],l⟩

theorem lookups (f : Binary) (prev : Option (Packet f.K h)) (rs : List (BootRow f.K h)) :
    Lookups f blank prev (rs.map expand) := by
  induction rs generalizing prev with
  | nil => exact trivial
  | cons r rs ih =>
    refine ⟨?_,ih _⟩
    intro a _ _
    funext i
    simp [expand,blank,bits,liftBit]

theorem roundtrip (f : Binary) (h : Nat) (prev : Option Entry) (ys : List Entry) :
    ((witness f h blank prev ys).map project).map expand = witness f h blank prev ys := by
  induction ys generalizing prev with
  | nil => rfl
  | cons y ys ih =>
    rw [witness,List.map_cons,List.map_cons,ih]
    simp [expand,project,Row.honest,blank]
    funext i
    simp [bits,liftBit]

end BootRow

end Uxn.ZK.Proof.Universal
