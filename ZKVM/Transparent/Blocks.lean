import ZKVM.Transparent.Seeded

/-! Reuse a SHAKE state within a range of 2^23 consecutive blocks.
Only a single high part is cached. The last block in a range uses
the same little-endian addressing convention as the first. -/
namespace Uxn.ZK.Transparent.Expanded
open Proof.Seed
open Proof.Compute (digits)
open Proof.Universal.Scale (tape)
open private Proof.Seed.block Proof.Seed.tagged Proof.Seed.select Proof.Seed.answer
  from ZKVM.Proof.Seed.Family
open private Proof.Seed.extract_index from ZKVM.Proof.Seed.Family
open private Proof.Universal.Scale.byte from ZKVM.Proof.Universal.Scale.EntropyWord
open private domain from ZKVM.Transparent.System

variable (d : Nat) (t : Bits)

private def prepare (page : Nat) : Shake.Context :=
  Proof.Seed.tagged domain 1 (t ++ digits (d-32) page)

private def bytes (j : Nat) := Proof.Seed.block (prepare d t (j / 2^23)) (j % 2^23)

private theorem low (h : 32 ≤ d) (i : Nat) :
    (digits d i).take 32 = Code.wordBits (BitVec.ofNat 32 i) := by
  rw [← Proof.Stream.word]
  apply List.ext_getElem
  · simp [min_eq_left h]
  intro j a b
  rw [List.getElem_take]
  simp only [digits,List.getElem_ofFn]
  rfl

private theorem high (i : Nat) :
    (digits d i).drop 32 = digits (d-32) (i / 2^32) := by
  apply List.ext_getElem
  · simp
  intro j a b
  rw [List.getElem_drop]
  simp only [digits,List.getElem_ofFn,Proof.Routing.bits,Nat.testBit_div_two_pow,Nat.add_comm 32]

theorem selected (b : ByteArray) (i : Nat) :
    Proof.Seed.select b i = tape b (i % 512) := by
  have eq : b[i%512/8]?.getD 0 = Proof.Universal.Scale.byte b (i%512/8) := by
    unfold Proof.Universal.Scale.byte
    split <;> simp_all
  apply Bool.eq_iff_iff.mpr
  simp only [Proof.Seed.select,eq,Proof.Universal.Scale.tape,Nat.testBit,bne_iff_ne,Ne]
  rw [← UInt8.toNat_inj,UInt8.toNat_and,UInt8.toNat_shiftRight,
    UInt8.toNat_ofNat',Nat.mod_mod_of_dvd i (by decide : 8 ∣ 512)]
  simp only [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 256),Nat.mod_mod]
  rw [Nat.and_comm]
  rfl

theorem byte_at (h : 32 ≤ d) (i : Nat) :
    tape (bytes d t (i/512)) (i%512) = publicHash.bit (key d t i) := by
  have len : (Code.wordBits (BitVec.ofNat 32 i)).length = 32 := by simp [Code.wordBits]
  have hi : i / 512 / 2^23 = i / 2^32 := by omega
  have lo : i % 2^32 / 512 = i / 512 % 2^23 := by omega
  change _ = Proof.Seed.answer domain (key d t i)
  simp only [Proof.Seed.answer,key,index,low d h,high,List.append_assoc,
    List.take_left' len,List.drop_left' len,len,if_true,Proof.Seed.extract_index,
    lo,selected,bytes,prepare,hi,Nat.mod_mod_of_dvd i (by decide : 512 ∣ 2^32)]

structure Page where
  number : Nat
  state : Shake.Context
  valid : state = prepare d t number

def page (j : Nat) : Page d t := ⟨j/2^23,prepare d t (j/2^23),rfl⟩

@[noinline] def load (p : Page d t) (j : Nat) : ByteArray :=
  if j/2^23 = p.number then Proof.Seed.block p.state (j%2^23)
  else bytes d t j

theorem load_eq (p : Page d t) (j : Nat) : load d t p j = bytes d t j := by
  unfold load
  split
  · next eq => rw [p.valid,← eq]; rfl
  · rfl

theorem load_bit (h : 32 ≤ d) (p : Page d t) (j i : Nat) (lt : i < 512) :
    tape (load d t p j) i = publicHash.bit (key d t (j*512+i)) := by
  rw [load_eq,← byte_at d t h,show (j*512+i)/512 = j by omega,show (j*512+i)%512 = i by omega]

end Uxn.ZK.Transparent.Expanded
