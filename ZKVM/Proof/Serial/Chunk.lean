import ZKVM.Proof.Serial.Form
import ZKVM.Proof.Routing.Address

/-! Rice coding for authentication path fields. A unary quotient and
eight remainder bits encode any natural length, including zero. Only
the quotient is unary, so each 256 payload bits cost one extra bit. -/
namespace Uxn.ZK.Proof.Serial
open Additive.Entropy

def chunkCost (n : Nat) := n + n/256 + 9

theorem chunkCost_mono {m n : Nat} (le : m ≤ n) : chunkCost m ≤ chunkCost n := by
  unfold chunkCost
  omega

theorem chunkCost_overhead (n : Nat) (large : 560 ≤ n) :
    50 * (chunkCost n - n) ≤ n := by
  unfold chunkCost
  omega

namespace Chunk

def low (n : Nat) := List.ofFn (Routing.bits 8 (n%256))

@[simp] theorem length_low (n : Nat) : (low n).length = 8 := List.length_ofFn

def value (bs : Bits) := number (fun j : Fin 8 => bs[j.val]?.getD false)

@[simp] theorem value_low (n : Nat) : value (low n) = n%256 := by
  have eq : (fun j : Fin 8 => (low n)[j.val]?.getD false) = Routing.bits 8 (n%256) := by
    funext i
    have small : i.val < (low n).length := by rw [length_low]; exact i.isLt
    rw [List.getElem?_eq_getElem small]
    simp only [low,List.getElem_ofFn,Option.getD_some]
  rw [value,eq]
  exact Routing.number_bits (Nat.mod_lt n (show 0 < 256 by decide))

theorem value_lt (bs : Bits) : value bs < 256 :=
  number_lt (fun j : Fin 8 => bs[j.val]?.getD false)

theorem low_value (bs : Bits) (len : bs.length = 8) : low (value bs) = bs := by
  rw [low,Nat.mod_eq_of_lt (value_lt bs),value,Routing.bits_number]
  apply List.ext_getElem
  · rw [List.length_ofFn,len]
  · intro j _ small
    rw [List.getElem_ofFn]
    simp only [List.getElem?_eq_getElem small,Option.getD_some]

def size (q : Nat) (bs : Bits) := 256*q + value (bs.take 8)

theorem take_low (n : Nat) (rest : Bits) : (low n ++ rest).take 8 = low n :=
  (length_low n) ▸ List.take_left

theorem drop_low (n : Nat) (rest : Bits) : (low n ++ rest).drop 8 = rest :=
  (length_low n) ▸ List.drop_left

theorem size_low (n : Nat) (rest : Bits) : size (n/256) (low n ++ rest) = n := by
  rw [size,take_low,value_low,Nat.div_add_mod]

theorem split_size (q : Nat) (bs : Bits) (len : (bs.take 8).length = 8) :
    size q bs / 256 = q ∧ low (size q bs) = bs.take 8 := by
  have short := value_lt (bs.take 8)
  unfold size
  refine ⟨by omega,?_⟩
  rw [low,show (256*q+value (bs.take 8))%256 = value (bs.take 8)%256 by omega]
  exact low_value _ len

end Chunk

open Chunk

def Form.chunk : Form Bits where
  put x := Form.nat.put (x.length/256) ++ low x.length ++ x
  get s := do
    let (q,t) ← Form.nat.get s
    let n := size q t
    let x := (t.drop 8).take n
    if (t.take 8).length = 8 ∧ x.length = n then some (x,(t.drop 8).drop n) else none
  read x rest := by
    rw [List.append_assoc,List.append_assoc,Form.read]
    simp only [Option.bind_eq_bind,Option.bind,take_low,length_low,drop_low,size_low,
      List.take_left,List.drop_left,and_self,if_true]

@[simp] theorem Form.length_chunk (x : Bits) :
    (Form.chunk.put x).length = chunkCost x.length := by
  simp only [Form.chunk,List.length_append,Form.length_nat,length_low,chunkCost]
  omega

end Uxn.ZK.Proof.Serial
