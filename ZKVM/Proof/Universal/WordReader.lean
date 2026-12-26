import ZKVM.Proof.Universal.CoinBlocks
import ZKVM.Proof.Universal.Direct

/-! Within one scan, the machine reads one bit every five ticks. Resolve
the absolute clock address once per mask word. Draws crossing a scan
boundary or outside the cached starts still use the bit reader. -/
namespace Uxn.ZK.Proof
open Universal Universal.Geometry
open private Universal.Circuit.Mask.scan Universal.Circuit.Mask.push
  Universal.Circuit.Mask.packed from ZKVM.Proof.Universal.WordDraw

namespace Executable.Timing
open private Reader Reader.mk Reader.get Reader.stride Reader.starts Reader.tape Executable.Timing.starts from ZKVM.Proof.Universal.CoinBlocks

private def scanFive (r : @& Coins) (stop : Nat) : Nat → UInt64 → UInt64
  | 0, w => w
  | n+1, w =>
    let j := stop-5
    scanFive r j n (Universal.Circuit.Mask.push w (r j))

private theorem five_eq (r f : Coins) (base start n : Nat) (w : UInt64)
    (agree : ∀ i, i < n → r (base+5*i) = f (start+i)) :
    scanFive r (base+5*n) n w = Universal.Circuit.Mask.scan f start n w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [scanFive,Universal.Circuit.Mask.scan,Nat.mul_succ,← Nat.add_assoc,Nat.add_sub_cancel,
      agree n (by omega)]
    exact ih _ (fun i hi => agree i (by omega))

@[noinline] private def fetch (a : @& Reader) (start : Nat) : UInt64 :=
  let q := start/(Reader.stride a)
  let i := start%(Reader.stride a)
  if ok : q < (Reader.starts a).size then
    if i+64 ≤ (Reader.stride a) then scanFive (Reader.tape a) ((Reader.starts a)[q]+5*i+5*64) 64 0
    else Universal.Circuit.Mask.scan (Reader.get a) start 64 0
  else Universal.Circuit.Mask.scan (Reader.get a) start 64 0

private theorem fetch_eq (a : Reader) (start : Nat) :
    fetch a start = Universal.Circuit.Mask.scan (Reader.get a) start 64 0 := by
  unfold fetch
  dsimp only
  split
  · rename_i ok
    split
    · rename_i room
      apply five_eq
      intro i hi
      have pos : 0 < (Reader.stride a) := by omega
      have small : start%(Reader.stride a)+i < (Reader.stride a) := by omega
      have div : (start+i)/(Reader.stride a) = start/(Reader.stride a) := by
        conv => lhs; rw [← Nat.div_add_mod start (Reader.stride a),Nat.add_assoc]
        rw [Nat.mul_add_div pos,Nat.div_eq_of_lt small,Nat.add_zero]
      have rem : (start+i)%(Reader.stride a) = start%(Reader.stride a)+i := by
        conv => lhs; rw [← Nat.div_add_mod start (Reader.stride a),Nat.add_assoc]
        rw [Nat.mul_add_mod,Nat.mod_eq_of_lt small]
      simp only [Reader.get,div,rem,dif_pos ok,Nat.mul_add,Nat.add_assoc]
    · rfl
  · rfl

structure WordTape where
  atBit : Coins
  atWord : Nat → UInt64
  correct : ∀ start, atWord start = Universal.Circuit.Mask.scan atBit start 64 0

@[noinline] def words (r : Coins) (start b m length : Nat) (_pos : 1 ≤ b) : WordTape :=
  let w := width b m
  let a := Reader.mk r start b m w (Executable.Timing.starts start b m (length/w))
  ⟨(Reader.get a),fetch a,fetch_eq a⟩

theorem words_eq (r : Coins) (start b m length : Nat) (pos : 1 ≤ b) :
    (words r start b m length pos).atBit = fun j => r (start + position b m j) :=
  indexed_eq r start b m length pos

end Executable.Timing

namespace Universal.Circuit
open Executable.Timing
open private draw drawBits from ZKVM.Proof.Universal.Random
open private maskCells from ZKVM.Proof.Universal.Direct

private def readWord (c h : Nat) (a : WordTape) (start : Nat) : Scalar c h :=
  if eq : (FieldAt c h).width = 64 then (a.atWord start).toBitVec.cast eq.symm
  else draw (FieldAt c h) a.atBit start

private theorem readWord_eq (c h : Nat) (a : WordTape) (start : Nat) :
    readWord c h a start = wordDraw c h a.atBit start := by
  simp only [readWord,wordDraw,Universal.Circuit.Mask.packed,a.correct]

private def wordCells (c h : Nat) (a : WordTape) (j : Nat) : Cells c h :=
  let width := (FieldAt c h).width
  let start := j*2^h
  Coset.fill (d := h) fun i => readWord c h a ((start+i.val)*width)

private theorem wordCells_eq (c h : Nat) (a : WordTape) (j : Nat) :
    wordCells c h a j = maskCells c h a.atBit j := by
  simp only [wordCells,maskCells,readWord_eq]
  rfl

def scheduled (n c h k l s : Nat) (a : WordTape) : Randomness c h k l s where
  base j := wordCells c h a j.val
  aux j := wordCells c h a (k+j.val)
  quotient j := wordCells c h a (k+l+j.val)
  left := wordCells c h a (k+l+s)
  right := wordCells c h a (k+l+s+1)
  salt j i := drawBits a.atBit
    ((k+l+s+2)*2^h*(FieldAt c h).width + (j.val*2^(h+4)+rowIndex i)*(3*n)) (3*n)

theorem scheduled_eq (n c h k l s : Nat) (a : WordTape) :
    scheduled n c h k l s a = direct n c h k l s a.atBit := by
  simp only [scheduled,direct,wordCells_eq]

end Universal.Circuit
end Uxn.ZK.Proof
