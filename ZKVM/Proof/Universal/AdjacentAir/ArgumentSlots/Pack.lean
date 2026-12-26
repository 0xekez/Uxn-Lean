import ZKVM.Proof.Universal.AdjacentAir.ArgumentSlots.Fill
import ZKVM.Proof.Universal.Cpu.Layout
import ZKVM.Proof.Universal.MemoryAir.Pack

/-! Pack the active bit, argument index, UTF-8 offset, byte and final
flag in that order. Numeric lanes use least significant bit first.
Inactive packets map to zero, disjoint from every genuine packet. -/
namespace Uxn.ZK.Proof.Universal.AdjacentAir.ArgumentSlots
open Arguments Proximity Cpu.Air Cpu.Layout Polynomial
variable {R S : Type} {d n : Nat}

def width (d : Nat) := 1+(d+(d+(8+1)))

theorem width_eq (d : Nat) : width d = 2*d+10 := by unfold width; omega

structure PortBits (R : Type) (d : Nat) where
  active : R
  index : Lane R d
  offset : Lane R d
  value : Lane R 8
  final : R

def lanes : Cpu.Layout R (width d) (PortBits R d) :=
  (pair scalar (pair (word d) (pair (word d) (pair (word 8) scalar)))).trans
    ⟨fun ⟨a,b,c,v,f⟩ => ⟨a,b,c,v,f⟩,fun w => (w.active,w.index,w.offset,w.value,w.final),
      fun _ => rfl,fun _ => rfl⟩

def PortBits.map (g : R → S) (w : PortBits R d) : PortBits S d :=
  ⟨g w.active,g ∘ w.index,g ∘ w.offset,g ∘ w.value,g w.final⟩

theorem lanes_map (w : PortBits R d) (g : R → S) :
    lanes.symm (w.map g) = g ∘ lanes.symm w := by
  apply lanes.injective
  rw [Equiv.apply_symm_apply]
  have eq : lanes (g ∘ lanes.symm w) = (lanes (lanes.symm w)).map g := rfl
  rw [eq,Equiv.apply_symm_apply]

def raw (d : Nat) (p : Packet) : PortBits Bool d :=
  ⟨true,fun j => p.index.testBit j.val,fun j => p.offset.testBit j.val,
    fun j => p.cell.value.toBitVec.getLsbD j.val,p.cell.final⟩

def port (R : Type) [One R] [Zero R] (d : Nat) (p : Packet) : PortBits R d :=
  ⟨1,bits R (BitVec.ofNat d p.index),bits R (BitVec.ofNat d p.offset),
    bits R p.cell.value.toBitVec,liftBit p.cell.final⟩

theorem port_eq (R : Type) [One R] [Zero R] (d : Nat) (p : Packet) :
    port R d p = (raw d p).map liftBit := by
  have term (x : Nat) :
      bits R (BitVec.ofNat d x) = fun j => liftBit (x.testBit j.val) := by
    funext j
    simp only [bits,BitVec.getLsbD_ofNat,decide_eq_true j.isLt,Bool.true_and]
  rw [port,term,term]
  rfl

def Fits (d : Nat) (p : Packet) := p.index < 2^d ∧ p.offset < 2^d

private theorem number {x y : Nat} (hx : x < 2^d) (hy : y < 2^d)
    (eq : (fun j : Fin d => x.testBit j.val) = fun j => y.testBit j.val) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases low : i < d
  · exact congrFun eq ⟨i,low⟩
  · have bound : 2^d ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (hx.trans_le bound),Nat.testBit_lt_two_pow (hy.trans_le bound)]

private theorem raw_inj {p q : Packet} (hp : Fits d p) (hq : Fits d q)
    (eq : raw d p = raw d q) : p = q := by
  have i := number hp.1 hq.1 (congrArg PortBits.index eq)
  have j := number hp.2 hq.2 (congrArg PortBits.offset eq)
  have byte : p.cell.value.toBitVec = q.cell.value.toBitVec := by
    apply BitVec.eq_of_getLsbD_eq
    intro z lt
    exact congrFun (congrArg PortBits.value eq) ⟨z,lt⟩
  have v : p.cell.value = q.cell.value := congrArg UInt8.ofBitVec byte
  have f : p.cell.final = q.cell.final := congrArg PortBits.final eq
  rcases p with ⟨_,_,⟨_,_⟩⟩
  rcases q with ⟨_,_,⟨_,_⟩⟩
  simp_all only

def extend (m : Nat) (a : Lane Bool n) (j : Fin m) : Bool :=
  if lt : j.val < n then a ⟨j.val,lt⟩ else false

private theorem extend_inj {m : Nat} (wide : n ≤ m) :
    Function.Injective (extend (n := n) m) := by
  intro a b eq
  funext i
  have atBit := congrFun eq ⟨i.val,i.isLt.trans_le wide⟩
  simpa [extend] using atBit

def pack (f : Binary) (d : Nat) (p : Packet) : f.K :=
  f.encode (extend f.width (lanes.symm (raw d p)))

def encode (f : Binary) (d : Nat) : Option Packet → f.K
  | none => 0
  | some p => pack f d p

theorem pack_inj (f : Binary) (wide : width d ≤ f.width) {p q : Packet}
    (hp : Fits d p) (hq : Fits d q) (eq : pack f d p = pack f d q) : p = q :=
  raw_inj hp hq (lanes.symm.injective (extend_inj wide (f.encode.injective eq)))

private theorem encode_zero (f : Binary) : f.encode (fun _ => false) = 0 := by
  have eq := f.additive (fun _ => false) (fun _ => false)
  exact add_left_cancel (eq.symm.trans (add_zero _).symm)

theorem pack_ne_zero (f : Binary) (wide : width d ≤ f.width) (p : Packet) :
    pack f d p ≠ 0 := by
  have pos : 0 < width d := by unfold width; omega
  intro zero
  rw [pack,← encode_zero f] at zero
  have eq := congrFun (f.encode.injective zero) ⟨0,pos.trans_le wide⟩
  simp only [extend,dif_pos pos] at eq
  exact Bool.noConfusion (show true = false from eq)

def linear [CommRing R] (b a : Lane R n) := ∑ i, b i * a i

private theorem partial_sum (f : Binary) (v : Lane Bool n) (s : Finset (Fin n)) :
    (∑ i ∈ s, MemoryAir.basis f n i * liftBit (v i)) =
      f.encode (fun j => decide (∃ i ∈ s, j.val = i.val) && extend f.width v j) := by
  induction s using Finset.induction_on with
  | empty => simp [encode_zero]
  | @insert i s hs ih =>
    rw [Finset.sum_insert hs,ih]
    have hit (j : Fin f.width) (eq : j.val = i.val) : extend f.width v j = v i := by
      rw [extend,dif_pos (show j.val < n by omega)]
      exact congrArg v (Fin.ext eq)
    have one : MemoryAir.basis f n i * liftBit (v i) =
        f.encode (fun j => decide (j.val = i.val) && extend f.width v j) := by
      cases hv : v i
      · rw [show liftBit false = (0 : f.K) from rfl,mul_zero,← encode_zero f]
        apply congrArg f.encode
        funext j
        by_cases eq : j.val = i.val
        · simp [eq,hit j eq,hv]
        · simp [eq]
      · rw [show liftBit true = (1 : f.K) from rfl,mul_one]
        apply congrArg f.encode
        funext j
        by_cases eq : j.val = i.val
        · simp [eq,hit j eq,hv]
        · simp [eq]
    rw [one,← f.additive]
    apply congrArg f.encode
    funext j
    by_cases eq : j.val = i.val
    · have absent : ¬ ∃ k ∈ s, i.val = k.val :=
        fun ⟨k,hk,same⟩ => hs ((Fin.ext same : i = k).symm ▸ hk)
      simp [xorBits,eq,absent]
    · simp [xorBits,eq]

theorem linear_pack (f : Binary) (d : Nat) (p : Packet) :
    linear (MemoryAir.basis f (width d)) (lanes.symm (port f.K d p)) = pack f d p := by
  rw [port_eq,lanes_map,linear,pack]
  simp only [Function.comp_apply,partial_sum]
  apply congrArg f.encode
  funext i
  by_cases small : i.val < width d
  · have hit : ∃ j ∈ (Finset.univ : Finset (Fin (width d))), i.val = j.val :=
      ⟨⟨_,small⟩,Finset.mem_univ _,rfl⟩
    rw [decide_eq_true hit,Bool.true_and]
  · simp [extend,small]

end Uxn.ZK.Proof.Universal.AdjacentAir.ArgumentSlots
