import ZKVM.Proof.Universal.Memory
import ZKVM.Proof.Universal.Batch
import ZKVM.Proof.Proximity.Binary

/-!
The chronological and address-ordered witnesses are committed before
sampling the product challenge. Pack each event in one binary field
element. Multiplication checks the permutation without sorting, dividing,
or scanning an address space. Both columns may have arbitrary proposed
partial products, chosen *after* the challenge.
-/
namespace Uxn.ZK.Proof.Universal.MemoryPackets
open Proximity

private theorem addr_bound (a : Loc) : a.code < 131072 := by
  cases a <;> simp only [Loc.code] <;> omega

/-- From low to high, eight new bits, eight old bits, seventeen address
bits (including the bank), then the untruncated timestamp. -/
def pack (e : Entry) : Nat :=
  ((e.2 * 131072 + e.1.addr.code) * 256 + e.1.old.toNat) * 256 + e.1.new.toNat

theorem pack_lt_iff (e : Entry) (h : Nat) : pack e < 2^(33+h) ↔ e.2 < 2^h := by
  have := addr_bound e.1.addr
  rw [pack,Nat.pow_add]
  omega

theorem pack_injective : Function.Injective pack := by
  rintro ⟨⟨a,b,c⟩,i⟩ ⟨⟨d,e,f⟩,j⟩ eq
  simp only [pack] at eq
  have := addr_bound a
  have := addr_bound d
  have addr : a = d := Loc.code_injective (by omega)
  have old : b = e := BitVec.eq_of_toNat_eq (by omega)
  have new : c = f := BitVec.eq_of_toNat_eq (by omega)
  have time : i = j := by omega
  rw [addr,old,new,time]

/-- Use binary coordinates directly. A natural number cast into a
characteristic-two field would discard every bit except the low bit. -/
def encode (f : Binary) (e : Entry) : f.K :=
  let n := pack e
  f.encode (fun i => n.testBit i.val)

theorem encode_injOn (f : Binary) {h : Nat} (fits : 33 + h ≤ f.width) :
    Set.InjOn (encode f) {e | e.2 < 2^h} := by
  intro x hx y hy same
  apply pack_injective
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < f.width
  · exact congrFun (f.encode.injective same) ⟨i,inside⟩
  have bound : 2^(33+h) ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow (((pack_lt_iff x h).mpr hx).trans_le bound),
    Nat.testBit_lt_two_pow (((pack_lt_iff y h).mpr hy).trans_le bound)]

/-- The top coordinate really is needed. For zero clock bits it separates
RAM zero from the working stack. With a positive clock width it separates
two visits to RAM zero. -/
theorem encode_injOn_iff (f : Binary) (h : Nat) :
    Set.InjOn (encode f) {e | e.2 < 2^h} ↔ 33 + h ≤ f.width := by
  refine ⟨fun inj => ?_,encode_injOn f⟩
  by_contra short
  have high : ∃ e : Entry, pack e = 2^(32+h) := by
    cases h with
    | zero => exact ⟨(⟨.wst 0,0,0⟩,0),rfl⟩
    | succ k =>
      refine ⟨(⟨.ram 0,0,0⟩,2^k),?_⟩
      rw [show 32 + (k + 1) = 33 + k by omega,Nat.pow_add]
      simp [pack,Loc.code]
      omega
  obtain ⟨e,top⟩ := high
  have bound : e.2 < 2^h := by
    rw [← pack_lt_iff,top]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  let low : Entry := (⟨.ram 0,0,0⟩,0)
  have zero : pack low = 0 := by simp [low,pack,Loc.code]
  have same : encode f e = encode f low := by
    apply congrArg f.encode
    funext i
    rw [top,zero,Nat.testBit_two_pow_of_ne (by omega),Nat.zero_testBit]
  have eq : e = low := inj bound (Nat.two_pow_pos h) same
  rw [← eq] at zero
  exact (Nat.two_pow_pos (32+h)).ne' (top.symm.trans zero)

variable {K : Type} [Field K]

/-- A single forward scan of each column, with no polynomial allocation. -/
def rows (enc : Entry → K) (xs ys : List Entry) (z : K) : List K × List K :=
  (scan z (xs.map enc),scan z (ys.map enc))

def Checked (enc : Entry → K) (xs ys : List Entry) (z : K) (rs : List K × List K) : Prop :=
  ∃ last : K, Accumulates z (xs.map enc) rs.1 1 last ∧ Accumulates z (ys.map enc) rs.2 1 last

theorem rows_checked (enc : Entry → K) {xs ys : List Entry} (p : xs.Perm ys) (z : K) :
    Checked enc xs ys z (rows enc xs ys z) := by
  refine ⟨_, ((scan_law K).1 z (xs.map enc)).2, ?_⟩
  rw [product_perm z (p.map enc)]
  exact ((scan_law K).1 z (ys.map enc)).2

omit [Field K] in
theorem perm_of_encoded {enc : Entry → K} {xs ys : List Entry}
    (inj : Set.InjOn enc {e | e ∈ xs ∨ e ∈ ys})
    (p : (xs.map enc).Perm (ys.map enc)) : xs.Perm ys := by
  let _ : Nonempty Entry := ⟨(⟨.ram 0,0,0⟩,0)⟩
  let back := Function.invFunOn enc {e | e ∈ xs ∨ e ∈ ys}
  have left : xs.map (back ∘ enc) = xs.map id :=
    List.map_congr_left fun _ mem => inj.leftInvOn_invFunOn (.inl mem)
  have right : ys.map (back ∘ enc) = ys.map id :=
    List.map_congr_left fun _ mem => inj.leftInvOn_invFunOn (.inr mem)
  simpa only [List.map_map,left,right,List.map_id] using p.map back

/-- The time bound must hold on the claimed sorted trace too. Its clocks
are chosen by the prover, unlike the indices in the chronological trace. -/
theorem encode_injOn_trace (f : Binary) {h : Nat} (fits : 33 + h ≤ f.width)
    {xs : List Access} {ys : List Entry}
    (size : xs.length ≤ 2^h) (clocks : ∀ e ∈ ys, e.2 < 2^h) :
    Set.InjOn (encode f) {e | e ∈ xs.zipIdx ∨ e ∈ ys} := by
  apply (encode_injOn f fits).mono
  rintro e (mem|mem)
  · exact (List.snd_lt_of_mem_zipIdx mem).trans_le size
  · exact clocks e mem

end Uxn.ZK.Proof.Universal.MemoryPackets
