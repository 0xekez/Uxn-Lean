import ZKVM.Transparent.Inspector

/-! One portable file. The public output is encoded as the specification
encodes a receipt with empty payload, one byte per bit. Byte 2 terminates
this header. The STARK body follows verbatim. -/
namespace Uxn.ZK.Transparent.Wire
open Proof.Universal.Scale
open Code (bits)

def header (y : PublicOutput) := shrink (bits (Receipt.mk y ByteArray.empty))

def serialize (z : Receipt) := header z.output ++ ByteArray.mk #[2] ++ z.proofBytes

/-- Inspect only the header bytes. Taking the data projection of the
whole receipt would first allocate an array slot per proof byte. -/
private def scan (b : ByteArray) (i : Nat) : Nat :=
  if h : i < b.size then
    if b[i] == 2 then i else scan b (i+1)
  else b.size
termination_by b.size-i

private theorem scan_eq (b : ByteArray) (i : Nat) (le : i ≤ b.data.findIdx (· == 2)) :
    scan b i = b.data.findIdx (· == 2) := by
  have top : b.data.findIdx (· == 2) ≤ b.size := Array.findIdx_le_size
  rw [scan]
  split
  · next h =>
    rcases le.eq_or_lt with eq|lt
    · subst i
      rw [if_pos (show b[b.data.findIdx (· == 2)] == 2 from
        Array.findIdx_getElem (w := h))]
    · have no : (b[i] == 2) = false := Array.not_of_lt_findIdx lt
      rw [no, if_neg (by decide : ¬false = true)]
      exact scan_eq b (i+1) lt
  · omega
termination_by b.size-i

@[simp] private theorem scan_start (b : ByteArray) :
    scan b 0 = b.data.findIdx (· == 2) := scan_eq b 0 (Nat.zero_le _)

def parse (b : ByteArray) : Option Receipt := do
  let i := scan b 0
  guard (i < b.size)
  let h := b.extract 0 i
  let z ← readReceipt (expand h)
  guard ((header z.output).data == h.data)
  return ⟨z.output,b.extract (i+1) b.size⟩

private theorem boundary (y : PublicOutput) (p : ByteArray) :
    (header y ++ ByteArray.mk #[2] ++ p).data.findIdx (· == 2) = (header y).size := by
  have clear : (header y).data.findIdx (· == 2) = (header y).data.size := by
    apply Array.findIdx_eq_size.mpr
    intro x hx
    obtain ⟨i,_,rfl⟩ := Array.mem_map.mp hx
    cases i <;> decide
  rw [ByteArray.data_append,ByteArray.data_append,Array.findIdx_append,Array.findIdx_append,clear]
  rw [if_neg (Nat.lt_irrefl _),show (#[2] : Array UInt8).findIdx (· == 2) = 0 by
      apply (Array.findIdx_eq (by decide)).mpr
      exact ⟨by decide,fun _ h => by omega⟩,
    Nat.zero_add,Array.size_append,if_pos (Nat.lt_add_of_pos_right (by decide))]
  rfl

theorem roundtrip (z : Receipt) : parse (serialize z) = some z := by
  obtain ⟨y,p⟩ := z
  let h := header y
  let tag := ByteArray.mk #[2]
  have cut : (h ++ tag ++ p).extract 0 h.size = h := by
    rw [ByteArray.append_assoc,ByteArray.extract_append]
    simp
  have tail : (h ++ tag ++ p).extract (h.size + 1) (h ++ tag ++ p).size = p := by
    apply ByteArray.ext
    rw [show h.size + 1 = (h ++ tag).size by rw [ByteArray.size_append]; rfl]
    rw [ByteArray.data_extract,ByteArray.data_append,ByteArray.size_append (a := h ++ tag) (b := p)]
    change ((h ++ tag).data ++ p.data).extract (h ++ tag).data.size
      ((h ++ tag).data.size + p.data.size) = _
    rw [Array.extract_append_right]
    simp
  have fits : h.size < (h ++ tag ++ p).size := by
    rw [ByteArray.size_append,ByteArray.size_append,show tag.size = 1 from rfl]
    omega
  have read : readReceipt (expand h) = some ⟨y,ByteArray.empty⟩ := by
    rw [show h = shrink (bits (Receipt.mk y ByteArray.empty)) from rfl,expand_shrink,readReceipt_bits]
  simp only [serialize,parse,scan_start,boundary]
  simp [h,tag] at cut tail fits read
  simp [fits,cut,read,tail,guard]

theorem canonical {b : ByteArray} {z : Receipt} (ok : parse b = some z) :
    serialize z = b := by
  let i := b.data.findIdx (· == 2)
  by_cases hi : i < b.size
  · have hit : b.data[i] = 2 := beq_iff_eq.mp (Array.findIdx_getElem (w := hi))
    have sep : b.extract i (i+1) = ByteArray.mk #[2] := by
      apply ByteArray.ext
      rw [ByteArray.data_extract]
      apply Array.ext
      · rw [Array.size_extract]
        change min (i+1) b.size - i = 1
        omega
      intro j a hj
      have e : j = 0 := by change j < 1 at hj; omega
      subst j
      rw [Array.getElem_extract]
      exact hit
    cases read : readReceipt (expand (b.extract 0 i)) with
    | none => simp [parse,hi,read,guard,i] at ok
    | some y =>
      by_cases head : (header y.output).data = (b.extract 0 i).data
      · have e : z = ⟨y.output,b.extract (i+1) b.size⟩ := by
          simpa [parse,hi,read,head,guard,i] using ok.symm
        rw [e,serialize,ByteArray.ext head,← sep,ByteArray.extract_append_extract,
          Nat.zero_min,max_eq_right (by omega),ByteArray.extract_append_extract,
          Nat.zero_min,max_eq_right (by omega)]
        exact ByteArray.ext (by rw [ByteArray.data_extract]; exact Array.extract_size)
      · rw [ByteArray.data_extract] at head
        simp [parse,hi,read,head,guard,i] at ok
  · simp [parse,hi,guard,i] at ok

def verify (n : Nat) (x : PublicInput) (b : ByteArray) :=
  match parse b with
  | none => false
  | some z => Inspector.inspect n x z

end Uxn.ZK.Transparent.Wire

namespace Uxn.ZK.Transparent.Expanded

variable (n : Nat) (x : PublicInput)

theorem verify_eq (z : Receipt) :
    Proof.Seed.verify publicHash n x z = (impl.val publicHash.bit).verify n x z := by
  change _ = Proof.Seed.verify (.single publicHash.bit) n x z
  rw [← publicHash.canonical]

theorem verify_serialized (z : Receipt) :
    Wire.verify n x (Wire.serialize z) = (impl.val publicHash.bit).verify n x z := by
  simp only [Wire.verify,Wire.roundtrip,Inspector.inspect_eq]
  exact verify_eq ..

theorem accepted (data : ByteArray) :
    Wire.verify n x data = true ↔
      ∃ z, data = Wire.serialize z ∧ (impl.val publicHash.bit).verify n x z = true := by
  constructor
  · unfold Wire.verify
    cases read : Wire.parse data with
    | none => simp
    | some z =>
      simp only [Inspector.inspect_eq]
      exact fun h => ⟨z,(Wire.canonical read).symm,(verify_eq ..).symm.trans h⟩
  · rintro ⟨z,rfl,h⟩
    exact (verify_serialized ..).trans h

end Uxn.ZK.Transparent.Expanded
