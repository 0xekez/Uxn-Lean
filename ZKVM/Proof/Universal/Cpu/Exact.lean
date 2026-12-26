import ZKVM.Proof.Universal.Cpu.Transition
import ZKVM.Proof.Universal.Memory

/-! Exact recovery of a valid bus transaction from a physical row.
The length conditions rule out truncating another, longer transaction. -/
namespace Uxn.ZK.Proof.Universal.Cpu
open Air Proximity
variable {R : Type} [Field R]

private theorem addr_injective : Function.Injective (fun a : Loc => BitVec.ofNat 17 a.code) := by
  have h (a : Loc) : a.code < 2^17 := by
    cases a <;> simp only [Loc.code] <;> omega
  intro x y e
  have eq := congrArg BitVec.toNat e
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (h _)] at eq
  exact Loc.code_injective eq

theorem Slot.encode_injective : Function.Injective (encode R) := by
  rintro (_|⟨a,b,c⟩) (_|⟨x,y,z⟩) <;> simp [encode,bits_injective.eq_iff,
    show ∀ x y : Loc, BitVec.ofNat 17 x.code = BitVec.ofNat 17 y.code ↔ x=y from
      fun _ _ => addr_injective.eq_iff]

theorem Registers.encode_injective : Function.Injective (encode R) := by
  rintro ⟨a,b,c,d,(_|e),g⟩ ⟨u,v,w,x,(_|y),z⟩ <;>
    simp [encode,bits_injective.eq_iff,liftBit]

private theorem writes_cases {xs : List Host.Write} (h : xs.length ≤ 1) :
    xs = [] ∨ (∃ b, xs = [.stdout b]) ∨ ∃ b, xs = [.stderr b] := by
  cases xs with
  | nil => exact .inl rfl
  | cons x xs =>
    cases xs with
    | nil => cases x <;> simp
    | cons => simp at h

theorem Retirement.encode_injective {x y : Retire} (hx : x.writes.length ≤ 1)
    (hy : y.writes.length ≤ 1) (e : encode R x = encode R y) : x = y := by
  obtain ⟨a,b,c⟩ := x
  obtain ⟨u,v,w⟩ := y
  change c.length ≤ 1 at hx
  change w.length ≤ 1 at hy
  rcases writes_cases hx with rfl|⟨x,rfl⟩|⟨x,rfl⟩ <;>
    rcases writes_cases hy with rfl|⟨y,rfl⟩|⟨y,rfl⟩ <;>
    simp [encode,Registers.encode_injective.eq_iff,bits_injective.eq_iff,lift_injective.eq_iff,
      UInt8.toBitVec_inj] at e ⊢ <;> exact e

theorem Row.encode_injective {r s : Regs} {xs ys : List Access} {x y : Retire}
    (hx : xs.length ≤ 13) (hy : ys.length ≤ 13)
    (hu : x.writes.length ≤ 1) (hv : y.writes.length ≤ 1)
    (e : encode R r xs x = encode R s ys y) :
    r = s ∧ xs = ys ∧ x = y := by
  obtain ⟨a,b,c⟩ := Row.mk.inj e
  refine ⟨Registers.encode_injective a, List.ext_getElem? ?_,Retirement.encode_injective hu hv c⟩
  intro i
  by_cases h : i < 13
  · exact Slot.encode_injective (congrFun b ⟨i,h⟩)
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

theorem Body.correct (f : Binary) (r : Regs) (xs : List Access) (t : Retire)
    (hx : xs.length ≤ 13) (ht : t.writes.length ≤ 1) :
    (∃ w : Aux f.K, Vanish (Body.mk (Row.encode f.K r xs t) w).residuals) ↔
      Bus.Matches (cpu r) xs t := by
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨s,ys,u,e,m,hy,hu⟩ := sound f _ h
    obtain ⟨rfl,rfl,rfl⟩ := Row.encode_injective hx hy ht hu e
    exact m
  · intro h
    exact ⟨_,complete f r xs t h⟩

end Uxn.ZK.Proof.Universal.Cpu
