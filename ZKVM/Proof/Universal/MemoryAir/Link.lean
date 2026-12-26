import ZKVM.Proof.Universal.MemoryAir.Packet

/-!
Local memory transitions. A larger address resets the byte from a
separate initial-memory lookup. Otherwise require identical addresses,
a strictly larger timestamp, and the previous post-write byte. No time
comparison crosses the boundary between two addresses.
-/
namespace Uxn.ZK.Proof.Universal.MemoryAir
open Cpu.Air Proximity Polynomial

variable {R S : Type} {h : Nat}

/-- The first row always reads the initial value. -/
def first [CommRing R] (init : Lane R 8) (q : Packet R h) :=
  List.ofFn (fun i => q.old i - init i)

theorem first_correct (f : Binary) (m : Store) (h : Nat) (q : Entry) :
    Vanish (first (bits f.K (m q.1.addr)) (Packet.honest f.K h q)) ↔ Follows m none q := by
  simp only [first,vanish_ofFn,sub_eq_zero,Packet.honest,Follows,← funext_iff]
  exact bits_injective.eq_iff.trans eq_comm

structure Link (R : Type) (h : Nat) where
  address : Lane R 18
  time : Lane R (h+1)

namespace Link

def map (f : R → S) (w : Link R h) : Link S h := ⟨f ∘ w.address, f ∘ w.time⟩

def Small [CommRing R] (d : Nat) (w : Link R[X] h) :=
  Bounded d w.address ∧ Bounded d w.time

def honest (R : Type) [Zero R] [One R] (h : Nat) (p q : Entry) : Link R h :=
  ⟨Less.honest R (addr p.1.addr) (addr q.1.addr),
    Less.honest R (BitVec.ofNat h p.2) (BitVec.ofNat h q.2)⟩

def gates [CommRing R] (init : Lane R 8) (p q : Packet R h) (reset later : R) : List R :=
  [(1-reset)*(1-later)] ++
  List.ofFn (fun i => (1-reset)*(p.addr i - q.addr i)) ++
  List.ofFn (fun i => q.old i - (p.new i + reset*(init i - p.new i)))

def residuals [CommRing R] (init : Lane R 8) (p q : Packet R h) (w : Link R h) : List R :=
  Less.residuals p.addr q.addr w.address ++ Less.residuals p.time q.time w.time ++
  gates init p q (w.address (Fin.last 17)) (w.time (Fin.last h))

private theorem later_correct (f : Binary) (init : Lane f.K 8)
    (p q : Packet f.K h) (later : f.K) :
    Vanish (gates init p q 1 later) ↔ q.old = init := by
  simp only [gates,vanish_append,vanish_ofFn,sub_self,zero_mul,one_mul,add_sub_cancel,
    sub_eq_zero,← funext_iff]
  simp [Vanish,funext_iff]

private theorem same_correct (f : Binary) (init : Lane f.K 8)
    (p q : Packet f.K h) (later : f.K) :
    Vanish (gates init p q 0 later) ↔ later = 1 ∧ p.addr = q.addr ∧ q.old = p.new := by
  simp only [gates,vanish_append,vanish_ofFn,sub_zero,one_mul,zero_mul,add_zero,
    sub_eq_zero,← funext_iff]
  simp [Vanish,sub_eq_zero,and_assoc]
  exact fun _ _ => eq_comm

theorem correct_on_reset (f : Binary) (m : Store) (p q : Entry) (w : Link f.K h)
    (hp : p.2 < 2^h) (hq : q.2 < 2^h) (init : Lane f.K 8)
    (lookup : p.1.addr ≠ q.1.addr → init = bits f.K (m q.1.addr)) :
    Vanish (residuals init
      (Packet.honest f.K h p) (Packet.honest f.K h q) w) ↔
    w = honest f.K h p q ∧ Follows m (some p) q := by
  obtain ⟨a,t⟩ := w
  simp only [residuals,vanish_append,Packet.honest,Less.correct,honest,Link.mk.injEq]
  apply and_congr_right
  rintro ⟨rfl,rfl⟩
  rw [Less.last,Less.last,addr_val,addr_val,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hp,Nat.mod_eq_of_lt hq]
  by_cases reset : p.1.addr.code < q.1.addr.code
  · have ne : p.1.addr ≠ q.1.addr := fun eq => (Nat.ne_of_lt reset) (congrArg Loc.code eq)
    rw [decide_eq_true reset,show liftBit true = (1 : f.K) from rfl,later_correct,lookup ne]
    simp only [bits_injective.eq_iff,Follows,Earlier,reset,ne,if_false,true_or,true_and,eq_comm]
  · rw [decide_eq_false reset,show liftBit false = (0 : f.K) from rfl,same_correct]
    have same : addr p.1.addr = addr q.1.addr ↔ p.1.addr = q.1.addr := by
      refine ⟨fun e => Loc.code_injective ?_,congrArg addr⟩
      rw [← addr_val,← addr_val,e]
    simp only [Follows,Earlier,reset,false_or,bits_injective.eq_iff,same]
    by_cases eq : p.1.addr = q.1.addr <;> simp [eq,liftBit,eq_comm]

end Link
end Uxn.ZK.Proof.Universal.MemoryAir
