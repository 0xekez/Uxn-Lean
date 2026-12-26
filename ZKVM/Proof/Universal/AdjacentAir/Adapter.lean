import ZKVM.Proof.Universal.AdjacentAir.Padding
import ZKVM.Proof.Universal.AdjacentAir.Scan
import ZKVM.Proof.Universal.Cpu.Row

/-!
From an active CPU slot to a chronological packet, or from an inactive
slot to a genuine idle read. Eight bit cells supply the idle byte. The
same byte enters both data lanes and must be zero on active slots.
-/
namespace Uxn.ZK.Proof.Universal.AdjacentAir.Padding
open Cpu.Air MemoryAir Proximity Polynomial
variable {R : Type} {d h n : Nat}

def padByte (a : Option Access) (t : Access) : Byte :=
  match a with
  | none => t.old
  | some _ => 0

def adapt [CommRing R] (slot : Cpu.Slot R) (u : Lane R 8) (clock : Lane R h) : Packet R h :=
  ⟨slot.addr,fun i => slot.old i + u i,fun i => slot.new i + u i,clock⟩

def equal [CommRing R] (a b : Lane R n) := List.ofFn fun i => a i - b i

def residuals [CommRing R] (s : Cpu.Slot R) (u : Lane R 8)
    (clock : Lane R h) (p : Packet R h) : List R :=
  let q := adapt s u clock
  bitChecks u ++ List.ofFn (fun i => s.active * u i) ++
    equal p.addr q.addr ++ equal p.old q.old ++ equal p.new q.new ++ equal p.time q.time

theorem count [CommRing R] (s : Cpu.Slot R) (u : Lane R 8) (clock : Lane R h) (p : Packet R h) :
    (residuals s u clock p).length = 49 + h := by
  simp only [residuals,bitChecks,equal,List.length_append,List.length_ofFn]

private theorem equal_iff [CommRing R] (a b : Lane R n) :
    Vanish (equal a b) ↔ a = b := by
  simp only [equal,vanish_ofFn,sub_eq_zero,← funext_iff]

private theorem checked (f : Binary) (s : Cpu.Slot f.K) (u : Lane f.K 8)
    (clock : Lane f.K h) (p : Packet f.K h) :
    Vanish (residuals s u clock p) ↔
    (∃ b, u = bits f.K b) ∧ (∀ i, s.active * u i = 0) ∧ p = adapt s u clock := by
  cases p
  simp only [residuals,vanish_append,bitChecks_correct,vanish_ofFn,equal_iff,adapt,
    Packet.mk.injEq,and_assoc]

theorem adapter_correct (f : Binary) (a : Option Access) (u : Lane f.K 8)
    (i : Nat) (p : Packet f.K h) :
    Vanish (residuals (Cpu.Slot.encode f.K a) u (bits f.K (BitVec.ofNat h i)) p) ↔
      ∃ t, Matches a t ∧ u = bits f.K (padByte a t) ∧ p = Packet.honest f.K h (t,i) := by
  rw [checked]
  cases a with
  | none =>
    have eq (b : Byte) :
        adapt (Cpu.Slot.encode f.K none) (bits f.K b) (bits f.K (BitVec.ofNat h i)) =
          Packet.honest f.K h (idle b,i) := by
      simp [adapt,Packet.honest,Cpu.Slot.encode,idle,addr,Loc.code]
      funext j
      simp [bits,liftBit]
    constructor
    · rintro ⟨⟨b,rfl⟩,_,rfl⟩
      exact ⟨idle b,⟨b,rfl⟩,rfl,eq b⟩
    · rintro ⟨_,⟨b,rfl⟩,rfl,rfl⟩
      exact ⟨⟨b,rfl⟩,fun _ => zero_mul _,(eq b).symm⟩
  | some a =>
    have zero : bits f.K (0 : Byte) = fun _ => 0 := by funext i; simp [bits,liftBit]
    have eq : adapt (Cpu.Slot.encode f.K (some a)) (bits f.K (0 : Byte))
        (bits f.K (BitVec.ofNat h i)) = Packet.honest f.K h (a,i) := by
      rw [zero]
      simp [adapt,Cpu.Slot.encode,Packet.honest,addr]
    constructor
    · rintro ⟨_,off,rfl⟩
      have same : u = bits f.K (0 : Byte) := by
        rw [zero]
        exact funext fun j => (one_mul _).symm.trans (off j)
      subst u
      exact ⟨a,rfl,rfl,eq⟩
    · rintro ⟨t,match_,rfl,rfl⟩
      change a = t at match_
      subst t
      exact ⟨⟨0,rfl⟩,by simp only [padByte,zero,mul_zero,implies_true],eq.symm⟩

private theorem equal_degree [CommRing R] {a b : Lane R[X] n} (ha : Bounded d a)
    (hb : Bounded d b) : Quadratic d (equal a b) := by
  intro p hp
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
  exact (degree_sub (ha i) (hb i)).trans (Nat.le_add_right ..)

theorem degree [CommRing R] {s : Cpu.Slot R[X]} {u : Lane R[X] 8} {clock : Lane R[X] h}
    {p : Packet R[X] h} (active : s.active.natDegree ≤ d) (addr : Bounded d s.addr)
    (old : Bounded d s.old) (new : Bounded d s.new) (pad : Bounded d u)
    (time : Bounded d clock) (hp : p.Small d) : Quadratic d (residuals s u clock p) := by
  simp only [residuals,quadratic_append,adapt]
  refine ⟨⟨⟨⟨⟨bitChecks_degree pad,?_⟩,equal_degree hp.1 addr⟩,equal_degree hp.2.1 ?_⟩,
    equal_degree hp.2.2.1 ?_⟩,equal_degree hp.2.2.2 time⟩
  · intro q hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    exact natDegree_mul_le.trans (Nat.add_le_add active (pad i))
  · exact fun i => (natDegree_add_le ..).trans (max_le (old i) (pad i))
  · exact fun i => (natDegree_add_le ..).trans (max_le (new i) (pad i))

theorem eval_residuals [CommRing R] (x : R) (s : Cpu.Slot R[X]) (u : Lane R[X] 8)
    (clock : Lane R[X] h) (p : Packet R[X] h) :
    (residuals s u clock p).map (eval x) =
      residuals (s.map (eval x)) (eval x ∘ u) (eval x ∘ clock) (p.map (eval x)) := by
  simp only [residuals,List.map_append,bitChecks_eval,List.map_ofFn,equal,adapt,Cpu.Slot.map,
    Packet.map,Function.comp_def,eval_add,eval_sub,eval_mul]

end Uxn.ZK.Proof.Universal.AdjacentAir.Padding
