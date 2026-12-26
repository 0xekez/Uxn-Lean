import ZKVM.Proof.Universal.MemoryAir.Less
import ZKVM.Proof.Universal.MemoryPackets

/-!
A memory packet is a tuple of bit columns. Legal addresses are precisely
the 65,536 RAM bytes and the 256 bytes in each of the three other banks.
An h-bit time column represents every legal timestamp without a separate
upper-bound comparison.
-/
namespace Uxn.ZK.Proof.Universal.MemoryAir
open Cpu.Air Proximity Polynomial

structure Packet (R : Type) (h : Nat) where
  addr : Lane R 17
  old : Lane R 8
  new : Lane R 8
  time : Lane R h

variable {R S : Type} {h n d : Nat}

theorem bits_injective [Field R] : Function.Injective (bits R (n := n)) := by
  intro x y eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have bit := congrFun eq ⟨i,hi⟩
  change liftBit (x.getLsbD i) = (liftBit (y.getLsbD i) : R) at bit
  cases ex : x.getLsbD i <;> cases ey : y.getLsbD i <;> simp_all [liftBit]

def addr (a : Loc) := BitVec.ofNat 17 a.code

theorem code_bound (a : Loc) : a.code < 66304 := by
  cases a <;> simp only [Loc.code] <;> omega

theorem addr_val (a : Loc) : (addr a).toNat = a.code := by
  have := code_bound a
  rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

private theorem represent (a : BitVec 17) (h : a.toNat < 66304) : ∃ l, addr l = a := by
  by_cases r : a.toNat < 65536
  · refine ⟨.ram (BitVec.ofNat 16 a.toNat),BitVec.eq_of_toNat_eq ?_⟩
    rw [addr_val,Loc.code,BitVec.toNat_ofNat]; omega
  by_cases w : a.toNat < 65792
  · refine ⟨.wst (BitVec.ofNat 8 (a.toNat-65536)),BitVec.eq_of_toNat_eq ?_⟩
    rw [addr_val,Loc.code,BitVec.toNat_ofNat]; omega
  by_cases t : a.toNat < 66048
  · refine ⟨.rst (BitVec.ofNat 8 (a.toNat-65792)),BitVec.eq_of_toNat_eq ?_⟩
    rw [addr_val,Loc.code,BitVec.toNat_ofNat]; omega
  · refine ⟨.port (BitVec.ofNat 8 (a.toNat-66048)),BitVec.eq_of_toNat_eq ?_⟩
    rw [addr_val,Loc.code,BitVec.toNat_ofNat]; omega

namespace Packet

def map (f : R → S) (p : Packet R h) : Packet S h :=
  ⟨f ∘ p.addr,f ∘ p.old,f ∘ p.new,f ∘ p.time⟩

def Small [CommRing R] (d : Nat) (p : Packet R[X] h) :=
  Bounded d p.addr ∧ Bounded d p.old ∧ Bounded d p.new ∧ Bounded d p.time

def honest (R : Type) [Zero R] [One R] (h : Nat) (e : Entry) : Packet R h :=
  ⟨bits R (MemoryAir.addr e.1.addr), bits R e.1.old, bits R e.1.new,
    bits R (BitVec.ofNat h e.2)⟩

private def limit : BitVec 17 := 66304

def range (R : Type) [Zero R] [One R] (e : Entry) : Lane R 18 :=
  Less.honest R (MemoryAir.addr e.1.addr) limit

def residuals [CommRing R] (p : Packet R h) (w : Lane R 18) : List R :=
  bitChecks p.addr ++ bitChecks p.old ++ bitChecks p.new ++ bitChecks p.time ++
  Less.residuals p.addr (bits R limit) w ++ [w (Fin.last 17) - 1]

private theorem checked (f : Binary) (p : Packet f.K h) (w : Lane f.K 18) :
    Vanish (residuals p w) ↔
      (∃ a, p.addr = bits f.K a) ∧ (∃ b, p.old = bits f.K b) ∧
      (∃ c, p.new = bits f.K c) ∧ (∃ t, p.time = bits f.K t) ∧
      Vanish (Less.residuals p.addr (bits f.K limit) w) ∧ w (Fin.last 17) = 1 := by
  simp only [residuals,vanish_append,bitChecks_correct,and_assoc]
  simp [Vanish,sub_eq_zero]

theorem correct (f : Binary) (p : Packet f.K h) (w : Lane f.K 18) :
    Vanish (residuals p w) ↔ ∃ e, e.2 < 2^h ∧ p = honest f.K h e ∧ w = range f.K e := by
  rw [checked]
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨t,ht⟩,less,ok⟩
    rw [ha,Less.correct] at less
    rw [less,Less.last] at ok
    have bound : a.toNat < 66304 := by
      simpa [liftBit,show limit.toNat = 66304 from rfl] using ok
    obtain ⟨l,rfl⟩ := represent a bound
    refine ⟨(⟨l,b,c⟩,t.toNat),t.isLt,?_,less⟩
    cases p
    simp_all [honest]
  · rintro ⟨e,_,rfl,rfl⟩
    refine ⟨⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩,(Less.correct f ..).mpr rfl,?_⟩
    rw [range,Less.last,addr_val]
    simp [liftBit,show limit.toNat = 66304 from rfl,code_bound]

theorem degree [CommRing R] {p : Packet R[X] h} {w : Lane R[X] 18}
    (hp : Small d p) (hw : Bounded d w) : Quadratic d (residuals p w) := by
  simp only [residuals,quadratic_append]
  refine ⟨⟨⟨⟨⟨bitChecks_degree hp.1,bitChecks_degree hp.2.1⟩,bitChecks_degree hp.2.2.1⟩,
    bitChecks_degree hp.2.2.2⟩,Less.degree hp.1 ?_ hw⟩,?_⟩
  · intro i
    unfold bits liftBit
    split <;> simp
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact (degree_sub (hw _) (by simp)).trans (Nat.le_add_right ..)

theorem eval_residuals [CommRing R] (t : R) (p : Packet R[X] h) (w : Lane R[X] 18) :
    (residuals p w).map (eval t) = residuals (p.map (eval t)) (eval t ∘ w) := by
  have const : eval t ∘ bits R[X] limit = bits R limit := by
    funext i
    simp [bits,liftBit,apply_ite (eval t)]
  simp only [residuals,List.map_append,bitChecks_eval,Less.eval_residuals,const,map,
    List.map_cons,List.map_nil,eval_sub,eval_one,Function.comp_apply]

end Packet
end Uxn.ZK.Proof.Universal.MemoryAir
