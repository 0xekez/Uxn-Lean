import ZKVM.Proof.Universal.Cpu.Validate
import ZKVM.Proof.Universal.AdjacentAir.Slots.Gate

/-! The three controls are exclusive. A disabled phase carries zero
payload. This makes the console contribution linear, leaving only a
single product with the public slot selector. -/
namespace Uxn.ZK.Proof.Universal.Cpu.SlotRouter
open Cpu.Air Cpu.Layout Polynomial
variable {R S : Type} {d : Nat}

inductive Mode where
  | eval | deliver | poll | idle
  deriving DecidableEq, Repr

structure Signals (R : Type) where
  evaluating : R
  delivering : R
  polling : R
  value : Lane R 8
  kind : Lane R 8
  oldRead : Lane R 8
  oldType : Lane R 8
  status : Lane R 8

def signals : Cpu.Layout R 43 (Signals R) :=
  (pair scalar (pair scalar (pair scalar (pair (word 8) (pair (word 8) (pair (word 8)
     (pair (word 8) (word 8)))))))).trans
    ⟨fun ⟨a,b,c,e,f,g,h,i⟩ => ⟨a,b,c,e,f,g,h,i⟩,
     fun w => (w.evaluating,w.delivering,w.polling,w.value,w.kind,w.oldRead,w.oldType,w.status),
     fun _ => rfl,fun _ => rfl⟩

namespace Signals

def map (g : R → S) (s : Signals R) : Signals S :=
  ⟨g s.evaluating,g s.delivering,g s.polling,g ∘ s.value,g ∘ s.kind,g ∘ s.oldRead,
    g ∘ s.oldType,g ∘ s.status⟩

theorem map_layout (g : R → S) (p : Lane R 43) : (signals p).map g = signals (g ∘ p) := rfl

theorem map_symm (g : R → S) (s : Signals R) :
    signals.symm (s.map g) = g ∘ signals.symm s := by
  apply signals.injective
  rw [Equiv.apply_symm_apply,← map_layout,Equiv.apply_symm_apply]

def payload (R : Type) [Zero R] [One R] (enabled : Bool) (x : Byte) : Lane R 8 :=
  if enabled then bits R x else fun _ => 0

def encode (R : Type) [Zero R] [One R] (m : Mode) (v k a b t : Byte) : Signals R :=
  let d := decide (m = .deliver)
  let p := decide (m = .poll)
  ⟨liftBit (decide (m = .eval)),liftBit d,liftBit p,payload R d v,payload R d k,
   payload R d a,payload R d b,payload R p t⟩

def flags [CommRing R] (e u p : R) := [e*(e-1),u*(u-1),p*(p-1),e*u,e*p,u*p]

def checked [CommRing R] (e : R) (v : Lane R 8) :=
  bitChecks v ++ gate (1-e) v (fun _ => 0)

def validate [CommRing R] (s : Signals R) :=
  flags s.evaluating s.delivering s.polling ++
  checked s.delivering s.value ++ checked s.delivering s.kind ++
  checked s.delivering s.oldRead ++ checked s.delivering s.oldType ++
  checked s.polling s.status

theorem flags_iff [Field R] (e u p : R) :
    Vanish (flags e u p) ↔ ∃ m : Mode, e = liftBit (decide (m = .eval)) ∧
      u = liftBit (decide (m = .deliver)) ∧ p = liftBit (decide (m = .poll)) := by
  simp only [flags,Vanish,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,
    and_true,mul_eq_zero,sub_eq_zero]
  constructor
  · rintro ⟨he,hu,hp,h⟩
    rcases he with rfl|rfl <;> rcases hu with rfl|rfl <;> rcases hp with rfl|rfl <;> simp at h
    · exact ⟨.idle,rfl,rfl,rfl⟩
    · exact ⟨.poll,rfl,rfl,rfl⟩
    · exact ⟨.deliver,rfl,rfl,rfl⟩
    · exact ⟨.eval,rfl,rfl,rfl⟩
  · rintro ⟨m,rfl,rfl,rfl⟩
    cases m <;> simp [liftBit]

theorem checked_iff [Field R] (e : Bool) (a : Lane R 8) :
    Vanish (checked (liftBit e) a) ↔ ∃ x, a = payload R e x := by
  rw [checked,vanish_append,bitChecks_correct,gate_iff]
  cases e
  · simp [payload,liftBit]
    exact fun h => ⟨0,h.trans bits_zero.symm⟩
  · simp [payload,liftBit]

theorem validate_iff [Field R] (s : Signals R) :
    Vanish s.validate ↔ ∃ m v k a b t, s = encode R m v k a b t := by
  obtain ⟨e,u,p,v,k,a,b,t⟩ := s
  simp only [validate,vanish_append,flags_iff,and_assoc]
  constructor
  · rintro ⟨⟨m,rfl,rfl,rfl⟩,h⟩
    simp only [checked_iff] at h
    obtain ⟨⟨v,rfl⟩,⟨k,rfl⟩,⟨a,rfl⟩,⟨b,rfl⟩,⟨t,rfl⟩⟩ := h
    exact ⟨m,v,k,a,b,t,rfl⟩
  · rintro ⟨m,x,y,r,z,w,h⟩
    cases h
    rw [checked_iff,checked_iff,checked_iff,checked_iff,checked_iff]
    exact ⟨⟨m,rfl,rfl,rfl⟩,⟨x,rfl⟩,⟨y,rfl⟩,⟨r,rfl⟩,⟨z,rfl⟩,⟨w,rfl⟩⟩

theorem count [CommRing R] (s : Signals R) : s.validate.length = 86 := by
  simp [validate,checked,flags,gate,bitChecks]

structure Small [CommRing R] (d : Nat) (s : Signals R[X]) : Prop where
  evaluating : s.evaluating.natDegree ≤ d
  delivering : s.delivering.natDegree ≤ d
  polling : s.polling.natDegree ≤ d
  value : Bounded d s.value
  kind : Bounded d s.kind
  oldRead : Bounded d s.oldRead
  oldType : Bounded d s.oldType
  status : Bounded d s.status

theorem small [CommRing R] {n : Nat} {p : Lane R[X] n} (h : Bounded d p)
    (s : Signals (Fin n)) : (s.map p).Small d :=
  ⟨h _,h _,h _,fun _ => h _,fun _ => h _,fun _ => h _,fun _ => h _,fun _ => h _⟩

theorem degree [CommRing R] {s : Signals R[X]} (h : s.Small d) : Quadratic d s.validate := by
  have byte {e : R[X]} {v : Lane R[X] 8} (he : e.natDegree ≤ d) (hv : Bounded d v) :
      Quadratic d (checked e v) :=
    quadratic_append.mpr ⟨bitChecks_degree hv,gate_degree (degree_sub (by simp) he) hv
      (fun _ => by simp)⟩
  have mul {x y : R[X]} (hx : x.natDegree ≤ d) (hy : y.natDegree ≤ d) :
      (x*y).natDegree ≤ d+d := natDegree_mul_le.trans (Nat.add_le_add hx hy)
  simp only [validate,quadratic_append,and_assoc]
  refine ⟨?_,byte h.delivering h.value,byte h.delivering h.kind,byte h.delivering h.oldRead,
    byte h.delivering h.oldType,byte h.polling h.status⟩
  simp only [flags,Quadratic,List.forall_mem_cons]
  exact ⟨mul h.evaluating (degree_sub h.evaluating (by simp)),
    mul h.delivering (degree_sub h.delivering (by simp)),
    mul h.polling (degree_sub h.polling (by simp)),mul h.evaluating h.delivering,
    mul h.evaluating h.polling,mul h.delivering h.polling,by simp⟩

theorem eval_validate [CommRing R] (t : R) (s : Signals R[X]) :
    s.validate.map (eval t) = (s.map (eval t)).validate := by
  simp only [validate,checked,flags,map,List.map_append,List.map_cons,List.map_nil,
    eval_mul,eval_sub,eval_one,eval_gate,bitChecks_eval]
  simp [Function.comp_def]

end Signals
end Uxn.ZK.Proof.Universal.Cpu.SlotRouter
