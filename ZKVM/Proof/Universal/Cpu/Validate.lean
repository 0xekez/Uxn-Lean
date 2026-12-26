import ZKVM.Proof.Universal.Cpu.BodyDegree

/-! Enforce the canonical representation of an input register bundle
and all old bytes. Unused slots have their zero padding checked by the
output routing constraints. -/
namespace Uxn.ZK.Proof.Universal.Cpu
open Air Polynomial
variable {R : Type} {d : Nat}

namespace Registers

def validate [CommRing R] (r : Registers R) : List R :=
  bitChecks r.pc ++ bitChecks r.wsp ++ bitChecks r.rsp ++ bitChecks r.vector ++
  [r.named*(r.named-1)] ++ bitChecks r.name ++ bitChecks r.length ++
  gate (1-r.named) r.name (fun _ => 0)

theorem validate_iff [Field R] (r : Registers R) :
    Vanish r.validate ↔ ∃ s, r = encode R s := by
  have bit (x : R) : Vanish [x*(x-1)] ↔ x = 0 ∨ x = 1 := by
    simp [Vanish,mul_eq_zero,sub_eq_zero]
  obtain ⟨a,b,c,e,k,v,l⟩ := r
  simp only [validate,vanish_append,bit,bitChecks_correct,gate_iff,and_assoc]
  constructor
  · rintro ⟨⟨pc,rfl⟩,⟨w,rfl⟩,⟨p,rfl⟩,⟨vec,rfl⟩,hk,⟨name,rfl⟩,⟨len,rfl⟩,h⟩
    rcases hk with rfl | rfl
    · refine ⟨⟨pc,w,p,vec,none,len⟩,?_⟩
      rw [h (by simp)]
      simp [encode,bits_zero,liftBit]
    · exact ⟨⟨pc,w,p,vec,some name,len⟩,rfl⟩
  · rintro ⟨⟨pc,w,p,vec,n,len⟩,h⟩
    cases h
    refine ⟨⟨pc,rfl⟩,⟨w,rfl⟩,⟨p,rfl⟩,⟨vec,rfl⟩,?_,⟨n.getD 0,rfl⟩,⟨len,rfl⟩,?_⟩
    all_goals cases n <;> simp [liftBit,bits_zero]

theorem validate_degree [CommRing R] {r : Registers R[X]} (h : r.Small d) :
    Quadratic d r.validate := by
  simp only [validate,quadratic_append,and_assoc]
  refine ⟨bitChecks_degree h.pc,bitChecks_degree h.wsp,bitChecks_degree h.rsp,
    bitChecks_degree h.vector,?_,bitChecks_degree h.name,bitChecks_degree h.length,
    gate_degree (degree_sub (by simp) h.named) h.name (fun _ => by simp)⟩
  intro p hp
  rw [List.mem_singleton.mp hp]
  exact natDegree_mul_le.trans (Nat.add_le_add h.named (degree_sub h.named (by simp)))

theorem eval_validate [CommRing R] (t : R) (r : Registers R[X]) :
    r.validate.map (eval t) = (r.map (eval t)).validate := by
  simp only [validate,map,List.map_append,bitChecks_eval,List.map_cons,List.map_nil,
    eval_mul,eval_sub,eval_one,eval_gate]
  simp [Function.comp_def]

theorem validate_count [CommRing R] (r : Registers R) : r.validate.length = 97 := by
  simp [validate,bitChecks,gate]

end Registers

namespace Row

def validate [CommRing R] (r : Row R) : List R :=
  r.initial.validate ++ (List.finRange 13).flatMap fun i => bitChecks (r.slots i).old

theorem validate_iff [Field R] (r : Row R) :
    Vanish r.validate ↔ (∃ s, r.initial = Registers.encode R s) ∧
      ∃ b, r.old = Tests.lift R b := by
  rw [validate,vanish_append,Registers.validate_iff,and_congr_right_iff]
  intro _
  have tests : Vanish ((List.finRange 13).flatMap fun i => bitChecks (r.slots i).old) ↔
      ∀ i, ∃ x, (r.slots i).old = bits R x := by
    simp only [← bitChecks_correct,Vanish,List.forall_mem_flatMap,List.mem_finRange,forall_const]
  rw [tests]
  constructor
  · intro h
    choose v hv using h
    refine ⟨fun i => if u : i < 13 then v ⟨i,u⟩ else 0,?_⟩
    funext i
    simp only [old,Tests.lift]
    split <;> simp [hv,bits_zero]
  · rintro ⟨b,h⟩ i
    have hb := congrFun h i.val
    simp only [old,dif_pos i.isLt,Tests.lift] at hb
    exact ⟨_,hb⟩

theorem validate_degree [CommRing R] {r : Row R[X]} (h : r.Small d) :
    Quadratic d r.validate := by
  rw [validate,quadratic_append]
  refine ⟨Registers.validate_degree h.initial,?_⟩
  intro p hp
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hp
  exact bitChecks_degree (h.slots i).old p hi

theorem eval_validate [CommRing R] (t : R) (r : Row R[X]) :
    r.validate.map (eval t) = (r.map (eval t)).validate := by
  simp only [validate,map,Slot.map,List.map_append,Registers.eval_validate,List.map_flatMap,
    Function.comp_def,bitChecks_eval]

end Row
end Uxn.ZK.Proof.Universal.Cpu
