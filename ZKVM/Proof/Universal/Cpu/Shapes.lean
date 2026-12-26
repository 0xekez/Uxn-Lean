import ZKVM.Proof.Universal.Cpu.PlanCorrect
import ZKVM.Proof.Universal.Cpu.Layout

/-! One selector per fixed layout. Mode bits for keep and return
are never enumerated. Only the active selector needs to satisfy its
linear dispatch conditions. -/
namespace Uxn.ZK.Proof.Universal.Cpu
open Air Polynomial

deriving instance DecidableEq for Op
deriving instance DecidableEq for Shape

namespace Shape

def ordinaryOps : List Op :=
  [.inc,.pop,.nip,.swp,.rot,.dup,.ovr,.equ,.neq,.gth,.lth,.jmp,.jcn,.jsr,.sth,
   .ldz,.stz,.ldr,.str,.lda,.sta,.dei,.deo,.add,.sub,.mul,.div,.and,.ora,.eor,.sft]

def devices : List Device := [.vector,.stdout,.stderr,.name,.length,.read,.plain]

def all : List Shape :=
  [.brk,.jci false,.jci true,.jmi,.jsi] ++ [false,true].flatMap fun s =>
    [.literal s,.jcnTaken s] ++ (ordinaryOps.map (fun op => .ordinary op s)) ++
      devices.map (.deo s)

theorem mem (s : Shape) : s ∈ all := by
  cases s with
  | ordinary op mode => cases mode <;> cases op <;> decide
  | deo mode d => cases mode <;> cases d <;> decide
  | literal b | jcnTaken b | jci b => cases b <;> decide
  | _ => decide

set_option maxHeartbeats 800000 in
theorem distinct : all.Nodup := by decide

instance : Fintype Shape := Fintype.ofList all mem

def index : Fin 85 ≃ Shape where
  toFun i := all.get i
  invFun s := ⟨all.idxOf s,List.idxOf_lt_length_iff.mpr (mem s)⟩
  left_inv i := Fin.ext (List.get_idxOf distinct i)
  right_inv _ := List.getElem_idxOf _

def layout : Layout R 85 (Shape → R) := Equiv.arrowCongr index (Equiv.refl _)

variable {R : Type}

def single (R : Type) [Zero R] [One R] (s : Shape) : Shape → R :=
  fun t => if t = s then 1 else 0

def residuals [CommRing R] (req : Shape → List R) (w : Shape → R) : List R :=
  ((∑ i, w i) - 1) :: all.flatMap fun t => (req t).map (w t * ·)

theorem correct [Field R] (req : Shape → List R) (s : Shape)
    (h : ∀ t, Vanish (req t) ↔ t = s) (w : Shape → R) :
    Vanish (residuals req w) ↔ w = single R s := by
  rw [residuals,Vanish,List.forall_mem_cons,sub_eq_zero]
  constructor
  · rintro ⟨sum,ok⟩
    have off (t : Shape) (ne : t ≠ s) : w t = 0 := by
      by_contra nz
      apply ne
      apply (h t).mp
      intro x hx
      exact (mul_eq_zero.mp (ok _ (List.mem_flatMap.mpr
        ⟨t,mem t,List.mem_map.mpr ⟨x,hx,rfl⟩⟩))).resolve_left nz
    rw [Finset.sum_eq_single s (fun t _ ht => off t ht) (by simp)] at sum
    funext i
    by_cases e : i = s
    · subst i
      simp [single,sum]
    · simp [single,e,off _ e]
  · rintro rfl
    constructor
    · simp [single]
    · intro y hy
      obtain ⟨t,_,m⟩ := List.mem_flatMap.mp hy
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
      by_cases e : t = s
      · rw [(h t).mpr e _ hx,mul_zero]
      · simp [single,e]

set_option maxRecDepth 4096 in
theorem degree [CommRing R] {d : Nat} {req : Shape → List R[X]} {w : Shape → R[X]}
    (hr : ∀ t, ∀ p ∈ req t, p.natDegree ≤ d) (hw : ∀ t, (w t).natDegree ≤ d) :
    Quadratic d (residuals req w) := by
  rw [residuals,Quadratic,List.forall_mem_cons]
  constructor
  · exact (degree_sub (natDegree_sum_le_of_forall_le Finset.univ w (fun i _ => hw i))
      (by simp : (1:R[X]).natDegree ≤ d)).trans (Nat.le_add_right d d)
  · intro x hx
    obtain ⟨t,_,m⟩ := List.mem_flatMap.mp hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp m
    exact natDegree_mul_le.trans (Nat.add_le_add (hw t) (hr t _ hy))

theorem eval_residuals [CommRing R] (x : R) (req : Shape → List R[X]) (w : Shape → R[X]) :
    (residuals req w).map (eval x) = residuals (fun t => (req t).map (eval x)) (eval x ∘ w) := by
  simp only [residuals,List.map_cons,eval_sub,eval_one,eval_finsetSum,List.map_flatMap,
    List.map_map,Function.comp_def,eval_mul]

end Shape
end Uxn.ZK.Proof.Universal.Cpu
