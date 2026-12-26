import ZKVM.Proof.Universal.ControllerMap

/-! The input and output links are contiguous bundles of 106+2d
columns each. All register and device inputs are references into
the CPU page, so this layout stores no copies of the CPU columns. -/
namespace Uxn.ZK.Proof.Universal.Controller
open Cpu Cpu.Air Cpu.Layout Cpu.SlotRouter
variable {R S : Type} {d k : Nat}

def armIndex : Arm → Fin 17
  | .hold => 0
  | .padding => 1
  | .execute => 2
  | .resetStop => 3
  | .resetStart => 4
  | .resume => 5
  | .bypass => 6
  | .invoke => 7
  | .argument => 8
  | .separator false false => 9
  | .separator false true => 10
  | .separator true false => 11
  | .separator true true => 12
  | .interrupted => 13
  | .endOfFile => 14
  | .getByte => 15
  | .halt => 16

theorem armIndex_eq (a : Arm) : arms.get (armIndex a) = a := by
  cases a with
  | separator s b => cases s <;> cases b <;> rfl
  | _ => rfl

def Result.layout : Cpu.Layout R (Link.width d + (10 + 1)) (Result R d) :=
  (pair Link.layout (pair (word 10) scalar)).trans
    ⟨fun ⟨s,w,q⟩ => ⟨s,w,q⟩,fun a => (a.next,a.write,a.query),fun _ => rfl,fun _ => rfl⟩

structure HostCols (R : Type) (d : Nat) where
  enabled : R
  now : Link R d
  payload : Lane R 8
  final : R
  advice : Advice R d
  weights : Lane R 17
  out : Result R d

namespace HostCols

def width (d : Nat) :=
  1+(Link.width d+(8+(1+((2*d+48)+(17+(Link.width d+(10+1)))))))

theorem size (d : Nat) : width d = 298 + 6*d := by
  rw [width,Link.size]
  omega

def layout : Cpu.Layout R (width d) (HostCols R d) :=
  (pair scalar (pair Link.layout (pair (word 8) (pair scalar
    (pair Advice.layout (pair (word 17) Result.layout)))))).trans
    ⟨fun ⟨e,l,p,f,a,w,o⟩ => ⟨e,l,p,f,a,w,o⟩,
      fun x => (x.enabled,x.now,x.payload,x.final,x.advice,x.weights,x.out),
      fun _ => rfl,fun _ => rfl⟩

def map (g : R → S) (w : HostCols R d) : HostCols S d :=
  ⟨g w.enabled,w.now.map g,g ∘ w.payload,g w.final,w.advice.map g,g ∘ w.weights,w.out.map g⟩

theorem map_layout (g : R → S) (p : Lane R (width d)) :
    (layout p).map g = layout (g ∘ p) := rfl

theorem layout_map (g : R → S) (s : HostCols R d) :
    layout.symm (s.map g) = g ∘ layout.symm s := by
  apply layout.injective
  rw [Equiv.apply_symm_apply,← map_layout,Equiv.apply_symm_apply]

theorem map_map {T : Type} (g : R → S) (f : S → T) (w : HostCols R d) :
    (w.map g).map f = w.map (f ∘ g) := rfl

def increment [Zero R] [One R] [Add R] (a carry : Lane R d) : Lane R d :=
  fun i => a i + (bits R (1 : BitVec d) i + Scan.before 0 carry i)

def delta [Zero R] [One R] [Add R] (w : HostCols R d) : Delta R d :=
  ⟨increment w.now.phase.work.index w.advice.index,
    increment w.now.phase.work.offset w.advice.offset,
    w.advice.vectorZero,w.advice.newVectorZero,w.advice.statusZero,w.advice.payloadZero⟩

def context [Zero R] [One R] [Add R] (w : HostCols R d) (cpu : Row R) (ctrl : Signals R) :
    Context R d :=
  ⟨w.enabled,w.now,cpu,ctrl,w.payload,w.final,w.delta⟩

section
variable {K : Type} [Field K] (r : Lane K k)

theorem map_increment (a b : Lane (Form K k) d) :
    Form.atRow r ∘ increment a b = increment (Form.atRow r ∘ a) (Form.atRow r ∘ b) := by
  funext i
  simp only [increment,Function.comp_apply,Form.at_add,bits,Form.map_bit,
    Scan.before,apply_dite (Form.atRow r),Form.at_zero]

theorem map_delta (w : HostCols (Form K k) d) :
    w.delta.map (Form.atRow r) = (w.map (Form.atRow r)).delta := by
  simp only [delta,Delta.map,map_increment]
  rfl

theorem map_context (w : HostCols (Form K k) d) (cpu : Row (Form K k))
    (ctrl : Signals (Form K k)) : (w.context cpu ctrl).map (Form.atRow r) =
      (w.map (Form.atRow r)).context (cpu.map (Form.atRow r)) (ctrl.map (Form.atRow r)) := by
  simp only [context,Context.map,map_delta]
  rfl

theorem context_eval (w : HostCols (Fin k) d) (cpu : Row (Fin k)) (ctrl : Signals (Fin k)) :
    ((w.map Form.wire).context (cpu.map Form.wire) (ctrl.map Form.wire)).map (Form.atRow r) =
    (w.map r).context (cpu.map r) (ctrl.map r) := by
  rw [map_context]
  rfl

end

end HostCols

variable [Zero R] [One R] [Add R] [Sub R]

theorem Context.requirements_bound (u : Context R d) (exit : UInt32) (a : Arm) :
    (u.requirements exit a).length ≤ 86 := by
  cases a <;> simp only [requirements.eq_def,processor,delivering,polling,equal,
    List.length_cons,List.length_append,List.length_nil,List.length_ofFn] <;> try decide
  split <;> simp

theorem Context.tests_bound (u : Context R d) (empty : Bool) (exit : UInt32)
    (out : Result R d) (a : Arm) :
    (u.tests empty exit out a).length ≤ 203 + 2*d := by
  have h := u.requirements_bound exit a
  simp only [tests,Result.check,List.length_append,equal,List.length_ofFn,List.length_cons,
    List.length_nil,Link.size]
  omega

end Uxn.ZK.Proof.Universal.Controller
