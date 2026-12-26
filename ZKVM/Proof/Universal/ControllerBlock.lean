import ZKVM.Proof.Universal.ControllerLayout

namespace Uxn.ZK.Proof.Universal.Controller.HostCols
open Cpu Cpu.Air Cpu.SlotRouter AdjacentAir Polynomial
variable {R : Type} {K : Type} [Field K] {d k : Nat}

def adviceChecks [CommRing R] (w : HostCols R d) (cpu : Row R) (ctrl : Signals R) :=
  Advice.residuals w.now.phase.work.index w.now.phase.work.offset w.now.regs.vector
    cpu.final.state.vector ctrl.status w.payload w.advice

def checks [CommRing R] (w : HostCols R d) (cpu : Row R) (ctrl : Signals R) :=
  bitChecks w.payload ++ [w.final * (w.final - 1),w.enabled * (w.enabled - 1)] ++
    w.adviceChecks cpu ctrl

def alternatives [Field R] (w : HostCols R d) (cpu : Row R) (ctrl : Signals R)
    (empty : Bool) (exit : UInt32) :=
  fun i : Fin 17 => (w.context cpu ctrl).tests empty exit w.out (arms.get i)

def Valid (w : HostCols K d) (cpu : Row K) (ctrl : Signals K)
    (empty : Bool) (exit : UInt32) : Prop :=
  Vanish (w.checks cpu ctrl) ∧ Vanish (Guard.test w.weights (w.alternatives cpu ctrl empty exit))

section
variable (w : HostCols (Fin k) d) (cpu : Row (Fin k)) (ctrl : Signals (Fin k))

private theorem advice_small {n : Nat} {p : Lane K[X] k} (hp : Bounded n p) :
    Advice.Small n (w.map p).advice :=
  ⟨fun _ => hp _,fun _ => hp _,fun _ => hp _,fun _ => hp _,fun _ => hp _,fun _ => hp _⟩

private theorem checks_degree {n : Nat} {p : Lane K[X] k} (hp : Bounded n p) :
    Quadratic n ((w.map p).checks (cpu.map p) (ctrl.map p)) := by
  have bit (i : Fin k) : (p i * (p i - 1)).natDegree ≤ n+n :=
    natDegree_mul_le.trans (Nat.add_le_add (hp i) (degree_sub (hp i) (by simp)))
  rw [checks,quadratic_append,quadratic_append]
  refine ⟨⟨bitChecks_degree (fun _ => hp _),?_⟩,?_⟩
  · exact List.forall_mem_cons.mpr ⟨bit w.final,List.forall_mem_singleton.mpr (bit w.enabled)⟩
  · exact Advice.degree (fun _ => hp _) (fun _ => hp _) (fun _ => hp _)
      (fun _ => hp _) (fun _ => hp _) (fun _ => hp _) (advice_small w hp)

theorem checks_eval (p : Lane K[X] k) (t : K) :
    ((w.map p).checks (cpu.map p) (ctrl.map p)).map (eval t) =
    (w.map (eval t ∘ p)).checks (cpu.map (eval t ∘ p)) (ctrl.map (eval t ∘ p)) := by
  simp only [checks,adviceChecks,List.map_append,List.map_cons,List.map_nil,
    eval_mul,eval_sub,eval_one,bitChecks_eval,Advice.eval_residuals]
  rfl

def arithmetic (n : Nat) : Block K k n 2 where
  run _ r := (w.map r).checks (cpu.map r) (ctrl.map r)
  count := 58+2*d
  bounded _ r := by
    simp only [checks,adviceChecks,List.length_append,bitChecks,List.length_ofFn,List.length_cons,
      List.length_nil,Advice.count]
    omega
  degree p low := by
    refine ⟨(w.map p).checks (cpu.map p) (ctrl.map p),?_,?_⟩
    · rw [two_mul]
      exact checks_degree w cpu ctrl low
    · intro t
      exact (checks_eval w cpu ctrl p t).symm

def forms (K : Type) [Field K] (empty : Bool) (exit : UInt32) (i : Fin 17) :=
  ((w.map (Form.wire (K := K))).context (cpu.map Form.wire) (ctrl.map Form.wire)).tests
    empty exit (w.map Form.wire).out (arms.get i)

theorem map_forms (empty : Bool) (exit : UInt32) (r : Lane K k) (i : Fin 17) :
    (forms w cpu ctrl K empty exit i).map (Form.atRow r) =
    (w.map r).alternatives (cpu.map r) (ctrl.map r) empty exit i := by
  rw [forms,Context.map_tests,context_eval]
  rfl

def block (empty : Bool) (exit : UInt32) (n : Nat) : Block K k n 2 :=
  (arithmetic w cpu ctrl n).append
    (Guard.block (Form.wire ∘ w.weights) (forms w cpu ctrl K empty exit) n)

theorem count (empty : Bool) (exit : UInt32) (n : Nat) :
    (block (K := K) w cpu ctrl empty exit n).count ≤ 3510 + 36*d := by
  have upper := Guard.limit (cs := forms w cpu ctrl K empty exit) (bound := 203+2*d)
    (fun i => Context.tests_bound _ _ _ _ (arms.get i))
  change 58+2*d+Guard.count (forms w cpu ctrl K empty exit) ≤ _
  omega

theorem block_iff (empty : Bool) (exit : UInt32) (n : Nat) (x : K) (r : Lane K k) :
    Vanish ((block w cpu ctrl empty exit n).run x r) ↔
    (w.map r).Valid (cpu.map r) (ctrl.map r) empty exit := by
  simp only [block,Block.append,arithmetic,Guard.block,Guard.run,map_forms,vanish_append]
  rfl

end

end Uxn.ZK.Proof.Universal.Controller.HostCols
