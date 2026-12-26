import ZKVM.Proof.Universal.GateMachine.Vector
import ZKVM.Proof.Universal.ControllerWord

/-! The two host continuation links are contiguous bundles. Their
offsets depend only on the public clock width. -/
namespace Uxn.ZK.Proof.Universal.GateMachine.ControllerPorts
open Compute Arithmetic Geometry Proximity Controller Controller.Grid
open Producer.Peripherals (byteLane)
open Uxn.ZK.Proof.Domain (Known)
open Controller.Compact
open private link_list phase_list work_list from
  ZKVM.Proof.Universal.ControllerWord

variable {I : Type} {u : Env I} {f : I → Binary} {d : I → Nat}

private def now (x : PublicInput) (j : Fin (Link.width x.logSteps)) : Fin (width x) :=
  ⟨1861+(1+j.val),by
    rw [Controller.Grid.size]
    have := j.isLt
    have widthEq := Link.size x.logSteps
    omega⟩

private def later (x : PublicInput) (j : Fin (Link.width x.logSteps)) : Fin (width x) :=
  ⟨1861+(1+(Link.width x.logSteps+(8+(1+(2*x.logSteps+48+(17+j.val)))))),by
    rw [Controller.Grid.size]
    have := j.isLt
    have widthEq := Link.size x.logSteps
    omega⟩

private theorem now_eq (x : PublicInput) : Link.layout.symm (wires x).now = now x :=
  Link.layout.symm_apply_apply (now x)

private theorem later_eq (x : PublicInput) : Link.layout.symm (wires x).out.next = later x :=
  Link.layout.symm_apply_apply (later x)

theorem count (log : Count u d) : Count u (fun i => Link.width (d i)) :=
  ((Count.const u 106).add ((Count.const u 2).mul log)).congr fun _ => congrArg unary (Link.size _).symm

variable {x : I → PublicInput} {r : (i : I) → Fin (width (x i)) → (f i).K}

private theorem registers {R : Type} (v : Cpu.Registers R) :
    List.ofFn (Cpu.Registers.layout.symm v) =
    List.ofFn v.pc ++ (List.ofFn v.wsp ++ (List.ofFn v.rsp ++ (List.ofFn v.vector ++
      ([v.named] ++ (List.ofFn v.name ++ List.ofFn v.length))))) := by
  change List.ofFn (Fin.append v.pc (Fin.append v.wsp (Fin.append v.rsp
    (Fin.append v.vector (Fin.append (fun _ : Fin 1 => v.named)
      (Fin.append v.name v.length)))))) = _
  simp only [List.ofFn_fin_append]
  rfl

theorem initial (ready : Ready u f) (log : Count u (fun i => (x i).logSteps)) :
    Vec u f (fun i => Link.layout.symm
      (Link.encode (f i).K (x i).logSteps (some (Console.initial (x i),false)))) := by
  have lo := Known.singleton ready.zero
  have hi := Known.singleton ready.one
  have z := Vec.constant log ready.zero
  have byte := Vec.constant (.const _ 8) ready.zero
  have word := byteLane ready (Fixed.const u (0 : Word))
  have ptr := byteLane ready (Fixed.const u (0 : Byte))
  have pc := byteLane ready (Fixed.const u (256 : Word))
  have regs := pc.append (ptr.append (ptr.append (word.append (lo.append (word.append word)))))
  have work := (lo.append (lo.append hi)).append (z.append z)
  have phase := (hi.append (lo.append (lo.append (lo.append lo)))).append
    (byte.append (byte.append work))
  refine (regs.append (lo.append phase)).eq fun i => ?_
  rw [link_list,registers,phase_list,work_list]
  rfl

theorem input (w : Width u f) (log : Count u (fun i => (x i).logSteps)) (data : Vec u f r) :
    Vec u f (fun i => r i ∘ Link.layout.symm (wires (x i)).now) := by
  refine Vec.pick data w (count log) _ (.const _ 1862) ?_
  intro i j
  rw [now_eq]
  simp only [now]
  omega

theorem output (w : Width u f) (log : Count u (fun i => (x i).logSteps)) (data : Vec u f r) :
    Vec u f (fun i => r i ∘ Link.layout.symm (wires (x i)).out.next) := by
  refine Vec.pick data w (count log) _ ((Count.const _ 2042).add ((Count.const _ 4).mul log)) ?_
  intro i j
  rw [later_eq]
  simp only [later,Link.size]
  omega

private theorem stop_index (x : PublicInput) :
    (wires x).out.next.phase.stopped.val = 2128 + 4*x.logSteps := by
  let d := x.logSteps
  change 1861+(1+(Link.width d+(8+(1+(2*d+48+(17+86)))))) = _
  rw [Link.size]
  unfold d
  omega

theorem stopped (w : Width u f) (log : Count u (fun i => (x i).logSteps)) (data : Vec u f r) :
    Value u f (fun i => r i (wires (x i)).out.next.phase.stopped) :=
  data.lookup w _ (((Count.const _ 2128).add ((Count.const _ 4).mul log)).congr fun _ =>
    congrArg unary (stop_index _).symm)

theorem enabled (w : Width u f) (data : Vec u f r) :
    Value u f (fun i => r i (wires (x i)).enabled) :=
  data.lookup w _ (.const _ 1861)

end Uxn.ZK.Proof.Universal.GateMachine.ControllerPorts
