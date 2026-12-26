import ZKVM.Proof.Universal.GateMachine.Host.Advice
import ZKVM.Proof.Universal.GateMachine.Host.Facts

/-! Read the host-controller columns once and evaluate all
nonlinear advice checks before the linear arm tests. -/
namespace Uxn.ZK.Proof.Universal.GateMachine.Host
open Compute Arithmetic Proximity Controller
open Uxn.ZK.Proof.Domain (Known)
variable {I : Type} {u : Env I} {f : I → Binary} {d : I → Nat}
    {p : (i : I) → HostCols (f i).K (d i)}
    {v : (i : I) → Cpu.Row (f i).K} {s : (i : I) → Cpu.SlotRouter.Signals (f i).K}

structure Fields (u : Env I) (f : I → Binary) {d : I → Nat}
    (p : (i : I) → HostCols (f i).K (d i)) : Prop where
  enabled : Value u f (fun i => (p i).enabled)
  now : Current u f (fun i => (p i).now)
  payload : Vec u f (fun i => (p i).payload)
  final : Value u f (fun i => (p i).final)
  advice : AdviceData u f (fun i => (p i).advice)
  weights : Vec u f (fun i => (p i).weights)
  out : ResultData u f (fun i => (p i).out)

theorem fields (w : Width u f) (num : Count u d)
    {r : (i : I) → Fin (HostCols.width (d i)) → (f i).K}
    (data : Vec u f r) : Fields u f (fun i => HostCols.layout (r i)) := by
  have first := rest data w
  have link := linkWidth num
  have bytes := Vec.right first w link
  have fin := Vec.right bytes w (.const _ 8)
  have aux := rest fin w
  have span := ((Count.const _ 2).mul num).add (.const _ 48)
  have guard := Vec.right aux w span
  have out := Vec.right guard w (.const _ 17)
  have bits := Vec.right out w link
  refine ⟨scalar data w,current w num (Vec.left first w link),Vec.left bytes w (.const _ 8),
    scalar fin w,advice w num (Vec.left aux w span),Vec.left guard w (.const _ 17),
    ?_,Vec.left bits w (.const _ 10),atIdx w bits 10⟩
  exact (Vec.left out w link).eq fun _ => congrArg List.ofFn (Link.layout.symm_apply_apply _).symm

namespace Fields
variable (data : Fields u f p) (r : Ready u f) (cpu : CpuData u f v) (device : SignalsData u f s)
include data r cpu device

theorem facts : Facts u f (fun i => (p i).context (v i) (s i)) :=
  ⟨data.enabled,data.now,cpu,device,data.payload,data.final,
    increment r data.now.index data.advice.index,
    increment r data.now.offset data.advice.offset,
    atIdx r.width data.advice.vector 15,atIdx r.width data.advice.newVector 15,
    atIdx r.width data.advice.status 7,atIdx r.width data.advice.payload 7⟩

theorem arithmetic : Known u f (fun i => (p i).checks (v i) (s i)) := by
  have carry := (add r data.now.index data.advice.index).append
    (add r data.now.offset data.advice.offset)
  have vectors := (carry.append (zeroTest r data.now.vector data.advice.vector)).append
    (zeroTest r cpu.vector data.advice.newVector)
  have flags := (vectors.append (zeroTest r device.status data.advice.status)).append
    (zeroTest r data.payload data.advice.payload)
  have valid := (Known.singleton (r.mul data.final (data.final.sub r.one))).append
    (Known.singleton (r.mul data.enabled (data.enabled.sub r.one)))
  exact ((Vec.checks data.payload r).append valid).append flags

end Fields
end Uxn.ZK.Proof.Universal.GateMachine.Host
