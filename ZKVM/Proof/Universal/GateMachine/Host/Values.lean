import ZKVM.Proof.Universal.GateMachine.Vector
import ZKVM.Proof.Universal.ControllerPorts

/-! Short vectors and physical rows needed by the host transition
table. Fixed projections read only the specified CPU columns. -/
namespace Uxn.ZK.Proof.Universal.GateMachine.Host
open Compute Arithmetic Proximity Controller Cpu
open Uxn.ZK.Proof.Domain (Known)
open Producer.Peripherals (attach byteLane finiteCount)
variable {I : Type} {u : Env I} {f : I → Binary} {d : I → Nat}
  {m n : Nat} {r : (i : I) → Fin m → (f i).K}

theorem fixed (sz : Width u f) (data : Vec u f r) (wire : Fin n → Fin m) :
    Vec u f (fun i => r i ∘ wire) := by
  refine Known.ofFn sz (.const _ n) _ ?_
  intro J z g k a idx
  have key : Fixed z k := ⟨_,n,idx,fun i => by simp,
    fun i j eq => Fin.ext (by simpa using congrArg List.length eq)⟩
  exact (data.pull a).lookup (sz.pull a) (fun i => wire (k i))
    (key.compute (fun b => unary (wire b).val))

theorem atIdx (sz : Width u f) (data : Vec u f r) (i : Fin m) :
    Value u f (fun j => r j i) := data.lookup sz (fun _ => i) (.const _ i.val)

structure CpuData (u : Env I) (f : I → Binary) (v : (i : I) → Cpu.Row (f i).K) : Prop where
  initial : Vec u f (fun i => Registers.layout.symm (v i).initial)
  final : Vec u f (fun i => Registers.layout.symm (v i).final.state)
  vector : Vec u f (fun i => (v i).final.state.vector)
  brk : Value u f (fun i => (v i).final.brk)
  write : Vec u f (fun i => AdjacentAir.Writes.fromCpu (v i).final)

structure SignalsData (u : Env I) (f : I → Binary)
    (s : (i : I) → SlotRouter.Signals (f i).K) : Prop where
  evaluating : Value u f (fun i => (s i).evaluating)
  delivering : Value u f (fun i => (s i).delivering)
  polling : Value u f (fun i => (s i).polling)
  value : Vec u f (fun i => (s i).value)
  kind : Vec u f (fun i => (s i).kind)
  status : Vec u f (fun i => (s i).status)

private theorem registers {R S : Type} (g : R → S) (p : Registers R) :
    Registers.layout.symm (p.map g) = g ∘ Registers.layout.symm p := by
  apply Registers.layout.injective
  rw [Equiv.apply_symm_apply]
  have eq : Registers.layout (g ∘ Registers.layout.symm p) =
      (Registers.layout (Registers.layout.symm p)).map g := rfl
  rw [eq,Equiv.apply_symm_apply]

private theorem written {R S : Type} (g : R → S) (p : Retirement R) :
    AdjacentAir.Writes.fromCpu (p.map g) = g ∘ AdjacentAir.Writes.fromCpu p := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => rfl

theorem cpu (w : Width u f) (data : Vec u f r) (v : Cpu.Row (Fin m)) :
    CpuData u f (fun i => v.map (r i)) where
  initial := (fixed w data (Registers.layout.symm v.initial)).eq
    fun _ => congrArg List.ofFn (registers _ _).symm
  final := (fixed w data (Registers.layout.symm v.final.state)).eq
    fun _ => congrArg List.ofFn (registers _ _).symm
  vector := fixed w data v.final.state.vector
  brk := atIdx w data v.final.brk
  write := (fixed w data (AdjacentAir.Writes.fromCpu v.final)).eq
    fun _ => congrArg List.ofFn (written _ _).symm

theorem signals (w : Width u f) (data : Vec u f r) (s : SlotRouter.Signals (Fin m)) :
    SignalsData u f (fun i => s.map (r i)) :=
  ⟨atIdx w data s.evaluating,atIdx w data s.delivering,atIdx w data s.polling,
    fixed w data s.value,fixed w data s.kind,fixed w data s.status⟩

structure ResultData (u : Env I) (f : I → Binary) {d : I → Nat}
    (p : (i : I) → Result (f i).K (d i)) : Prop where
  next : Vec u f (fun i => Link.layout.symm (p i).next)
  write : Vec u f (fun i => (p i).write)
  query : Value u f (fun i => (p i).query)

theorem ResultData.check {x y : (i : I) → Result (f i).K (d i)}
    (a : ResultData u f x) (b : ResultData u f y) (w : Width u f) :
    Known u f (fun i => (x i).check (y i)) :=
  ((Vec.minus a.next b.next w).append (Vec.minus a.write b.write w)).append
    (Known.singleton (a.query.sub b.query))

theorem linkWidth (num : Count u d) : Count u (fun i => Link.width (d i)) :=
  ((Count.const _ 106).add ((Count.const _ 2).mul num)).congr
    (fun _ => congrArg unary (Link.size _).symm)

end Uxn.ZK.Proof.Universal.GateMachine.Host
