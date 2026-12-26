import ZKVM.Proof.Universal.GateMachine.Host.Values

/-! Decompose the controller link into its fixed-size header and
the two variable-width cursor lanes. -/
namespace Uxn.ZK.Proof.Universal.GateMachine.Host
open Compute Arithmetic Proximity Controller Cpu
open Uxn.ZK.Proof.Domain (Known)
open Producer.Peripherals (attach)
variable {I : Type} {u : Env I} {f : I → Binary} {d : I → Nat}

structure Current (u : Env I) (f : I → Binary) {d : I → Nat}
    (p : (i : I) → Link (f i).K (d i)) : Prop where
  words : Vec u f (fun i => Link.layout.symm (p i))
  regs : Vec u f (fun i => Registers.layout.symm (p i).regs)
  vector : Vec u f (fun i => (p i).regs.vector)
  invoke : Vec u f (fun i => Registers.layout.symm {(p i).regs with pc := (p i).regs.vector})
  eof : Value u f (fun i => (p i).eof)
  phase : Vec u f (fun i => Phase.layout.symm (p i).phase)
  reset : Value u f (fun i => (p i).phase.reset)
  eval : Value u f (fun i => (p i).phase.eval)
  deliver : Value u f (fun i => (p i).phase.deliver)
  poll : Value u f (fun i => (p i).phase.poll)
  stopped : Value u f (fun i => (p i).phase.stopped)
  value : Vec u f (fun i => (p i).phase.value)
  kind : Vec u f (fun i => (p i).phase.kind)
  work : Vec u f (fun i => Work.layout.symm (p i).phase.work)
  arg : Value u f (fun i => (p i).phase.work.arg)
  stdin : Value u f (fun i => (p i).phase.work.stdin)
  done : Value u f (fun i => (p i).phase.work.done)
  index : Vec u f (fun i => (p i).phase.work.index)
  offset : Vec u f (fun i => (p i).phase.work.offset)

theorem scalar {n : I → Nat} {r : (i : I) → Fin (1+n i) → (f i).K}
    (data : Vec u f r) (w : Width u f) : Value u f (fun i => r i ⟨0,by omega⟩) :=
  data.lookup w _ (.const _ 0)

theorem rest {n : I → Nat} {r : (i : I) → Fin (1+n i) → (f i).K}
    (data : Vec u f r) (w : Width u f) : Vec u f (fun i => r i ∘ Fin.natAdd 1) :=
  Vec.right data w (.const _ 1)

private theorem replace {R : Type} (x : Registers R) :
    Fin.append x.vector (Registers.layout.symm x ∘ Fin.natAdd (16) (m := 65)) =
      Registers.layout.symm {x with pc := x.vector} := by
  funext j
  cases j using Fin.addCases with
  | left j => simp only [Registers.layout,Cpu.Layout.pair,Cpu.Layout.split,Equiv.symm_trans_apply,
      Equiv.symm_mk,Equiv.coe_fn_mk,Fin.append_left]; rfl
  | right j =>
    let rest := (Cpu.Layout.pair (Cpu.Layout.word 8) (Cpu.Layout.pair (Cpu.Layout.word 8)
      (Cpu.Layout.pair (Cpu.Layout.word 16) (Cpu.Layout.pair Cpu.Layout.scalar
        (Cpu.Layout.pair (Cpu.Layout.word 16) (Cpu.Layout.word 16)))))).symm
      (x.wsp,x.rsp,x.vector,x.named,x.name,x.length)
    change Fin.append _ ((Fin.append x.pc rest) ∘ Fin.natAdd 16) (j.natAdd 16) =
      Fin.append x.vector rest (j.natAdd 16)
    rw [Fin.append_right,Function.comp_apply,Fin.append_right,Fin.append_right]

theorem current {r : (i : I) → Fin (Link.width (d i)) → (f i).K}
    (w : Width u f) (num : Count u d) (data : Vec u f r) :
    Current u f (fun i => Link.layout (r i)) := by
  have reg : Vec u f (fun i => Registers.layout.symm (Link.layout (r i)).regs) := by
    have fields := Vec.pick data w (.const _ 81)
      (fun i => Fin.castAdd (1+Phase.width (d i))) (.const _ 0) (by simp)
    exact fields.eq fun _ => congrArg List.ofFn (Registers.layout.symm_apply_apply _).symm
  have vector : Vec u f (fun i => (Link.layout (r i)).regs.vector) :=
    Vec.pick data w (.const _ 16) (fun i => (Link.layout (d := d i) id).regs.vector)
      (.const _ 32) (fun _ j => by change 16+(8+(8+j.val)) = _; omega)
  have invoke := attach vector (Vec.right (m := fun _ => 16) (n := fun _ => 65) reg w (.const _ 16))
  have phase : Vec u f (fun i => Phase.layout.symm (Link.layout (r i)).phase) := by
    have fields := Vec.pick data w (n := fun i => Phase.width (d i))
      (((Count.const _ 24).add (num.add num)).congr fun i =>
        congrArg unary (by dsimp only [Phase.width,Work.width]; omega))
      (fun i => (Fin.natAdd (m := 1+Phase.width (d i)) 81) ∘ Fin.natAdd 1)
      (.const _ 82) (by intro i j; change 81+(1+j.val) = 82+j.val; omega)
    exact fields.eq fun _ => congrArg List.ofFn (Phase.layout.symm_apply_apply _).symm
  have work : Vec u f (fun i => Work.layout.symm (Link.layout (r i)).phase.work) := by
    have fields := Vec.pick data w (n := fun i => Work.width (d i))
      (((Count.const _ 3).add (num.add num)).congr fun i =>
        congrArg unary (by dsimp only [Work.width]; omega))
      (fun _ => Fin.natAdd 81 ∘ Fin.natAdd 1 ∘ Fin.natAdd 1 ∘ Fin.natAdd 1 ∘
        Fin.natAdd 1 ∘ Fin.natAdd 1 ∘ Fin.natAdd 1 ∘ Fin.natAdd 8 ∘ Fin.natAdd 8)
      (.const _ 103) (by intro i j; change 81+(1+(1+(1+(1+(1+(1+(8+(8+j.val)))))))) = 103+j.val; omega)
    exact fields.eq fun _ => congrArg List.ofFn (Work.layout.symm_apply_apply _).symm
  refine ⟨data.eq (fun _ => congrArg List.ofFn (Link.layout.symm_apply_apply _).symm),
    reg,vector,invoke.eq (fun _ => congrArg List.ofFn (replace _)),?_,phase,?_,?_,?_,?_,?_,
    ?_,?_,work,?_,?_,?_,?_,?_⟩
  · exact data.lookup w (fun i => (Link.layout (d := d i) id).eof) (.const _ 81)
  · exact data.lookup w (fun i => (Link.layout (d := d i) id).phase.reset) (.const _ 82)
  · exact data.lookup w (fun i => (Link.layout (d := d i) id).phase.eval) (.const _ 83)
  · exact data.lookup w (fun i => (Link.layout (d := d i) id).phase.deliver) (.const _ 84)
  · exact data.lookup w (fun i => (Link.layout (d := d i) id).phase.poll) (.const _ 85)
  · exact data.lookup w (fun i => (Link.layout (d := d i) id).phase.stopped) (.const _ 86)
  · exact Vec.pick data w (.const _ 8) (fun i => (Link.layout (d := d i) id).phase.value)
      (.const _ 87) (fun i j => by
        change (81+(1+(1+(1+(1+(1+(1+j.val))))))) = _
        omega)
  · exact Vec.pick data w (.const _ 8) (fun i => (Link.layout (d := d i) id).phase.kind)
      (.const _ 95) (fun i j => by
        change (81+(1+(1+(1+(1+(1+(1+(8+j.val)))))))) = _
        omega)
  · exact data.lookup w (fun i => (Link.layout (d := d i) id).phase.work.arg) (.const _ 103)
  · exact data.lookup w (fun i => (Link.layout (d := d i) id).phase.work.stdin) (.const _ 104)
  · exact data.lookup w (fun i => (Link.layout (d := d i) id).phase.work.done) (.const _ 105)
  · exact Vec.pick data w (num) (fun i => (Link.layout (d := d i) id).phase.work.index)
      (.const _ 106) (fun i j => by
        change (81+(1+(1+(1+(1+(1+(1+(8+(8+(1+(1+(1+j.val)))))))))))) = _
        omega)
  · exact Vec.pick data w (num) (fun i => (Link.layout (d := d i) id).phase.work.offset)
      ((Count.const _ 106).add num) (fun i j => by
        change (81+(1+(1+(1+(1+(1+(1+(8+(8+(1+(1+(1+(d i+j.val))))))))))))) = _
        omega)

end Uxn.ZK.Proof.Universal.GateMachine.Host
