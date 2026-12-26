import ZKVM.Proof.Universal.GateMachine.Host.Facts

/-! Build the host links from registers, phase bits and the two
cursor lanes in the physical layout order. -/
namespace Uxn.ZK.Proof.Universal.GateMachine.Host
open Arithmetic Compute Proximity Controller
open Producer.Peripherals (attach)
open Uxn.ZK.Proof.Domain (Known)

variable {I : Type} {u : Env I} {f : I → Binary} {d : I → Nat}

abbrev WorkVec (u : Env I) (f : I → Binary) {d : I → Nat}
    (p : (i : I) → Work (f i).K (d i)) :=
  Vec u f (fun i => Work.layout.symm (p i))

abbrev PhaseVec (u : Env I) (f : I → Binary) {d : I → Nat}
    (p : (i : I) → Phase (f i).K (d i)) :=
  Vec u f (fun i => Phase.layout.symm (p i))

abbrev LinkVec (u : Env I) (f : I → Binary) {d : I → Nat}
    (p : (i : I) → Link (f i).K (d i)) :=
  Vec u f (fun i => Link.layout.symm (p i))

theorem workArg (r : Ready u f) {a b : (i : I) → Fin (d i) → (f i).K}
    (idx : Vec u f a) (off : Vec u f b) :
    WorkVec u f (fun i => Work.argument (a i) (b i)) :=
  attach (Vec.singleton r.one) (attach (Vec.singleton r.zero)
    (attach (Vec.singleton r.zero) (attach idx off)))

theorem input (r : Ready u f) (num : Count u d) :
    WorkVec u f (fun i => Work.input (R := (f i).K) (d := d i)) := by
  have z := Vec.constant num r.zero
  exact attach (Vec.singleton r.zero) (attach (Vec.singleton r.one)
    (attach (Vec.singleton r.zero) (attach z z)))

theorem finish (r : Ready u f) (num : Count u d) :
    WorkVec u f (fun i => Work.finish (R := (f i).K) (d := d i)) := by
  have z := Vec.constant num r.zero
  exact attach (Vec.singleton r.zero) (attach (Vec.singleton r.zero)
    (attach (Vec.singleton r.one) (attach z z)))

theorem workIf {b : I → Bool} {a c : (i : I) → Work (f i).K (d i)}
    (flag : Bit u b) (x : WorkVec u f a) (y : WorkVec u f c) :
    WorkVec u f (fun i => if b i then a i else c i) := by
  refine Known.cases flag ?_ ?_
  · exact (x.pull ((Compute.Access.id u).on _)).eq fun i => by simp [i.property]
  · exact (y.pull ((Compute.Access.id u).on _)).eq fun i => by simp [i.property]

theorem phase {a b c e g : (i : I) → (f i).K} {x y : (i : I) → Fin 8 → (f i).K}
    {w : (i : I) → Work (f i).K (d i)} (reset : Value u f a) (eval : Value u f b)
    (send : Value u f c) (poll : Value u f e) (stop : Value u f g) (v : Vec u f x)
    (k : Vec u f y) (job : WorkVec u f w) :
    PhaseVec u f (fun i => ⟨a i,b i,c i,e i,g i,x i,y i,w i⟩) :=
  attach (Vec.singleton reset) (attach (Vec.singleton eval) (attach (Vec.singleton send)
    (attach (Vec.singleton poll) (attach (Vec.singleton stop) (attach v (attach k job))))))

theorem polling (r : Ready u f) {w : (i : I) → Work (f i).K (d i)}
    (job : WorkVec u f w) : PhaseVec u f (fun i => Phase.polling (w i)) := by
  have z := Vec.constant (.const _ 8) r.zero
  exact phase r.zero r.zero r.zero r.one r.zero z z job

theorem running (r : Ready u f) {w : (i : I) → Work (f i).K (d i)}
    (job : WorkVec u f w) : PhaseVec u f (fun i => Phase.running (w i)) := by
  have z := Vec.constant (.const _ 8) r.zero
  exact phase r.zero r.one r.zero r.zero r.zero z z job

theorem emit (r : Ready u f) {x y : (i : I) → Fin 8 → (f i).K}
    {w : (i : I) → Work (f i).K (d i)}
    (v : Vec u f x) (k : Vec u f y) (job : WorkVec u f w) :
    PhaseVec u f (fun i => Phase.emit (x i) (y i) (w i)) :=
  phase r.zero r.zero r.one r.zero r.zero v k job

theorem link {s : (i : I) → Cpu.Registers (f i).K} {e : (i : I) → (f i).K}
    {p : (i : I) → Phase (f i).K (d i)}
    (regs : Vec u f (fun i => Cpu.Registers.layout.symm (s i))) (eof : Value u f e)
    (mode : PhaseVec u f p) : LinkVec u f (fun i => ⟨s i,e i,p i⟩) :=
  attach regs (attach (Vec.singleton eof) mode)

theorem ended (r : Ready u f) (num : Count u d) :
    LinkVec u f (fun i => Link.ended (R := (f i).K) (d := d i)) := by
  have z := Vec.constant (.const _ 8) r.zero
  have regs : Vec u f (fun i =>
      Cpu.Registers.layout.symm (Cpu.Registers.layout (Controller.zeros (R := (f i).K) 81))) :=
    (Vec.constant (.const _ 81) r.zero).eq fun _ =>
      congrArg List.ofFn (Cpu.Registers.layout.symm_apply_apply _).symm
  exact link regs r.zero (phase r.zero r.zero r.zero r.zero r.one z z (finish r num))

theorem quiet (r : Ready u f) {p : (i : I) → Link (f i).K (d i)}
    (data : LinkVec u f p) : ResultData u f (fun i => silent (p i)) :=
  ⟨data,Vec.constant (.const _ 10) r.zero,r.zero⟩

end Uxn.ZK.Proof.Universal.GateMachine.Host
