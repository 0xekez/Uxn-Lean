import ZKVM.Proof.Universal.GateMachine.Host.Facts

/-! The local machine can evaluate the guard on each arm of the host
transition, including the seven public bits of the exit code. -/
namespace Uxn.ZK.Proof.Universal.GateMachine.Host
open Compute Arithmetic Proximity Controller Cpu.Air
open Uxn.ZK.Proof.Domain (Known)
open Producer.Peripherals (byteLane)
variable {I : Type} {u : Env I} {f : I → Binary} {d : I → Nat}
    {p : (i : I) → Context (f i).K (d i)} {e : I → UInt32}

private theorem exitCode (r : Ready u f) (data : Facts u f p) (exit : Fixed u e) :
    Known u f (fun i => if (e i).toNat < 128 then
      Controller.equal (fun j : Fin 7 => (p i).device.status j.castSucc)
        (bits (f i).K (BitVec.ofNat 7 (e i).toNat)) else [1]) := by
  have actual := fixed r.width data.device.status (Fin.castSucc (n := 7))
  have claimed := byteLane r (exit.map (fun x => BitVec.ofNat 7 x.toNat))
  have good := Vec.minus actual claimed r.width
  refine Known.cases (exit.bit (fun x => decide (x.toNat < 128))) ?_ ?_
  · refine (good.pull ((Compute.Access.id _).on _)).eq ?_
    intro i
    rw [if_pos (of_decide_eq_true i.property)]
    rfl
  · refine ((Known.singleton r.one).pull ((Compute.Access.id _).on _)).eq ?_
    intro i
    rw [if_neg (of_decide_eq_false i.property)]

private theorem two {a b : (i : I) → (f i).K} (x : Value u f a) (y : Value u f b) :
    Known u f (fun i => [a i,b i]) :=
  (Known.singleton x).append (Known.singleton y)

private theorem three {a b c : (i : I) → (f i).K} (x : Value u f a) (y : Value u f b)
    (z : Value u f c) : Known u f (fun i => [a i,b i,c i]) :=
  (Known.singleton x).append (two y z)

theorem requirements (r : Ready u f) (data : Facts u f p) (exit : Fixed u e) (a : Arm) :
    Known u f (fun i => (p i).requirements (e i) a) := by
  have act := Known.singleton (data.enabled.sub r.one)
  have proc : Known u f (fun i => (p i).processor) :=
    (Known.singleton (data.device.evaluating.sub r.one)).append
      (Vec.minus data.now.regs data.cpu.initial r.width)
  have send : Known u f (fun i => (p i).delivering) :=
    ((two (data.now.deliver.sub r.one) (data.device.delivering.sub r.one)).append
      (Vec.minus data.now.value data.device.value r.width)).append
      (Vec.minus data.now.kind data.device.kind r.width)
  have poll {which : (i : I) → (f i).K} (w : Value u f which) :
      Known u f (fun i => (p i).polling (which i)) :=
    three (data.now.poll.sub r.one) (data.device.polling.sub r.one) (w.sub r.one)
  have brk := data.cpu.brk.sub r.one
  have reset := data.now.reset.sub r.one
  have zero := data.statusZero.sub r.one
  cases a with
  | hold => exact Known.singleton data.enabled
  | padding => exact act.append ((Known.singleton (data.now.stopped.sub r.one)).append
      (three data.device.evaluating data.device.delivering data.device.polling))
  | execute => exact act.append (proc.append
      (two ((data.now.reset.add data.now.eval).sub r.one) data.cpu.brk))
  | resetStop => exact act.append (proc.append (three reset brk (data.newVectorZero.sub r.one)))
  | resetStart => exact act.append (proc.append (three reset brk data.newVectorZero))
  | resume => exact act.append (proc.append (two (data.now.eval.sub r.one) brk))
  | bypass => exact act.append (send.append (Known.singleton (data.vectorZero.sub r.one)))
  | invoke => exact act.append (send.append (Known.singleton data.vectorZero))
  | argument => exact act.append ((poll data.now.arg).append (two zero data.payloadZero))
  | separator status last =>
    have check : Value u f (fun i => (p i).final - liftBit last) :=
      data.final.sub (Producer.Peripherals.fieldBit r (Bit.const _ last))
    cases status
    · exact act.append ((poll data.now.arg).append (two check (data.payloadZero.sub r.one)))
    · exact act.append ((poll data.now.arg).append (two check data.statusZero))
  | interrupted => exact act.append ((poll data.now.stdin).append (Known.singleton data.statusZero))
  | endOfFile => exact act.append ((poll data.now.stdin).append (Known.singleton zero))
  | getByte => exact act.append ((poll data.now.stdin).append (two zero data.now.eof))
  | halt => exact act.append ((poll data.now.done).append (exitCode r data exit))

end Uxn.ZK.Proof.Universal.GateMachine.Host
