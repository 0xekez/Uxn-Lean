import ZKVM.Proof.Universal.Cpu.Program

/-! A second interpretation of the byte program updates the corresponding
components of a UXN frame. Only used to relate the free program to the
original semantics. Registers are reassembled at retirement. -/
namespace Uxn.ZK.Proof.Universal.Cpu
open Interpreter

def write (f : Frame) : Loc → Byte → Frame
  | .ram i,b => { f with vm.mem.ram := Function.update f.vm.mem.ram i b }
  | .wst i,b => { f with vm.mem.wstk.data := Function.update f.vm.mem.wstk.data i b }
  | .rst i,b => { f with vm.mem.rstk.data := Function.update f.vm.mem.rstk.data i b }
  | .port i,b => { f with ports := f.ports.set i.toNat b i.isLt }

theorem store_write (f : Frame) (a : Loc) (b : Byte) :
    store (write f a b) = Function.update (store f) a b := by
  funext j
  cases a <;> cases j <;> simp only [write,store,Function.update_apply,Loc.ram.injEq,
    Loc.wst.injEq,Loc.rst.injEq,Loc.port.injEq,reduceCtorEq,if_false]
  rename_i i k
  change (f.ports.set i.toNat b i.isLt)[k.toNat]'k.isLt =
    if k = i then b else f.ports[k.toNat]'k.isLt
  rw [Vector.getElem_set]
  by_cases eq : i = k
  · subst k
    simp
  · have neq : i.toNat ≠ k.toNat := fun e => eq (BitVec.eq_of_toNat_eq e)
    simp [neq,Ne.symm eq]

def retire (f : Frame) (r : Retire) : Tick :=
  ⟨⟨⟨r.state.pc, f.vm.mem.ram, ⟨f.vm.mem.wstk.data,r.state.wsp⟩,
      ⟨f.vm.mem.rstk.data,r.state.rsp⟩⟩,f.ports,r.state.vector,r.state.name,r.state.length⟩,
    r.brk,r.writes⟩

def interpret : Code → Frame → Tick
  | .done r, f => retire f r
  | .read a k, f => interpret (k (store f a)) f
  | .write a b p, f => interpret p (write f a b)

theorem run (p : Code) (f : Frame) :
    p.run (store f) = observe (interpret p f) := by
  induction p generalizing f with
  | done r =>
    apply Prod.ext
    · rfl
    · funext a; cases a <;> rfl
  | read a k ih => exact ih _ f
  | write a b p ih => rw [Bus.run,← store_write]; exact ih _

end Uxn.ZK.Proof.Universal.Cpu
