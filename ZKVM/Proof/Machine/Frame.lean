import ZKVM.Interpreter.Finite
import ZKVM.Proof.Machine.Either

/-! A closed host has bounded RAM, two wrapping stacks, a port
vector, the separately latched console vector and two file fields.
All registers retain their exact bit widths. -/
namespace Uxn.ZK.Proof.Logic.Codec
open Interpreter

def stackFields : Stack ≃ ((Byte → Byte) × Byte) where
  toFun s := (s.data,s.ptr)
  invFun p := ⟨p.1,p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def stack := ((array (.word 8) (word 8)).pair (word 8)).change stackFields

def memoryFields : Memory ≃ ((Word → Byte) × Stack × Stack) where
  toFun m := (m.ram,m.wstk,m.rstk)
  invFun p := ⟨p.1,p.2.1,p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def memory := ((array (.word 16) (word 8)).pair (stack.pair stack)).change memoryFields

def vmFields : Uxn.State ≃ (Word × Memory) where
  toFun q := (q.pc,q.mem)
  invFun p := ⟨p.1,p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def vm := ((word 16).pair memory).change vmFields

def portFields : Vector Byte 256 ≃ (Byte → Byte) where
  toFun v i := v.get i.toFin
  invFun f := Vector.ofFn fun i => f (.ofFin i)
  left_inv v := by
    change Vector.ofFn (fun i => v[i.val]) = v
    rw [Vector.ofFn_getElem]
  right_inv f := by
    funext i
    change (Vector.ofFn fun j : Fin 256 => f (.ofFin j))[i.toNat] = _
    rw [Vector.getElem_ofFn]
    rfl

def ports := (array (.word 8) (word 8)).change portFields

def frameFields : Frame ≃ (Uxn.State × Vector Byte 256 × Word × Option Word × Word) where
  toFun s := (s.vm,s.ports,s.consoleVector,s.name,s.length)
  invFun p := ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def frame := (vm.pair (ports.pair ((word 16).pair
  ((word 16).optional.pair (word 16))))).change frameFields

end Uxn.ZK.Proof.Logic.Codec
