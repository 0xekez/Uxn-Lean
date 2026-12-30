import ZKVM.Proof.Compiler.Lower
import ZKVM.Proof.Compiler.Halt
import ZKVM.Proof.Realization.Draws

/-!
The input and output conventions of the bit machine. A resource
bound on transitions excludes the last halt. A single additional
factor of two pays for it, including on empty inputs.
-/
namespace Uxn.ZK.Proof.Compiler
open Uxn.ZK.Proof.Cost Realization

abbrev Program := Block Unit
abbrev Answer := Option Bits × Oracle

def Returns (p : Program) (mode : Access) (input : Bits) (r : Coins)
    (g : Oracle) (ticks : Nat) (out : Answer) :=
  ∃ k d, p.Runs mode (initial input r g) k () d ∧ k ≤ ticks ∧
    (some d.store.io,d.oracle) = out

def Samples (p : Program) (mode : Access) (input : Bits) (ticks : Nat)
    (f : Coins → Oracle → Answer) :=
  ∃ k : Nat, ∃ atTick : Fin k → Nat, Function.Injective atTick ∧
    ∀ r s : Coins, (∀ i, r (atTick i) = s i.val) →
      ∀ g, Returns p mode input r g ticks (f s g)

variable {p : Program} {mode : Access} {input : Bits} {r : Coins} {g : Oracle}
  {ticks fuel : Nat} {out : Answer} {f : Coins → Oracle → Answer}

theorem Returns.weaken (ret : Returns p mode input r g ticks out) (le : ticks ≤ fuel) :
    Returns p mode input r g fuel out := by
  obtain ⟨k,d,run,bound,eq⟩ := ret
  exact ⟨k,d,run,bound.trans le,eq⟩

theorem Returns.eval (ret : Returns p mode input r g ticks out) (le : ticks < fuel) :
    p.compile.eval mode fuel input r g = out := by
  obtain ⟨_,_,run,ok,rfl⟩ := ret
  exact p.compiled run fuel (lt_of_le_of_lt ok le)

theorem Returns.only (ret : Returns p mode input r g ticks out) {y : Bits}
    (eq : (p.compile.eval mode fuel input r g).1 = some y) :
    p.compile.eval mode fuel input r g = out := by
  obtain ⟨_,_,run,ok,rfl⟩ := ret
  have sent := p.compiled run (ticks+1) (Nat.lt_succ_of_le ok)
  have early : p.compile.eval mode fuel input r g =
      (some y,(p.compile.eval mode fuel input r g).2) := Prod.ext eq rfl
  exact early.trans (unique early sent)

theorem Samples.draws (h : Samples p mode input ticks f) (le : ticks < fuel) :
    Draws (p.compile.eval mode fuel input) f := by
  obtain ⟨k,t,inj,correct⟩ := h
  exact ⟨k,t,inj,fun r s same => funext fun g => (correct r s same g).eval le⟩

theorem slack {l n d e : Nat} (length : 0 < l) (size : 2 ≤ n) (le : d ≤ e) :
    l * n^d < l * n^(e+1) := by
  apply Nat.mul_lt_mul_of_pos_left _ length
  exact Nat.pow_lt_pow_right size (Nat.lt_succ_of_le le)

end Uxn.ZK.Proof.Compiler
