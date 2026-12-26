import ZKVM.Proof.FoldChecker.Lookup

/-! Every cell returns the specified option, including failure on a
missing opening. The local zero default is always paired with a flag. -/
namespace Uxn.ZK.Proof.Checking
open Compute Decoding Proximity Protocol
open Arithmetic (Value)

structure Cell {I : Type} (u : Env I) (f : I → Binary)
    (v : (i : I) → Option (f i).K) : Prop where
  live : Bit u (fun i => (v i).isSome)
  value : Value u f (fun i => (v i).getD 0)

variable {I : Type} {u : Env I} {f : I → Binary} {v w : (i : I) → Option (f i).K}

theorem Cell.some {a : (i : I) → (f i).K} (h : Value u f a) :
    Cell u f (fun i => Option.some (a i)) := ⟨Bit.const u true,h⟩

theorem Cell.eq (a : Cell u f v) (same : ∀ i, v i = w i) : Cell u f w :=
  (funext same : v = w) ▸ a

theorem Cell.cases {b : I → Bool} (test : Bit u b)
    (yes : Cell (u.on (fun i => b i = true)) (fun i => f i.val) (fun i => v i.val))
    (no : Cell (u.on (fun i => b i = false)) (fun i => f i.val) (fun i => v i.val)) :
    Cell u f v :=
  ⟨test.cases yes.live no.live,test.cases yes.value no.value⟩

end Uxn.ZK.Proof.Checking
