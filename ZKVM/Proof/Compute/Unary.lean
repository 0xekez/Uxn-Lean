import ZKVM.Proof.Compute.Fold

/-!
Counters small enough to store in unary. The representation is
the run of ones in the public code, without the final zero.
-/
namespace Uxn.ZK.Proof.Compute

def unary (n : Nat) : Bits := List.replicate n true

@[simp] theorem unary_length (n : Nat) : (unary n).length = n := List.length_replicate ..

theorem unary_add (n m : Nat) : unary (n+m) = unary n ++ unary m := List.replicate_add ..

theorem unary_succ (n : Nat) : unary (n+1) = true :: unary n := List.replicate_succ ..

variable {I J : Type} {e : Env I} {d : Env J} {n m : I → Nat}

abbrev Count (e : Env I) (n : I → Nat) := Computes e (fun i => unary (n i))

theorem Computes.length {x : I → Bits} (a : Computes e x) :
    Count e (fun i => (x i).length) := by
  refine fold a (fun _ s => unary s.length) (Computes.const _ [])
    ⟨_,a.small,fun i s le => by simpa using le⟩ ?_
  intro J d f s b _ current _
  exact (current.cons true).congr fun _ => by simp [unary_succ]

namespace Count

theorem bound (a : Count e n) : Poly e.scale n := a.small.mono (by simp)

theorem const (e : Env I) (c : Nat) : Count e (fun _ => c) := Computes.const _ _

theorem add (a : Count e n) (b : Count e m) : Count e (fun i => n i + m i) :=
  (a.append b).congr fun i => (unary_add (n i) (m i)).symm

theorem succ (a : Count e n) : Count e (fun i => n i + 1) :=
  (a.cons true).congr fun i => (unary_succ (n i)).symm

theorem pred (a : Count e n) : Count e (fun i => n i - 1) :=
  a.tail.congr fun i => by dsimp only; cases n i <;> rfl

theorem pull {f : J → I} (h : Count e n) (a : Access e d f) :
    Count d (fun j => n (f j)) := Computes.pull (f := f) h a

theorem on (a : Count e n) (p : I → Prop) :
    Count (e.on p) (fun i => n i.val) := Computes.on a p

theorem zero (a : Count e n) : Bit e (fun i => n i == 0) :=
  a.empty.congr fun i => by dsimp only; cases n i <;> rfl

theorem code (a : Count e n) : Computes e (fun i => Code.bits (n i)) :=
  a.append (Computes.const e [false])

end Count
end Uxn.ZK.Proof.Compute
