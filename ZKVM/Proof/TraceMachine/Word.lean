import ZKVM.Proof.Duration.Fields

/-! Read a fixed-width word directly into the finite control, leaving
the rest of the stream in place. -/
namespace Uxn.ZK.Proof.Compiler.Routine
open Proximity Logic

def receive : (n : Nat) → Routine (VectorBits n)
  | 0 => give Fin.elim0
  | n+1 => uncons.bind fun b => (receive n).map (Cube.push (b.getD false))

theorem received {n : Nat} (x : VectorBits n) (r i k w : Bits) :
    (receive n).Acts ⟨frame (List.ofFn x ++ r) ++ i,k,w⟩ (2*n+1) x ⟨frame r ++ i,k,w⟩ := by
  induction n with
  | zero =>
    have eq : x = Fin.elim0 := funext fun j => Fin.elim0 j
    rw [eq,List.ofFn_zero]
    exact given _ _
  | succ n ih =>
    have eq : Cube.push (x 0) (fun j => x j.succ) = x := by
      funext j
      cases j using Fin.cases <;> simp [Cube.push]
    rw [receive,List.ofFn_succ,List.cons_append,show 2*(n+1)+1 = 2+(2*n+1) by omega]
    have last := (ih (fun j => x j.succ)).map (Cube.push (x 0))
    rw [eq] at last
    exact (uncons_bit i k w (x 0) _).bind
      (q := fun b : Option Bool => (receive n).map (Cube.push (b.getD false))) last

def restore {X B : Type} (c : Codec X B) :=
  (receive c.bits.size).map (fun s => c.decode (s ∘ c.bits.index))

theorem restored {X B : Type} (c : Codec X B) (x : X) (r i k w : Bits) :
    (restore c).Acts ⟨frame ((Register.encoded c).put x ++ r) ++ i,k,w⟩
      (2*c.bits.size+1) x ⟨frame r ++ i,k,w⟩ := by
  have h := (received (fun j => c.encode x (c.bits.index.symm j)) r i k w).map
    (fun s => c.decode (s ∘ c.bits.index))
  have eq : ((fun j => c.encode x (c.bits.index.symm j)) ∘ c.bits.index) = c.encode x :=
    funext fun _ => congrArg _ (c.bits.index.symm_apply_apply _)
  rw [eq,c.roundtrip x] at h
  exact h

end Uxn.ZK.Proof.Compiler.Routine
