import ZKVM.Proof.Realization.Draws
import ZKVM.Proof.Uniform.Game

/-!
The chooser runs before the producer and can retain arbitrary state.
For each fixed security level only finitely many different messages
fit in its clock, so a single tape threshold works for all its runs.
-/
namespace Uxn.ZK.Proof.Realization
open Uniform Code Finset Proximity

def Aligned (P Q : Producer) := ∀ n r, Draws (P n r) (Q n r)

private theorem bounded (l : Nat) (f : Bits → Nat) :
    ∃ b, ∀ x : Bits, x.length ≤ l → f x ≤ b := by
  let size := fun i : Fin (l+1) =>
    univ.sup (fun t : VectorBits i.val => f (List.ofFn t))
  refine ⟨univ.sup size,fun x hx => ?_⟩
  let i : Fin (l+1) := ⟨x.length,Nat.lt_succ_of_le hx⟩
  have le : f (List.ofFn x.get) ≤ size i :=
    le_sup (f := fun t : VectorBits i.val => f (List.ofFn t)) (mem_univ x.get)
  rw [List.ofFn_get] at le
  exact le.trans (le_sup (mem_univ i))

variable {P Q S T : Producer} (a w : Cost.PPT)

theorem Aligned.wins (h : Aligned P Q) (n : Nat) :
    ∃ b, ∀ m ≥ b, Game.wins m (distinguish a w P n) = Game.wins m (distinguish a w Q n) := by
  choose k ok using fun r => (h n r).count
  obtain ⟨b,le⟩ := bounded (Protocol.limit a n) fun x =>
    match decode (Run × ByteArray) (some x) with
    | some (r,_) => k r
    | none => 0
  refine ⟨4*(b+1),fun m hm => ?_⟩
  have room : b ≤ produceBits m := by unfold produceBits; omega
  rw [Uniform.count,Uniform.count]
  apply congrArg (tally _)
  funext s
  apply congrArg (tally _)
  funext c
  unfold trial
  apply congrArg (tally _)
  funext o
  let g : Oracle := {tape := o}
  let out := selectRun a n c g
  change continueWith w n _ P s out.1 out.2 = continueWith w n _ Q s out.1 out.2
  unfold continueWith
  cases eq : decode (Run × ByteArray) out.1 with
  | none => rfl
  | some msg =>
    obtain ⟨r,saved⟩ := msg
    have enc := Protocol.decoded eq
    have small := le _ (Protocol.ppt_limit a n c g enc)
    rw [enc] at eq
    simp only [eq] at small
    exact ok r _ (small.trans room) fun p => (Uniform.evaluate w n r.input saved s (p out.2)).toNat

theorem aligned_close (p : Aligned P S) (q : Aligned Q T)
    (close : Game.Close (distinguish a w S) (distinguish a w T)) :
    Game.Close (distinguish a w P) (distinguish a w Q) := by
  intro d
  obtain ⟨n₀,h⟩ := close d
  refine ⟨n₀,fun n hn => ?_⟩
  obtain ⟨x,hx⟩ := p.wins a w n
  obtain ⟨y,hy⟩ := q.wins a w n
  obtain ⟨z,hz⟩ := h n hn
  refine ⟨max x (max y z),fun m hm => ?_⟩
  rw [hx m (by omega),hy m (by omega)]
  exact hz m (by omega)

end Uxn.ZK.Proof.Realization
