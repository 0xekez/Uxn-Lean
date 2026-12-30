import ZKVM.Proof.Seed.Base

/-! A bulk evaluation is valid only if it agrees with the bit interface
on every frame, at every length. This lets the prover and verifier share
hash work within a single request without caching any prior requests. -/
namespace Uxn.ZK.Proof.Seed

structure Blocks where
  bit : Bits → Bool
  batch : Nat → Bits → Bits
  correct : ∀ n frame, batch n frame = digest bit n frame

namespace Blocks

def single (H : Bits → Bool) : Blocks := ⟨H,digest H,fun _ _ => rfl⟩

theorem canonical (b : Blocks) : b = single b.bit := by
  cases b with
  | mk bit batch eq =>
    have : batch = digest bit := funext fun n => funext (eq n)
    subst batch
    rfl

theorem resolve (b : Blocks) (n : Nat) (frame : Bits) :
    Resolves b.bit (RO.Block.digest n frame) (b.batch n frame) :=
  b.correct n frame ▸ resolve_digest b.bit n frame

end Blocks
end Uxn.ZK.Proof.Seed
