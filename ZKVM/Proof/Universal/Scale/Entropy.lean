import ZKVM.Proof.Universal.Scale.EntropyWord
import ZKVM.Proof.Universal.WordPrefill
import ZKVM.Proof.Executable.Input

/-! The prover consumes coins in machine-clock order. A scheduled source
reads an arbitrary machine tape at the designated ticks. A packed source
stores exactly those reads consecutively, skipping the unused ticks. -/
namespace Uxn.ZK.Proof.Universal.Scale
open Geometry Executable
open private Circuit.maskCells from ZKVM.Proof.Universal.Direct
open private Circuit.drawBits from ZKVM.Proof.Universal.Random

inductive Source where
  | scheduled (r : Coins)
  | packed (bs : ByteArray)

private theorem injective (i : Executable.Request) : Function.Injective i.position := by
  intro j k eq
  let d := max j k
  have fit : d < (i.blocks d).count := calc
    d < 2^d := Nat.lt_two_pow_self
    _ ≤ (Executable.Request.clock.scale i+2)^d := Nat.pow_le_pow_left (by omega) d
    _ ≤ Executable.Request.clock.span i * (Executable.Request.clock.scale i+2)^d :=
      Nat.le_mul_of_pos_left _ (Executable.Request.clock.positive i)
    _ ≤ (i.blocks d).count := i.enough d
  exact congrArg Fin.val (i.distinct d
    (a₁ := ⟨j,(le_max_left ..).trans_lt fit⟩)
    (a₂ := ⟨k,(le_max_right ..).trans_lt fit⟩) eq)

noncomputable def inflate (i : Executable.Request) (r : Coins) : Coins :=
  Function.extend i.position r (fun _ => false)

theorem inflate_eq (i : Executable.Request) (r : Coins) :
    (fun j => inflate i r (i.position j)) = r := by
  funext j
  exact (injective i).extend_apply r (fun _ => false) j

/-- Logical tape represented by a source. The packed implementation
never needs to construct this extension at runtime. -/
noncomputable def Source.coins (a : Source) (i : Executable.Request) : Coins :=
  match a with
  | .scheduled r => r
  | .packed bs => inflate i (tape bs)

@[simp] theorem Source.coins_scheduled (r : Coins) (i : Executable.Request) :
    (Source.scheduled r).coins i = r := rfl

@[simp] theorem Source.coins_packed (bs : ByteArray) (i : Executable.Request) :
    (Source.packed bs).coins i ∘ i.position = tape bs := inflate_eq i (tape bs)

/-- Resolve the common clock parameters once for all mask draws. -/
@[noinline] private def prepare (i : Executable.Request) (r : Coins) (length : Nat) :
    Timing.WordTape :=
  let b := i.n+i.x.logSteps+2
  let suffix := 9*i.w.length+1+(i.x.steps+1)
  let m := (Code.bits (i.n,i.x)).length+suffix
  Timing.words r (Executable.Request.setupTime b m suffix (Header.parseTime i.n i.x))
    b m length (by unfold b; omega)

private theorem prepare_eq (i : Executable.Request) (r : Coins) (length : Nat) :
    (prepare i r length).atBit = r ∘ i.position := by
  funext j
  simp only [prepare,Executable.Request.position,Function.comp_def,Timing.words_eq]

private def masks (c h : Nat) (bs : ByteArray) (j : Nat) : Cells c h :=
  let start := j*2^h
  Coset.fill (d := h) fun i => scalar c h bs (start+i.val)

private theorem masks_eq (c h : Nat) (bs : ByteArray) (j : Nat) :
    masks c h bs j = Circuit.maskCells c h (tape bs) j := by
  simp only [masks,scalar_eq,Circuit.maskCells]
  rfl

private def packedRandom (n c h k l s : Nat) (bs : ByteArray) : Circuit.Randomness c h k l s where
  base j := masks c h bs j.val
  aux j := masks c h bs (k+j.val)
  quotient j := masks c h bs (k+l+j.val)
  left := masks c h bs (k+l+s)
  right := masks c h bs (k+l+s+1)
  salt j i := Circuit.drawBits (tape bs)
    ((k+l+s+2)*2^h*(FieldAt c h).width + (j.val*2^(h+4)+Circuit.rowIndex i)*(3*n)) (3*n)

def random (n c h k l s : Nat) (i : Executable.Request) (a : Source) :
    Circuit.Randomness c h k l s :=
  match a with
  | .scheduled r =>
    Circuit.prefilled n c h k l s (prepare i r (Circuit.tapeLength n c h k l s))
  | .packed bs => packedRandom n c h k l s bs

theorem random_eq (n c h k l s : Nat) (i : Executable.Request) (a : Source) :
    random n c h k l s i a = Circuit.random n c h k l s (a.coins i ∘ i.position) := by
  cases a with
  | scheduled r =>
    rw [random,Circuit.prefilled_eq,Circuit.direct_eq,prepare_eq,Source.coins_scheduled]
  | packed bs =>
    simp only [random,Source.coins_packed,← Circuit.direct_eq,packedRandom,masks_eq,Circuit.direct]

end Uxn.ZK.Proof.Universal.Scale
