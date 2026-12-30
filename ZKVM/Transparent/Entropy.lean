import ZKVM.Transparent.Wire

/-! Generate one column's masks on demand. A 512-bit field value
uses a single SHAKE block, and a salt draws only the blocks it spans.
No array or closure holds the complete private tape. -/
namespace Uxn.ZK.Transparent.Expanded
open Proof.Universal
open Proof.Universal.Geometry
open Proof.Universal.Circuit (wordDraw)
open private Circuit.maskCells Circuit.maskCells_eq from ZKVM.Proof.Universal.Direct
open private Circuit.draw Circuit.drawBits from ZKVM.Proof.Universal.Random

variable (d : Nat) (t : Bits) (c h : Nat)

@[noinline] private def scalar (ctx : Page d t) (j : Nat) : Scalar c h :=
  if (FieldAt c h).width = 512 then Scale.scalar c h (load d t ctx j) 0
  else wordDraw c h (publicHash.bit ∘ key d t) (j*(FieldAt c h).width)

private theorem scalar_eq (big : 32 ≤ d) (ctx : Page d t) (j : Nat) :
    scalar d t c h ctx j = wordDraw c h (publicHash.bit ∘ key d t) (j*(FieldAt c h).width) := by
  unfold scalar
  split
  · next w =>
    rw [Scale.scalar_eq,Circuit.wordDraw_eq,Circuit.wordDraw_eq,Circuit.draw,Circuit.draw]
    apply congrArg (FieldAt c h).encode
    funext i
    simp only [Nat.zero_mul,Nat.zero_add,Function.comp_apply,w]
    exact load_bit d t big ctx j i.val (i.isLt.trans_eq w)
  · rfl

@[noinline] def column (j : Nat) : Cells c h :=
  let start := j*2^h
  let ctx := page d t start
  Coset.fill (d := h) fun i => scalar d t c h ctx (start+i.val)

theorem column_eq (big : 32 ≤ d) (j : Nat) :
    column d t c h j = Circuit.sample c h (publicHash.bit ∘ key d t) j := by
  rw [← Circuit.maskCells_eq]
  simp only [column,Circuit.maskCells,scalar_eq d t c h big]
  rfl

@[noinline] def segment (ctx : Page d t) (start count : Nat) : Bits :=
  let blocks := Vector.ofFn fun i : Fin ((start%512+count+511)/512) =>
    load d t ctx (start/512+i.val)
  List.ofFn fun j : Fin count =>
    Scale.tape (blocks.get ⟨(start%512+j.val)/512,by omega⟩) ((start+j.val)%512)

theorem segment_eq (big : 32 ≤ d) (ctx : Page d t) (start count : Nat) :
    segment d t ctx start count = Circuit.drawBits (publicHash.bit ∘ key d t) start count := by
  unfold segment Circuit.drawBits
  apply congrArg List.ofFn
  funext j
  have get {α : Type} {n : Nat} (f : Fin n → α) (i : Fin n) :
      (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt
  simp only [get,load_eq,show start/512+(start%512+j.val)/512 = (start+j.val)/512 by omega,
    byte_at d t big,Function.comp_apply]

/-- Adjacent salts can lie on different 2^32-bit pages. Include every
page intersecting the three tapes up to a budget linear in n+h. The
loader also works for a salt outside this interval or crossing its end. -/
private structure Directory where
  start : Nat
  size : Nat
  pages : Vector (Page d t) (size+1)

@[noinline] private def directory (first length budget : Nat) : Directory d t :=
  let start := first / 2^32
  let size := min budget ((first+length) / 2^32 - start)
  ⟨start,size,Vector.ofFn fun i => page d t ((start+i.val)*2^23)⟩

private def Directory.lookup (ds : Directory d t) (i : Nat) : Page d t :=
  ds.pages[min ds.size (i / 2^32 - ds.start)]'(Nat.lt_succ_of_le (min_le_left ..))

def entropy (n k l s : Nat) : Circuit.Randomness c h k l s :=
  let firstSalt := (k+l+s+2)*2^h*(FieldAt c h).width
  let suffix := directory d t firstSalt (3*2^(h+4)*(3*n)) (n+h)
  { base := fun j => column d t c h j.val
    aux := fun j => column d t c h (k+j.val)
    quotient := fun j => column d t c h (k+l+j.val)
    left := column d t c h (k+l+s)
    right := column d t c h (k+l+s+1)
    salt := fun j i =>
      let off := firstSalt+(j.val*2^(h+4)+Circuit.rowIndex i)*(3*n)
      segment d t (suffix.lookup d t off) off (3*n) }

theorem entropy_eq (big : 32 ≤ d) (n k l s : Nat) :
    entropy d t c h n k l s = Circuit.random n c h k l s (publicHash.bit ∘ key d t) := by
  simp only [entropy,Circuit.random,column_eq d t c h big,segment_eq d t big,Circuit.drawBits]

end Uxn.ZK.Transparent.Expanded
