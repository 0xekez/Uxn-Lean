import ZKVM.Transparent.Capacity

/-! Choose a bounded read-only tree for the exact distribution of
receipt bits. Equality here includes all reference history effects. -/
namespace Uxn.ZK.Transparent.Expanded
open Proof.Oracles
open Proof.Universal
open Proof.Seed (read)
open Proof.Executable (Request)
open private Family.deliver from ZKVM.Proof.Universal.Privacy.Distance

variable {n c h k l s : Nat} {p q : Coins}

theorem random_same (eq : ∀ i < Circuit.tapeLength n c h k l s, p i = q i) :
    Circuit.random n c h k l s p = Circuit.random n c h k l s q := by
  have sample (j : Nat) (lt : j < k+l+s+2) :
      Circuit.sample c h p j = Circuit.sample c h q j := by
    unfold Circuit.sample
    apply congrArg Proof.Additive.Table.build
    funext x
    apply congrArg (Geometry.FieldAt c h).encode
    funext t
    exact eq _ ((Privacy.address_lt (k := k+l) (s := s) (c := c) (h := h)
      (⟨j,lt⟩,x,t)).trans_le (Nat.le_add_right ..))
  simp only [Circuit.random]
  congr 1
  · funext j; exact sample _ (by omega)
  · funext j; exact sample _ (by omega)
  · funext j; exact sample _ (by omega)
  · exact sample _ (by omega)
  · exact sample _ (by omega)
  · funext j i
    apply congrArg List.ofFn
    funext t
    exact eq _ (Privacy.saltBit_lt (j,i) t)

variable (n : Nat) (r : Run)

theorem same (eq : ∀ i < length n r, p i = q i) : original n r p = original n r q := by
  funext g
  unfold original Processor.argument
  rw [Family.deliver uxn.family,Family.deliver uxn.family]
  simp only [Processor.family,Processor.instanceAt]
  rw [random_same eq]

noncomputable section

open scoped Classical in
private def select (m : Nat) (f : Proof.RO.Read (Option Bits)) :=
  if h : Budgeted true m f then h.choose else Tree.done none

def receipt : Party := fun n r p =>
  select (Queries.budget n r.input r.output) (original n r p)

theorem receipt_spec (p : Coins) :
    Calls (Queries.budget n r.input r.output) (receipt n r p) ∧
      (receipt n r p).ReadOnly ∧ (receipt n r p).run reference = original n r p := by
  have ok := Queries.real_count n r p
  rw [receipt,select,dif_pos ok]
  exact ⟨ok.choose_spec.1,ok.choose_spec.2.1 rfl,ok.choose_spec.2.2⟩

theorem receipt_same (a b : Coins) (eq : ∀ i < length n r, a i = b i) :
    receipt n r a = receipt n r b := by
  unfold receipt
  rw [same n r eq]

theorem receipt_read (H : Oracle) (p : Coins) :
    read H (receipt n r p) =
      (maskedReceipt (.single H) n r.input r.stdin p).map Code.bits := by
  have spec := receipt_spec n r p
  have h := Proof.Seed.resolve_tree H _ spec.2.1
  rw [spec.2.2] at h
  exact h.unique ((resolves_masked (.single H) n r.input r.stdin p).map
    (fun o => o.map Code.bits))

def compressed : Party := fun n r p =>
  (fetch (address n r.input p) (length n r)).bind (receipt n r)

theorem compressed_read (H : Oracle) (p : Coins) :
    read H (compressed n r p) = (maskedReceipt (.single H) n r.input r.stdin
      (expand H n r.input.logSteps p)).map Code.bits := by
  rw [compressed,read_bind,address,receipt_same n r _ (expand H n r.input.logSteps p)
    (fetch_exact _ _ _),receipt_read]

def timed (F : Party) : Party :=
  fun n r p => F n r (p ∘ Request.position ⟨n,r.input,r.stdin⟩)

theorem plain (H : Oracle) (p : Coins) :
    read H (timed receipt n r p) =
      ((maskedSystem H).prove n r.input r.stdin p).map Code.bits :=
  receipt_read ..

theorem short (H : Oracle) (p : Coins) :
    read H (timed compressed n r p) =
      ((system H).prove n r.input r.stdin p).map Code.bits :=
  compressed_read ..

end
end Uxn.ZK.Transparent.Expanded
