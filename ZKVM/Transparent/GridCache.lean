import ZKVM.Transparent.Layers

/-! The first FRI word is the sum of three families of polynomials.
Pack it coset by coset, without ever constructing the full word and
its packed copy at the same time. -/
namespace Uxn.ZK.Transparent.GridCache
open Proof.Universal
open Proof.Universal.Geometry Proof.Universal.Circuit
open Proof.Additive (Table Label select localIndex)
open private Proof.Segmented.Rows.vector Proof.Segmented.Rows.vector_get
  from ZKVM.Proof.Segmented.Rows

variable {c h : Nat} (f : Label → Cells c h)

@[noinline] def build : Fri.Cached (Scalar c h) (h+4) :=
  if h+4 ≤ 19 then Compact.parallelCache (symbol (Table.build f)) else
    let data := Table.build fun l =>
      Window.save (w := (FieldAt c h).width) true (Proof.Segmented.Rows.vector (d := h) (f l))
    ⟨fun i => (data.get (select i)).get (Adjacent.index (h := h) (localIndex i))⟩

theorem build_eq :
    build f = Fri.cache (symbol (Table.build f)) := by
  unfold build
  split
  · exact Compact.parallelCache_eq _
  have eq (g : Point h → Scalar c h) : Fri.cache g = ⟨g⟩ :=
    congrArg Fri.Cached.mk (Fri.buffer_eq g)
  rw [eq]
  apply congrArg Fri.Cached.mk
  funext i
  simp only [Table.get_build,symbol]
  erw [Window.load,Proof.Segmented.Rows.vector_get _ (Adjacent.index (h := h) (localIndex i))]
  simp only [Coset.addr,Adjacent.row_index]
  rfl

end Uxn.ZK.Transparent.GridCache
