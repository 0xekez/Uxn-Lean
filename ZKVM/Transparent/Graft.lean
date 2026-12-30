import ZKVM.Transparent.Openings
import ZKVM.Transparent.RowHash
import ZKVM.Transparent.Spine

/-! Serve the final base authentication paths using the same sparse
column projections as the transmitted rows. Only queried local rows
need all sixteen leaf hashes again. -/
namespace Uxn.ZK.Transparent.Graft
open Proof.Universal Proof.Universal.Geometry
open Proof.Universal.Streaming (Setup Opening)
open Proof.Segmented (Columns)
open Proof.Proximity (Address Batch)
open private Prune.openings Prune.wanted from ZKVM.Transparent.Openings
open private Proof.Segmented.Gather.lookup Proof.Segmented.Gather.lookup_eq
  from ZKVM.Proof.Segmented.Finish

variable {c h k : Nat} (p : Setup c h) (x : Columns c h k)
  (n : Nat) (salt : Point h → Bits) (d : Spine.Store h) (label : Bits)
  (v : Fri.Plan (FieldAt c h) n 3 (h+1)) (z : Batch)

private def tree (xs : List (Opening p x.unpack)) :=
  let bank := xs.foldl (fun m o => m.insert (Adjacent.index (h := h+4) o.point).val o)
    (∅ : Std.HashMap Nat (Opening p x.unpack))
  Spine.Store.use (3*n) 0 d fun i =>
    Proof.Seed.RowHash.digest n 0 (Proof.Segmented.Gather.lookup p x bank i) (salt i)

private theorem tree_eq (xs : List (Opening p x.unpack)) :
    tree p x n salt d xs = Spine.Store.use (3*n) 0 d
      (Compact.leaf publicHash (3*n) 0 ∘ Compact.payload p x salt) := by
  unfold tree
  apply congrArg (Spine.Store.use (3*n) 0 d)
  funext i
  simp only [Proof.Seed.RowHash.digest_eq,Proof.Segmented.Gather.lookup_eq,
    Function.comp_apply,Compact.payload]

def restore :=
  let qs := v.requests z.messages z.final.reply
  let xs := Prune.openings p x (Spine.needed d (Prune.wanted qs z.layers.length))
  let b := RowBytes.base n p x salt (tree p x n salt d xs) label xs
  let layers := z.final :: (z.layers.dropLast ++ [b])
  Scale.close layers (qs.filterMap (Address.pick layers))

theorem restore_eq :
    restore p x n salt d label v z =
      Compact.restore publicHash n p x salt (Spine.Store.use (3*n) 0 d
        (Compact.leaf publicHash (3*n) 0 ∘ Compact.payload p x salt)) label v z := by
  rw [← Prune.restore_eq]
  let finish := fun b : Proof.Protocol.Layer =>
    let layers := z.final :: (z.layers.dropLast ++ [b])
    Scale.close layers ((v.requests z.messages z.final.reply).filterMap (Address.pick layers))
  have same (xs ys : List (Opening p x.unpack)) :
      RowBytes.base n p x salt (tree p x n salt d xs) label xs =
        RowBytes.base n p x salt (Spine.Store.use (3*n) 0 d
          (Compact.leaf publicHash (3*n) 0 ∘ Compact.payload p x salt)) label ys := by
    erw [tree_eq,RowBytes.base_eq,RowBytes.base_eq]
    unfold Compact.base
    rw [Compact.cached_eq p x salt xs,Compact.cached_eq p x salt ys]
  exact congrArg finish (same _ _)

end Uxn.ZK.Transparent.Graft
