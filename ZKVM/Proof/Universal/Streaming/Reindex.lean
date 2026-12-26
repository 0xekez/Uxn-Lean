import ZKVM.Proof.Universal.Streaming.Commit
import ZKVM.Proof.Universal.Streaming.Groups

/-! Install selected coordinates both on the Merkle paths and in the
oracle's digest cache. A verifier querying these coordinates now reads
the selected row directly. Neither operation changes a single reply. -/
namespace Uxn.ZK.Proof.Universal.Streaming
open RO Protocol Proximity Geometry Circuit Transform Uxn.ZK.Proof.Additive
open private Stream.Deferred Stream.Deferred.data Stream.framed Stream.defer
    from ZKVM.Proof.Universal.LazyRows

variable {n c h k : Nat} (p : Setup c h) (x : Coefficients c h k)
  (b : Commitment (h+4)) (salt : Point h → Bits)

def stamp (n : Nat) (g : Oracle) (ok : StableAt p x b salt n g) (r : Opening p x) :
    Answered g.table :=
  let payload := Stream.defer (FieldAt c h) r.cells.get (salt r.point)
  ⟨(3*n,Stream.framed (3*n) 0 payload),b.tree.leaf r.point,by
    intro o ext
    have eq : Stream.Deferred.data payload () = full p x salt r.point := by
      have cells : r.cells.get = fun j => board (dense p x) j r.point := by
        funext j
        exact r.exactAt j
      simp only [payload,Stream.defer,full,cells]
    change Merkle.hash (3*n) 0 (.leaf (Stream.Deferred.data payload ())) o = _
    rw [eq]
    exact ok o ext r.point⟩

variable (tag : Bits) (extra : Nat)

/-- A deferred layer before batch addresses are available. Only its
root, sizes and reply are needed for the Fiat–Shamir transcript. -/
def base : Layer :=
  b.layer tag extra fun i =>
    let row := projected p x i
    Columns.encodeRow (FieldAt c h) row.get (salt i)

theorem base_eq : base p x b salt tag extra = b.layer tag extra (full p x salt) := by
  have eq (i : Point h) : (projected p x i).get = fun j => board (dense p x) j i :=
    funext (projected_get p x i)
  simp only [base,eq]
  rfl

def restore (z : Proximity.Batch) (rows : List (Opening p x)) : Proximity.Batch :=
  let bank := store p x rows
  let layer := b.layer tag extra (unpack p x bank salt)
  ⟨z.final,z.layers.dropLast ++ [layer]⟩

theorem restore_eq (z : Proximity.Batch) (rows : List (Opening p x))
    (last : z.layers.dropLast ++ [base p x b salt tag extra] = z.layers) :
    restore p x b salt tag extra z rows = z := by
  have eq : unpack p x (store p x rows) salt = full p x salt :=
    funext (unpack_eq p x (store p x rows) salt)
  rw [base_eq] at last
  simp only [restore,eq,last]

def finish (a : Fri.Plan (FieldAt c h) n 3 (h+1)) (z : Proximity.Batch) (g : Journal.State)
    (ok : StableAt p x b salt n g.oracle) : Protocol.Transcript × Journal.State :=
  let qs := a.requests z.messages z.final.reply
  let rows := openRows p x qs z.layers.length
  let result := restore p x b salt tag extra z rows
  (Protocol.finish result.all (qs.filterMap (Address.pick result.all)),
    refresh g (rows.map (stamp p x b salt n g.oracle ok)))

theorem finish_eq (a : Fri.Plan (FieldAt c h) n 3 (h+1)) (z : Proximity.Batch) (g : Journal.State)
    (ok : StableAt p x b salt n g.oracle)
    (last : z.layers.dropLast ++ [base p x b salt tag extra] = z.layers) :
    let r := finish p x b salt tag extra a z g ok
    (r.1,r.2.oracle) = (a.transcript z,g.oracle) := by
  simp only [finish,refresh_eq,Fri.Plan.transcript]
  rw [restore_eq p x b salt tag extra z _ last]

end Uxn.ZK.Proof.Universal.Streaming
