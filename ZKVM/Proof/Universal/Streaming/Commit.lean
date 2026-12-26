import ZKVM.Proof.Universal.Streaming.Branches

/-! The journal indexes at most 640 payload bits per Merkle leaf. Keep just
that prefix of the public columns dense, with an exact point evaluation
for the rest of the row on a possible index hit. -/
namespace Uxn.ZK.Proof.Universal.Streaming
open RO Protocol Proximity Geometry Circuit Transform Uxn.ZK.Proof.Additive
open private Stream.Deferred Stream.deferredRows Stream.rows_eq from ZKVM.Proof.Universal.LazyRows

variable {c h k : Nat}

def count (c h k : Nat) :=
  let width := (FieldAt c h).width
  min k ((640 + width - 1) / width)

abbrev Front (c h k : Nat) := Storage c h (count c h k)

variable (p : Setup c h) (x : Coefficients c h k)

def front : Front c h k :=
  Stripe.generate fun j =>
    let a := x[j.val]'(j.isLt.trans_le (min_le_left ..))
    Table.build fun b =>
      let t := p.targets.get b
      wordInverse t.2 t.1 a.1 a.2

def preview (v : Front c h k) : Board c h k :=
  fun j i =>
    if lt : j.val < count c h k then symbol v[j.val] i
    else
      let t := p.targets.get (select i)
      PointPlan.wordRead t.2 (PointPlan.path t.1 (localIndex i)) x[j.val].1 x[j.val].2

theorem preview_eq : preview p x (front p x) = board (dense p x) := by
  funext j i
  simp only [preview,front,Stripe.generate_eq,dense,board,Vector.getElem_ofFn,Table.get_build,
    transform,PointPlan.wordRead_eq,PointPlan.read_eq]
  split
  · simp only [symbol,Table.get_build,wordInverse_eq]
  · rfl

structure Commitment (h : Nat) where
  tree : Skeleton h
  reply : Bits

def Commitment.layer (b : Commitment (h+4)) (label : Bits) (extra : Nat) (rows : Point h → Bits) :
    Layer :=
  ⟨h+4,0,b.tree.fill rows,label,extra,b.reply⟩

def full (salt : Point h → Bits) : Point h → Bits :=
  fun i => Columns.encodeRow (FieldAt c h) (fun j => board (dense p x) j i) (salt i)

structure Pending (h : Nat) where
  get : Point h → Stream.Deferred

@[noinline] def delayedRows (salt : Point h → Bits) : Pending h :=
  let short := front p x
  ⟨Stream.deferredRows (preview p x short) salt⟩

theorem delayed_eq (salt : Point h → Bits) :
    data (h := h+4) (delayedRows p x salt).get = full p x salt := by
  funext i
  simp only [delayedRows,preview_eq,data,Stream.rows_eq,full]

@[noinline] def sendRows {d : Nat} (n extra : Nat) (label : Bits) (rows : Merkle.Index d → Stream.Deferred) :
    Stream.Run (Commitment d) := do
  let t ← build (3*n) 0 d rows
  let b : Commit := ⟨label,t.root,extra⟩
  let reply ← Stream.digest (b.width n) (Protocol.frame n b [])
  return ⟨t,reply⟩

def send (n extra : Nat) (label : Bits) (salt : Point h → Bits) :
    Stream.Run (Commitment (h+4)) :=
  sendRows n extra label (delayedRows p x salt).get

private theorem answered {d : Nat} (n extra : Nat) (label : Bits)
    (rows : Merkle.Index d → Stream.Deferred)
    (s : Journal.State) (g : Oracle) (ext : Extends (sendRows n extra label rows s).2.oracle g)
    (i : Merkle.Index d) :
    Merkle.hash (3*n) 0 (.leaf (data rows i)) g = ((sendRows n extra label rows s).1.tree.leaf i,g) := by
  let y := build (3*n) 0 d rows s
  let b : Commit := ⟨label,y.1.root,extra⟩
  have e := ((Block.digest_reads (b.width n) (Protocol.frame n b [])).stable y.2.oracle).1
  rw [← Stream.digest_eq _ _ y.2] at e
  simp only [sendRows,bind_apply,pure_apply] at ext ⊢
  exact leaf_stable (3*n) 0 d rows s g (e.trans ext) i

theorem send_eq (n extra : Nat) (label : Bits) (salt : Point h → Bits) (s : Journal.State) :
    let z := send p x n extra label salt s
    (z.1.layer label extra (full p x salt),z.2) =
      Stream.sendBoard n [] 0 extra label (board (dense p x)) salt s := by
  rw [Stream.sendBoard_eq]
  have tree := build_eq (3*n) 0 (h+4) (delayedRows p x salt).get s
  rw [delayed_eq] at tree
  change _ = Stream.send n [] ⟨h+4,0,full p x salt,label,extra⟩ s
  simp only [send,sendRows,Stream.send,bind_apply,pure_apply,← tree,Commitment.layer,List.map_nil,Skeleton.fill]

def StableAt (b : Commitment (h+4)) (salt : Point h → Bits) (n : Nat) (g : Oracle) : Prop :=
  ∀ o, Extends g o → ∀ i, Merkle.hash (3*n) 0 (.leaf (full p x salt i)) o = (b.tree.leaf i,o)

theorem stable (n extra : Nat) (label : Bits) (salt : Point h → Bits)
    (s : Journal.State) :
    StableAt p x (send p x n extra label salt s).1 salt n
      (send p x n extra label salt s).2.oracle := by
  intro g ext i
  rw [← delayed_eq]
  unfold send at ext ⊢
  exact answered (d := h+4) n extra label (delayedRows p x salt).get s g ext i

end Uxn.ZK.Proof.Universal.Streaming
