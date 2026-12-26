import ZKVM.Proof.Universal.Scale.Tree
import ZKVM.Proof.Universal.Streaming.Later

/-! A tree and its rows can be retained separately. During the first
round the tree uses just enough of each deferred row for exact key
lookup. Once the opening schedule is known the layer gets a table of
selected coordinates, with identical values. -/
namespace Uxn.ZK.Proof.Universal.Scale
open Uxn.ZK.Proof.Additive (board)
open RO Protocol Proximity Geometry Circuit Streaming
open private Stream.Deferred Stream.Deferred.short Stream.Deferred.data Stream.Deferred.ok
  Stream.deferredRows Stream.rows_eq from ZKVM.Proof.Universal.LazyRows

variable {S : Type} (db : Store S) {n c h k : Nat}

private def plain (row : Unit → Bits) : Row :=
  ⟨row,fun n id => Journal.frame (fun _ => Merkle.frame n id (.leaf (row ()))),fun _ _ => rfl⟩

private def shortFrame (row : Unit → Stream.Deferred) (n id : Nat) : Journal.Frame :=
  ⟨fun _ => Merkle.frame n id (.leaf (Stream.Deferred.data (row ()) ())),
   Journal.leafIndex id (Stream.Deferred.short (row ())),by
     simp only [Journal.bucket_leaf,Journal.leafIndex,Stream.Deferred.ok (row ())]⟩

/-- Recompute ephemeral salts on demand instead of retaining a list
of 3n Booleans at every leaf. -/
private def cells (v : Board c h k) (salt : Point h → Bits) (i : Point h) : Row :=
  let row := fun _ : Unit => Stream.deferredRows v salt i
  ⟨fun _ => Stream.Deferred.data (row ()) (),shortFrame row,fun _ _ => rfl⟩

private theorem data_cells (v : Board c h k) (salt : Point h → Bits) :
    data (h := h+4) (cells v salt) =
    (fun i => Columns.encodeRow (FieldAt c h) (fun j => v j i) (salt i)) :=
  funext (Stream.rows_eq v salt)

def commit (n : Nat) (ls : List Layer) (id extra : Nat) (label : Bits) {d : Nat}
    (r : Merkle.Index d → Row) : StateM S (Streaming.Commitment d) := do
  let t ← build db (3*n) id d r
  let b : Commit := ⟨label,t.view.root,extra⟩
  let reply ← digest db (b.width n) (Protocol.frame n b (ls.map Layer.message))
  return ⟨t.view,reply⟩

def transmit (n : Nat) (ls : List Layer) (id extra : Nat) (label : Bits) {d : Nat}
    (r : Merkle.Index d → Row) : StateM S Layer := do
  let t ← commit db n ls id extra label r
  return ⟨d,id,t.tree.fill (data r),label,extra,t.reply⟩

theorem transmit_eq (n : Nat) (ls : List Layer) (id extra : Nat) (label : Bits) {d : Nat}
    (r : Merkle.Index d → Row) :
    Same db (transmit db n ls id extra label r)
      (Protocol.send n ls ⟨d,id,data r,label,extra⟩) := by
  intro s
  simp only [transmit,commit,Protocol.send,then_eq,pure_eq,← build_eq,
    Protocol.request,← digest_eq db _ _ _]
  rfl

def send (n : Nat) (ls : List Layer) (d : Draft) :=
  transmit db n ls d.id d.extra d.data (fun i => plain (fun _ => d.rows i))

theorem send_eq (n : Nat) (ls : List Layer) (d : Draft) :
    Same db (send db n ls d) (Protocol.send n ls d) :=
  transmit_eq db n ls d.id d.extra d.data (d := d.height) (fun i => plain (fun _ => d.rows i))

def sendBoard (n : Nat) (ls : List Layer) (id extra : Nat) (label : Bits)
    (v : Board c h k) (salt : Point h → Bits) :=
  transmit db n ls id extra label (d := h+4) (cells v salt)

theorem board_eq (n : Nat) (ls : List Layer) (id extra : Nat) (label : Bits)
    (v : Board c h k) (salt : Point h → Bits) :
    Same db (sendBoard db n ls id extra label v salt)
      (Protocol.send n ls (Circuit.draft id extra label v salt)) := by
  have eq := transmit_eq db n ls id extra label (d := h+4) (cells v salt)
  rw [data_cells] at eq
  exact eq

variable (p : Setup c h) (x : Coefficients c h k) (salt : Point h → Bits)

def initial (n extra : Nat) (label : Bits) :=
  commit db n [] 0 extra label (d := h+4) (cells (preview p x (front p x)) salt)

theorem initial_eq (n extra : Nat) (label : Bits) (s : S) :
    let z := initial db p x salt n extra label s
    (z.1.layer label extra (full p x salt),db.oracle z.2) =
      Protocol.send n [] (Circuit.draft 0 extra label (board (dense p x)) salt) (db.oracle s) := by
  have eq := board_eq db n [] 0 extra label (board (dense p x)) salt s
  simp only [initial,preview_eq]
  simp only [sendBoard,transmit,then_eq,pure_eq,data_cells] at eq
  exact eq

private theorem answered {d : Nat} (n extra : Nat) (label : Bits)
    (r : Merkle.Index d → Row) (s : S) (o : Oracle)
    (ext : Extends (db.oracle (commit db n [] 0 extra label r s).2) o) (i : Merkle.Index d) :
    Merkle.hash (3*n) 0 (.leaf (data r i)) o = ((commit db n [] 0 extra label r s).1.tree.leaf i,o) := by
  let u := build db (3*n) 0 d r s
  let b : Commit := ⟨label,u.1.view.root,extra⟩
  have e := ((Block.digest_reads (b.width n) (Protocol.frame n b [])).stable (db.oracle u.2)).1
  rw [← digest_eq db _ _ _] at e
  simp only [commit,then_eq,pure_eq,List.map_nil] at ext ⊢
  exact leaf_stable db (3*n) 0 d r s o (e.trans ext) i

private theorem cells_full :
    data (h := h+4) (cells (preview p x (front p x)) salt) = full p x salt := by
  simp only [data_cells,preview_eq]
  rfl

theorem stable (n extra : Nat) (label : Bits) (s : S) :
    StableAt p x (initial db p x salt n extra label s).1 salt n
      (db.oracle (initial db p x salt n extra label s).2) := by
  intro o ext i
  rw [← cells_full]
  unfold initial at ext ⊢
  exact answered db n extra label (d := h+4) (cells (preview p x (front p x)) salt) s o ext i

end Uxn.ZK.Proof.Universal.Scale
