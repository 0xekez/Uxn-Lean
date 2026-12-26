import ZKVM.Proof.Universal.Issue.Bind

/-! Three application commitments use the same row and salt encoding,
but only the oldest carries the public label. -/
namespace Uxn.ZK.Proof.Universal.Issue
open Compute Uxn.ZK.Proof.Stream Protocol Proximity Geometry

namespace Job
variable (p : Job)

abbrev Board (m : Nat) := Circuit.Board p.c p.h m
abbrev Salt := Point p.h → Bits
abbrev scalar := scalarExtra p.n p.c p.h
abbrev mix := mixExtra p.n p.c p.h (p.k+p.l) p.s

def base (x : p.Board p.k) (salt : p.Salt) := Circuit.draft 0 p.scalar p.label x salt
def aux (x : p.Board p.l) (salt : p.Salt) := Circuit.draft 1 p.scalar [] x salt
def pieces (x : p.Board (p.s*2+1)) (salt : p.Salt) := Circuit.draft 2 p.mix [] x salt

open private Proximity.lengths from ZKVM.Proof.Proximity.Calls in
theorem fits {m : Nat} (x : p.Board m) {salt : p.Salt} (small : ∀ t, (salt t).length ≤ 3*p.n)
    {id extra : Nat} {tag : Bits} (num : id ≤ 2) (cols : m ≤ p.k+p.l+(p.s*2+1))
    (wide : extra ≤ p.f.width+p.mix) (data : tag = p.label ∨ tag = []) :
    Fits p (Circuit.draft id extra tag x salt) := by
  intro ls g
  apply Size.Cap.fits_send
  · exact num.trans (by change 2 ≤ p.h+4; omega)
  · exact le_rfl
  · intro i
    change (Columns.encodeRow p.f (fun j => x j i) (salt i)).length ≤
      (p.k+p.l+(p.s*2+1))*p.f.width+3*p.n
    rw [Columns.encodeRow,List.length_append]
    exact Nat.add_le_add
      ((Proximity.lengths _ _ List.length_finRange (fun _ => (Binary.write_length ..).le)).trans
        (Nat.mul_le_mul_right _ cols)) (small i)
  · change (Serial.compact p.label tag).length ≤ p.f.width+1
    rcases data with rfl|rfl
    · rw [show Serial.compact p.label p.label = [true] by simpa using Serial.compact_append p.label []]
      exact Nat.succ_le_succ (Nat.zero_le _)
    · exact (Serial.length_compact ..).trans (Nat.succ_le_succ (Nat.zero_le _))
  · exact wide.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))

theorem baseFits (x : p.Board p.k) {salt : p.Salt} (small : ∀ t, (salt t).length ≤ 3*p.n) :
    Fits p (p.base x salt) :=
  p.fits x small (by decide) (by omega) ((Nat.sub_le ..).trans (Nat.le_add_right ..)) (.inl rfl)

theorem auxFits (x : p.Board p.l) {salt : p.Salt} (small : ∀ t, (salt t).length ≤ 3*p.n) :
    Fits p (p.aux x salt) :=
  p.fits x small (by decide) (by omega) ((Nat.sub_le ..).trans (Nat.le_add_right ..)) (.inr rfl)

theorem piecesFit (x : p.Board (p.s*2+1)) {salt : p.Salt} (small : ∀ t, (salt t).length ≤ 3*p.n) :
    Fits p (p.pieces x salt) :=
  p.fits x small (by decide) (Nat.le_add_left ..) (Nat.le_add_left ..) (.inr rfl)

end Job

namespace Inputs
variable {I : Type} {e : Source I} {u : Env I} {p : I → Job}
    {salt : (i : I) → (p i).Salt} {ls : I → List Layer} (d : Inputs e u p)
include d

theorem scalar : Counter e (fun i => (p i).scalar) :=
  d.shape.params.counter (d.shape.ready.width.sub d.shape.saltWidth)

theorem base {x : (i : I) → (p i).Board (p i).k}
    (data : Batch.Matrix e (fun i => (p i).f) x) (noise : Batch.Table e salt) :
    Prepared e (fun i => (p i).label) (fun _ => []) (fun i => (p i).base (x i) (salt i)) := by
  refine ⟨Counter.const _ 0,data.salted noise,d.label,d.scalar,?_,Stream.Produces.const _ (Rounds.log [] [])⟩
  exact (Stream.Produces.const _ [true]).congr fun i => by
    simpa only [List.nil_append] using! (Serial.compact_append (p i).label []).symm

theorem aux {x : (i : I) → (p i).Board (p i).l}
    (data : Batch.Matrix e (fun i => (p i).f) x) (noise : Batch.Table e salt)
    (log : Stream.Produces e (fun i => Rounds.log (p i).label (ls i))) :
    Prepared e (fun i => (p i).label) ls (fun i => (p i).aux (x i) (salt i)) :=
  ⟨Counter.const _ 1,data.salted noise,Stream.Produces.const _ [],d.scalar,empty _ d.label,log⟩

theorem pieces {x : (i : I) → (p i).Board ((p i).s*2+1)}
    (data : Batch.Matrix e (fun i => (p i).f) x) (noise : Batch.Table e salt)
    (log : Stream.Produces e (fun i => Rounds.log (p i).label (ls i))) :
    Prepared e (fun i => (p i).label) ls (fun i => (p i).pieces (x i) (salt i)) :=
  ⟨Counter.const _ 2,data.salted noise,Stream.Produces.const _ [],
    d.shape.params.counter d.shape.mix,empty _ d.label,log⟩

end Inputs
end Uxn.ZK.Proof.Universal.Issue
