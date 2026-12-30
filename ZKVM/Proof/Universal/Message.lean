import ZKVM.Proof.Protocol.Dispatch
import ZKVM.Proof.Universal.Sound
import ZKVM.Proof.Universal.Fri.Prover

/-! Pack whole rows into one leaf. The two quotient pieces are
interleaved by group, followed by the free blinding column. Every
table also takes an independent per-leaf salt. -/
namespace Uxn.ZK.Proof.Universal.Circuit
open Geometry Proximity Protocol
variable {n c h k l s : Nat}

abbrev Board (c h k : Nat) := Mat (Fin k) (Point h) (Scalar c h)
abbrev Words (c h k s : Nat) := Mat (Key k s) (Point h) (Scalar c h)

def draft (id extra : Nat) (label : Bits) (cells : Board c h k) (salt : Point h → Bits) :
    Draft :=
  ⟨h+1+3,id,fun i => Columns.encodeRow (FieldAt c h) (fun j => cells j i) (salt i),label,extra⟩

structure Stored (layer : Layer) (cells : Board c h k) (extra : Nat) (label : Bits) : Prop where
  height : layer.height = h+1+3
  width : layer.commit.extra = extra
  tag : layer.commit.data = label
  value : ∀ (i : Point h) (j : Fin k), readAt (FieldAt c h) ((entry layer).rows i) j.val = cells j i

private theorem deliveredTable (n : Nat) (older : List Layer) (d : Draft) (g : Oracle) :
    let layer := (send n older d g).1
    layer.height = d.height ∧ layer.commit.extra = d.extra ∧ layer.commit.data = d.data ∧
    ∀ i : RO.Merkle.Index d.height, (entry layer).rows i = d.rows i := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro i
  change (((send n older d g).1.tree.path (resize d.height i)).data) = _
  rw [resize_same,send_data]

set_option maxHeartbeats 1500000 in
theorem stored (n : Nat) (older : List Layer) (id extra : Nat) (label : Bits)
    (cells : Board c h k) (salt : Point h → Bits) (g : Oracle) :
    Stored (send n older (draft id extra label cells salt) g).1 cells extra label := by
  obtain ⟨ht,ex,tag,hit⟩ := deliveredTable n older (draft id extra label cells salt) g
  generalize (send n older (draft id extra label cells salt) g).1 = layer at ht ex tag hit ⊢
  refine ⟨ht,ex,tag,fun i j => ?_⟩
  exact (congrArg (fun data => readAt (FieldAt c h) data j.val) (hit i)).trans
    (read_encode (FieldAt c h) (fun j => cells j i) (salt i) j)

def pack (v : Words c h k s) (m : Point h → Scalar c h) : Board c h (s*2+1) :=
  fun j => if lt : j.val < s*2 then
    v (.inr (⟨j.val/2,by omega⟩,decide (j.val%2 = 1))) else m

def pieces (_v : Words c h k s) (j : Fin s) (b : Bool) : Fin (s*2+1) :=
  ⟨j.val*2 + b.toNat, by cases b <;> simp⟩

theorem unpack_piece (v : Words c h k s) (m : Point h → Scalar c h) (j : Fin s) (b : Bool) :
    pack v m (pieces v j b) = v (.inr (j,b)) := by
  unfold pack
  have index : (pieces v j b).val = j.val*2 + b.toNat := rfl
  rw [dif_pos (show (pieces v j b).val < s*2 by rw [index]; cases b <;> simp; omega)]
  congr 3
  · apply Fin.ext
    simp only [index]
    cases b <;> simp; omega
  · rw [index]
    cases b <;> simp

variable (v : Circuit n c h k l s) {b a q : Layer} {label : Bits}
    {before : Board c h k} {after : Board c h l}
    {all : Words c h (k+l) s} {noise : Point h → Scalar c h}

theorem assembled {eb ea eq : Nat}
    (hb : Stored b before eb label) (ha : Stored a after ea [])
    (hq : Stored q (pack all noise) eq [])
    (orig : ∀ j, all (.inl j) = Fin.append before after j) :
    matrix c h k l s (entry b).rows (entry a).rows (entry q).rows = all ∧
    mask c h s (entry q).rows = noise := by
  constructor
  · funext j i
    cases j with
    | inl j =>
      rw [orig]
      cases j using Fin.addCases <;>
        simp only [matrix,full,join,Fin.append_left,Fin.append_right,unpack,hb.value,ha.value]
    | inr pair =>
      obtain ⟨t,y⟩ := pair
      exact (hq.value i (pieces all t y)).trans (congrFun (unpack_piece all noise t y) i)
  · funext i
    exact (hq.value i ⟨s*2,Nat.lt_succ_self _⟩).trans
      (congrFun (dif_neg (show ¬ s*2 < s*2 by omega)) i)

theorem fits (hb : b.height = h+1+3) (ha : a.height = h+1+3)
    (hq : q.height = h+1+3) : v.plan.Fits [q,a,b] := by
  intro i x mem
  change x ∈ v.ask i at mem
  simp only [ask,List.mem_cons,List.mem_ofFn] at mem
  rcases mem with rfl|rfl|rfl|⟨j,rfl⟩
  · exact ⟨b,rfl,hb⟩
  · exact ⟨a,rfl,ha⟩
  · exact ⟨q,rfl,hq⟩
  · exact ⟨a,rfl,ha⟩

end Uxn.ZK.Proof.Universal.Circuit
