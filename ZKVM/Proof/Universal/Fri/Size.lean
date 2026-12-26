import ZKVM.Proof.Universal.Fri.SizeQueries
import ZKVM.Proof.Universal.Message

/-!
A serialized receipt bound, in bytes. The oldest commitment contains
the exact public statement, which Serial.compact replaces by one bit.
The cap is independent of ROM, arguments, output and secret input sizes.
Here h is the logarithm of the private row count, and the scalar tower
has h+1 folds. The column count includes base and auxiliary columns.
-/
namespace Uxn.ZK.Proof.Universal.Fri.Budget
open Proximity Protocol Size Geometry

def header (n data extra : Nat) := 1 + (extra + 2*(data+1) + 2*(3*n) + 3)

def initial (n w cols s : Nat) :=
  header n 0 (w*(cols+s*2)-3*n) + 2 * header n 0 (w-3*n)

def bits (n h w k l s : Nat) :=
  let H := h+1
  2 + (initial n w (k+l) s + H * header n 0 (FriSupport.foldExtra n 0 H) +
    header n w (FriSupport.extra n 0 H)) + 4*n * pointCost n H w k l s

def bytes (n h w k l s : Nat) := (bits n h w k l s + 7)/8

variable {n c h k l s w H : Nat} {b a q : Layer} {label : Bits}

/-- The first three layers, newest first. Each row may carry 3n salt bits. -/
structure PrefixBound (n h w k l s : Nat) (label : Bits) (q a b : Layer) : Prop where
  base : (rowCap n (h+1) w 0 k (w-3*n)).Fits n label b
  aux : (rowCap n (h+1) w 1 l (w-3*n)).Fits n label a
  mix : (rowCap n (h+1) w 2 (s*2+1) (w*(k+l+s*2)-3*n)).Fits n label q

private theorem initial_headers (prior : PrefixBound n h w k l s label q a b) :
    headers label [q,a,b] ≤ initial n w (k+l) s := by
  rw [initial,two_mul]
  simp only [headers,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
  exact Nat.add_le_add (Nat.add_le_add_left prior.mix.commit _)
    (Nat.add_le_add (Nat.add_le_add_left prior.aux.commit _) (Nat.add_le_add_left prior.base.commit _))

private theorem within (prior : PrefixBound n h w k l s label q a b) :
    Within n label (profile n (h+1) w (earlier n (h+1) w k l s)) (h+1+1) [q,a,b] := by
  have start : Within n label (earlier n (h+1) w k l s) 0 [q,a,b] :=
    Within.cons prior.mix (Within.cons prior.aux (Within.cons prior.base (by simp [Within])))
  intro i x hit
  rw [profile,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel_left]
  exact Nat.zero_add i ▸ start i x hit

open private nextState from ZKVM.Proof.Universal.Fri.Sent in
private theorem generic {f : Binary} (plan : Fri.Plan f n 3 (h+1)) (g : Oracle)
    (u : Geometry.Point h → f.K)
    (prior : PrefixBound n h f.width k l s label q a b)
    (cost : ∀ ms d, ((plan.requests ms d).map (charges n h f.width k l s)).sum =
      4*n * pointCost n (h+1) f.width k l s) :
    (Serial.encode label (plan.prove [q,a,b] u g).1).size ≤
      bytes n h f.width k l s := by
  have size := emitted plan _ (h+1) (le_refl _) g u (by simp; omega) (within prior)
  simp only [Plan.prove,nextState,pure,StateT.pure]
  dsimp only at size
  generalize (plan.emit (h+1) (le_refl _) [q,a,b] u g).1 = z at size ⊢
  have hd := size.2.trans (Nat.add_le_add_right (Nat.add_le_add_right (initial_headers prior) _) _)
  have total := bound size.1 (plan.requests z.messages z.final.reply)
  rw [Serial.size_encode,bytes]
  apply Nat.div_le_div_right
  apply Nat.add_le_add_right
  exact total.trans (Nat.add_le_add (Nat.add_le_add_left hd _)
    (cost z.messages z.final.reply).le)

theorem prove (v : Circuit n c h k l s) (g : Oracle)
    (u : Geometry.Point h → Scalar c h)
    (prior : PrefixBound n h (FieldAt c h).width k l s label q a b) :
    (Serial.encode label (v.plan.prove [q,a,b] u g).1).size ≤
      bytes n h (FieldAt c h).width k l s :=
  generic v.plan g u prior (requests v)

open private Proximity.lengths from ZKVM.Proof.Proximity.Calls in
theorem row_sent {tag : Bits} (g : Oracle) (ls : List Layer) (id extra : Nat)
    (v : Circuit.Board c h k) (salt : Geometry.Point h → Bits)
    (small : ∀ i, (salt i).length ≤ 3*n) (data : tag = label ∨ tag = []) :
    (rowCap n (h+1) (FieldAt c h).width id k extra).Fits n label
      (send n ls (Circuit.draft id extra tag v salt) g).1 := by
  apply Cap.fits_send
  · exact le_rfl
  · exact le_rfl
  · intro i
    change (Columns.encodeRow (FieldAt c h) (fun j => v j i) (salt i)).length ≤
      k*(FieldAt c h).width+3*n
    rw [Columns.encodeRow,List.length_append]
    exact Nat.add_le_add
      (Proximity.lengths _ _ List.length_finRange (fun _ => (Binary.write_length ..).le)) (small i)
  · change (Serial.compact label tag).length ≤ 1
    rcases data with rfl|rfl
    · rw [show Serial.compact tag tag = [true] by simpa using Serial.compact_append tag []]
      exact le_rfl
    · exact Serial.length_compact _ _
  · exact le_rfl

end Uxn.ZK.Proof.Universal.Fri.Budget
