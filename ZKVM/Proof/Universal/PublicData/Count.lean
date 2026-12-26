import ZKVM.Proof.Duration.Decrease
import ZKVM.Proof.Universal.Limits

/-! Read a potentially long unary field with a saturating binary
counter. Only the counter width needs a unary bound on the short tape. -/
namespace Uxn.ZK.Proof.Universal.PublicData
open Compute Compiler Uxn.ZK.Proof.Stream

variable {I : Type} {u : Env I} {e : Source I} {m n d : I → Nat}

theorem equal (x : Digits u d n) (y : Digits u d m)
    (left : ∀ i, n i < 2^d i) (right : ∀ i, m i < 2^d i) :
    Bit u (fun i => decide (n i = m i)) := by
  refine (x.equal y).congr fun i => ?_
  simp only [List.cons.injEq,and_true]
  rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]
  refine ⟨fun h => ?_,by intro h; rw [h]⟩
  have h := congrArg Additive.Entropy.number (List.ofFn_injective h)
  rwa [Routing.number_bits (left i),Routing.number_bits (right i)] at h

theorem advance (limit : Digits u d m) (fits : ∀ i, m i < 2^d i)
    (pos : Digits u d (fun i => min (m i) (n i))) :
    Digits u d (fun i => min (m i) (n i+1)) := by
  have atEnd := equal pos limit (fun i => (min_le_left ..).trans_lt (fits i)) fits
  refine (atEnd.ite limit pos.succ).congr fun i => ?_
  simp only [decide_eq_true_eq]
  split <;> congr 1 <;> omega

theorem offset {a : I → Nat} (q : Params e u) (start : Digits u d a) (le : ∀ i, a i ≤ m i)
    (limit : Digits u d m) (fits : ∀ i, m i < 2^d i)
    (num : Stream.Produces e (fun i => unary (n i))) :
    Stream.Produces e (fun i => digits (d i) (min (m i) (a i+n i))) := by
  let state := fun i t => digits (d i) (min (m i) (a i+t))
  have data : Stream.Produces e (fun i => records (List.ofFn fun _ : Fin (n i) => [])) :=
    (Sources.units num).congr fun _ => by simp
  have len : Fits e.toClock n := num.fits.mono fun _ => (unary_length _).ge
  have size : Small e.toClock n state :=
    ⟨_,q.size limit.size.bound,fun _ _ _ => (digits_length ..).le⟩
  have out : Stream.Produces e (fun i =>
      pair (blocks (fun _ : Fin (n i) => [])) (state i (n i))) := by
    refine Stream.Produces.pass q.data q.scale ?_ data len size (Poly.const 0) ?_
    · exact (q.get start).congr fun i => by simp [state,min_eq_right (le i)]
    intro J z f j key prev _
    exact (Computes.const _ []).pair (advance (n := fun i => a (f i)+(j i).val)
      (limit.pull key) (fun i => fits (f i)) prev)
  exact out.second

theorem count (q : Params e u) (limit : Digits u d m) (fits : ∀ i, m i < 2^d i)
    (num : Stream.Produces e (fun i => unary (n i))) :
    Stream.Produces e (fun i => digits (d i) (min (m i) (n i))) :=
  (offset q (Digits.zero limit.size) (fun _ => Nat.zero_le _) limit fits num).congr
    fun _ => by simp

theorem counted (q : Params e u) (width : Count u d) (num : Stream.Produces e (fun i => unary (n i))) :
    Stream.Produces e (fun i => digits (d i) (n i)) := by
  let state := fun i => digits (d i)
  have data : Stream.Produces e (fun i => records (List.ofFn fun _ : Fin (n i) => [])) :=
    (Sources.units num).congr fun _ => by simp
  have len : Fits e.toClock n := num.fits.mono fun _ => (unary_length _).ge
  have size : Small e.toClock n state :=
    ⟨_,q.size width.bound,fun _ _ _ => (digits_length ..).le⟩
  have out : Stream.Produces e (fun i =>
      pair (blocks (fun _ : Fin (n i) => [])) (state i (n i))) := by
    refine Stream.Produces.pass q.data q.scale (q.get (Digits.zero width)) data len size (Poly.const 0) ?_
    intro J a f j _ prev _
    have pos : Digits a (fun i => d (f i)) (fun i => (j i).val) := prev
    exact (Computes.const _ []).pair pos.succ
  exact out.second

end Uxn.ZK.Proof.Universal.PublicData
