import ZKVM.Proof.OracleChecker.Packets

/-! A replay state has two parts. The reply list fits the local
polynomial budget. The history also includes up to one whole public
label per commitment, so it uses the verifier's linear input factor. -/
namespace Uxn.ZK.Proof.Checking
open Compiler Compute Decoding Uxn.ZK.Proof.Stream Protocol
open private length_sized from ZKVM.Proof.Rounds.Space

def replies (ms : Prefix) := pack (ms.map Message.reply) id
def state (ms : Prefix) := pair (replies ms) (history ms)
def play (n : Nat) (label : Bits) (cs : List Raw) (g : Oracle) :=
  replay n (cs.map (restore label)) g

theorem grew (label x : Bits) : (Serial.expand label x).length ≤ x.length + label.length := by
  match x with
  | [] => exact Nat.zero_le _
  | true :: x => simp [Serial.expand]
  | false :: x => simp [Serial.expand]; omega

theorem length_raw (c : Raw) :
    (raw.view c).length = 2*c.1+1+(2*c.2.1.length+1+c.2.2.length) := by
  change (pair (unary c.1) (pair c.2.1 c.2.2)).length = _
  rw [pair_length,pair_length,unary_length]

theorem cons_play (n : Nat) (label : Bits) (c : Raw) (cs : List Raw) (g : Oracle) :
    play n label (c::cs) g =
      let a := play n label cs g
      let b := request n (restore label c) a.1 a.2
      (⟨restore label c,b.1⟩::a.1,b.2) := rfl

theorem reply_size (n : Nat) (c : Commit) (ms : Prefix) (g : Oracle) :
    (request n c ms g).1.length = n + (2*n + c.extra) := (RO.Block.observed ..).1

theorem space (n : Nat) (label : Bits) (cs : List Raw) (g : Oracle) :
    let ms := (play n label cs g).1
    let m := (cs.flatMap raw.view).length
    (replies ms).length ≤ cs.length*(6*n+1)+m ∧
    (history ms).length ≤ cs.length*(6*n+2*label.length+5)+3*m+1 := by
  induction cs with
  | nil =>
    change 0 ≤ 0*(6*n+1)+0 ∧ 1 ≤ 0*(6*n+2*label.length+5)+3*0+1
    simp
  | cons c cs ih =>
    have lt := grew label c.2.1
    simp only [cons_play,replies,pack,List.map_cons,List.flatMap_cons,id_eq,
      List.length_append,List.length_cons,history,frame_length,reply_size,length_raw,
      Commit.encode,length_sized,nat_size,Nat.succ_mul cs.length] at ih ⊢
    dsimp only [restore] at *
    omega

variable {I : Type} {u : Env I} {e : Source I} {xs : I → List Raw}
    {n : I → Nat} {label : I → Bits}

theorem raw_size (cs : Catalog u raw.view xs) :
    Poly u.scale (fun i => ((xs i).flatMap raw.view).length) :=
  (cs.concat raw.view (fun _ _ _ h => h)).small

theorem local_replies (g : I → Oracle) (num : Count u n) (l : I → Bits)
    (cs : Catalog u raw.view xs) :
    Poly u.scale (fun i => (replies (play (n i) (l i) (xs i) (g i)).1).length) :=
  ((cs.length.bound.mul (((Poly.const 6).mul num.bound).add
    (Poly.const 1))).add (raw_size cs)).mono (fun _ => (space ..).1)

theorem state_space (g : I → Oracle) (q : Params e u) (num : Counter e n)
    (l : Stream.Produces e label) (cs : Catalog u raw.view xs) :
    ∃ k, Fits e.toClock k ∧ ∀ i j,
      (state (play (n i) (label i) ((xs i).drop j) (g i)).1).length ≤ k i := by
  let s := fun i => ((xs i).flatMap raw.view).length
  let cap := fun i => 2*((xs i).length*(6*n i+1)+s i)+1+
    ((xs i).length*(6*n i+2*(label i).length+5)+3*s i+1)
  have small : Poly e.scale s := q.size (raw_size cs)
  have count := q.size cs.length.bound
  have time := num.poly
  have input := l.fits
  have fits : Fits e.toClock cap := by
    unfold cap
    with_reducible
      repeat' first | assumption | apply Fits.add | apply Fits.left | apply Poly.mul |
        apply Poly.add | apply Poly.const | apply Fits.const | apply Fits.small
  refine ⟨_,fits,?_⟩
  intro i j
  have le : (((xs i).drop j).flatMap raw.view).length ≤ s i := by
    unfold s
    calc
      _ ≤ (((xs i).take j).flatMap raw.view ++ ((xs i).drop j).flatMap raw.view).length := by
        rw [List.length_append]
        exact Nat.le_add_left ..
      _ = _ := by rw [← List.flatMap_append,List.take_append_drop]
  have bound := space (n i) (label i) ((xs i).drop j) (g i)
  have len : ((xs i).drop j).length ≤ (xs i).length := by simp
  have a := Nat.mul_le_mul_right (6*n i+1) len
  have b := Nat.mul_le_mul_right (6*n i+2*(label i).length+5) len
  rw [state,pair_length]
  unfold cap
  dsimp only at bound
  omega

end Uxn.ZK.Proof.Checking
