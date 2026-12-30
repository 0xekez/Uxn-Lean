import ZKVM.Transparent.Tapes
import ZKVM.Transparent.Games

/-! Compare the sessions after replacing one more real proof by a
simulated proof. Every continuation used by the local privacy argument
contains only real provers. The induction carries the simulated prefix
with all of its programmed keys into the next comparison. -/
namespace Uxn.ZK.Transparent
open Proof.Oracles
open Proof.Proximity (VectorBits)
open Proof.Uniform (tally tape Distance Gap)
open Proof.RO (History Reads)
open Code (bits)
open Finset

noncomputable section
variable {B t u v n q k e m : Nat} {R I : Party}

abbrev Observer := Option Bits → Client (Option Bool)

def win (t : Client (Option Bool)) (g : Proof.Oracle) :=
  ((t.run reference g).1 == some true).toNat

def observe (w : Observer) (z : Option Bits × Proof.Oracle) := win (w z.1) z.2

def sample (F : Party) (n : Nat) (r : Run) (v : Nat) (w : Observer) (g : Proof.Oracle) :=
  tally v (fun p => observe w (interpret F n r p g))

def Local (R I : Party) (n B v m k e : Nat) :=
  ∀ r s, (bits ((r,s) : Run × ByteArray)).length ≤ B →
    ∀ w : Observer, (∀ z, Calls m (w z)) → (∀ z, (w z).ReadOnly) →
    ∀ h : History, h.length ≤ m → ∀ a, k ≤ a →
      Distance (3*n) (2^v*e) a h (sample R n r v w) (sample I n r v w)

def cost (B q t : Nat) := t*(B+q)

variable (A : Cost.PPT) (c : Coins)

def following (F : Party) (n B : Nat) {t v : Nat} (z : Rows t v) (s : ByteArray) : Observer
  | none => .done none
  | some msg => rolls A B (F n) c t z (bits s ++ msg)

private theorem tail_calls (law : Law R n B v q) (z : Rows t v) (s : ByteArray) :
    ∀ msg, Calls (cost B q t) (following A c R n B z s msg) := by
  induction t generalizing s with
  | zero =>
    rintro (_|msg) <;> exact .done ..
  | succ t ih =>
    rintro (_|msg)
    · exact .done ..
    rw [following,rolls,show cost B q (t+1) = B+(q+cost B q t) by
      unfold cost; rw [Nat.succ_mul]; omega]
    apply Calls.bind (Calls.steps _ _ _ _ _ _)
    intro data
    cases request B data with
    | stop => exact .done ..
    | ask r s small =>
      exact Calls.bind ((law r s small).1 _) (ih (takeRows z) s)

def Ordinary (R : Party) := ∀ n r p, (R n r p).ReadOnly

private theorem tail_read (ro : Ordinary R) (z : Rows t v) (s : ByteArray) :
    ∀ msg, (following A c R n B z s msg).ReadOnly := by
  induction t generalizing s with
  | zero =>
    rintro (_|msg) <;> exact .done _
  | succ t ih =>
    rintro (_|msg)
    · exact .done _
    rw [following,rolls]
    apply Tree.ReadOnly.bind (steps_read ..)
    intro data
    cases request B data with
    | stop => exact .done _
    | ask r s small =>
      exact Tree.ReadOnly.bind (ro n r _) (ih (takeRows z) s)

def total (F : Party) (n B t v : Nat) (x : Bits) (g : Proof.Oracle) :=
  ∑ z : Rows t v, win (rolls A B (F n) c t z x) g

def reply (F : Party) (n t v : Nat) (act : Action B) (g : Proof.Oracle) :=
  ∑ z : Rows (t+1) v, win
    (respond (F n) (tape (z (Fin.last t))) (rolls A B (F n) c t (takeRows z)) act) g

def middle (F G : Party) (n B t v : Nat) (r : Run) (s : ByteArray) (g : Proof.Oracle) :=
  ∑ z : Rows t v, sample F n r v (following A c G n B z s) g

theorem reply_eq (F : Party) (n t v : Nat) (r : Run) (s : ByteArray)
    (h : (bits (r,s)).length ≤ B) :
    reply A c F n t v (.ask r s h) = middle A c F F n B t v r s := by
  funext g
  let cut : VectorBits v × Rows t v ≃ Rows (t+1) v :=
    Fin.snocEquiv (fun _ => VectorBits v)
  have last (a : VectorBits v) (b : Rows t v) : cut (a,b) (Fin.last t) = a :=
    Fin.snoc_last (α := fun _ => VectorBits v) _ _
  have rest (a : VectorBits v) (b : Rows t v) : takeRows (cut (a,b)) = b :=
    funext fun i => Fin.snoc_castSucc (α := fun _ => VectorBits v) _ _ i
  rw [reply,← Equiv.sum_comp cut,Fintype.sum_prod_type,sum_comm]
  simp only [last,rest,respond,win,Tree.run_bind,middle,sample,tally,observe,interpret,following]
  rfl

def resume (G : Party) (n B t v : Nat) (s : ByteArray) (msg : Option Bits) (g : Proof.Oracle) :=
  ∑ z : Rows t v, win (following A c G n B z s msg) g

theorem middle_eq (F G : Party) (n B t v : Nat) (r : Run) (s : ByteArray) :
    middle A c F G n B t v r s = fun g => tally v (fun p =>
      Proof.Uniform.play (interpret F n r p) (resume A c G n B t v s) g) := by
  funext g
  unfold middle sample tally
  rw [sum_comm]
  rfl

theorem rows_succ (t v : Nat) :
    Fintype.card (Rows (t+1) v) = Fintype.card (Rows t v) * 2^v := by
  rw [← Fintype.card_congr (Fin.snocEquiv (fun _ : Fin (t+1) => VectorBits v)),
    Fintype.card_prod,Proof.Proximity.Cube.card_bits,mul_comm]

def loss (v t e : Nat) := Fintype.card (Rows t v) * (t*e)

private theorem replace_one (law : Law R n B v q) (ro : Ordinary R)
    (one : Local R I n B v m k e) (time : cost B q t ≤ m)
    (r : Run) (s : ByteArray) (h : (bits (r,s)).length ≤ B)
    (a : History) (len : a.length ≤ m) (space : k ≤ u) :
    Distance (3*n) (Fintype.card (Rows (t+1) v)*e) u a
      (middle A c R R n B t v r s) (middle A c I R n B t v r s) := by
  have all := Gap.sum (n := 3*n) (univ : Finset (Rows t v)) fun z _ =>
    one r s h (following A c R n B z s)
      (fun msg => (tail_calls A c law z s msg).weaken time) (tail_read A c ro z s) a len u space
  rw [card_univ] at all
  rw [Distance,rows_succ,Nat.mul_assoc,Nat.mul_left_comm]
  unfold middle tally
  rw [sum_comm,sum_comm (γ := VectorBits u)]
  exact all

private theorem compose {a b d : Proof.Oracle → Nat} {h : History} {x y : Nat}
    (left : Distance n x u h a b) (right : Distance n y u h b d) :
    Distance n (x+y) u h a d := by
  unfold Distance Gap at *
  rw [Nat.mul_add]
  omega

def Invariant (R I : Party) (n B q v m k e t : Nat) :=
  ∀ x (h : History), h.length + cost B q t ≤ m → ∀ a, cost B q t + k ≤ a →
    Distance (3*n) (loss v t e) a h (total A c R n B t v x) (total A c I n B t v x)

private theorem continue_session (law : Law I n B v q)
    (ih : Invariant A c R I n B q v m k e t)
    (r : Run) (s : ByteArray) (h : (bits (r,s)).length ≤ B)
    (a : History) (len : a.length + q + cost B q t ≤ m) (space : q+(cost B q t+k) ≤ u) :
    Distance (3*n) (2^v * loss v t e) u a
      (middle A c I R n B t v r s) (middle A c I I n B t v r s) := by
  have later (msg : Option Bits) (b : History) (hb : b.length ≤ a.length+q)
      (j : Nat) (enough : cost B q t + k ≤ j) :
      Distance (3*n) (loss v t e) j b (resume A c R n B t v s msg)
        (resume A c I n B t v s msg) := by
    cases msg with
    | none => exact Gap.same ..
    | some z => exact ih (bits s ++ z) b (by omega) j enough
  have all := Gap.tally (m := v) fun p =>
    ((law r s h).1 p).choose _ _ a space later
  rw [middle_eq,middle_eq,Distance,Nat.mul_left_comm]
  rw [Proof.Uniform.commute u v,Proof.Uniform.commute u v]
  exact all

theorem hybrid (realLaw : Law R n B v q) (simLaw : Law I n B v q)
    (ro : Ordinary R) (one : Local R I n B v m k e) (t : Nat) :
    Invariant A c R I n B q v m k e t := by
  induction t with
  | zero =>
    intro x a _ u _
    exact Gap.same ..
  | succ t ih =>
    intro x a len u space
    have time : cost B q (t+1) = B + (q + cost B q t) := by
      unfold cost; rw [Nat.succ_mul]; omega
    rw [time] at len space
    let f := exec (adversary A.machine) .readOnly B x (column B t c).1
    let next := fun (F : Party) msg => reply A c F n t v (request B msg)
    have advance (F : Party) :
        total A c F n B (t+1) v x = Proof.Uniform.play (f.run reference) (next F) := by
      funext g
      simp only [total,rolls,win,Tree.run_bind,Proof.Uniform.play,f,next,reply]
    rw [advance,advance]
    have calls : Calls B f := Calls.steps ..
    apply calls.choose (k := q + (cost B q t + k)) _ _ a (by omega)
    intro msg b hb j hj
    unfold next
    cases request B msg with
    | stop g => exact Gap.same ..
    | ask r s small =>
      rw [reply_eq,reply_eq]
      have first := replace_one A c (t := t) realLaw ro one (by omega)
        r s small b (by omega) (show k ≤ j by omega)
      have rest := continue_session A c simLaw ih r s small b (by omega) hj
      have eq : loss v (t+1) e =
          Fintype.card (Rows (t+1) v)*e + 2^v * loss v t e := by
        unfold loss
        rw [rows_succ,Nat.succ_mul,Nat.mul_add,Nat.add_comm]
        simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
      rw [eq]
      exact compose first rest

end
end Uxn.ZK.Transparent
