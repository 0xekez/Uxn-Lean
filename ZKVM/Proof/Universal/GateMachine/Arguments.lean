import ZKVM.Proof.Universal.GateMachine.Stream

/-! The public argument product streams the retained packets once.
A short binary countdown computes the remaining padding exponent.
Exponentiation uses squaring and multiplication, including at z = 0. -/
namespace Uxn.ZK.Proof.Universal.GateMachine
open Compute Compiler Arithmetic Proximity AdjacentAir Sources Uxn.ZK.Proof.Stream
variable {I : Type} {e : Source I} {u : Env I} {d n h : I → Nat}
    {x : I → PublicInput} {f : I → Binary} {a : (i : I) → (f i).K}

private theorem bitStep {K : Type} [Field K] (x : K) (n k : Nat) :
    let a := x^(n / 2^(k+1))
    a * a * (if n.testBit k then x else 1) = x^(n / 2^k) := by
  dsimp only
  rw [← pow_add,Nat.testBit_eq_decide_div_mod_eq,pow_succ 2,← Nat.div_div_eq_div_mul]
  simp only [decide_eq_true_eq]
  split
  · rw [← pow_succ]
    congr 1
    omega
  · rw [mul_one]
    congr 1
    omega

theorem power (ready : Ready u f) (z : Value u f a) (exp : Digits u d n)
    (lt : ∀ i, n i < 2^d i) : Value u f (fun i => a i ^ n i) := by
  let val := fun i t => a i ^ (n i / 2^(d i-t))
  let s := fun i t => (f i).write (val i t)
  have out : Computes u (fun i => s i (d i)) := by
    refine exp.size.iterate s (ready.one.congr fun i => by simp [s,val,Nat.div_eq_of_lt (lt i)])
      ⟨_,ready.width.bound,fun _ _ _ => (Binary.write_length ..).le⟩ ?_
    intro J b g t access idx hi prev
    let j := fun i => d (g i)-(t i+1)
    have bit := (exp.pull access).lookup (fun i =>
      ⟨j i,by have := hi i; unfold j; omega⟩) ((exp.size.pull access).sub idx.succ)
    have r := ready.pull access
    have acc : Value b (f ∘ g) (fun i => val (g i) (t i)) := prev
    refine (r.mul (r.mul acc acc) (Value.select bit (z.pull access) r.one)).eq fun i => ?_
    simp only [val,Routing.bits,j]
    rw [show d (g i)-t i = d (g i)-(t i+1)+1 by have := hi i; omega]
    exact bitStep _ _ _
  exact out.congr fun _ => by simp [s,val]

theorem packet {p : I → Arguments.Packet} (w : Width u f)
    (data : Computes u (fun i => PublicData.key (d i) (p i))) :
    Value u f (fun i => ArgumentSlots.pack (f i) (d i) (p i)) := by
  refine (Value.read w data).eq fun i => ?_
  unfold ArgumentSlots.pack Binary.read PublicData.key
  apply congrArg (f i).encode
  funext j
  simp [ArgumentSlots.extend]
  split <;> rfl

theorem remaining (q : Params e u) (num : Count u h) (head : Header e n x)
    (fits : ∀ i, (Arguments.table (x i)).length ≤ 2^h i) :
    Stream.Produces e (fun i => digits (h i+1) (2^h i-(Arguments.table (x i)).length)) := by
  let s := fun i j => digits (h i+1) (2^h i-j)
  refine scan q (PublicData.packets_stream head) (PublicData.narrow head) s
    ⟨_,q.size num.succ.bound,fun _ _ _ => (digits_length ..).le⟩ (Digits.power num.succ num) ?_
  intro J z g j _ prev _
  have val : Digits z (fun i => h (g i)+1) (fun i => 2^h (g i)-(j i).val) := prev
  exact (val.pred (fun i => Nat.sub_pos_of_lt ((j i).isLt.trans_le (fits _)))).congr
    fun _ => by simp only [s,Nat.sub_sub]

private theorem product_eq {K : Type} [Field K] {A : Type} (z : K) (p : A → K)
    (xs : List A) (s : K) :
    xs.foldl (fun a b => a * (z - p b)) s = s * product z (xs.map p) := by
  induction xs generalizing s with
  | nil => simp [product]
  | cons x xs ih => simp [ih,product,mul_assoc]

theorem argument (q : Params e u) (num : Count u h) (head : Header e n x)
    (ready : Ready u f) (z : Value u f a) (fits : ∀ i, (Arguments.table (x i)).length ≤ 2^h i) :
    Stream.Produces e (fun i => (f i).write (ArgumentSlots.terminal (f i) (x i) (h i) (a i))) := by
  have ex := remaining q num head fits
  have prod := aggregate q (PublicData.packets_stream head) (PublicData.narrow head)
    ready.one (fun i b p => b * (a i - ArgumentSlots.pack (f i) (x i).logSteps p)) (by
      intro J d g j prev access acc data
      have r := ready.pull access
      exact r.mul acc ((z.pull access).sub (packet (d := fun i => (x (g i)).logSteps)
        (p := j) r.width data)))
  obtain ⟨_,r,l,exp⟩ := q.extend ex (by simpa using q.size num.succ.bound)
  obtain ⟨_,s,k,val⟩ := r.extend prod (by
    simp only [Binary.write_length]; exact q.size ready.width.bound)
  have ready' := ready.pull (l.trans k)
  have pow := power ready' (z.pull (l.trans k)) (exp.pull k) (by
    intro i
    apply (Nat.sub_le ..).trans_lt
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _))
  exact (s.get (ready'.mul val pow)).congr fun _ => by
    simp only [id_eq,product_eq,one_mul,ArgumentSlots.terminal]

end Uxn.ZK.Proof.Universal.GateMachine
