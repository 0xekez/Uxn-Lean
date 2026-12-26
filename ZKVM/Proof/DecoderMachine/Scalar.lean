import ZKVM.Proof.TraceMachine.Run

/-! Total parsers for short verifier data. Each returns a candidate
and the unread suffix. The final byte comparison enforces canonicity and
rejects any missing fields, extra bytes or wrong padding. -/
namespace Uxn.ZK.Proof.Decoding
open Compiler Compute Uxn.ZK.Proof.Stream

structure Parser (A : Type) where
  put : A → Bits
  view : A → Bits
  get : Bits → A × Bits
  read : ∀ a s, get (put a ++ s) = (a,s)
  shrinks : ∀ s, (get s).2.length ≤ s.length
  compute : ∀ {I : Type} {u : Env I} {s : I → Bits}, Computes u s →
    Computes u (fun i => pair (view (get (s i)).1) (get (s i)).2)

def leading : Bits → Nat
  | [] => 0
  | false::_ => 0
  | true::s => leading s + 1

theorem leading_le (s : Bits) : leading s ≤ s.length := by
  induction s with
  | nil => exact le_rfl
  | cons b s ih =>
    cases b
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ ih

theorem leading_bits (n : Nat) (s : Bits) : leading (Code.bits n ++ s) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Routine.nat_cons,List.cons_append,leading,ih]

variable {I : Type} {u : Env I} {s : I → Bits}

theorem readCount (h : Computes u s) : Count u (fun i => leading (s i)) := by
  suffices p : Computes u (fun i => unary (leading (s i).reverse.reverse)) by
    simpa only [List.reverse_reverse] using p
  refine fold h.reverse (fun _ v => unary (leading v.reverse)) (Computes.const _ [])
    ⟨_,h.reverse.small,fun i v le => ?_⟩ ?_
  · rw [unary_length]
    exact (leading_le v.reverse).trans (List.length_reverse.le.trans le)
  intro J d g v b _ prev bit
  refine (bit.ite (prev.cons true) (Computes.const d [])).congr ?_
  intro i
  simp only [List.reverse_append,List.reverse_singleton,List.singleton_append]
  cases b i <;> rfl

private theorem drop_le (x : Bits) (n : Nat) : (x.drop n).length ≤ x.length := by
  rw [List.length_drop]
  exact Nat.sub_le ..

def nat : Parser Nat where
  put := Code.bits
  view := unary
  get s := (leading s,s.drop (leading s+1))
  read n s := by rw [leading_bits,← nat_size n,List.drop_left]
  shrinks s := drop_le ..
  compute h := (readCount h).pair (h.drop (readCount h).succ)

def data : Parser Bits where
  put := Protocol.sized
  view := id
  get s :=
    let (n,t) := nat.get s
    (t.take n,t.drop n)
  read v s := by
    unfold Protocol.sized
    rw [List.append_assoc,show Code.bits v.length = nat.put v.length from rfl,nat.read]
    simp
  shrinks s := (drop_le ..).trans (nat.shrinks s)
  compute h := by
    have p := nat.compute h
    exact (p.second.take p.first).pair (p.second.drop p.first)

end Uxn.ZK.Proof.Decoding
