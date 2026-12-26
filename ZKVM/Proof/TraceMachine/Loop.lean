import ZKVM.Proof.TraceMachine.Stdin

/-! Consume the remaining clock on the key stack. A single finite
control state holds the residual host between two successive ticks. -/
namespace Uxn.ZK.Proof.Tracing
open Compiler Compiler.Routine Compute Logic
open Uxn.ZK.Proof.Global (Token Row Linked record suffix)

private theorem finite {X B : Type} (c : Codec X B) : Finite X := by
  let _ : Finite B := Finite.of_equiv _ c.bits.index.symm
  exact Finite.of_injective _ c.roundtrip.injective

local instance : Finite Global.State := finite Codec.state
local instance : Finite Token := finite Codec.byte.optional

structure Writer where
  row : Row → Bits
  last : Global.State → Bits
  width : Nat
  small : ∀ x, (row x).length ≤ width
  stop : ∀ q, (last q).length ≤ width

namespace Writer
variable (f : Writer)

def data (xs : List Row) (r : Global.State) := xs.flatMap f.row ++ f.last r

def produce (q : Global.State) (b : Token) : Routine (Global.State ⊕ Unit) :=
  (say (f.row ⟨q,b⟩)).map (fun _ => .inl (Global.step q b).next)

def route (q : Global.State) : Option Bool → Routine (Global.State ⊕ Unit)
  | none => ((say (f.last q)).seq erase).map (fun _ => .inr ())
  | some _ => (next q).bind (f.produce q)

def body (q : Global.State) :=
  (uncons.onStacks swapKey).bind (f.route q)

def clock (t m : Nat) := (2*f.width+22)*t + (2*f.width+6) + 3*m

private theorem linked_tail {q r : Global.State} {x : Row} {xs : List Row}
    (h : Linked q (x::xs) r) : Linked x.move.next xs r := by
  cases h
  assumption

theorem run (t : Nat) (q : Global.State) (xs : Stdin) (r : Global.State)
    (h : Linked q (record t q xs) r) (z : Bits) :
    ∃ a ≤ f.clock t (input xs).length, ∀ i k w,
      (loop f.body q).Acts ⟨frame (input xs) ++ i,frame (unary t) ++ k,frame z ++ w⟩ a ()
        ⟨i,k,frame ((f.data (record t q xs) r).reverse ++ z) ++ w⟩ := by
  induction t generalizing q xs z with
  | zero =>
    rw [record] at h ⊢
    cases h
    let q := r
    refine ⟨2+(2*(f.last q).length+1+(3*(input xs).length+3)),?_,?_⟩
    · unfold clock
      have := f.stop q
      omega
    intro i k w
    have endBit := (uncons_nil k (frame (input xs) ++ i) (frame z ++ w)).onStacks swapKey
    have write := said (f.last q) (input xs) z i k w
    exact Acts.stop (body := f.body) (a := q)
      (endBit.bind (q := f.route q)
        ((write.seq (erased i k _ (input xs))).map
          (fun _ => (.inr () : Global.State ⊕ Unit))))
  | succ t ih =>
    let row := Row.ofInput q xs
    let ys := suffix row.move xs
    let tail := record t row.move.next ys
    have rest : Linked row.move.next tail r := by
      rw [record] at h
      exact linked_tail h
    obtain ⟨b,size,read⟩ := next_cost q xs
    obtain ⟨c,cost,run⟩ := ih row.move.next ys rest ((f.row row).reverse ++ z)
    refine ⟨2+(b+(2*(f.row row).length+1))+c,?_,?_⟩
    · have le : (input ys).length ≤ (input xs).length := shorter q xs
      have := f.small row
      simp only [clock,Nat.mul_succ] at cost ⊢
      omega
    intro i k w
    have tick := (uncons_bit k (frame (input xs) ++ i) (frame z ++ w) true (unary t)).onStacks swapKey
    have write := said (f.row row) (input ys) z i (frame (unary t) ++ k) w
    have first := tick.bind (q := f.route q)
      ((read i (frame (unary t) ++ k) (frame z ++ w)).bind (q := f.produce q)
        (write.map (fun _ => (.inl row.move.next : Global.State ⊕ Unit))))
    rw [unary_succ,show f.data (record (t+1) q xs) r = f.row row ++ f.data tail r by
      rw [record,data,List.flatMap_cons,List.append_assoc]; rfl,
      List.reverse_append,List.append_assoc]
    exact Acts.again (body := f.body) (a := q) (x := row.move.next) first (run i k w)

end Writer
end Uxn.ZK.Proof.Tracing
