import ZKVM.Transparent.Sample

/-! Stateless authentication. Paths can use independent workers because
every oracle query reads the same fixed function. The verifier shares
its table of addresses, packed evaluation plan and column weights. -/
namespace Uxn.ZK.Transparent.Inspector
open Proof.Universal
open private Proof.Seed.Checking.packet from ZKVM.Proof.Seed.Verify
open private Proof.Segmented.Verify.test Proof.Segmented.Verify.test_eq from ZKVM.Proof.Segmented.Verify

private structure Pair (α : Type) where
  left : List α
  right : List α
  low : Nat
  high : Nat

/-- Assign the next packet to the lighter side. An even split by
packet count can put every wide base leaf on the same worker. -/
private def assign (weight : α → Nat) (p : Pair α) (a : α) : Pair α :=
  let w := p.low + weight a
  if w ≤ p.high then ⟨a::p.left,p.right,w,p.high⟩
  else ⟨p.right,a::p.left,p.high,w⟩

private theorem assign_all (f : α → Bool) (weight : α → Nat) (xs : List α) (p : Pair α) :
    let v := xs.foldl (assign weight) p
    (v.left.all f && v.right.all f) = (xs.all f && p.left.all f && p.right.all f) := by
  induction xs generalizing p with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldl_cons,ih,List.all_cons,assign]
    split <;> simp only [List.all_cons,Bool.and_assoc,Bool.and_left_comm,Bool.and_comm]

private def all (f : α → Bool) (weight : α → Nat) : Nat → List α → Bool
  | 0, xs => xs.all f
  | d+1, xs =>
    let v := xs.foldl (assign weight) ⟨[],[],0,0⟩
    let right := Task.spawn fun _ => all f weight d v.right
    all f weight d v.left && right.get

private theorem all_eq (f : α → Bool) (weight : α → Nat) (d : Nat) (xs : List α) :
    all f weight d xs = xs.all f := by
  induction d generalizing xs with
  | zero => rfl
  | succ _ ih => simp only [all,Task.spawn,ih,assign_all,List.all_nil,Bool.and_true]

private def cost (n : Nat) (p : Locate.Packet) :=
  p.path.data.length + (p.query.height+1)*(6*n+1)

variable (n : Nat) (x : PublicInput) (z : Receipt)

def inspect : Bool :=
  let h := Limits.depth n x
  let bound := Fri.Budget.bytes n h (uxn.F n x z.output).width (uxn.width n x z.output) 14 (h+1)
  decide (z.proofBytes.size ≤ bound) &&
    let label := Proof.Protocol.statement (x,z.output)
    match Locate.decode label z.proofBytes with
    | none => false
    | some b =>
      all (Locate.check n b.commits) (cost n) 4 b.packets &&
        Sample.test (Proof.Segmented.Gates.circuit n x z.output) label
          (Proof.Seed.Checking.messages publicHash n b.commits) b.packets

theorem inspect_eq : inspect n x z = Proof.Seed.verify publicHash n x z := by
  simp only [inspect,all_eq,Sample.test_eq,Proof.Segmented.Gates.circuit_eq,Proof.Segmented.Verify.test_eq,
    Proof.Seed.verify,Proof.Seed.Checking.authenticate,← Locate.decode_eq]
  cases Locate.decode (Proof.Protocol.statement (x,z.output)) z.proofBytes with
  | none => rfl
  | some b =>
    simp only [Option.map_some,Locate.Message.expand,List.all_map]
    rw [show Locate.check n b.commits =
        Proof.Seed.Checking.packet publicHash n b.commits ∘ Locate.Packet.expand from
      funext (Locate.check_eq _ _)]

end Uxn.ZK.Transparent.Inspector
