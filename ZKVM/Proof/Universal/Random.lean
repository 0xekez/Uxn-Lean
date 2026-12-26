import ZKVM.Proof.Universal.Prover
import ZKVM.Proof.Universal.Fri.SizePoly

/-! Fixed, disjoint slices of the private tape. Draws are addressed by
column, then row, then bit. Salts follow all the field elements. -/
namespace Uxn.ZK.Proof.Universal.Circuit
open Geometry Proximity Protocol Uxn.ZK.Proof.Additive

variable {n c h k l s : Nat}

def rowIndex {d : Nat} (x : VectorBits d) := (BitVec.ofBoolListLE (List.ofFn x)).toNat

theorem rowIndex_lt {d : Nat} (x : VectorBits d) : rowIndex x < 2^d := by
  simpa only [List.length_ofFn,rowIndex] using (BitVec.ofBoolListLE (List.ofFn x)).isLt

theorem rowIndex_inj {d : Nat} : Function.Injective (@rowIndex d) := by
  intro x y eq
  funext i
  have same := congrArg (fun a => a.testBit i.val) eq
  change (BitVec.ofBoolListLE (List.ofFn x)).getLsbD i.val =
    (BitVec.ofBoolListLE (List.ofFn y)).getLsbD i.val at same
  rw [BitVec.getLsbD_ofBoolListLE,BitVec.getLsbD_ofBoolListLE] at same
  simpa [List.getD,i.isLt] using same

def sample (c h : Nat) (r : Coins) (j : Nat) : Cells c h :=
  let f := FieldAt c h
  Table.build fun i => f.encode fun t => r ((j*2^h + rowIndex i)*f.width + t.val)

def random (n c h k l s : Nat) (r : Coins) : Randomness c h k l s where
  base j := sample c h r j.val
  aux j := sample c h r (k+j.val)
  quotient j := sample c h r (k+l+j.val)
  left := sample c h r (k+l+s)
  right := sample c h r (k+l+s+1)
  salt j i := List.ofFn fun t : Fin (3*n) =>
    r ((k+l+s+2)*2^h*(FieldAt c h).width + (j.val*2^(h+4)+rowIndex i)*(3*n) + t.val)

/-- Compute the linear offset once per field element or salt. Holding
the coordinate fixed in the bit loop avoids traversing a Merkle address
for each bit. -/
@[noinline] private def draw (f : Binary) (r : Coins) (offset : Nat) : f.K :=
  f.encode fun t => r (offset+t.val)

@[noinline] private def drawBits (r : Coins) (offset length : Nat) : Bits :=
  List.ofFn fun t : Fin length => r (offset+t.val)

def tapeLength (n c h k l s : Nat) :=
  (k+l+s+2)*2^h*(FieldAt c h).width + 3*2^(h+4)*(3*n)

theorem salt_size (r : Coins) (j : Fin 3) (i : Point h) :
    ((random n c h k l s r).salt j i).length ≤ 3*n := List.length_ofFn.le

def cap (_v : Circuit n c h k l s) := Fri.Budget.bytes n h (FieldAt c h).width k l s

open Fri.Budget

private theorem nextBound {label tag : Bits} {bound : Nat}
    (g : Oracle) (older : List Layer) (id extra : Nat) (cells : Board c h k)
    (salt : Point h → Bits) (small : ∀ i, (salt i).length ≤ 3*n)
    (data : tag = label ∨ tag = []) (next : Layer → RO.Read Transcript)
    (step : ∀ l g', (rowCap n (h+1) (FieldAt c h).width id k extra).Fits n label l →
      (Serial.encode label (next l g').1).size ≤ bound) :
    (Serial.encode label (commitThen n older (draft id extra tag cells salt) next g).1).size ≤ bound :=
  step _ _ (row_sent g older id extra cells salt small data)

theorem bounded (v : Circuit n c h k l s) (label : Bits) (t : Witness c h k l)
    (r : Randomness c h k l s) (g : Oracle) (salt : ∀ j i, (r.salt j i).length ≤ 3*n) :
    (Serial.encode label (v.prove label t r g).1).size ≤ v.cap := by
  let x := prepare t.before r.base
  refine nextBound g [] 0 (scalarExtra n c h) (board x) (r.salt 0) (salt 0)
    (tag := label) (.inl rfl) (fun b => v.secondStage t r b x) ?_
  intro b g' hb
  let y := prepare (t.after ((FieldAt c h).read b.reply)) r.aux
  refine nextBound g' [b] 1 (scalarExtra n c h) (board y) (r.salt 1) (salt 1)
    (tag := []) (.inr rfl) (fun a => v.lastStage r b a x y) ?_
  intro a g'' ha
  let all := materialize (v.gates ((FieldAt c h).read b.reply)) ((FieldAt c h).read a.reply)
    (together x y) r.quotient
  refine nextBound g'' [a,b] 2 (mixExtra n c h (k+l) s) (pack all (blindWord r))
    (r.salt 2) (salt 2) (tag := []) (.inr rfl)
    (fun q => v.plan.prove [q,a,b] (Fri.buffer (compressed all (blindWord r) q.reply))) ?_
  intro q g3 hq
  exact Fri.Budget.prove v g3 _ ⟨hb,ha,hq⟩

end Uxn.ZK.Proof.Universal.Circuit
