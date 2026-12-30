import ZKVM.Proof.RO.NodeRead

/-!
An oracle table determined *before* a Fiat–Shamir challenge. The
table is represented lazily. At each step its decoder consults only
earlier frames and follows the two explicit children of an observed
node. Missing rows are unconstrained defaults. All successful openings
must use the rows fixed by this one table, except on a scored event.
-/
namespace Uxn.ZK.Proof.RO.Merkle

def lookupFrame (n : Nat) (t : History) (d : Bits) : Option Bits :=
  (frames t).find? fun s => decide (2^(2*n) < (predicts s (asCoins d)).value (3*n) t)

def frozen (n : Nat) : {h : Nat} → History → Bits → Index h → Option Bits
  | 0, t, d, _ => do
    let .leaf data := Node.read (← lookupFrame n t d) | none
    some data
  | _+1, t, d, i => do
    let s ← lookupFrame n t d
    let .branch l r := Node.read s | none
    frozen n (Replies.before s t) (if i 0 then r else l) (fun j => i j.succ)

end Uxn.ZK.Proof.RO.Merkle
