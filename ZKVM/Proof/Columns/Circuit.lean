import ZKVM.Proof.Columns.Block

/-! The scalar field and evaluation matrix for a column commitment. -/
namespace Uxn.ZK.Proof.Columns
open Proximity

abbrev Base (n b h : Nat) := (field n b (h+1)).K
abbrev Board (n b h k : Nat) := Matrix (Base n b h) b k h

end Uxn.ZK.Proof.Columns
