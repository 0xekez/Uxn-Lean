import ZKVM.ZK

namespace Uxn.ZK

namespace Receipt

abbrev Parser := StateT Bits Option

def readBit : Parser Bool
  | [] => none
  | b :: bs => some (b, bs)

def readLength : Parser Nat := go 0
where
  go (n : Nat) : Bits → Option (Nat × Bits)
    | [] => none
    | false :: bs => some (n, bs)
    | true :: bs => go (n + 1) bs

def readWord (width : Nat) : Parser Nat := do
  let mut n := 0
  for i in [:width] do
    if ← readBit then n := n + 2^i
  return n

def readByte : Parser UInt8 := do
  return (← readWord 8).toUInt8

def readWrite : Parser Host.Write := do
  return (if ← readBit then Host.Write.stderr else Host.Write.stdout) (← readByte)

def parse : Parser Receipt := do
  return {
    output := {
      writes := ← List.ofFnM (n := ← readLength) fun _ => readWrite
      exitCode := (← readWord 32).toUInt32
    }
    proofBytes := ⟨← Array.ofFnM (n := ← readLength) fun _ => readByte⟩
  }

end Receipt

def readReceipt (bs : Bits) : Option Receipt :=
  match Receipt.parse bs with
  | some (r, []) => if Code.bits r = bs then some r else none
  | _ => none

end Uxn.ZK
