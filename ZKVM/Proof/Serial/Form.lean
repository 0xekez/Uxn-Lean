import ZKVM.Proof.Protocol.Verify

/-! Prefix decoding for transcript fields. Each success theorem
preserves the unconsumed suffix, including arbitrary padding. -/
namespace Uxn.ZK.Proof.Serial
open Code (bits)

structure Form (X : Type) where
  put : X → Bits
  get : Bits → Option (X × Bits)
  read : ∀ x rest, get (put x ++ rest) = some (x,rest)

namespace Form
variable {X Y : Type}

def readNat (n : Nat) : Bits → Option (Nat × Bits)
  | [] => none
  | false :: rest => some (n,rest)
  | true :: xs => readNat (n+1) xs

theorem readNat_bits (x n : Nat) (rest : Bits) :
    readNat n (bits x ++ rest) = some (n+x,rest) := by
  induction x generalizing n with
  | zero => rfl
  | succ x ih =>
    change readNat n (true :: (bits x ++ rest)) = _
    rw [readNat,ih,show n+1+x = n+x.succ by omega]

def nat : Form Nat where
  put := bits
  get := readNat 0
  read x rest := by rw [readNat_bits,Nat.zero_add]

def data : Form Bits where
  put := Protocol.sized
  get xs := do
    let (n,ys) ← nat.get xs
    -- Scanning the entire remaining transcript per sibling is quadratic.
    let chunk := ys.take n
    if n ≤ chunk.length then some (chunk,ys.drop n) else none
  read x rest := by
    simp only [Protocol.sized,List.append_assoc]
    rw [show bits x.length = nat.put x.length from rfl,nat.read]
    simp

def readList (p : Form X) : Nat → Bits → Option (List X × Bits)
  | 0, xs => some ([],xs)
  | n+1, xs => do
    let (x,left) ← p.get xs
    let (ys,right) ← readList p n left
    return (x::ys,right)

theorem readList_flatMap (p : Form X) (xs : List X) (rest : Bits) :
    readList p xs.length (xs.flatMap p.put ++ rest) = some (xs,rest) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,List.flatMap_cons,List.append_assoc,readList,p.read]
    simp [ih]

def many (p : Form X) : Form (List X) where
  put := Code.listBits p.put
  get xs := do
    let (n,ys) ← nat.get xs
    readList p n ys
  read xs rest := by
    change (nat.get ((nat.put xs.length ++ _) ++ _) >>= _) = _
    rw [List.append_assoc,nat.read]
    exact readList_flatMap p xs rest

@[simp] theorem length_nat (n : Nat) : (nat.put n).length = n + 1 := by
  change (List.replicate n true ++ [false]).length = _
  simp

@[simp] theorem length_data (x : Bits) : (data.put x).length = 2*x.length + 1 := by
  change (nat.put x.length ++ x).length = _
  rw [List.length_append,length_nat]
  omega

theorem length_many (p : Form X) (xs : List X) :
    (p.many.put xs).length = xs.length+1+(xs.map fun x => (p.put x).length).sum := by
  change (nat.put xs.length ++ xs.flatMap p.put).length = _
  rw [List.length_append,length_nat,List.length_flatMap]

end Form
end Uxn.ZK.Proof.Serial
