import ZKVM.Proof.Serial.Chunk

/-! A packet carries its address bits from the root downward. The
height determines both their count and the number of siblings. -/
namespace Uxn.ZK.Proof.Serial
open RO.Merkle

def index : (h : Nat) → Form (Index h)
  | 0 => ⟨List.ofFn,fun xs => some (Fin.elim0,xs),by
    intro x rest
    rw [List.ofFn_zero,List.nil_append]
    exact congrArg (fun i => some (i,rest)) (funext fun j => Fin.elim0 j)⟩
  | h+1 =>
    { put := fun x => x 0 :: (index h).put (fun i => x i.succ)
      get := fun
        | [] => none
        | b :: xs => do
          let (i,rest) ← (index h).get xs
          return (Fin.cons b i,rest)
      read := by
        intro x rest
        simp only [List.cons_append,Form.read]
        have eta : Fin.cons (α := fun _ => Bool) (x 0) (fun i => x i.succ) = x := by
          funext i
          cases i using Fin.cases <;> rfl
        exact congrArg (fun i => some (i,rest)) eta }

@[simp] theorem length_index {h : Nat} (i : Index h) : ((index h).put i).length = h := by
  induction h with
  | zero => exact List.length_ofFn
  | succ h ih => exact congrArg Nat.succ (ih fun j => i j.succ)

def path : (h : Nat) → Form (Path h)
  | 0 =>
    { put := fun | .leaf x => Form.chunk.put x
      get := fun xs => do
        let (x,rest) ← Form.chunk.get xs
        return (.leaf x,rest)
      read := by rintro ⟨x⟩ rest; simp [Form.read] }
  | h+1 =>
    { put := fun | .next p s => Form.chunk.put s ++ (path h).put p
      get := fun xs => do
        let (s,ys) ← Form.chunk.get xs
        let (p,rest) ← (path h).get ys
        return (.next p s,rest)
      read := by rintro ⟨p,s⟩ rest; simp [List.append_assoc,Form.read] }

def short : {h : Nat} → Path h → Nat → Nat → Prop
  | _, .leaf x, d, _ => x.length ≤ d
  | _, .next p s, d, w => s.length ≤ w ∧ short p d w

theorem length_path {h d w : Nat} {p : Path h} (ok : short p d w) :
    ((path h).put p).length ≤ h*chunkCost w + chunkCost d := by
  induction p with
  | leaf x =>
    change x.length ≤ d at ok
    change (Form.chunk.put x).length ≤ _
    rw [Form.length_chunk,Nat.zero_mul,Nat.zero_add]
    exact chunkCost_mono ok
  | @next h p s ih =>
    obtain ⟨len,ok⟩ := ok
    change (Form.chunk.put s ++ (path h).put p).length ≤ _
    rw [List.length_append,Form.length_chunk,Nat.succ_mul h, Nat.add_comm (h * _),Nat.add_assoc]
    exact Nat.add_le_add (chunkCost_mono len) (ih ok)

end Uxn.ZK.Proof.Serial
