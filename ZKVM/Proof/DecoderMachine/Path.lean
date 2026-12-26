import ZKVM.Proof.DecoderMachine.Many
import ZKVM.Proof.DecoderMachine.Chunk

/-! Siblings are serialized root first, with the leaf at the end. -/
namespace Uxn.ZK.Proof.Decoding
open Compiler Compute RO.Merkle Protocol

def parts : {h : Nat} → Path h → List Bits
  | _, .leaf x => [x]
  | _, .next p x => x :: parts p

theorem parts_length {h : Nat} (p : Path h) : (parts p).length = h+1 := by
  induction p <;> simp [parts, *]

theorem parts_put {h : Nat} (p : Path h) :
    (parts p).flatMap chunk.put = (Serial.path h).put p := by
  induction p with
  | leaf x => exact List.append_nil (chunk.put x)
  | next p x ih => rw [parts,List.flatMap_cons,ih]; rfl

def assemble : (h : Nat) → List Bits → Path h
  | 0, xs => .leaf (xs.headD [])
  | h+1, xs => .next (assemble h xs.tail) (xs.headD [])

@[simp] theorem assemble_parts {h : Nat} (p : Path h) : assemble h (parts p) = p := by
  induction p <;> simp [parts,assemble, *]

theorem parts_assemble {h : Nat} (xs : List Bits) (len : xs.length = h+1) :
    parts (assemble h xs) = xs := by
  induction h generalizing xs with
  | zero =>
    match xs with
    | [x] => rfl
    | [] | _::_::_ => simp at len
  | succ h ih =>
    cases xs with
    | nil => simp at len
    | cons x xs => simp [assemble,parts,ih xs (by simpa using len)]

def readPath (h : Nat) (s : Bits) := (assemble h (chunk.take (h+1) s),chunk.seek (h+1) s)

theorem read_path {h : Nat} (p : Path h) (s : Bits) :
    readPath h ((Serial.path h).put p ++ s) = (p,s) := by
  have eq := chunk.readList (parts p) s
  rw [parts_length,parts_put] at eq
  simpa only [assemble_parts,readPath] using congrArg (fun v => (assemble h v.1,v.2)) eq

theorem shrinks_path (h : Nat) (s : Bits) : (readPath h s).2.length ≤ s.length := by
  suffices p : ∀ n, (chunk.seek n s).length ≤ s.length from p _
  intro n
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (chunk.shrinks _).trans ih

def address (h : Nat) (s : Bits) : Index h := fun j => s[j.val]?.getD false

theorem address_read {h : Nat} (x : Index h) (s : Bits) :
    address h ((Serial.index h).put x ++ s) = x := by
  rw [Openings.index_eq]
  funext j
  simp [address,List.getElem?_append_left]

def fields := (nat.product nat).product nat

def packet : Parser Packet where
  put := Serial.packet.put
  view p := pair (fields.view ((p.position,p.tree),p.height))
    (pair (List.ofFn p.index) (listView id (parts p.path)))
  get s :=
    let ms := fields.get s
    let h := ms.1.2
    let v := readPath h (ms.2.drop h)
    (⟨⟨ms.1.1.1,h,ms.1.1.2,address h ms.2⟩,v.1⟩,v.2)
  read p s := by
    rcases p with ⟨⟨j,h,t,x⟩,v⟩
    have eq : Serial.packet.put ⟨⟨j,h,t,x⟩,v⟩ ++ s = fields.put ((j,t),h) ++
        ((Serial.index h).put x ++ ((Serial.path h).put v ++ s)) := by
      rw [← List.append_assoc,← List.append_assoc]
      rfl
    have dr (a : Bits) : ((Serial.index h).put x ++ a).drop h = a := by
      exact (congrArg (fun n => ((Serial.index h).put x ++ a).drop n)
        (Serial.length_index x)).symm.trans List.drop_left
    rw [eq,fields.read]
    dsimp only
    rw [address_read,dr,read_path]
  shrinks s := by
    refine (shrinks_path _ _).trans (le_trans ?_ (fields.shrinks _))
    rw [List.length_drop]
    exact Nat.sub_le ..
  compute {I u s} a := by
    have m := fields.compute a
    have h : Count u (fun i => (fields.get (s i)).1.2) := m.first.second
    have idx := ofFn h (fun i => address _ (fields.get (s i)).2)
      (fun _ _ l j => (m.second.pull l).atBit j)
    have r := m.second.drop h
    refine ((m.first.pair (idx.pair (chunk.entries h.succ r).view)).pair
      (chunk.suffix h.succ r)).congr fun _ => ?_
    dsimp only [readPath]
    rw [parts_assemble _ (chunk.taken ..)]
    rfl

end Uxn.ZK.Proof.Decoding
