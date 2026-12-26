import ZKVM.Proof.Universal.Codec.Chunk

/-! A cursor indexes an address directly. The path parser advances over
each encoded sibling and the leaf, saving their locations for later. -/
namespace Uxn.ZK.Proof.Universal.Codec.Cursor
open RO.Merkle

private theorem index_put (h : Nat) (i : Index h) :
    (Serial.index h).put i = List.ofFn i := by
  induction h with
  | zero => rfl
  | succ h ih => rw [List.ofFn_succ,Serial.index]; exact congrArg (i 0 :: ·) (ih _)

def index (h : Nat) : Parse (Index h) := fun w =>
  if h ≤ w.remaining then some ((fun i => w.bit i.val),w.skip h) else none

theorem index_reads (h : Nat) : Reads (Serial.index h) id (index h) := by
  constructor
  · intro w i v eq
    unfold index at eq
    split at eq
    · next le =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
      rw [index_put]
      exact split w h le
    · contradiction
  · intro w i rest eq
    rw [index_put] at eq
    obtain ⟨fit,bits,tail⟩ := consume w (List.ofFn i) rest eq
    rw [List.length_ofFn] at fit bits tail
    refine ⟨_,w.skip h,if_pos fit,?_,tail⟩
    exact List.ofFn_injective bits

private def walk {m : Nat} : (h : Nat) → (Path h → Path m) → Parse (Unit → Path m)
  | 0, k, w => do
    let (a,v) ← w.chunk
    return (fun _ => k (.leaf (a ())),v)
  | h+1, k, w => do
    let (a,v) ← w.chunk
    walk h (fun p => k (.next p (a ()))) v

private theorem walk_ok {h m : Nat} {k : Path h → Path m} {w f v}
    (eq : walk h k w = some (f,v)) :
    ∃ p : Path h, f () = k p ∧ w.view = (Serial.path h).put p ++ v.view := by
  induction h generalizing w with
  | zero =>
    simp only [walk,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at eq
    obtain ⟨a,u,e,rfl,rfl⟩ := eq
    exact ⟨.leaf (a ()),rfl,chunk_reads.ok e⟩
  | succ h ih =>
    simp only [walk,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at eq
    obtain ⟨a,u,e,tail⟩ := eq
    obtain ⟨p,b,c⟩ := ih tail
    refine ⟨.next p (a ()),b,?_⟩
    rw [chunk_reads.ok e,c,Serial.path]
    simp only [List.append_assoc]

private theorem walk_read {h m : Nat} (k : Path h → Path m) {p : Path h} {w : Cursor} {rest}
    (eq : w.view = (Serial.path h).put p ++ rest) :
    ∃ f v, walk h k w = some (f,v) ∧ f () = k p ∧ v.view = rest := by
  induction p generalizing w with
  | leaf x =>
    change w.view = Serial.Form.chunk.put x ++ rest at eq
    obtain ⟨a,u,e,rfl,c⟩ := chunk_reads.read eq
    exact ⟨fun _ => k (.leaf (a ())),u,by rw [walk,e]; rfl,rfl,c⟩
  | next p s ih =>
    simp only [Serial.path,List.append_assoc] at eq
    obtain ⟨a,u,e,rfl,c⟩ := chunk_reads.read eq
    obtain ⟨f,v,d,b,t⟩ := ih (fun p => k (.next p (a ()))) c
    exact ⟨f,v,by rw [walk,e]; exact d,b,t⟩

def path (h : Nat) : Parse (Unit → Path h) := walk h id

theorem path_reads (h : Nat) : Reads (Serial.path h) (fun p => p ()) (path h) := by
  constructor
  · intro w f v eq
    obtain ⟨p,rfl,e⟩ := walk_ok eq
    exact e
  · intro w p rest eq
    exact walk_read id eq

end Uxn.ZK.Proof.Universal.Codec.Cursor
