import ZKVM.Transparent.Span

/-! Parse paths into references to the original proof. The reference
decoder can be recovered exactly, on every input including failures,
by expanding these references on demand. -/
namespace Uxn.ZK.Transparent.Locate
open Proof.Universal Proof.Universal.Codec Proof.RO
open private Codec.Cursor.delayed from ZKVM.Proof.Universal.Codec.Chunk
open private Codec.Cursor.walk from ZKVM.Proof.Universal.Codec.Path
open private Codec.Cursor.collect from ZKVM.Proof.Universal.Codec.Bundle

inductive Path : Nat → Type where
  | leaf (s : Span) : Path 0
  | next {d : Nat} (child : Path d) (sibling : Span) : Path (d+1)

def Path.expand : {d : Nat} → Path d → Merkle.Path d
  | _, .leaf s => .leaf s.bits
  | _, .next p s => .next p.expand s.bits

def Path.data : {d : Nat} → Path d → Span
  | _, .leaf s => s
  | _, .next p _ => p.data

theorem Path.data_eq {d : Nat} (p : Path d) : p.data.bits = p.expand.data := by
  induction p with
  | leaf => rfl
  | next _ _ ih => exact ih

structure Packet where
  query : Proof.Protocol.Query
  path : Path query.height

def Packet.expand (p : Packet) : Codec.Pkt := ⟨p.query,fun _ => p.path.expand⟩

private def field : Parse Span := fun w => do
  let (q,u) ← w.unary
  let n := 256*q + Proof.Serial.Chunk.value (u.slice 8)
  if n+8 ≤ u.remaining then some (⟨u.skip 8,n⟩,u.skip (8+n)) else none

private theorem field_eq (w : Cursor) :
    (field w).map (fun (s,v) => ((fun _ : Unit => s.bits),v)) = w.chunk := by
  simp only [field,Cursor.chunk]
  cases w.unary with
  | none => rfl
  | some a =>
    obtain ⟨q,u⟩ := a
    simp only [Option.bind_eq_bind,Option.bind]
    split <;> rfl

private def walk {m : Nat} : (h : Nat) → (Path h → Path m) → Parse (Path m)
  | 0, k, w => do
    let (a,v) ← field w
    return (k (.leaf a),v)
  | h+1, k, w => do
    let (a,v) ← field w
    walk h (fun p => k (.next p a)) v

private theorem walk_eq {m : Nat} (h : Nat) (k : Path h → Path m)
    (f : Merkle.Path h → Merkle.Path m) (w : Cursor)
    (agree : ∀ a, (k a).expand = f a.expand) :
    (walk h k w).map (fun (a,v) => ((fun _ : Unit => a.expand),v)) =
      Codec.Cursor.walk h f w := by
  induction h generalizing w with
  | zero =>
    rw [walk,Codec.Cursor.walk,← field_eq]
    cases field w with
    | none => rfl
    | some v => obtain ⟨a,v⟩ := v; simp [agree,Path.expand]
  | succ h ih =>
    rw [walk,Codec.Cursor.walk,← field_eq]
    cases field w with
    | none => rfl
    | some v =>
      obtain ⟨a,v⟩ := v
      exact ih (fun p => k (.next p a)) (fun p => f (.next p a.bits)) v
        (fun p => agree (.next p a))

private def packet : Parse Packet := fun w => do
  let (pos,w) ← w.unary
  let (tree,w) ← w.unary
  let (h,w) ← w.unary
  let (i,w) ← Cursor.index h w
  let (p,w) ← walk h id w
  return (⟨⟨pos,h,tree,i⟩,p⟩,w)

private theorem packet_eq (w : Cursor) :
    (packet w).map (fun (a,v) => (a.expand,v)) = Cursor.packet w := by
  unfold packet Cursor.packet
  simp only [Option.bind_eq_bind,Option.map_bind,Function.comp_def]
  repeat' first | apply congrArg | funext ⟨_,_⟩
  simp only [Cursor.path,← walk_eq _ id id _ (fun _ => rfl)]
  generalize walk _ id _ = q
  cases q <;> rfl

private theorem collect_eq (n : Nat) (xs : List Packet) (w : Cursor) :
    (Codec.Cursor.collect packet n xs w).map (fun (ps,v) => (ps.map Packet.expand,v)) =
      Codec.Cursor.collect Cursor.packet n (xs.map Packet.expand) w := by
  induction n generalizing w xs with
  | zero => simp [Codec.Cursor.collect]
  | succ n ih =>
    rw [Codec.Cursor.collect,Codec.Cursor.collect,← packet_eq]
    cases packet w with
    | none => rfl
    | some a =>
      obtain ⟨a,v⟩ := a
      exact ih (a::xs) v

private theorem many_eq (w : Cursor) :
    (Cursor.many packet w).map (fun (ps,v) => (ps.map Packet.expand,v)) =
      Cursor.many Cursor.packet w := by
  unfold Cursor.many
  cases w.unary with
  | none => rfl
  | some a =>
    obtain ⟨n,v⟩ := a
    exact collect_eq n [] v

structure Message where
  commits : List Proof.Protocol.Commit
  packets : List Packet

def Message.expand (b : Message) : Codec.Bundle := ⟨b.commits,b.packets.map Packet.expand⟩

def decode (label : Bits) (bytes : ByteArray) : Option Message := do
  let (cs,u) ← Cursor.many (Cursor.commit label) ⟨bytes,0⟩
  let (ps,v) ← Cursor.many packet u
  if v.padded then return ⟨cs,ps⟩ else none

theorem decode_eq (label : Bits) (bytes : ByteArray) :
    (decode label bytes).map Message.expand = Codec.decode label bytes := by
  unfold decode Codec.decode Cursor.bundle
  cases Cursor.many (Cursor.commit label) ⟨bytes,0⟩ with
  | none => rfl
  | some a =>
    obtain ⟨cs,u⟩ := a
    simp only [Option.bind_eq_bind,Option.bind,← many_eq]
    cases Cursor.many packet u with
    | none => rfl
    | some b =>
      obtain ⟨ps,v⟩ := b
      cases h : v.padded <;> simp [h,Message.expand]

end Uxn.ZK.Transparent.Locate
