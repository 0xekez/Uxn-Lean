import ZKVM.Proof.Serial.Bytes

/-! Stream the transcript prefix code directly to the receipt. Only
an unfinished byte crosses a field boundary. A long unary count is
written as a run of 0xff after the first partial byte. -/
namespace Uxn.ZK.Proof.Universal.EmitBytes
open Protocol RO.Merkle

private structure Writer where
  out : ByteArray
  pending : Bits

/-- Semantics of a partially written receipt, given any future bits. -/
private def emit (out : ByteArray) (s : Bits) : List UInt8 :=
  out.data.toList ++ Serial.pack ((s.length+7)/8) s

private def view (w : Writer) (rest : Bits) := emit w.out (w.pending ++ rest)

private theorem push (out : ByteArray) (p s : Bits) (len : p.length = 8) :
    emit (out.push (Serial.octet p)) s = emit out (p ++ s) := by
  have byte : Serial.octet (p ++ s) = Serial.octet p := by
    apply congrArg Logic.Codec.byte.decode
    funext i
    simp only [Serial.digits,List.getElem?_append_left (len.symm ▸ i.isLt : i.val < p.length)]
  unfold emit
  rw [ByteArray.data_push,Array.toList_push,List.append_assoc,List.length_append,len,
    show (8+s.length+7)/8 = (s.length+7)/8+1 by omega,Serial.pack,byte,
    show (p ++ s).drop 8 = s by rw [← len,List.drop_left]]
  rfl

@[inline] private def byte (a b c d e f g h : Bool) : UInt8 :=
  (2*(2*(2*(2*(2*(2*(2*(2*0+h.toNat)+g.toNat)+f.toNat)+e.toNat)+d.toNat)+c.toNat)+b.toNat)+a.toNat).toUInt8

private theorem byte_eq (a b c d e f g h : Bool) :
    byte a b c d e f g h = Serial.octet [a,b,c,d,e,f,g,h] := by
  apply UInt8.toNat_inj.mp
  exact Nat.mod_eq_of_lt (Additive.Entropy.number_lt (Serial.digits [a,b,c,d,e,f,g,h]))

private def aligned : ByteArray → Bits → Writer
  | out, a::b::c::d::e::f::g::h::s => aligned (out.push (byte a b c d e f g h)) s
  | out, s => ⟨out,s⟩

private theorem view_aligned (out : ByteArray) (s rest : Bits) :
    view (aligned out s) rest = emit out (s ++ rest) := by
  fun_induction aligned out s with
  | case1 out a b c d e f g h s ih =>
    rw [ih,byte_eq,push _ _ _ rfl]
    rfl
  | case2 => rfl

private def raw (w : Writer) (s : Bits) := aligned w.out (w.pending ++ s)

private theorem view_raw (w : Writer) (s rest : Bits) :
    view (raw w s) rest = view w (s ++ rest) := by
  rw [raw,view_aligned,List.append_assoc]; rfl

private def ones : Nat → ByteArray → ByteArray
  | 0, out => out
  | n+1, out => ones n (out.push 255)

private theorem emit_ones (n : Nat) (out : ByteArray) (s : Bits) :
    emit (ones n out) s = emit out (List.replicate (8*n) true ++ s) := by
  induction n generalizing out with
  | zero => simp [ones]
  | succ n ih =>
    rw [ones,ih,show (255 : UInt8) = Serial.octet (List.replicate 8 true) from rfl,
      push _ _ _ (by simp),show 8*(n+1) = 8+8*n by omega,
      List.replicate_add,List.append_assoc]

private def count (out : ByteArray) (n : Nat) : Writer :=
  aligned (ones (n/8) out) (Code.bits (n%8))

private theorem view_count (out : ByteArray) (n : Nat) (s : Bits) :
    view (count out n) s = emit out (Code.bits n ++ s) := by
  rw [count,view_aligned,emit_ones]
  change emit out (_ ++ ((List.replicate (n%8) true ++ [false]) ++ s)) =
    emit out ((List.replicate n true ++ [false]) ++ s)
  rw [← List.append_assoc,← List.append_assoc,List.replicate_append_replicate,
    Nat.div_add_mod]

private def unary (w : Writer) (n : Nat) : Writer :=
  let gap := 8-w.pending.length
  if w.pending.length ≤ 8 ∧ gap ≤ n then
    count (w.out.push (Serial.octet (w.pending ++ List.replicate gap true))) (n-gap)
  else raw w (Code.bits n)

private theorem view_unary (w : Writer) (n : Nat) (s : Bits) :
    view (unary w n) s = view w (Serial.Form.nat.put n ++ s) := by
  unfold unary
  dsimp only
  split
  · next le =>
    rw [view_count,push _ _ _ (by simp; omega)]
    change emit _ ((_ ++ _) ++ ((List.replicate _ true ++ [false]) ++ s)) =
      emit _ (_ ++ ((List.replicate n true ++ [false]) ++ s))
    rw [List.append_assoc,← List.append_assoc (List.replicate _ true),
      ← List.append_assoc (List.replicate _ true),List.replicate_append_replicate,
      Nat.add_sub_of_le le.2]
  · exact view_raw ..

private def data (w : Writer) (s : Bits) : Writer := raw (unary w s.length) s

private theorem view_data (w : Writer) (s rest : Bits) :
    view (data w s) rest = view w (Serial.Form.data.put s ++ rest) := by
  rw [data,view_raw,view_unary]
  exact congrArg (view w) (List.append_assoc (Code.bits s.length) s rest).symm

private def commit (label : Bits) (w : Writer) (c : Commit) : Writer :=
  data (data (unary w c.extra) (Serial.compact label c.data)) c.root

private theorem view_commit (label : Bits) (w : Writer) (c : Commit) (s : Bits) :
    view (commit label w c) s = view w ((Serial.commit label).put c ++ s) := by
  simp only [commit,view_data,view_unary,Serial.commit,List.append_assoc]

private def chunk (w : Writer) (s : Bits) : Writer :=
  let n := s.length
  raw (raw (unary w (n/256)) (Serial.Chunk.low n)) s

private theorem view_chunk (w : Writer) (s rest : Bits) :
    view (chunk w s) rest = view w (Serial.Form.chunk.put s ++ rest) := by
  simp only [chunk,view_raw,view_unary,Serial.Form.chunk,List.append_assoc]

private def path : {h : Nat} → Writer → Path h → Writer
  | _, w, .leaf x => chunk w x
  | _, w, .next p t => path (chunk w t) p

private theorem view_path {h : Nat} (w : Writer) (p : Path h) (s : Bits) :
    view (path w p) s = view w ((Serial.path h).put p ++ s) := by
  induction p generalizing w with
  | leaf x => exact view_chunk ..
  | next p t ih => rw [path,ih,view_chunk,Serial.path]; simp only [List.append_assoc]

private def packet (w : Writer) (p : Packet) : Writer :=
  let w := unary (unary (unary w p.position) p.tree) p.height
  path (raw w ((Serial.index p.height).put p.index)) p.path

private theorem view_packet (w : Writer) (p : Packet) (s : Bits) :
    view (packet w p) s = view w (Serial.packet.put p ++ s) := by
  simp only [packet,view_path,view_raw,view_unary,Serial.packet,List.append_assoc]

private def many {X : Type} (put : Writer → X → Writer) (w : Writer) (xs : List X) : Writer :=
  xs.foldl put (unary w xs.length)

private theorem view_many {X : Type} {put : Writer → X → Writer} {p : Serial.Form X}
    (ok : ∀ w x s, view (put w x) s = view w (p.put x ++ s))
    (w : Writer) (xs : List X) (s : Bits) :
    view (many put w xs) s = view w (p.many.put xs ++ s) := by
  have fold (v : Writer) :
      view (xs.foldl put v) s = view v (xs.flatMap p.put ++ s) := by
    induction xs generalizing v with
    | nil => rfl
    | cons x xs ih => rw [List.foldl_cons,ih,ok,List.flatMap_cons,List.append_assoc]
  rw [many,fold,view_unary]
  exact congrArg (view w) (List.append_assoc (Code.bits xs.length) (xs.flatMap p.put) s).symm

private def finish (w : Writer) :=
  w.out ++ ByteArray.mk (Serial.pack ((w.pending.length+7)/8) w.pending).toArray

def encode (label : Bits) (t : Transcript) : ByteArray :=
  let start : Writer := ⟨ByteArray.empty,[]⟩
  finish (many packet (many (commit label) start t.commits) t.packets)

@[csimp] theorem encode_fast : @Serial.encode = @encode := by
  have done (w : Writer) : (finish w).data.toList = view w [] := by
    simp only [finish,ByteArray.data_append,Array.toList_append,view,
      List.append_nil,emit]
  funext label t
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [encode,done,view_many view_packet,view_many (view_commit label),List.append_nil]
  simp only [Serial.encode,List.toList_toArray,view,emit,List.nil_append]
  rfl


end Uxn.ZK.Proof.Universal.EmitBytes
