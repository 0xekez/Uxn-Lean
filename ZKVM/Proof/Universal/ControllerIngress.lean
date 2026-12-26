import ZKVM.Proof.FixedMachine.Local

/-! The byte stream for the trace transducer. A backwards pass adds
the last-argument flag to each byte, including the actual end marker.
The final two empty tokens serve the first EOF and the halt poll. -/
namespace Uxn.ZK.Proof.Universal.Controller.Capture
open Uxn.ZK.Proof.Stream Compiler
abbrev Item := Bool × Option UInt8

def packet := Register.bit.pair Register.token

def block (last : Bool) (bs : List UInt8) :=
  bs.map (fun b => (last,some b)) ++ [(last,none)]

def arguments : List String → List Item
  | [] => []
  | s::ss => block ss.isEmpty s.toUTF8.data.toList ++ arguments ss

def stdin (w : Stdin) := w.map (fun b => (false,some b)) ++ [(false,none),(false,none)]

def tape (ss : List String) (w : Stdin) := arguments ss ++ stdin w

private def tag (s : Bool × Bool) : Option UInt8 → (Bool × Bool) × List Item
  | none => ((true,!s.1),[(!s.1,none)])
  | some b => (s,[(s.2,some b)])

private theorem tag_bytes (s : Bool × Bool) (bs : List UInt8) :
    walk tag s (bs.map some) = (s,bs.map (fun b => (s.2,some b))) := by
  induction bs <;> simp [walk,tag, *]

private theorem tag_args (ss : List String) :
    let v := walk tag (false,false) (Sources.events ss).reverse
    v.1.1 = !ss.isEmpty ∧ v.2 = (arguments ss).reverse := by
  induction ss with
  | nil => exact ⟨rfl,rfl⟩
  | cons s ss ih =>
    rw [Sources.events,List.flatMap_cons,List.reverse_append,walk.append]
    simp only [Sources.symbols,List.reverse_append,List.reverse_singleton,← List.map_reverse,
      List.cons_append,List.nil_append,walk,tag,tag_bytes]
    unfold Sources.events at ih
    simp [ih.1,ih.2,arguments,block]

private theorem reverse_frames {A : Type} (xs : List A) (put : A → Bits) :
    (xs.flatMap (fun a => (frame (put a)).reverse)).reverse = pack xs.reverse put := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.reverse_append,List.reverse_reverse,ih,List.reverse_cons]
    simp [pack]

variable {I : Type} {e : Source I} {n : I → Nat} {x : I → PublicInput} {w : I → Stdin}

theorem arg_input (hdr : Sources.Header e n x) :
    Stream.Produces e (fun i => pack (arguments (x i).args) packet.put) := by
  let raw := fun i => Sources.events (x i).args
  have back : Stream.Produces e (fun i => pack (raw i).reverse Register.token.put) :=
    (Register.token.flat (xs := raw) hdr.arguments
      (fun a => (frame (Register.token.put a)).reverse)).reverse.congr fun _ => reverse_frames ..
  let state := Register.bit.pair Register.bit
  have labels := walking (xs := fun i => (raw i).reverse) (s := fun _ => (false,false))
    state Register.token tag (fun a => (frame (packet.put a)).reverse)
    (Stream.Produces.const _ _) back
  refine labels.first.reverse.congr fun i => ?_
  rw [reverse_frames,(tag_args (x i).args).2,List.reverse_reverse]

theorem input (hdr : Sources.Header e n x)
    (bytes : Stream.Produces e (fun i => Code.bits (w i))) :
    Stream.Produces e (fun i => pack (tape (x i).args (w i)) packet.put) := by
  have v := Sources.Parse.bytes.read (x := w) bytes
  have b := Register.byte.flat (xs := w) v (fun a => frame (packet.put (false,some a)))
  have stops := Stream.Produces.const e (pack [(false,none),(false,none)] packet.put)
  refine ((arg_input hdr).append (b.append stops)).congr fun i => ?_
  simp only [tape,stdin,pack,List.flatMap_append,List.flatMap_map]

end Uxn.ZK.Proof.Universal.Controller.Capture
