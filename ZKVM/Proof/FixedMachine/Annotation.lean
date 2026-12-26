import ZKVM.Proof.FixedMachine.Prefix

/-! Decode the timing and channel views independently. A payload
after the write marker is always data, even when it equals a marker. -/
namespace Uxn.ZK.Proof.Sources
open Compute Compiler Uxn.ZK.Proof.Stream
open Uxn.ZK.Interpreter (markTick markWrite Annotates timedReader timed_marked)
open private unpack unpack_marked from ZKVM.Proof.Global.Start

def decode (tick : Bits) (send : Host.Write → Bits) (payload : Bool) (w : Host.Write) :
    Bool × List Bool :=
  if payload then (false,send w)
  else if w = markTick then (false,tick) else (true,[])

theorem decode_correct {xs ws : List Host.Write} {n : Nat} (h : Annotates xs n ws) :
    (walk (decode [true] (fun _ => [])) false xs).2 = unary n ∧
    (walk (decode [] (fun w => frame (Code.writeBits w))) false xs).2 = marked ws := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | tick _ ih =>
    rw [unary_succ]
    exact ⟨congrArg (true :: ·) ih.1,ih.2⟩
  | @emit _ _ _ w _ ih =>
    exact ⟨ih.1,congrArg (frame (Code.writeBits w) ++ ·) ih.2⟩

variable {I : Type} {e : Source I} {n : I → Nat} {x : I → PublicInput}

theorem readMarks {xs : I → List Host.Write} (data : Stream.Produces e (fun i => marked (xs i)))
    (tick : Bits) (send : Host.Write → Bits) :
    Stream.Produces e (fun i => (walk (decode tick send) false (xs i)).2) := by
  have h := walking (e := e) Register.bit Register.write (s := fun _ => false) (xs := xs)
    (decode tick send) (fun b => [b]) (Stream.Produces.const e [false]) data
  refine h.first.congr fun i => ?_
  generalize (walk _ false (xs i)).2 = v
  induction v with
  | nil => rfl
  | cons _ _ ih => rw [List.flatMap_cons,ih]; rfl

def observed (x : PublicInput) (fit : x.rom.size ≤ 0xff00) :=
  timedReader.read ⟨x.rom,fit⟩ x.args

def spent (x : PublicInput) (fit : x.rom.size ≤ 0xff00) :=
  (unpack (observed x fit).2).1

def before (x : PublicInput) (fit : x.rom.size ≤ 0xff00) :=
  (unpack (observed x fit).2).2

theorem annotations (p : Header e n x) (fit : ∀ i, (x i).rom.size ≤ 0xff00) :
    Stream.Produces e (fun i => unary (spent (x i) (fit i))) ∧
    Circuits.Writes e (fun i => before (x i) (fit i)) ∧
    Stream.Produces e (fun i => Register.cursor.put (observed (x i) (fit i)).1) := by
  let xs := fun i => (observed (x i) (fit i)).2
  have a : Stream.Produces e (fun i => pair (marked (xs i))
      (Register.cursor.put (observed (x i) (fit i)).1)) := reader p timedReader fit
  have h (i : I) : Annotates (xs i) (spent (x i) (fit i)) (before (x i) (fit i)) := by
    obtain ⟨_,_,d⟩ := timed_marked ⟨(x i).rom,fit i⟩ (x i).args
    unfold spent before observed
    rwa [unpack_marked d]
  exact ⟨(readMarks (xs := xs) a.first [true] (fun _ => [])).congr
    (fun i => (decode_correct (h i)).1),
    (readMarks (xs := xs) a.first [] (fun w => frame (Code.writeBits w))).congr
    (fun i => (decode_correct (h i)).2),a.second⟩

end Uxn.ZK.Proof.Sources
