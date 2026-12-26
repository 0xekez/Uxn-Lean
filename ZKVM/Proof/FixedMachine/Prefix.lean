import ZKVM.Proof.FixedMachine.Reader

/-! Execute the deterministic reader on the public input. Its output
is still the annotated sequence of ticks and writes at this stage. -/
namespace Uxn.ZK.Proof.Sources
open Compiler Compute Uxn.ZK.Proof.Stream
open Uxn.ZK.Interpreter (Cursor)
open Uxn.ZK.Interpreter.Stream (Rom Reader feed Emit)

def marked (ws : List Host.Write) := pack ws Code.writeBits

theorem marked_append (xs ys : List Host.Write) :
    marked (xs ++ ys) = marked xs ++ marked ys := List.flatMap_append

variable {I : Type} {e : Source I} {n : I → Nat} {x : I → PublicInput}

theorem Header.fits (p : Header e n x) :
    Flag e (fun i => decide ((x i).rom.size ≤ 0xff00)) := by
  refine (p.rom.short (Counter.const _ (9*0xff00+1))).congr ?_
  intro i
  simp only [array_size,List.cons.injEq,and_true]
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  omega

theorem Header.hasArgs (p : Header e n x) :
    Flag e (fun i => !(x i).args.isEmpty) := by
  refine (p.program.second.head (·.getD false)).congr ?_
  intro i
  simp only [argv,Code.listBits]
  cases (x i).args with
  | nil => rfl
  | cons s xs => rw [List.length_cons,Routine.nat_cons]; rfl

def initial (d : Reader Cursor) (x : PublicInput) (fit : x.rom.size ≤ 0xff00) :=
  d.boot ⟨x.rom,fit⟩ (!x.args.isEmpty)

theorem reader (p : Header e n x) (d : Reader Cursor) (fit : ∀ i, (x i).rom.size ≤ 0xff00) :
    Stream.Produces e (fun i =>
      let v := d.read ⟨(x i).rom,fit i⟩ (x i).args
      pair (marked v.2) (Register.cursor.put v.1)) := by
  let q := fun i => initial d (x i) (fit i)
  let st := Register.cursor.pair Register.bit
  let init := fun i => ((q i).1,false)
  let args := fun i => events (x i).args
  let body := fun i => walk (Pending.step d) (init i) (args i)
  let rom : I → Rom := fun i => ⟨(x i).rom,fit i⟩
  let flag := fun i => !(x i).args.isEmpty
  have r : Stream.Produces e (fun i => Register.rom.put (rom i)) := p.rom
  have b : Stream.Produces e (fun i => Register.bit.put (flag i)) := p.hasArgs
  have boot (f : Emit Cursor → Bits) : Stream.Produces e (fun i => f (q i)) :=
    Register.rom.combine (e := e) Register.bit (x := rom) (y := flag) r b (fun rom b => f (d.boot rom b))
  have data : Stream.Produces e (fun i => pair (marked (body i).2) (st.put (body i).1)) :=
    walking (e := e) st Register.token (s := init) (xs := args) (Pending.step d)
      (fun w => frame (Code.writeBits w)) (boot fun v => st.put (v.1,false)) p.arguments
  have last (f : Emit Cursor → Bits) :
      Stream.Produces e (fun i => f (Pending.clear d (body i).1 true)) :=
    st.compute (e := e) (x := fun i => (body i).1) data.second (fun v => f (Pending.clear d v true))
  refine (((boot fun v => marked v.2).append (data.first.append (last fun v => marked v.2))).pair
    (last fun v => Register.cursor.put v.1)).congr ?_
  intro i
  simp only [Reader.read,← Pending.correct,Pending.run,feed,marked_append]
  rfl

end Uxn.ZK.Proof.Sources
