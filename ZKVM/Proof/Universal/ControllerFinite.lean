import ZKVM.Proof.Universal.ControllerTape
import ZKVM.Proof.Universal.ControllerIngress
import ZKVM.Proof.Universal.ControllerBurst

/-! The finite control never stores argument addresses. At a poll it
reads the next marked byte. The arithmetic pass reconstructs both
cursors in the AIR witness. -/
namespace Uxn.ZK.Proof.Universal.Controller.Capture
open Console Compact Cpu.PageUnit Proximity

abbrev Tag := Option (Option (Option (Byte × Byte)) × Option Bool)

def kind : Resume → Option Bool
  | .arg .. => none
  | .stdin => some false
  | .done => some true

def resume : Option Bool → Resume
  | none => .arg 0 0
  | some false => .stdin
  | some true => .done

def tagOf : Console.Mode → Tag
  | .reset => none
  | .eval k => some (none,kind k)
  | .deliver b t k => some (some (some (b,t)),kind k)
  | .poll k => some (some none,kind k)

def mode : Tag → Console.Mode
  | none => .reset
  | some (none,k) => .eval (resume k)
  | some (some (some (b,t)),k) => .deliver b t (resume k)
  | some (some none,k) => .poll (resume k)

def erase (s : Console.State) : Console.State := ⟨s.regs,mode (tagOf s.mode)⟩

abbrev Control := Option (Interpreter.Frame × Bool × Bool × Bool × Tag)

def control : Register Control :=
  let bytes := Logic.Codec.word 8
  let tag := ((bytes.pair bytes).optional.optional.pair Logic.Codec.bit.optional).optional
  Register.encoded (Logic.Codec.frame.pair (Logic.Codec.bit.pair
    (Logic.Codec.bit.pair (Logic.Codec.bit.pair tag)))).optional

def pack (m : Store) (s : Console.State) (quiet eof skip : Bool) : Control :=
  some (Universal.frame s.regs m,quiet,eof,skip,tagOf s.mode)

def card (quiet en : Bool) (s : Console.State) (eof : Bool) (xs : List Access) (tok : Option UInt8)
    (b : Cell) :=
  let a := make s xs
  let arm := if en then choose s a b tok else .hold
  key a ++ register.put (model Binary.base 0 quiet en (some (s,eof)) a b arm)

def print (quiet : Bool) (s : Console.State) (eof : Bool) (xs : List Access) (tok : Option UInt8)
    (b : Cell) :=
  Compiler.pair (card quiet false s eof xs tok b) (card quiet true s eof xs tok b)

theorem erased_phase (s : Console.State) :
    Phase.encode Binary.base.K 0 (erase s).mode = Phase.encode Binary.base.K 0 s.mode := by
  have ok (k : Resume) : Work.encode Binary.base.K 0 (resume (kind k)) =
      Work.encode Binary.base.K 0 k := by
    cases k with
    | arg i j => exact congrArg₂ Work.argument (Compact.empty _ _) (Compact.empty _ _)
    | _ => rfl
  rcases s with ⟨r,_|k|⟨v,t,k⟩|k⟩
  · rfl
  · exact congrArg Phase.running (ok k)
  · exact congrArg (Phase.emit _ _) (ok k)
  · exact congrArg Phase.polling (ok k)

theorem erased_pointer (s : Console.State) (eof : Bool) : pointer (some (erase s,eof)) = (0,0) := by
  rcases s with ⟨r,_|k|⟨v,t,k⟩|k⟩
  · rfl
  all_goals cases k <;> rfl

theorem erased_link (s : Console.State) (eof : Bool) :
    Link.encode Binary.base.K 0 (some (erase s,eof)) = Link.encode Binary.base.K 0 (some (s,eof)) :=
  congrArg (Link.mk _ _) (erased_phase s)

theorem erased_model (quiet en : Bool) (s : Console.State) (eof : Bool) (a : Data)
    (b : Cell) (arm : Arm) :
    model Binary.base 0 quiet en (some (erase s,eof)) a b arm =
      model Binary.base 0 quiet en (some (s,eof)) a b arm := by
  have v : vector (some (erase s,eof)) = vector (some (s,eof)) := rfl
  have z (i j : Nat) : BitVec.ofNat 0 i = BitVec.ofNat 0 j :=
    Subsingleton.elim _ _
  have p := z (pointer (some (erase s,eof))).1 (pointer (some (s,eof))).1
  have q := z (pointer (some (erase s,eof))).2 (pointer (some (s,eof))).2
  simp only [model,HostCols.honest,HostCols.adviceFor,typed,v,p,q,erased_link]

theorem erased_card (quiet en : Bool) (s : Console.State) (eof : Bool) (xs : List Access)
    (tok : Option UInt8) (b : Cell) :
    card quiet en (erase s) eof xs tok b = card quiet en s eof xs tok b := by
  have a : make (erase s) xs = make s xs := by
    rcases s with ⟨r,_|k|⟨v,t,k⟩|k⟩ <;> rfl
  have c : choose (erase s) (make s xs) b tok = choose s (make s xs) b tok := by
    rcases s with ⟨r,_|k|⟨v,t,k⟩|⟨⟨_,_⟩|_|_⟩⟩ <;> rfl
  simp only [card,a,c,erased_model]

theorem emit (x : PublicInput) (s : Console.State) (eof : Bool) (xs : List Access)
    (tok : Option UInt8) (result : Console.Result) :
    print x.args.isEmpty (erase s) eof xs tok (cell x.args s tok) =
      pageWord x (some ⟨s,eof,⟨xs,tok⟩,result⟩) := by
  rw [print,erased_card,erased_card]
  rfl

end Uxn.ZK.Proof.Universal.Controller.Capture
