import Uxn.Uxn
import Lean.Elab.Tactic.Basic
import Lean.Meta.Transform

/-!
# Opcode specialization

Compute a separate implementation of each decoded instruction from
`Uxn.stepM`. Splitting the modes makes stack selection and the cursor
discipline static. Staging is outside the trust boundary. Each specialized
branch carries an equality checked by kernel conversion, and the public
equivalence theorem also covers the instruction fetch.
-/

namespace Uxn.ZK.Interpreter
namespace Specialize

private def fetch (i : Instruction) : StateM State Instruction :=
  fun s => (i, {s with pc := s.pc + 1})

open Lean Meta Elab Term in
local elab "instruction% " i:term : term => do
  let instr ← elabTerm i (some (mkConst ``Instruction))
  return (← getConstInfoDefn ``stepM).value.replace fun t =>
    if t.isConstOf ``fetchInstruction then some (mkApp (mkConst ``fetch) instr) else none

private def run (i : Instruction) (s : State) : Step :=
  ((instruction% i : StateM State Step).run s).1

private theorem run_eq (s : State) : run (Instruction.ofByte (s.mem.ram s.pc)) s = Uxn.step s := rfl

-- The unsigned primitives below have exactly the BitVec definitions
-- needed here. Re-express them so the compiler emits machine arithmetic.
open Lean Meta in
private def arithmetic (t : Expr) : MetaM TransformStep := do
  if t.isAppOfArity ``BitVec.setWidth 3 then
    let #[w, v, x] := t.getAppArgs | return .done t
    if ← isDefEq w v then return .done x
    if (← isDefEq w (mkNatLit 8)) && (← isDefEq v (mkNatLit 16)) then
      return .done (mkApp (mkConst ``UInt16.toBitVec)
        (mkApp (mkConst ``UInt8.toUInt16) (mkApp (mkConst ``UInt8.ofBitVec) x)))
    if (← isDefEq w (mkNatLit 16)) && (← isDefEq v (mkNatLit 8)) then
      return .done (mkApp (mkConst ``UInt8.toBitVec)
        (mkApp (mkConst ``UInt16.toUInt8) (mkApp (mkConst ``UInt16.ofBitVec) x)))
  let some op := t.getAppFn.constName? | return .done t
  -- Immediate 8-bit shifts assemble or split a word. A computed shift
  -- amount follows BitVec semantics, including shifts beyond the width.
  if op == ``HShiftLeft.hShiftLeft || op == ``HShiftRight.hShiftRight then
    let #[a, _, _, _, x, y] := t.getAppArgs | return .done t
    if (← isDefEq a (mkConst ``Word)) && (← isDefEq y (mkNatLit 8)) then
      return .done (mkApp (mkConst ``UInt16.toBitVec)
        (← mkAppM op #[mkApp (mkConst ``UInt16.ofBitVec) x, toExpr (8 : UInt16)]))
  if ![``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HAnd.hAnd, ``HOr.hOr,
        ``HXor.hXor].contains op then return .done t
  let #[a, _, _, _, x, y] := t.getAppArgs | return .done t
  for (ty, ctor, val) in [(``Byte, ``UInt8.ofBitVec, ``UInt8.toBitVec),
      (``Word, ``UInt16.ofBitVec, ``UInt16.toBitVec)] do
    if ← isDefEq a (mkConst ty) then
      return .done (mkApp (mkConst val) (← mkAppM op #[mkApp (mkConst ctor) x, mkApp (mkConst ctor) y]))
  return .done t

open Lean Meta in
private def specialize (t : Expr) : MetaM TransformStep := do
  if let .letE _ _ v b _ := t then return .visit (b.instantiate1 v)
  if t.isHeadBetaTarget then return .visit t.headBeta
  if t.isAppOfArity ``ite 5 && !t.getAppArgs[1]!.hasFVar then
    if let some e ← unfoldDefinition? t then return .visit (← whnfCore e)
  if let some e ← reduceProjOf? t (fun n => n.getRoot == `Uxn || n == ``Prod) then
    return .visit e
  if let some e ← reduceProj? t then return .visit e
  -- Normalizing conditional jumps exposes a recursor on the condition.
  -- Use its definitionally equal, compilable case analysis.
  if let .const ``Decidable.rec us := t.getAppFn then
    let args := t.getAppArgs
    if h : args.size ≥ 5 then
      return .visit (mkAppN (mkApp5 (mkConst ``Decidable.casesOn us)
        args[0] args[1] args[4] args[2] args[3]) (args.extract 5 args.size))
  return .continue

open Lean Meta Elab Tactic in
local elab "specialize_step" : tactic => withMainContext do
  let_expr Subtype ty pred := ← getMainTarget | throwError "expected a certified step"
  let_expr Eq _ _ rhs := pred.bindingBody! | throwError "expected a step equality"
  let body ← Meta.transform (m := MetaM) (← whnf rhs) specialize arithmetic
  closeMainGoalUsing `specialize_step fun _ _ => do
    return mkApp4 (mkConst ``Subtype.mk [1]) ty pred body (← mkEqRefl body)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private def specialized (i : Instruction) (s : State) : { v : Step // v = run i s } := by
  cases i with
  | normal op mode =>
    cases mode with
    | mk w k r => cases op <;> cases w <;> cases k <;> cases r <;> specialize_step
  | lit w r => cases w <;> cases r <;> specialize_step
  | _ => specialize_step

-- Cache the decoding of all 256 bytes. Fetch still reads RAM at each
-- instruction, so this also handles self-modifying programs.
@[noinline] private def decoder : Vector Instruction 256 :=
  Vector.ofFn fun i => Instruction.ofByte (BitVec.ofFin i)

private def decode (b : Byte) := decoder[b.toNat]'b.isLt

private theorem decode_eq (b : Byte) : decode b = Instruction.ofByte b := by
  simp [decode, decoder]

end Specialize

def fastStep (s : State) : Step :=
  (Specialize.specialized (Specialize.decode (s.mem.ram s.pc)) s).val

set_option maxRecDepth 4096 in
theorem fastStep_eq : fastStep = Uxn.step :=
  funext fun s => by
    rw [fastStep, Specialize.decode_eq]
    exact (Specialize.specialized _ s).property.trans (Specialize.run_eq s)

-- Simplify with fastStep_eq without expanding the 256 opcode cases.
attribute [irreducible] fastStep

end Uxn.ZK.Interpreter
