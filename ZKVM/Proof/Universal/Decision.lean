import ZKVM.Proof.Universal.Outcome

namespace Uxn.ZK.Proof.Universal.Controller
open Cpu Cpu.Air Cpu.PageUnit Cpu.SlotRouter AdjacentAir

/-- Deterministic branch choice for the witness. If an interrupted
argument also ends with NUL, either separator case would be valid. -/
def choose (s : Console.State) (a : Data) (b : Console.Cell) (token : Option UInt8) : Arm :=
  match s.mode with
  | .reset =>
    if a.retire.brk then
      if a.retire.state.vector = 0 then .resetStop else .resetStart
    else .execute
  | .eval _ => if a.retire.brk then .resume else .execute
  | .deliver .. => if s.regs.vector = 0 then .bypass else .invoke
  | .poll (.arg ..) =>
    if a.status = 0 then
      if b.value = 0 then .separator false b.final else .argument
    else .separator true b.final
  | .poll .stdin =>
    if a.status = 0 then if token.isSome then .getByte else .endOfFile
    else .interrupted
  | .poll .done => .halt

def cell (args : List String) (s : Console.State) (token : Option UInt8) : Console.Cell :=
  match s.mode with
  | .poll (.arg i j) => Console.lookup args i j
  | _ => ⟨token.getD 0,false⟩

theorem demand_cell (args : List String) (s : Console.State) (token : Option UInt8) :
    demand s (cell args s token) = Console.query args s.mode := by
  rcases s with ⟨r,_|k|⟨v,t,k⟩|⟨⟨i,j⟩|_|_⟩⟩ <;> rfl

theorem chosen (args : List String) (s : Console.State) (a : Data)
    (exit : UInt32) (eof : Bool) (token : Option UInt8)
    (ok : Permitted exit eof token (effect args a s)) :
    let b := cell args s token
    let arm := choose s a b token
    Route exit a b eof s arm ∧
      after eof (arm.token b) (effect args a s) = after eof token (effect args a s) := by
  rcases s with ⟨r,_|k|⟨v,t,k⟩|⟨⟨i,j⟩|_|_⟩⟩
  · simp only [choose,effect,Console.reset]
    split_ifs <;> simp_all [Route,after]
  · simp only [choose,effect,Console.finish]
    split_ifs <;> simp_all [Route,after]
  · simp only [choose,effect,Console.deliver]
    split_ifs <;> simp_all [Route,after]
  · simp only [choose,effect,Console.poll]
    split_ifs <;> simp_all [Route,after]
  · by_cases h : a.status = 0
    · simp [effect,Console.poll,h,Permitted] at ok
      cases token <;> simp_all [choose,cell,Route,effect,Console.poll,Arm.token]
    · change a.status ≠ 0#8 at h
      simp [choose,h,Route,effect,Console.poll,after]
  · exact ⟨⟨rfl,ok⟩,rfl⟩

theorem reports_query {K : Type} [Field K] {d : Nat} {s : Console.State} {a : Data}
    {b : Console.Cell} {exit : UInt32} {eof : Bool} {arm : Arm}
    (ok : Route exit a b eof s arm) (empty : Bool) :
    ((typed K d true (some (s,eof)) a b).destination empty arm).query =
      liftBit (demand s b).isSome := by
  rcases s with ⟨r,_|k|⟨v,t,k⟩|⟨⟨i,j⟩|_|_⟩⟩ <;> cases arm <;>
    simp [Route] at ok <;> rfl

theorem advance {x : PublicInput} {s : Console.State} {a : Data}
    {exit : UInt32} {eof : Bool} {token : Option UInt8} {t : Console.Result}
    (hit : Bus.Matches (Console.action x.args s) a.events t) (ok : Permitted exit eof token t) :
    Advances x exit a (some (s,eof)) t.writes.head? (Console.query x.args s.mode)
      (after eof token t) := by
  cases t with
  | stop c =>
    change c = exit at ok
    subst c
    exact .stop hit
  | move u w =>
    have hw : w = w.head?.toList := writes_one (Console.bounds hit).2
    rw [hw] at hit
    exact .move hit
  | input => exact .input hit ok

end Uxn.ZK.Proof.Universal.Controller
