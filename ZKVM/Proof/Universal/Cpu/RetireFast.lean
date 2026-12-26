import ZKVM.Proof.Universal.Cpu.PacketFast

namespace Uxn.ZK.Proof.Universal.Cpu.Wires
open Air Groups Plan
variable {R : Type} [CommRing R]

def pushKey (p : Plan) := (p.pops,if p.cross then 0 else p.pushes)
def oppositeKey (p : Plan) := if p.cross then p.pushes else 0
def nameKey (p : Plan) := if p.setName then p.name else W.name

def printed : Print → Option B
  | .none => none
  | .stdout x | .stderr x => some x

def printsTo (stdout : Bool) : Print → Option Unit
  | .stdout _ => if stdout then some () else none
  | .stderr _ => if stdout then none else some ()
  | .none => none

structure RegisterTable where
  pc : Table W
  wsp : Table (Nat × Nat)
  rsp : Table Nat
  vector : Table W
  named : Table Bool
  name : Table W
  length : Table W

def registers : RegisterTable where
  pc := compile fun s => some (build s).pc
  wsp := compile fun s => some (pushKey (build s))
  rsp := compile fun s => some (oppositeKey (build s))
  vector := compile fun s => some (build s).vector
  named := compile fun s => some (build s).setName
  name := compile fun s => some (nameKey (build s))
  length := compile fun s => some (build s).length

structure ResultTable where
  brk : Table Unit
  stdout : Table Unit
  stderr : Table Unit
  value : Table B

def results : ResultTable where
  brk := compile fun s => if (build s).brk then some () else none
  stdout := compile fun s => printsTo true (build s).out
  stderr := compile fun s => printsTo false (build s).out
  value := compile fun s => printed (build s).out

def stateFast (q : Wires R) : Registers R :=
  let w := q.aux.select.enabled
  ⟨(Groups.prepare w registers.pc q.word).get,
    (Groups.prepare w registers.wsp (fun j => Stack.push q.aux.stack j.1 j.2)).get,
    (Groups.prepare w registers.rsp (Stack.opposite q.r q.aux.stack)).get,
    (Groups.prepare w registers.vector q.word).get,
    scalar w registers.named (fun b => if b then 1 else q.r.named),
    (Groups.prepare w registers.name q.word).get,(Groups.prepare w registers.length q.word).get⟩

def resultFast (q : Wires R) : Retirement R :=
  let w := q.aux.select.enabled
  ⟨q.stateFast,scalar w results.brk (fun _ => 1),scalar w results.stdout (fun _ => 1),
    scalar w results.stderr (fun _ => 1),(Groups.prepare w results.value q.byte).get⟩

private theorem after_state (q : Wires R) (p : Plan) : (q.after p).state = q.state p := by
  unfold after
  cases p.out <;> rfl

theorem state_eq (q : Wires R) : q.stateFast = Registers.project q.aux.select.enabled
    (fun s => (q.after (build s)).state) := by
  simp only [stateFast,registers,Registers.project,after_state]
  congr 1
  · exact lane_eq_mix _ _ _ _ (fun _ => rfl)
  · exact lane_eq_mix _ _ _ _ (fun _ => rfl)
  · exact lane_eq_mix _ _ _ _ (fun _ => rfl)
  · exact lane_eq_mix _ _ _ _ (fun _ => rfl)
  · exact scalar_eq_blend _ _ _ _ (fun _ => rfl)
  · apply lane_eq_mix
    intro s
    simp only [state,nameKey]
    cases (build s).setName <;> rfl
  · exact lane_eq_mix _ _ _ _ (fun _ => rfl)

theorem result_eq (q : Wires R) : q.resultFast = q.result := by
  simp only [resultFast,results,result,Retirement.project,state_eq]
  congr 1
  · apply scalar_eq_blend
    intro s
    simp only [after]
    cases (build s).out <;> cases (build s).brk <;> rfl
  · apply scalar_eq_blend
    intro s
    simp only [after]
    cases (build s).out <;> rfl
  · apply scalar_eq_blend
    intro s
    simp only [after]
    cases (build s).out <;> rfl
  · apply lane_eq_mix
    intro s
    simp only [after]
    cases (build s).out <;> rfl

def outputsFast (q : Wires R) (x : Row R) :=
  (List.finRange 13).flatMap (fun i => Slot.checks (x.slots i) (q.packetFast i)) ++
  Retirement.checks (orient q.ret x.final) q.resultFast

theorem outputs_eq (q : Wires R) (x : Row R) : q.outputsFast x = q.outputs x := by
  simp only [outputsFast,outputs,packet_eq,result_eq]

end Uxn.ZK.Proof.Universal.Cpu.Wires
