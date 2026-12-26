import ZKVM.Proof.Universal.Cpu.Render

namespace Uxn.ZK.Proof.Universal.Cpu

def emit (r : Regs) (p x : Byte) (d : Device) : Code :=
  open Host in
  .write (.port p) x <| match d with
    | .vector => wordAt Port.Console.vector fun v => finish { r with vector := v }
    | .stdout => .done ⟨r,false,[.stdout (UInt8.ofBitVec x)]⟩
    | .stderr => .done ⟨r,false,[.stderr (UInt8.ofBitVec x)]⟩
    | .name => wordAt Port.File.name fun v =>
        .write (.port Port.File.success) 0
          (.write (.port (Port.File.success+1)) 0 (finish { r with name := some v }))
    | .length => wordAt Port.File.length fun v => finish { r with length := v }
    | .read => .write (.port Port.File.success) 0
        (.write (.port (Port.File.success+1)) 0 (finish r))
    | .plain => finish r

theorem deo_emit (r : Regs) (p x : Byte) : deo r p x = emit r p x (device p) := by
  unfold deo emit device
  split <;> try rfl
  split <;> try rfl
  all_goals rename_i h; split at h <;> contradiction

def flags : Instruction → Bool × Bool
  | .normal _ m => (m.ret,m.keep)
  | .lit _ r => (r,true)
  | .jsi | .jmi => (true,false)
  | _ => (false,false)

theorem fetched_flags (b : Byte) :
    flags (Instruction.ofByte b) = (b.getLsbD 6,b.getLsbD 7) := by
  rw [← (Decode.dispatch b).2]
  have h := (Decode.dispatch b).1
  generalize Decode.route b = r at h ⊢
  cases r with
  | ordinary => rfl
  | special i =>
    obtain ⟨_,rfl⟩ := h
    simp only [Decode.Route.instruction,Decode.escape,Decode.high,BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight,Nat.reduceAdd,show decide (2 < 3) = true by rfl,
      show decide (1 < 3) = true by rfl,show decide (0 < 3) = true by rfl,Bool.true_and]
    cases b.getLsbD 7 <;> cases b.getLsbD 6 <;> cases b.getLsbD 5 <;> rfl

theorem render_deo (r : Regs) (b : Window) (m : Mode) :
    (Input.mk r b m.ret m.keep).render (Plan.build (shape b (.normal .deo m))) =
      follow b (normal {r with pc := r.pc+1} .deo m) 1 := by
  rcases m with ⟨_|_,_|_,_|_⟩ <;>
    simp only [shape,normal,Plan.build,pop,pop8,pop16,stack,beginStack,pointer,setPtr,
      follow,deo_emit,Bool.false_eq_true,if_true,if_false,Nat.reduceAdd] <;>
    generalize device _ = d <;> cases d <;> rfl

end Uxn.ZK.Proof.Universal.Cpu
