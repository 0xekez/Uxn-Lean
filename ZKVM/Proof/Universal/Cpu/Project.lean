import ZKVM.Proof.Universal.Cpu.Projected

/-! Route one of the legal opcode templates into each physical packet.
Each output wire gets one quadratic equality, independent of the number
of templates. -/
namespace Uxn.ZK.Proof.Universal.Cpu
open Air Polynomial
variable {R : Type} [CommRing R] {d : Nat}

private theorem scalar_iff (x y : R) : Vanish [x-y] ↔ x = y := by
  simp [Vanish,sub_eq_zero]

private theorem scalar_degree {x y : R[X]} (hx : x.natDegree ≤ d+d) (hy : y.natDegree ≤ d+d) :
    Quadratic d [x-y] := fun _ hp => (List.mem_singleton.mp hp).symm ▸ degree_sub hx hy

namespace Slot

def project (w : Shape → R) (v : Shape → Slot R) : Slot R where
  active := blend w (fun s => (v s).active)
  addr := mix w (fun s => (v s).addr)
  old := mix w (fun s => (v s).old)
  new := mix w (fun s => (v s).new)

def checks (x y : Slot R) : List R :=
  [x.active - y.active] ++
  equal x.addr y.addr ++
  equal x.old y.old ++
  equal x.new y.new

theorem project_single (s : Shape) (v : Shape → Slot R) : project (Shape.single R s) v = v s := by
  simp only [project,blend_single,mix_single]

theorem checks_iff (x y : Slot R) : Vanish (checks x y) ↔ x = y := by
  cases x; cases y
  simp only [checks,vanish_append,equal_iff,scalar_iff,mk.injEq,and_assoc]

theorem checks_count (x y : Slot R) : (checks x y).length = 34 := by
  simp [checks,equal]

theorem project_degree {w : Shape → R[X]} {v : Shape → Slot R[X]}
    (hw : ∀ s, (w s).natDegree ≤ d) (hv : ∀ s, (v s).Small d) :
    (project w v).Small (d+d) :=
  ⟨blend_degree (v := fun s => (v s).active) hw (fun s => (hv s).active),
   mix_degree (v := fun s => (v s).addr) hw (fun s => (hv s).addr),
   mix_degree (v := fun s => (v s).old) hw (fun s => (hv s).old),
   mix_degree (v := fun s => (v s).new) hw (fun s => (hv s).new)⟩

theorem checks_degree {x y : Slot R[X]} (hx : x.Small (d+d)) (hy : y.Small (d+d)) :
    Quadratic d (checks x y) := by
  simp only [checks,quadratic_append,and_assoc]
  exact ⟨scalar_degree hx.active hy.active,
    equal_degree hx.addr hy.addr,
    equal_degree hx.old hy.old,
    equal_degree hx.new hy.new⟩

theorem eval_project (t : R) (w : Shape → R[X]) (v : Shape → Slot R[X]) :
    (project w v).map (eval t) = project (eval t ∘ w) (fun s => (v s).map (eval t)) := by
  simp only [project,map,eval_blend,eval_mix]
  rfl

theorem eval_checks (t : R) (x y : Slot R[X]) :
    (checks x y).map (eval t) = checks (x.map (eval t)) (y.map (eval t)) := by
  simp only [checks,map,List.map_append,List.map_cons,List.map_nil,eval_sub,eval_equal]

end Slot

namespace Registers

def project (w : Shape → R) (v : Shape → Registers R) : Registers R where
  pc := mix w (fun s => (v s).pc)
  wsp := mix w (fun s => (v s).wsp)
  rsp := mix w (fun s => (v s).rsp)
  vector := mix w (fun s => (v s).vector)
  named := blend w (fun s => (v s).named)
  name := mix w (fun s => (v s).name)
  length := mix w (fun s => (v s).length)

def checks (x y : Registers R) : List R :=
  equal x.pc y.pc ++
  equal x.wsp y.wsp ++
  equal x.rsp y.rsp ++
  equal x.vector y.vector ++
  [x.named - y.named] ++
  equal x.name y.name ++
  equal x.length y.length

theorem project_single (s : Shape) (v : Shape → Registers R) : project (Shape.single R s) v = v s := by
  simp only [project,blend_single,mix_single]

theorem checks_iff (x y : Registers R) : Vanish (checks x y) ↔ x = y := by
  cases x; cases y
  simp only [checks,vanish_append,equal_iff,scalar_iff,mk.injEq,and_assoc]

theorem checks_count (x y : Registers R) : (checks x y).length = 81 := by
  simp [checks,equal]

theorem project_degree {w : Shape → R[X]} {v : Shape → Registers R[X]}
    (hw : ∀ s, (w s).natDegree ≤ d) (hv : ∀ s, (v s).Small d) :
    (project w v).Small (d+d) :=
  ⟨mix_degree (v := fun s => (v s).pc) hw (fun s => (hv s).pc),
   mix_degree (v := fun s => (v s).wsp) hw (fun s => (hv s).wsp),
   mix_degree (v := fun s => (v s).rsp) hw (fun s => (hv s).rsp),
   mix_degree (v := fun s => (v s).vector) hw (fun s => (hv s).vector),
   blend_degree (v := fun s => (v s).named) hw (fun s => (hv s).named),
   mix_degree (v := fun s => (v s).name) hw (fun s => (hv s).name),
   mix_degree (v := fun s => (v s).length) hw (fun s => (hv s).length)⟩

theorem checks_degree {x y : Registers R[X]} (hx : x.Small (d+d)) (hy : y.Small (d+d)) :
    Quadratic d (checks x y) := by
  simp only [checks,quadratic_append,and_assoc]
  exact ⟨equal_degree hx.pc hy.pc,
    equal_degree hx.wsp hy.wsp,
    equal_degree hx.rsp hy.rsp,
    equal_degree hx.vector hy.vector,
    scalar_degree hx.named hy.named,
    equal_degree hx.name hy.name,
    equal_degree hx.length hy.length⟩

theorem eval_project (t : R) (w : Shape → R[X]) (v : Shape → Registers R[X]) :
    (project w v).map (eval t) = project (eval t ∘ w) (fun s => (v s).map (eval t)) := by
  simp only [project,map,eval_blend,eval_mix]
  rfl

theorem eval_checks (t : R) (x y : Registers R[X]) :
    (checks x y).map (eval t) = checks (x.map (eval t)) (y.map (eval t)) := by
  simp only [checks,map,List.map_append,List.map_cons,List.map_nil,eval_sub,eval_equal]

end Registers

namespace Retirement

def project (w : Shape → R) (v : Shape → Retirement R) : Retirement R where
  state := Registers.project w (fun s => (v s).state)
  brk := blend w (fun s => (v s).brk)
  stdout := blend w (fun s => (v s).stdout)
  stderr := blend w (fun s => (v s).stderr)
  value := mix w (fun s => (v s).value)

def checks (x y : Retirement R) : List R :=
  Registers.checks x.state y.state ++
  [x.brk - y.brk] ++
  [x.stdout - y.stdout] ++
  [x.stderr - y.stderr] ++
  equal x.value y.value

theorem project_single (s : Shape) (v : Shape → Retirement R) : project (Shape.single R s) v = v s := by
  simp only [project,blend_single,mix_single,Registers.project_single]

theorem checks_iff (x y : Retirement R) : Vanish (checks x y) ↔ x = y := by
  cases x; cases y
  simp only [checks,vanish_append,equal_iff,scalar_iff,mk.injEq,Registers.checks_iff,and_assoc]

theorem checks_count (x y : Retirement R) : (checks x y).length = 92 := by
  simp [checks,equal,Registers.checks_count]

theorem project_degree {w : Shape → R[X]} {v : Shape → Retirement R[X]}
    (hw : ∀ s, (w s).natDegree ≤ d) (hv : ∀ s, (v s).Small d) :
    (project w v).Small (d+d) :=
  ⟨Registers.project_degree (v := fun s => (v s).state) hw (fun s => (hv s).state),
   blend_degree (v := fun s => (v s).brk) hw (fun s => (hv s).brk),
   blend_degree (v := fun s => (v s).stdout) hw (fun s => (hv s).stdout),
   blend_degree (v := fun s => (v s).stderr) hw (fun s => (hv s).stderr),
   mix_degree (v := fun s => (v s).value) hw (fun s => (hv s).value)⟩

theorem checks_degree {x y : Retirement R[X]} (hx : x.Small (d+d)) (hy : y.Small (d+d)) :
    Quadratic d (checks x y) := by
  simp only [checks,quadratic_append,and_assoc]
  exact ⟨Registers.checks_degree hx.state hy.state,
    scalar_degree hx.brk hy.brk,
    scalar_degree hx.stdout hy.stdout,
    scalar_degree hx.stderr hy.stderr,
    equal_degree hx.value hy.value⟩

theorem eval_project (t : R) (w : Shape → R[X]) (v : Shape → Retirement R[X]) :
    (project w v).map (eval t) = project (eval t ∘ w) (fun s => (v s).map (eval t)) := by
  simp only [project,map,eval_blend,eval_mix,Registers.eval_project]
  rfl

theorem eval_checks (t : R) (x y : Retirement R[X]) :
    (checks x y).map (eval t) = checks (x.map (eval t)) (y.map (eval t)) := by
  simp only [checks,map,List.map_append,List.map_cons,List.map_nil,eval_sub,eval_equal,Registers.eval_checks]

end Retirement

end Uxn.ZK.Proof.Universal.Cpu
