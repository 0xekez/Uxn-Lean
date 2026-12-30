import ZKVM.Proof.Universal.Processor.Uxn
import ZKVM.Proof.Universal.Fast
import ZKVM.Proof.Segmented.Gates.Boot

/-!
Evaluate each physical CPU row from a local table of wires and thirteen
memory slots. A routed instruction reads each selector many times. Use
a direct opcode index for each lookup. The equations are identical
even at non-Boolean points, on both prover and verifier paths.
-/
namespace Uxn.ZK.Proof.Segmented.Gates
open Universal Universal.Cpu Universal.Cpu.Air Universal.AdjacentAir Universal.Geometry
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

private def deviceIndex : Cpu.Device → Fin 7
  | .vector => 0
  | .stdout => 1
  | .stderr => 2
  | .name => 3
  | .length => 4
  | .read => 5
  | .plain => 6

private def mode (short : Bool) (j : Fin 40) : Fin 85 :=
  ⟨(if short then 45 else 5) + j.val, by split <;> omega⟩

/-- The instruction table has five fixed shapes, then forty per operand width.
The ordinary opcode is already numbered 1 through 31. -/
private def ordinal : Cpu.Shape → Fin 85
  | .brk => 0
  | .jci false => 1
  | .jci true => 2
  | .jmi => 3
  | .jsi => 4
  | .literal s => mode s 0
  | .jcnTaken s => mode s 1
  | .ordinary op s => mode s ⟨1+(Cpu.Decode.code op).toNat, by
      have := (Cpu.Decode.code op).isLt
      omega⟩
  | .deo s d => mode s (Fin.natAdd 33 (deviceIndex d))

private theorem ordinal_eq (s : Cpu.Shape) : ordinal s = Shape.index.symm s := by
  apply Shape.index.injective
  rw [Equiv.apply_symm_apply]
  cases s with
  | ordinary op short => cases short <;> cases op <;> rfl
  | deo short d => cases short <;> cases d <;> rfl
  | jci b | jcnTaken b | literal b => cases b <;> rfl
  | _ => rfl

variable {R : Type}

/-- Follow the same physical offsets as `Body.compact` and `Select.layout`.
The selector flags follow the row, decode tree and byte tests. -/
private def indexed (v : Vector R 1605) (s : Shape) : R :=
  v.get (Fin.castAdd 157 (Fin.natAdd 615
    (Fin.castAdd 552 (Fin.natAdd 76 (Fin.natAdd 120 (ordinal s))))))

private theorem indexed_eq [Zero R] (v : Vector R 1605) :
    indexed v = (Body.read v.get).aux.select.enabled := by
  funext s
  rw [indexed, ordinal_eq]
  rfl

private theorem table_eq {m : Nat} (p : Lane R m) :
    (Vector.ofFn p).get = p := by
  funext i
  exact Vector.getElem_ofFn i.isLt

private def read [Zero R] (p : Lane R 1605) : Body R :=
  let v := Vector.ofFn p
  let b := Body.read v.get
  {b with row.slots := (Vector.ofFn b.row.slots).get, aux.select.enabled := indexed v}

private theorem read_eq [Zero R] (p : Lane R 1605) : read p = Body.read p := by
  simp only [read, indexed_eq, table_eq]

private def routed {K : Type} [Field K] {k : Nat} (d : Nat) (body : Port K k 1605)
    (product : Port K k 32) : Block K k d 2 where
  run _ p := (read (body.run p)).portResiduals (product.run p)
  count := 1925
  bounded x r := by rw [read_eq]; exact (Body.routed d body product).bounded x r
  degree p low := by simp only [read_eq]; exact (Body.routed d body product).degree p low

private theorem routed_eq {K : Type} [Field K] {k : Nat} (d : Nat) (body : Port K k 1605)
    (product : Port K k 32) : routed d body product = Body.routed d body product := by
  unfold routed
  simp only [read_eq]
  rfl

private def kernel (c h : Nat) : Slots.Kernel c h PageUnit.width 1701 :=
  let m := Slots.Product.kernel (Repeated.multiplier.map PageUnit.cpuCols) c h
  let main := Port.pick (K := Scalar c h) (PageUnit.cpuCols ∘ Repeated.primary)
  { step := m.step.append (routed (budget h) main (Port.pick (PageUnit.cpuCols ∘ Repeated.z)))
    entry := m.entry
    exit := m.exit
    input := m.input.append main
    output := m.output.append main }

private theorem kernel_eq (c h : Nat) :
    kernel c h = Repeated.kernelAt PageUnit.cpuCols c h := by
  simp only [kernel, routed_eq]
  rfl

private def page (c h : Nat) :=
  PageUnit.join (kernel c h)
    (SlotRouter.kernel PageUnit.row.slots PageUnit.ctrl PageUnit.aux PageUnit.slot c h)

private theorem page_eq (c h : Nat) : page c h = PageUnit.kernel c h := by
  rw [page, kernel_eq]
  rfl

open Universal.Controller

section
variable {K : Type} [Field K] {k d : Nat}
variable (w : HostCols (Fin k) d) (cpu : Cpu.Row (Fin k)) (ctrl : SlotRouter.Signals (Fin k))
    (empty : Bool) (exit : UInt32)

/-- Evaluate affine host equations at the row directly. All seventeen arms
compare their destination to the same flattened output link. -/
private def host (r : Lane K k) :=
  let a := w.map r
  let b := cpu.map r
  let c := ctrl.map r
  let ctx := a.context b c
  let link := Vector.ofFn (Link.layout.symm a.out.next)
  a.checks b c ++ Guard.test a.weights fun i =>
    let arm := arms.get i
    let dst := ctx.destination empty arm
    ctx.requirements exit arm ++ (Controller.equal link.get (Link.layout.symm dst.next) ++
      Controller.equal a.out.write dst.write ++ [a.out.query - dst.query])

private theorem host_eq (n : Nat) (x : K) (r : Lane K k) :
    host w cpu ctrl empty exit r = (HostCols.block w cpu ctrl empty exit n).run x r := by
  simp only [host, table_eq, HostCols.block, Block.append, HostCols.arithmetic, Guard.block,
    Guard.run, HostCols.map_forms]
  rfl

private def prepared (n : Nat) : Block K k n 2 where
  run _ := host w cpu ctrl empty exit
  count := (HostCols.block (K := K) w cpu ctrl empty exit n).count
  bounded x r := by
    rw [host_eq _ _ _ _ _ n x]
    exact (HostCols.block w cpu ctrl empty exit n).bounded x r
  degree p low := by
    obtain ⟨qs, deg, h⟩ := (HostCols.block w cpu ctrl empty exit n).degree p low
    exact ⟨qs, deg, fun t => (host_eq _ _ _ _ _ n t _).trans (h t)⟩

private theorem prepared_eq (n : Nat) :
    prepared (K := K) w cpu ctrl empty exit n = HostCols.block w cpu ctrl empty exit n := by
  have eq : (fun (_ : K) => host (K := K) w cpu ctrl empty exit) =
      (HostCols.block w cpu ctrl empty exit n).run := funext fun x => funext (host_eq _ _ _ _ _ n x)
  simp only [prepared, eq]

end

private def controller (c h : Nat) (x : PublicInput) (y : PublicOutput) :=
  {Grid.layout c h x y with
    body := (Grid.clock c h x (Grid.wires x).enabled).append
      (prepared (Grid.wires x) (PageUnit.row.map (Grid.first x)) (PageUnit.ctrl.map (Grid.first x))
        x.args.isEmpty y.exitCode (budget h))}

private theorem controller_eq (c h : Nat) (x : PublicInput) (y : PublicOutput) :
    controller c h x y = Grid.layout c h x y := by
  rw [controller, prepared_eq]
  rfl

private def core (c h : Nat) (x : PublicInput) (y : PublicOutput) :
    Peripherals.Core c h (Grid.width x) x :=
  {Grid.core c h x y with
    layout := ((page c h).air.rewire (Grid.first x)).append (controller c h x y).air}

private theorem core_eq (c h : Nat) (x : PublicInput) (y : PublicOutput) :
    core c h x y = Grid.core c h x y := by
  rw [core, page_eq, controller_eq]
  rfl

/-- The base and first eight auxiliary columns are consecutive. Take the
whole prefix without dispatching on which side of the join each read uses. -/
private def columns (k : Nat) (i : Fin (k+8)) : Fin (k+14) := ⟨i.val, by omega⟩

private theorem columns_eq (k : Nat) : columns k = Relay.old k := by
  funext i
  cases i using Fin.addCases <;> simp only [Relay.old, Fin.append_left, Fin.append_right] <;> rfl

section
open Relay Peripherals
variable {c h k u w : Nat} {x : PublicInput} {v : Core c h k x}

private def bundle (p : Routing v u w) (z : Scalar c h)
    (g : Relay.Gates c h (width h k+8)) : Relay.Gates c h (width h k+14) :=
  ((restrict g (fun i => decide (i.val = 0))).rewire (columns _)).append <|
  (check (pagePort p) z 8 9 true).append <|
  (check (hostPort p) z 10 11 false).append <|
  (check (mem c h k) z 12 13 false).append (scan (scans c h) (width h k)).air

private theorem bundle_eq (p : Routing v u w) (z : Scalar c h) (g : Relay.Gates c h (width h k+8)) :
    bundle p z g = Relay.bundle p z g := by
  rw [bundle, columns_eq]
  rfl

end

variable (n : Nat) (x : PublicInput) (y : PublicOutput)

private def constraints (cached : Bool) (z : Scalar (uxn.cap n x y) (Limits.depth n x)) :=
  let c := uxn.cap n x y
  let h := Limits.depth n x
  bundle (Relay.route c h x y) z
    (if cached then Boot.peripherals (core c h x y) y z
     else Peripherals.layout (core c h x y) y z)

private theorem accelerated_constraints :
    constraints n x y true = (uxn.accelerated n x y).gates := by
  funext z
  simp only [constraints, bundle_eq, core_eq, if_true, Boot.peripherals_eq]
  rfl

private theorem sparse_constraints :
    constraints n x y false = (uxn.circuit n x y).gates := by
  funext z
  simp only [constraints, bundle_eq, core_eq, Bool.false_eq_true, if_false]
  rfl

private def optimize {n c h k s : Nat} (v : Circuit n c h k 14 s)
    (g : Scalar c h → Air (grid c v.slots) (Fin (k+14))) (eq : g = v.gates) :
    Circuit n c h k 14 s :=
  {v with
    gates := g
    localRight := by rw [eq]; exact v.localRight
    size := by rw [eq]; exact v.size}

private theorem optimize_eq {n c h k s : Nat} (v : Circuit n c h k 14 s)
    (g : Scalar c h → Air (grid c v.slots) (Fin (k+14))) (eq : g = v.gates) :
    optimize v g eq = v := by
  subst g
  rfl

def circuit :=
  optimize (uxn.circuit n x y) (constraints n x y false) (sparse_constraints n x y)

theorem circuit_eq : circuit n x y = uxn.circuit n x y :=
  optimize_eq ..

end Uxn.ZK.Proof.Segmented.Gates
