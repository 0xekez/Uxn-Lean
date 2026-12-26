import ZKVM.Proof.Universal.GateMachine.Packets

/-! Scalar evaluation of the auxiliary write and argument scans,
the sparse boot constraints and the memory/CPU coupling checks. -/
namespace Uxn.ZK.Proof.Universal.GateMachine
open Compute Arithmetic Geometry AdjacentAir
open Uxn.ZK.Proof.Domain (Known)
open Producer.Peripherals (Ports Cores)
variable {I : Type} {u : Env I} {n c h k : I → Nat}
    {x : I → PublicInput} {y : I → PublicOutput} {v : Cores c h k x}
    {j : (i : I) → Fin (h i+1)} {a t : (i : I) → Scalar (c i) (h i)}

theorem args (p : Site u c h j t) (ctx : Terms u n c h x y a) :
    Evaluated p (fun i => ArgumentSlots.layout (c i) (h i) (x i) (a i)) where
  body _ data := by
    have r := p.ready
    have atIdx (i : Fin 3) := data.lookup r.width (fun _ => i) (.const _ i.val)
    exact Known.singleton ((atIdx 2).sub (r.mul (atIdx 1) (ctx.alpha.sub (atIdx 0))))
  entry _ data := Known.singleton ((data.lookup p.ready.width (fun _ => 1)
    (.const _ 1)).sub p.ready.one)
  exit _ data := Known.singleton ((data.lookup p.ready.width (fun _ => 2)
    (.const _ 2)).sub ctx.arguments)
  input _ data := Vec.singleton (data.lookup p.ready.width (fun _ => 1) (.const _ 1))
  output _ data := Vec.singleton (data.lookup p.ready.width (fun _ => 2) (.const _ 2))

theorem writes (p : Site u c h j t) (ctx : Terms u n c h x y a)
    (cols : Count u k) (ports : Ports u v) :
    Evaluated p (fun i => Writes.layout (Writes.lift 2 (v i).writes)
      (Writes.appended (c i) (h i) (k i)) (a i) (y i).writes) where
  body r data := by
    have w := p.ready.width
    have events := ports.writes id _ (.id _) (Vec.left data w cols)
    have pair := Vec.right data w cols
    have prev := pair.lookup w (fun _ => 0) (.const _ 0)
    have cur := pair.lookup w (fun _ => 1) (.const _ 1)
    exact Known.singleton (cur.sub (Producer.Peripherals.advance p.ready ctx.alpha prev events))
  entry _ data := Known.singleton (((Vec.right data p.ready.width cols).lookup
    p.ready.width (fun _ => 0) (.const _ 0)).sub p.ready.one)
  exit _ data := by
    have last := (Vec.right data p.ready.width cols).lookup p.ready.width (fun _ => 1) (.const _ 1)
    have flag : Value u (Producer.F c h)
        (fun i => if (y i).writes.length ≤ 2^h i then 0 else 1) :=
      (Value.select ctx.short p.ready.zero p.ready.one).eq fun _ => by simp
    exact (Known.singleton (last.sub ctx.writes)).append (Known.singleton flag)
  input _ data := Vec.singleton ((Vec.right data p.ready.width cols).lookup
    p.ready.width (fun _ => 0) (.const _ 0))
  output _ data := Vec.singleton ((Vec.right data p.ready.width cols).lookup
    p.ready.width (fun _ => 1) (.const _ 1))

private theorem slot_read {R : Type} {d : Nat} (r : Fin (Memory.width d + 4) → R) :
    Cpu.Slot.layout.symm (Memory.cells r).slot =
      r ∘ Cpu.Slot.layout.symm (Memory.columns d).slot := by
  rw [← BootSlots.map_slot]
  rfl

theorem boot (p : Site u c h j t) (log : Count u (fun i => (x i).logSteps))
    (table : Known u (Producer.F c h) (BootValues c h x t)) :
    Evaluated p (fun i =>
      BootSlots.layout (c i) (h i) (x i) (Memory.columns (h i)).slot) where
  body r data := by
    have f := p.ready
    have slot := (cells f.width p.height data).slot
    have scaled := Vec.times slot f (f.one.sub (p.suffix (x := x) log))
    refine (Vec.minus scaled table f.width).eq ?_
    intro i
    simp only [BootSlots.layout,BootSlots.block,BootSlots.residuals_eq,slot_read,Function.comp_def]
  entry _ _ := Known.none _ _
  exit _ _ := Known.none _ _
  input _ _ := Vec.empty _ _ _
  output _ _ := Vec.empty _ _ _

theorem memWidth (ht : Count u h) : Count u (fun i => Memory.width (h i)) :=
  ((Count.const _ 178).add ((Count.const _ 4).mul ht)).congr
    fun _ => congrArg unary (Memory.width_eq _).symm

theorem bridge (p : Site u c h j t) (ctx : Terms u n c h x y a)
    (cols : Count u k) (ports : Ports u v) :
    Evaluated p (fun i => Peripherals.bridge (v i)) where
  body r data := by
    have f := p.ready
    have core := Vec.left data f.width cols
    have rest := Vec.right data f.width cols
    have src := ports.slot id _ (.id _) core
    have dst := Vec.pick rest f.width (.const _ 34)
      (fun i z => Fin.castAdd 1 (Cpu.Slot.layout.symm (Memory.base _ (h i) id).slot z))
      (.const _ 0) (by
        intro i z
        rw [Nat.zero_add]
        change (Cpu.Slot.layout.symm (Cpu.Slot.layout _ : Cpu.Slot (Fin (Memory.width (h i)))) z).val = _
        rw [Equiv.symm_apply_apply]
        rfl)
    have copy := Vec.times (Vec.minus src dst f.width) f (p.suffix (x := x) ctx.log)
    have payload := ports.args id _ (.id _) core
    have flag := payload.lookup f.width (fun i => Fin.castAdd ((x i).logSteps+((x i).logSteps+(8+1))) (0 : Fin 1)) (.const _ 0)
    have actual := (Vec.right rest f.width (memWidth p.height)).lookup f.width
      (fun _ => 0) (.const _ 0)
    have wire := f.mul flag (actual.sub (Vec.dot payload f))
    refine (copy.append (Known.singleton wire)).eq ?_
    intro i
    simp only [Peripherals.bridge,Block.append,Peripherals.copy,ArgumentSlots.wire,
      Peripherals.memorySlot,BootSlots.map_slot,ArgumentSlots.lanes_map,Function.comp_def,id_eq]
    rfl
  entry _ _ := Known.singleton ((Value.select ctx.valid p.ready.zero p.ready.one).eq
    fun _ => by simp)
  exit _ _ := Known.none _ _
  input _ _ := Vec.empty _ _ _
  output _ _ := Vec.empty _ _ _

end Uxn.ZK.Proof.Universal.GateMachine
