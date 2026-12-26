import ZKVM.Proof.Universal.KernelMachine

namespace Uxn.ZK.Proof.Universal.GateMachine
open Compute Arithmetic Geometry AdjacentAir Proximity
open Uxn.ZK.Proof.Domain (Known)

open Slots
variable {I : Type} {u : Env I} {c h : I → Nat} {k l m : Nat}
    {j : (i : I) → Fin (h i+1)} {t : (i : I) → Scalar (c i) (h i)}

open Cpu.Air
open Product
variable (p : Site u c h j t) (w : Product.Row (Fin k))

include p
theorem product_step (r : LocalRows c h k) (hr : Read u c h r) :
    Known u (Producer.F c h) (fun i => (Product.arithmetic w (c i) (h i)).run (t i) (r i)) := by
  apply (terms p.ready (w.map (wires p.ready hr)).residuals).eq
  intro i
  simp only [Product.arithmetic,Product.Row.residuals,List.map_append,List.map_ofFn,
    Cpu.Air.Add.hom_residuals,map_zero]
  simp only [Function.comp_def,map_sub,map_mul]
  rfl

theorem product_advance (r : LocalRows c h k) (hr : Read u c h r) :
    Read u c h (fun i => (Product.advancePort w (c i) (h i)).run (r i)) := by
  apply (lanes p.ready (w.map (wires p.ready hr)).advance).eq
  intro i
  rw [Product.Row.advance,Cpu.Air.Add.hom_output,map_zero]
  rfl

theorem product_select (r : LocalRows c h k) (hr : Read u c h r) (a : Fin 16) :
    Read u c h (fun i => (Product.select w (c i) (h i) a).run (r i)) := by
  have first : Read u c h (fun i => fun _ : Fin 1 => r i (w.shared.y a)) :=
    picks p hr (fun _ => w.shared.y a)
  have shift : Read u c h (fun i => Cpu.Air.Mul.pad a.val (r i ∘ w.stage.term)) := by
    apply (lanes p.ready (Cpu.Air.Mul.pad a.val (wires p.ready hr ∘ w.stage.term))).eq
    intro i
    rw [Cpu.Air.Mul.hom_pad]
    rfl
  exact append_ports first shift

theorem product : Staged p (fun i => Product.kernel w (c i) (h i)) where
  step r hr := (product_step p w r hr).append
    (mux p _ _ (product_select p w r hr)
      (picks p hr (Fin.append (fun _ : Fin 1 => w.bit) w.shifted)))
  input r hr := append_ports (picks p hr (Product.shared.symm w.shared)) (picks p hr w.acc)
  output r hr := append_ports (picks p hr (Product.shared.symm w.shared)) (product_advance p w r hr)
  entry r hr := picks p hr w.acc
  exit r hr := by
    apply (lanes p.ready (fun s => (w.map (wires p.ready hr)).advance s -
      wires p.ready hr (w.shared.product s))).eq
    intro i
    change List.ofFn _ = List.ofFn _
    apply congrArg List.ofFn
    funext a
    rw [Function.comp_apply,map_sub,Product.Row.advance]
    let z := w.map (wires p.ready hr)
    have q := Cpu.Air.Add.hom_output (atInput p.ready i) z.acc z.shifted 0 z.stage.carry
    simp only [Function.comp_def,map_zero] at q
    rw [congrFun q a]
    rfl

end Uxn.ZK.Proof.Universal.GateMachine
