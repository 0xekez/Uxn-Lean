import ZKVM.Proof.Universal.Producer.Peripherals.Order
import ZKVM.Proof.FixedMachine.Prefix

/-! Assemble the scheduled slot stream. The CPU port contributes on
the final 16T rows only. The public prefix consists of actual boot
writes followed by inactive slots. -/
namespace Uxn.ZK.Proof.Universal.Producer.Peripherals
open Compute Uxn.ZK.Proof.Stream Geometry Arithmetic AdjacentAir Adjacent
open Uxn.ZK.Proof.Sources (Header)

variable {I : Type} {e : Uxn.ZK.Proof.Stream.Source I} {u : Env I} {c h k n : I → Nat}
    {x : I → PublicInput} {v : Cores c h k x} {s : Sources c h k}
    {rs : I → List Sample}

theorem active (height : Count u h) (log : Count u (fun i => (x i).logSteps))
    (j : (i : I) → Fin (2^h i)) (addr : Computes u (fun i => List.ofFn (row _ (j i)))) :
    Bit u (fun i => decide (Padding.base (x i) (h i) ≤ (j i).val)) := by
  let d := fun i => (x i).logSteps+4
  let cond := fun i (l : Fin (h i)) =>
    (!decide (l.val < h i - d i)) || row _ (j i) l.rev
  have check : Bit u (fun i => decide (∀ l, cond i l = true)) := by
    refine height.all cond ?_
    intro J z g l access idx
    have top := height.pull access
    have size := (height.sub (log.add (Count.const _ 4))).pull access
    have val := (addr.pull access).lookup (fun i => (l i).rev)
      ((top.sub idx).sub (Count.const _ 1))
    exact (idx.lt size).binary val (fun a b => (!a) || b)
  refine check.congr fun i => ?_
  have eq : Padding.base (x i) (h i) = 2^h i-2^d i := by
    rw [Padding.base,PublicInput.steps,show d i = (x i).logSteps+4 from rfl,
      Nat.pow_add,Nat.mul_comm (2^(x i).logSteps)]
  simp only [List.cons.injEq,and_true,eq]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq,← BootSlots.high]
  simp only [cond,Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,Match,Function.comp_apply]
  simp [imp_iff_not_or,Constraint.dim]

private def fromRom (r : Interpreter.Stream.Rom) (b : Bool) : PublicInput :=
  ⟨⟨r.val,if b then [""] else []⟩,0⟩

open private flag load romByte from ZKVM.Proof.Universal.Boot in
private theorem fromRom_eq (x : PublicInput) (fit : x.rom.size ≤ 0xff00) :
    boot (fromRom ⟨x.rom,fit⟩ (!x.args.isEmpty)) = boot x := by
  simp [boot,load,flag,romByte,fromRom]

theorem bootTable (d : Grid e u c h) (head : Header e n x)
    (rom : ∀ i, (x i).rom.size ≤ 0xff00) (height : ∀ i, bootClockBits (x i) ≤ h i) :
    Batch.Table e (fun i (a : Geometry.Row (h i)) =>
      slotRegister.put ((boot (x i))[(index a).val]?)) := by
  let encode := fun y => (boot y).map (fun b => slotRegister.put (some b))
  have data : Stream.Produces e (fun i => records (encode (x i))) := by
    let r := fun i => (⟨(x i).rom,rom i⟩ : Interpreter.Stream.Rom)
    have go := Register.rom.combine (e := e) Register.bit (x := r)
      (y := fun i => !(x i).args.isEmpty) head.rom head.hasArgs
      (fun rom b => records (encode (fromRom rom b)))
    refine go.congr fun i => ?_
    simp only [encode,r,fromRom_eq]
  have size (i : I) : (encode (x i)).length ≤ 2^h i := by
    rw [show (encode (x i)).length = (boot (x i)).length from List.length_map _]
    exact (BootSlots.boot_fits (height i)).trans (Nat.sub_le ..)
  have narrow : Narrow e.toClock (fun i => encode (x i)) (fun _ => id) := by
    refine ⟨_,Poly.const slotRegister.width,?_⟩
    intro i y mem
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
    exact slotRegister.short _
  have tab := Batch.Table.pad d.params d.height d.privateRows (Computes.const _ (slotRegister.put none))
    data size narrow
  refine tab.map d.params ?_
  intro J z g a _ _ bits
  refine bits.congr fun i => ?_
  have eq : Additive.Entropy.number (a i) = (index (a i)).val := by
    have b := congrArg Additive.Entropy.number (row_index (a i))
    exact b.symm.trans (Routing.number_bits (index (a i)).isLt)
  change (encode (x (g i)))[Additive.Entropy.number (a i)]?.getD (slotRegister.put none) = _
  rw [eq]
  simp only [encode,List.getElem?_map]
  cases (boot (x (g i)))[(index (a i)).val]? <;> rfl

theorem suffixSlot {c h k : Nat} {x : PublicInput} (v : AdjacentAir.Peripherals.Core c h k x)
    (height : bootClockBits x ≤ h) {r : List Sample} (fits : Padding.Fits x r)
    (m : Matrix c h k) (links : v.SuffixLinked m height r)
    (i : Fin (2^h)) (ge : Padding.base x h ≤ i.val) :
    v.slot.map (read m i) = Cpu.Slot.encode (Scalar c h) ((Memory.prepare h x r).slots i) := by
  let t := i.val - Padding.base x h
  let n : Fin x.steps := ⟨t/16,by
    have := Padding.capacity height
    unfold t; unfold Padding.base at ge ⊢
    omega⟩
  let j : Fin 16 := ⟨t%16,by omega⟩
  have same : i = BootSlots.index height n j := Fin.ext (by simp [BootSlots.index,n,t,j]; omega)
  rw [same,links]
  simp only [Memory.prepare,Memory.load,List.getElem?_toArray,BootSlots.index,
    Padding.scheduled_at height fits,Option.getD_some]

end Uxn.ZK.Proof.Universal.Producer.Peripherals
