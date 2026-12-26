import ZKVM.Proof.Universal.Producer.Peripherals.Scan
import ZKVM.Proof.Universal.Cpu.Exact
import ZKVM.Proof.FixedMachine.Codes
import ZKVM.Proof.SignalMachine.Pad

/-! The interpreter's bus fields have a fixed width. Only the timestamp
depends on the size of the trace. The stream uses the CPU's 34 slot bits
and a separate h-bit little-endian clock. -/
namespace Uxn.ZK.Proof.Universal.Producer.Peripherals
open Compute Uxn.ZK.Proof.Stream Geometry Arithmetic AdjacentAir Adjacent Cpu.Air
open Uxn.ZK.Proof.Domain (Known)

variable {I : Type} {u : Env I} {f : I → Proximity.Binary}

theorem unlift {n : I → Nat} (r : Ready u f) (num : Count u n)
    (b : (i : I) → Fin (n i) → Bool)
    (kb : Known u f (fun i => List.ofFn (fun j => liftBit ((b i) j)))) :
    Computes u (fun i => List.ofFn (b i)) := by
  refine Compute.ofFn num b ?_
  intro J z g j access idx
  have small := r.pull access
  refine (Value.equal ((kb.pull access).lookup small.width j idx) small.one).congr fun i => ?_
  cases h : b (g i) (j i) <;> simp [liftBit,h]

def rawSlot : Option Universal.Access → Cpu.Slot Bool
  | none => ⟨false,fun _ => false,fun _ => false,fun _ => false⟩
  | some a => ⟨true,fun j => a.addr.code.testBit j.val,
      fun j => a.old.getLsbD j.val,fun j => a.new.getLsbD j.val⟩

theorem liftSlot (R : Type) [Zero R] [One R] (a : Option Universal.Access) :
    (rawSlot a).map (liftBit (R := R)) = Cpu.Slot.encode R a := by
  cases a with
  | none => rfl
  | some a =>
    simp only [rawSlot,Cpu.Slot.map,Cpu.Slot.encode,Function.comp_def]
    congr 1
    funext j
    simp only [Cpu.Air.bits,BitVec.getLsbD_ofNat,j.isLt,decide_true,Bool.true_and]

def slotBits (a : Option Universal.Access) := Cpu.Slot.layout.symm (rawSlot a)

theorem mapSlot (R : Type) [Zero R] [One R] (a : Option Universal.Access) :
    liftBit ∘ slotBits a = Cpu.Slot.layout.symm (Cpu.Slot.encode R a) := by
  apply Cpu.Slot.layout.injective
  rw [Equiv.apply_symm_apply]
  change Cpu.Slot.read _ = _
  rw [Cpu.Slot.read_map,Cpu.Slot.read,slotBits,Equiv.apply_symm_apply,liftSlot]

def slotRegister : Register (Option Universal.Access) where
  put x := List.ofFn (slotBits x)
  width := 34
  short _ := List.length_ofFn.le
  inj := by
    intro x y eq
    have same : slotBits x = slotBits y := List.ofFn_injective eq
    apply Cpu.Slot.encode_injective (R := Proximity.Binary.base.K)
    apply Cpu.Slot.layout.symm.injective
    rw [← mapSlot,← mapSlot,same]

def accessRegister : Register Universal.Access where
  put x := slotRegister.put (some x)
  width := 34
  short _ := List.length_ofFn.le
  inj _ _ eq := Option.some.inj (slotRegister.inj eq)

theorem slotRead (r : Ready u f) {a : I → Option Universal.Access}
    (port : Known u f (fun i => List.ofFn (Cpu.Slot.layout.symm
      (Cpu.Slot.encode (f i).K (a i))))) :
    Computes u (fun i => slotRegister.put (a i)) := by
  refine unlift r (Count.const u 34) (fun i => slotBits (a i)) ?_
  simpa only [← mapSlot,Function.comp_def] using port

def entry (h : Nat) (p : Entry) : Bits :=
  Compiler.pair (accessRegister.put p.1) (digits h p.2)

@[simp] theorem entry_length (h : Nat) (p : Entry) : (entry h p).length = 69+h := by
  simp only [entry,Compiler.pair_length,digits_length,accessRegister,slotRegister,List.length_ofFn]

theorem asTable {e : Uxn.ZK.Proof.Stream.Source I} {h : I → Nat}
    (params : Params e u) (height : Count u h)
    {w : (i : I) → Fin (2^h i) → Bits}
    (small : ∃ t, Poly e.scale t ∧ ∀ i j, (w i j).length ≤ t i)
    (data : Stream.Produces e (fun i => records (List.ofFn (w i)))) :
    Batch.Table e (fun i x => w i (index x)) := by
  obtain ⟨t,b,le⟩ := small
  let state := fun i => digits (h i)
  let dst := fun i (j : Fin (2^h i)) => Compiler.frame (Compiler.pair (state i j.val) (w i j))
  have len : Fits e.toClock (fun i => 2^h i) := by
    refine data.fits.mono fun i => ?_
    simpa [records,Stream.pack] using (length_le_pack (List.ofFn (w i)) id)
  have go : Stream.Produces e (fun i => Compiler.pair (blocks (dst i)) (state i (2^h i))) := by
    refine Stream.Produces.pass params.data params.scale (params.get (Digits.zero height)) data len
      ⟨_,params.size height.bound,fun _ _ _ => (digits_length ..).le⟩
      ((b.map Sigma.fst).mono fun _ => le _ _) ?_
    intro J z g j _ prev data
    have old : Digits z (h ∘ g) (fun i => (j i).val) := prev
    exact (framed (prev.pair data)).pair old.succ
  refine ⟨params.counter height,⟨_,b,fun _ _ => le _ _⟩,go.first.congr fun i => ?_⟩
  simp only [blocks,Batch.encode,Batch.order,Stream.pack,List.flatMap_def,List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  change dst i j = Compiler.frame (Compiler.pair _ (w i (index (row _ j))))
  rw [index_row]
  rfl

end Uxn.ZK.Proof.Universal.Producer.Peripherals
