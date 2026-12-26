import ZKVM.Proof.Universal.Producer.Peripherals.Leftovers
import ZKVM.Proof.Universal.Producer.Peripherals.Order

/-! Inactive argument ports need not be zero, so only inspect their
active bit. Active ports are read exactly as committed. -/
namespace Uxn.ZK.Proof.Universal.Producer.Peripherals.Argument
open Compute Uxn.ZK.Proof.Stream Geometry Arithmetic AdjacentAir Adjacent Arguments
open PublicData (key)
open Uxn.ZK.Proof.Domain (Known)
open Uxn.ZK.Proof.Sources (Header)

def value (d : Nat) : Option Packet → Bits
  | none => []
  | some a => key d a

theorem value_length (d : Nat) (a : Option Packet) : (value d a).length ≤ 2*d+10 := by
  cases a <;> simp [value,key_len]

@[simp] theorem value_empty (d : Nat) (a : Option Packet) :
    (value d a).isEmpty = a.isNone := by
  cases a <;> simp [value,PublicData.key_eq]

theorem value_read (f : Proximity.Binary) (d : Nat) (a : Option Packet) :
    f.read (value d a) = ArgumentSlots.encode f d a := by
  cases a with
  | none =>
    apply f.encode.symm.injective
    simp [Proximity.Binary.read,ArgumentSlots.encode,value,zero_bits]
  | some a =>
    simp only [Proximity.Binary.read,ArgumentSlots.encode,ArgumentSlots.pack,value,key]
    apply congrArg f.encode
    funext j
    simp only [List.getElem?_ofFn,ArgumentSlots.extend]
    split <;> rfl

variable {I : Type} {e : Uxn.ZK.Proof.Stream.Source I} {u : Env I} {c h k n d : I → Nat}
    {x : I → PublicInput} {v : Cores c h k x} {s : Sources c h k}
    {rs : I → ArgumentSlots.Requests}

abbrev Reported (e : Uxn.ZK.Proof.Stream.Source I) (h d : I → Nat)
    (rs : I → ArgumentSlots.Requests) :=
  Batch.Table e (fun i (a : Geometry.Row (h i)) =>
    value (d i) ((rs i)[(index a).val]?.getD none))

theorem atRow {r : (i : I) → ArgumentSlots.PortBits (Scalar (c i) (h i)) (d i)}
    {p : I → Option Packet} (field : Ready u (F c h))
    (report : ∀ i, ArgumentSlots.Reports (r i) (p i))
    (data : Known u (F c h) (fun i => List.ofFn (ArgumentSlots.lanes.symm (r i)))) :
    Computes u (fun i => value (d i) (p i)) := by
  have flag : Value u (F c h) (fun i => (r i).active) :=
    (data.lookup field.width (fun i => Fin.castAdd (d i+(d i+(8+1))) (0 : Fin 1))
      (Count.const u 0)).eq (fun i => Fin.append_left (fun _ : Fin 1 => (r i).active)
        (Fin.append (r i).index (Fin.append (r i).offset (Fin.append (r i).value
          (fun _ : Fin 1 => (r i).final)))) 0)
  have active : Bit u (fun i => (p i).isSome) := by
    refine (Value.equal flag field.one).congr fun i => ?_
    have ok := report i
    cases eq : p i with
    | none =>
      rw [eq,ArgumentSlots.Reports] at ok
      simp [ok,eq]
    | some a =>
      rw [eq,ArgumentSlots.Reports] at ok
      simp [ok.2,eq,ArgumentSlots.port]
  apply active.cases
  · let yes := fun i => (p i).isSome = true
    let packet := fun i : Subtype yes => (p i.val).get i.property
    have eq (i : Subtype yes) : p i.val = some (packet i) := (Option.some_get i.property).symm
    have wires (i : Subtype yes) :
        ArgumentSlots.lanes.symm (r i.val) =
        Cpu.Air.liftBit ∘ ArgumentSlots.lanes.symm (ArgumentSlots.raw (d i.val) (packet i)) := by
      have ok := report i.val
      rw [eq,ArgumentSlots.Reports] at ok
      rw [ok.2,ArgumentSlots.port_eq,ArgumentSlots.lanes_map]
    have l := Compute.Access.map u (fun i : Subtype yes => i.val)
    have small := (data.pull l).eq (fun i => congrArg List.ofFn (wires i))
    have width : Count (u.on yes) (fun i => ArgumentSlots.width (d i.val)) :=
      small.count.congr fun _ => by simp
    refine (unlift (field.pull l) width
      (fun i => ArgumentSlots.lanes.symm (ArgumentSlots.raw (d i.val) (packet i))) small).congr ?_
    intro i
    rw [eq]
    rfl
  · refine (Computes.const _ []).congr ?_
    intro i
    have off : p i.val = none := by simpa using i.property
    rw [off]
    rfl

theorem requests (d : Grid e u c h) (cols : Count u k) (inp : Input e u v s)
    (report : ∀ i j, ArgumentSlots.Reports ((v i).args.map (read (s i).rows j))
      ((s i).requests[j.val]?.getD none)) :
    Reported e h (fun i => (x i).logSteps) (fun i => (s i).requests) := by
  refine Batch.Table.map inp.rows d.params ?_
  intro J a g r access _ data
  have rowPort := inp.ports.args g (fun i => read (s (g i)).rows (index (r i))) access
    ((Batch.known (cols.pull access) data).eq (fun i =>
      congrArg (fun a => List.ofFn (fun t => (s (g i)).rows t a)) (row_index (r i)).symm))
  exact atRow (h := h ∘ g) (c := c ∘ g) (d := fun i => (x (g i)).logSteps)
    (d.ready.pull access) (fun i => report (g i) (index (r i))) rowPort

theorem actual (head : Header e n x) (len : ∀ i, (rs i).length = 2^h i)
    (data : Reported e h (fun i => (x i).logSteps) rs) :
    Stream.Produces e (fun i => pack ((rs i).filterMap id) (key (x i).logSteps)) := by
  let d := fun i => (x i).logSteps
  let src := fun i (j : Fin (2^h i)) => value (d i) ((rs i)[j.val]?.getD none)
  have bits : Stream.Produces e (fun i => pack (rs i) (value (d i))) := by
    refine (asStream (w := src) data).congr fun i => ?_
    have eq := Memory.load_ok none (len i)
    have rows : List.ofFn (src i) = (rs i).map (value (d i)) := by
      conv_rhs => rw [← eq,List.map_ofFn]
      simp only [src,Function.comp_def,Memory.load,List.getElem?_toArray]
    rw [rows]
    simp only [records,pack,List.flatMap_map]
  let send := fun i (a : Option Packet) =>
    if a.isNone then [] else Compiler.frame (value (d i) a)
  have go := Stream.Produces.emit (g := send) (Params.empty e) bits
    ⟨_,((Poly.const 2).mul head.log.poly).add (Poly.const 10),fun _ _ _ => value_length ..⟩
    (by
      intro J z g a _ _ data
      simp only [send]
      exact (data.empty.ite (Computes.const _ []) (framed data)).congr fun _ => by simp)
  refine go.congr fun i => ?_
  generalize rs i = xs
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.flatMap_cons,ih]
    cases a <;> simp [send,pack,d,value]

end Uxn.ZK.Proof.Universal.Producer.Peripherals.Argument
