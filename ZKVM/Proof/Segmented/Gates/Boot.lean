import ZKVM.Proof.Segmented.Rows
import ZKVM.Proof.Segmented.Coefficients.Index
import ZKVM.Proof.Universal.AdjacentAir.Peripherals.Fast

/-!
The public boot table uses one transform per nonzero wire, shared by
the three quotient cosets. Pack each inverse before joining workers.
The table lookup uses the packed field representation directly.
-/
namespace Uxn.ZK.Proof.Segmented.Gates.Boot
open Universal Universal.Geometry Universal.AdjacentAir
open Universal.AdjacentAir.BootSlots (atRow privateCol encode interpolate)
open Uxn.ZK.Proof.Additive (second third Table)
open Constraint (subspace outside)
open private Rows.vector Rows.vector_get from ZKVM.Proof.Segmented.Rows
open private Transform.linearTree Transform.linearTree_eq from ZKVM.Proof.Universal.Normalized
variable {c h k : Nat}

/-- The cache index is already the little-endian integer of the packed element. -/
private def key (t : Scalar c h) : Nat :=
  (show BitVec (FieldAt c h).width from t).toNat

private theorem key_eq (t : Scalar c h) : key t = BootSlots.key t :=
  congrArg BitVec.toNat ((FieldAt c h).encode.apply_symm_apply t).symm

/-- Generate the entire coset by additive shifts of the basis. -/
private def points (t : Scalar c h) : Vector (Scalar c h) (2^h) :=
  Rows.vector (Transform.linearTree t (subspace c 0 (h+1)).point)

private theorem points_get (t : Scalar c h) (n : Fin (2^h)) :
    (points t)[n.val] = atRow t n := by
  erw [points, Rows.vector_get, Transform.linearTree_eq _ _ (subspace c 0 (h+1)).add,
    Table.get_build]
  rfl

private abbrev Address (h : Nat) := Fin 3 × Fin (2^h)
private abbrev Index (h : Nat) := Std.TreeMap Nat (Address h)
private abbrev Wires := Vector (Option (Vector ByteArray 3)) 34

private structure Cache (h : Nat) where
  wires : Wires
  index : Index h

private def targets (c h : Nat) : Vector (Scalar c h) 3 :=
  #v[0, second c 0 (h+1), third c 0 (h+1)]

private def insert (c h : Nat) (m : Index h) (j : Fin 3) : Index h :=
  let ps := points ((targets c h).get j)
  (List.finRange (2^h)).foldl (fun acc i => acc.insert (key ps[i.val]) (j,i)) m

private def Valid (s : Scalar c h) (m : Index h) : Prop :=
  ∀ a, m[key s]? = some a → atRow ((targets c h).get a.1) a.2 = s

private theorem valid_insert (s : Scalar c h) (m : Index h) (j : Fin 3) (ok : Valid s m) :
    Valid s (insert c h m j) := by
  unfold insert
  generalize List.finRange (2^h) = ns
  induction ns generalizing m with
  | nil => exact ok
  | cons i rest ih =>
    rw [List.foldl_cons]
    apply ih
    intro a ha
    simp only [Std.TreeMap.getElem?_insert, compare_eq_iff_eq, points_get] at ha
    split at ha
    · rename_i eq
      cases Option.some.inj ha
      rw [key_eq, key_eq] at eq
      exact BootSlots.key_inj eq
    · exact ok a ha

/-- Each worker handles all three cosets for a wire. Its only persistent
output is three packed columns. Zero wires allocate no column data. -/
private def wires (c h : Nat) (xs : Array Access) : Wires :=
  let u := subspace c 0 (h+1)
  let src := Transform.normalizedPrepare u (outside c 0 (h+1))
  let dst := (targets c h).map (Transform.normalizedPrepare u)
  distribute 3 fun j =>
    if xs.all (fun a => decide (encode (Scalar c h) (some a) j = 0)) then none
    else
      let a := Transform.wordForward src (privateCol c h xs j)
      some (dst.map fun p => Packed.pack (w := (FieldAt c h).width) (d := h)
        (Transform.wordInverse 0 p a a))

private def read (c h : Nat) (v : Wires) (a : Address h) : BootSlots.Word c h :=
  let w := (FieldAt c h).width
  let off := Packed.offset w h a.2
  Vector.ofFn fun j => match v[j.val] with
    | none => 0
    | some b => Packed.load w off b[a.1.val]

private theorem read_eq (xs : Array Access) (size : xs.size ≤ 2^h) (a : Address h) :
    read c h (wires c h xs) a =
      Vector.ofFn (interpolate c h xs (atRow ((targets c h).get a.1) a.2)) := by
  apply Vector.ext
  intro j hj
  simp only [read, wires, distribute_eq, Vector.getElem_ofFn]
  split_ifs with hz
  · simp only [Array.all_eq_true, decide_eq_true_eq] at hz
    simp only [interpolate, BootSlots.weighted, hz, mul_zero, Finset.sum_const_zero]
  · have eq := congrArg (fun v : BootSlots.Word c h => v[j])
      (BootSlots.gather_eq xs size ((targets c h).get a.1) a.2)
    simp only [BootSlots.gather, BootSlots.columns, BootSlots.coefficients, Vector.getElem_ofFn] at eq
    simp only
    erw [Vector.getElem_map, Vector.getElem_map, Packed.load_pack]
    exact eq

private def prepare (c h : Nat) (xs : Array Access) : Option (Cache h) :=
  if xs.size ≤ 2^h then
    some ⟨wires c h xs, insert c h (insert c h (insert c h ∅ 0) 1) 2⟩
  else none

private def fetch (xs : Array Access) (m : Option (Cache h)) (t : Scalar c h) :
    BootSlots.Word c h :=
  match m.bind (fun v => v.index[key t]?.map (read c h v.wires)) with
  | some r => r
  | none => Vector.ofFn (BootSlots.weighted xs (BootSlots.weights c h xs.size t))

private theorem fetch_eq (xs : Array Access) (t : Scalar c h) :
    fetch xs (prepare c h xs) t = Vector.ofFn (interpolate c h xs t) := by
  unfold fetch prepare
  split_ifs with size
  · have ok := valid_insert t _ 2 (valid_insert t _ 1 (valid_insert t ∅ 0 (by
      intro a ha
      simp at ha)))
    simp only [Option.bind_some]
    cases eq : (insert c h (insert c h (insert c h ∅ 0) 1) 2)[key t]? with
    | none => rfl
    | some a =>
      simp only [Option.map_some, read_eq xs size, ok a eq]
  · rfl

open private BootSlots.highBasis from ZKVM.Proof.Universal.AdjacentAir.BootSlots.Region
open private BootSlots.replaceRun BootSlots.replaceRun_eq
  from ZKVM.Proof.Universal.AdjacentAir.BootSlots.Fast

@[noinline] private def evaluate (xs : Array Access) (m : Option (Cache h))
    (depth : Nat) (plan : Adjacent.PrefixPlan (Scalar c h)) (center : Scalar c h)
    (w : Cpu.Slot (Fin k)) (t : Scalar c h) (r : Cpu.Air.Lane (Scalar c h) k) :=
  let scale := 1 - plan.run depth (t-center)
  let expected := fetch xs m t
  let wires := Cpu.Slot.layout.symm w
  List.ofFn fun i => scale * r (wires i) - expected[i.val]

/-- Share the public interpolation cache and the suffix selector across all rows. -/
private def block (c h : Nat) (x : PublicInput) (w : Cpu.Slot (Fin k)) :
    Block (Scalar c h) k (budget h) 2 :=
  let xs := (boot x).toArray
  let depth := h-(x.logSteps+4)
  let basis := BootSlots.highBasis c h
  let run := evaluate xs (prepare c h xs) depth (Adjacent.PrefixPlan.prepare basis depth)
    (basis.point (fun _ => true) + outside c 0 (h+1)) w
  have same : run = BootSlots.residuals c h x w := by
    funext t r
    simp only [run, xs, evaluate, fetch_eq, Vector.getElem_ofFn, BootSlots.residuals_eq,
      Adjacent.PrefixPlan.run_eq _ _ _ _ le_rfl]
    rfl
  BootSlots.replaceRun (BootSlots.block c h x w) run same

private theorem block_eq (c h : Nat) (x : PublicInput) (w : Cpu.Slot (Fin k)) :
    block c h x w = BootSlots.block c h x w := by
  unfold block
  exact BootSlots.replaceRun_eq _ _ _

private def layout (c h : Nat) (x : PublicInput) (w : Cpu.Slot (Fin k)) : Layout c h k 0 :=
  {BootSlots.layout c h x w with body := block c h x w}

private theorem layout_eq (c h : Nat) (x : PublicInput) (w : Cpu.Slot (Fin k)) :
    layout c h x w = BootSlots.fastLayout c h x w := by
  rw [layout, block_eq, BootSlots.fastLayout_eq]
  rfl

open Peripherals
variable {x : PublicInput} (v : Core c h k x) (y : PublicOutput) (z : Scalar c h)

def peripherals : Air (grid c (Adjacent.slots h)) (Fin (width h k+8)) :=
  (v.layout.rewire (Fin.castAdd 8 ∘ coreWire h k)).append <|
  ((bridge v).air.rewire (Fin.castAdd 8)).append <|
  ((Memory.layout c h z).air.rewire (extend (memWire h k) memAux)).append <|
  ((layout c h x (Memory.columns h).slot).air.rewire (extend (memWire h k) memAux)).append <|
  ((ArgumentSlots.layout c h x z).air.rewire (extend (argWire h k) argAux)).append <|
  (Writes.layout (Writes.lift 2 v.writes) (Writes.appended c h k) z y.writes).air.rewire
    (extend (coreWire h k) writeAux)

theorem peripherals_eq : peripherals v y z = Peripherals.fastLayout v y z := by
  rw [peripherals, layout_eq]
  rfl

end Uxn.ZK.Proof.Segmented.Gates.Boot
