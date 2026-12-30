import ZKVM.Transparent.RowBatch
import ZKVM.Transparent.Schedule
import ZKVM.Transparent.Mask
import ZKVM.Transparent.MaskColumns
import ZKVM.Transparent.Retain
import ZKVM.Transparent.Links
import ZKVM.Transparent.PageWitness

/-! Bounded caches for pairs of coefficients or just their private side.
The transcript, query count and private seed schedule do not depend
on which coefficients are retained. -/
namespace Uxn.ZK.Transparent.Tiles
open Proof.Universal
open Proof.Universal.Geometry
open Proof.Universal.Transform
open Proof.Universal.Streaming (Setup)
open Proof.Universal.Circuit (PrivateRows Witness materializeColumn)
open Proof.Segmented (Columns)
open private Proof.Segmented.Prove.store Proof.Segmented.Prove.store_eq
  Proof.Segmented.Prove.remaining from ZKVM.Proof.Segmented.Prove
open private Compact.execute Compact.finish from ZKVM.Transparent.Prover

variable {c h k l s n : Nat} (p : Setup c h) (t : PrivateRows c h k)
  (m : Fin k → Cells c h)

def regenerate : Columns c h k := Shifted.dense p t m

private theorem stored (x : Columns c h k)
    (hx : x.unpack = Streaming.coefficients p t m) :
    x = Proof.Segmented.Prove.store p t m := by
  have eq (a b : Columns c h k) (h : a.unpack = b.unpack) : a = b := by
    have idx (j : Fin k) := congrArg (fun v => Vector.get v j) h
    have same : a.get = b.get := by
      funext j
      exact (Columns.unpack_get a j).symm.trans ((idx j).trans (Columns.unpack_get b j))
    cases a; cases b
    exact congrArg Columns.mk same
  exact eq _ _ (hx.trans (Proof.Segmented.Prove.store_eq ..).symm)

theorem regenerate_eq :
    regenerate p t m = Proof.Segmented.Prove.store p t m := by
  apply stored
  rw [Columns.unpack,regenerate,Shifted.dense,Streaming.coefficients,Stripe.generate_eq]

theorem packed_eq :
    Columns.build p t m = Proof.Segmented.Prove.store p t m :=
  stored _ _ _ _ (Columns.unpack_build ..)

/-- The two arrays use a fast flat cache up to 3 GiB of raw payload,
then one packed byte array per column half up to 5 GiB. Round each
scalar up to whole 64-bit lanes before comparing to the cache budget. -/
def payload (c h k : Nat) := 2*k*2^h*(8*(((FieldAt c h).width+63)/64))

def keep (c h k : Nat) := decide (payload c h k ≤ 5*2^30)

def columns : Columns c h k :=
  if keep c h k then
    if payload c h k ≤ 3*2^30 then Proof.Segmented.Prove.store p t m
    else Columns.build p t m
  else regenerate p t m

theorem columns_eq : columns p t m = Proof.Segmented.Prove.store p t m := by
  simp [columns,regenerate_eq,packed_eq]

def zeroRows (x : Columns c h k) (read : Panels.Reader c h k) :=
  if keep c h k then Panels.view p x.get 0 else read

theorem zeroRows_eq (base : p = Proof.Segmented.Plan.base c h) :
    zeroRows p (columns p t m) (Panels.fromCells m) =
      Panels.view p (columns p t m).get 0 := by
  simp only [zeroRows,columns_eq,← regenerate_eq]
  split
  · rfl
  subst p
  unfold Panels.view
  apply congrArg Panels.fromCells
  funext j
  exact (Mask.unshifted (materializeColumn (t j)) (m j)).symm

def source (x : Columns c h k) (read : Panels.Reader c h k)
    (shifted : Panels.Source c h k) : Panels.Source c h k :=
  if keep c h k then Panels.view p x.get else
    fun z => if z = 0 then read else shifted z

theorem source_eq (base : p = Proof.Segmented.Plan.base c h) :
    source p (columns p t m) (Panels.fromCells m) (Shifted.read p t m) =
      Panels.view p (columns p t m).get := by
  unfold source
  split
  · rfl
  · next large =>
    funext z
    split
    · subst z
      simpa only [zeroRows,if_neg large] using zeroRows_eq p t m base
    · rw [Shifted.read_eq,columns,if_neg large,regenerate]

def withBank (v : Vector Spectrum.Entry k) : Columns c h k :=
  if keep c h k then columns p t m else
    ⟨fun j => (Spectrum.cached p t v j,wordForward p.right (m j))⟩

theorem withBank_eq :
    withBank p t m (Spectrum.prepare p t) = columns p t m := by
  unfold withBank
  split
  · rfl
  · next large =>
    rw [columns,if_neg large,Spectrum.cached_prepare]
    rfl

def input (d : Nat) (key : Bits) (saved : Vector Spectrum.Entry k) : Input p k :=
  if keep c h k then
    let x := columns p t (fun j => Expanded.column d key c h j.val)
    ⟨x,fun active => NativeTiles.update active p x,fun _ _ _ => rfl⟩
  else
    let left := Spectrum.cached p t saved
    let x : Columns c h k := ⟨fun j => (left j, MaskColumns.interpolate p d key j.val)⟩
    ⟨x,fun active => MaskColumns.update active p x left d key,
      fun active js prior => MaskColumns.update_eq active p x left d key js prior
        (fun j => congrArg (Prod.mk (left j)) (MaskColumns.interpolate_eq p d key j.val))⟩

theorem input_data (d : Nat) (key : Bits) (saved : Vector Spectrum.Entry k) :
    (input p t d key saved).data =
      withBank p t (fun j => Expanded.column d key c h j.val) saved := by
  unfold input withBank
  split
  · rfl
  · simp only [MaskColumns.interpolate_eq]

theorem retained (n d : Nat) (key : Bits) (salt : Point h → Bits) :
    let x := columns p t (fun j => Expanded.column d key c h j.val)
    Spine.Store.use (3*n) 0 (RowBatch.retain n p (input p t d key (Spectrum.prepare p t)) salt)
      (Compact.leaf publicHash (3*n) 0 ∘ Compact.payload p x salt) =
        Compact.nodes publicHash n p x salt (Proof.Seed.Octets.fast n) := by
  have same := RowBatch.retain_eq n p (input p t d key (Spectrum.prepare p t)) salt
  simpa only [nodes_eq,input_data,withBank_eq] using same

variable (v : Circuit n c h k l s) (method : Panels.Method v) (label : Bits) (w : Witness c h k l)
  (d : Nat) (key : Bits)

def run :=
  let setup := Cosets.base c h
  let rand := Expanded.entropy d key c h n k l s
  let saved := Spectrum.prepare setup w.before
  let x := input setup w.before d key saved
  let roots := RowBatch.retain n setup x (rand.salt 0)
  Series.finish v setup x.data (Proof.Segmented.Prove.remaining rand)
    (source setup x.data (Mask.read d key c h k)
      (fun z => Spectrum.shifted setup w.before d key z saved)) method label roots w.after

theorem run_eq :
    run v method label w d key = Compact.run publicHash (Proof.Seed.Octets.fast n)
      v (Expanded.entropy d key c h n k l s) label w := by
  unfold run
  rw [Cosets.base_eq]
  simp only [input_data,withBank_eq,Mask.read_eq,Spectrum.shifted_eq]
  erw [Series.finish_eq v (Proof.Segmented.Plan.base c h) _ _ rfl _
    (source_eq _ w.before (Expanded.entropy d key c h n k l s).base rfl) method]
  erw [retained (Proof.Segmented.Plan.base c h) w.before n d key ((Expanded.entropy d key c h n k l s).salt 0)]
  simp only [columns_eq,Compact.run,Compact.execute]
  rfl

variable (n : Nat) (x : PublicInput) (stdin : Stdin) (seed : ByteArray)

def issue : Option Receipt :=
  (Interpreter.execute x stdin).map fun y =>
    let label := Proof.Protocol.statement (x,y)
    let d := Expanded.width n x.logSteps
    let key := Expanded.tag n (Expanded.secret n (Scale.tape seed))
    ⟨y,Codec.encode label (run (Ports.accelerated n x y) (Links.method n x y) label
      (PageWitness.assignment x y n (traceFast cpu x stdin)) d key)⟩

theorem issue_eq :
    issue n x stdin seed = (Expanded.impl.val publicHash.bit).prove n x stdin
      (Scale.inflate ⟨n,x,stdin⟩ (Scale.tape seed)) := by
  change _ = maskedReceipt (.single publicHash.bit) n x stdin
    (Expanded.expand publicHash.bit n x.logSteps (Scale.inflate ⟨n,x,stdin⟩ (Scale.tape seed) ∘
      Proof.Executable.Request.position ⟨n,x,stdin⟩))
  rw [Scale.inflate_eq,← publicHash.canonical]
  simp only [issue,maskedReceipt,PageWitness.assignment_eq,Expanded.expand]
  apply congrArg (fun f => (Interpreter.execute x stdin).map f)
  funext y
  apply congrArg (fun b => Receipt.mk y (Codec.encode (Proof.Protocol.statement (x,y)) b))
  erw [run_eq]
  rw [Ports.accelerated_eq,Expanded.entropy_eq _ _ _ _ (show 32 ≤ Expanded.width n x.logSteps by
    unfold Expanded.width; omega)]
  exact Compact.run_eq ..

theorem roundtrip (a : Run) :
    ∃ z, issue n a.input a.stdin seed = some z ∧ z.output = a.output ∧
      Wire.verify n a.input (Wire.serialize z) = true := by
  rw [issue_eq]
  obtain ⟨z,eq,out,ok⟩ := Expanded.impl.property.complete publicHash.bit n a
    (Scale.inflate ⟨n,a.input,a.stdin⟩ (Scale.tape seed))
  exact ⟨z,eq,out,(Expanded.verify_serialized ..).trans ok⟩

end Uxn.ZK.Transparent.Tiles
