import ZKVM.Proof.Segmented.Gates
import ZKVM.Transparent.OctetProduct
import ZKVM.Transparent.Window

/-! Evaluate the constraints a band of rows at a time. Base columns
only occur in the current row. All fourteen auxiliary columns stay
addressable for shifted reads. The number of passes is bounded by
the square of the height plus one, even for unbounded deadlines. -/
namespace Uxn.ZK.Transparent.Panels
open Proof.Universal
open Proof.Universal.Geometry
open Proof.Universal.Circuit
open Proof.Universal.Transform
open Proof.Universal.Streaming (Setup)
open Proof.Additive
open Proof.Segmented
open Proof.Segmented.Gates (distribute distribute_eq)
open private Proof.Segmented.Windows.column Proof.Segmented.Windows.row
  Proof.Segmented.Windows.evaluate Proof.Segmented.Windows.prepare
  from ZKVM.Proof.Segmented.Windows
open private Proof.Segmented.Rows.vector Proof.Segmented.Rows.vector_get
  Proof.Segmented.Rows.transpose from ZKVM.Proof.Segmented.Rows
open private Proof.Segmented.Gates.Boot.points Proof.Segmented.Gates.Boot.points_get
  from ZKVM.Proof.Segmented.Gates.Boot

/-- Once coefficients no longer fit in the cache, use the released
memory for a larger band. At the largest heights keep extra room for
the auxiliary and quotient grids. -/
def tiers (h : Nat) := min (h - (if h ≤ 17 then 15 else 14)) (2*(h+1).log2)

theorem replays (h : Nat) : 2^tiers h ≤ (h+1)^2 := by
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_right ..)).trans ?_
  rw [Nat.mul_comm, Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.log2_self_le (by omega)) _

variable {α : Type} {m : Nat}
abbrev Band (m : Nat) (α : Type) := (a len : Nat) → a+len ≤ m → Vector α len

private def concat (f : Band m α) : Nat → Band m α
  | 0 => f
  | d+1 => fun a len _ =>
    let half := len/2
    (concat f d a half (by omega) ++
      concat f d (a+half) (len-half) (by omega)).cast (by omega)

private def portion (f : Fin m → α) : Band m α :=
  fun a len h => Vector.ofFn fun j => f ⟨a+j.val,by omega⟩

private theorem concat_eq (f : Fin m → α) (d : Nat) :
    concat (portion f) d = portion f := by
  induction d with
  | zero => rfl
  | succ _ ih =>
    funext a len h
    rw [concat,ih]
    apply Vector.ext
    intro i hi
    simp only [portion,Vector.getElem_cast,Vector.getElem_append,Vector.getElem_ofFn]
    split <;> apply congrArg f <;> apply Fin.ext <;> dsimp
    omega

variable {c h k l s n : Nat} (p : Setup c h) (z : Scalar c h)
  (x : Fin k → Streaming.Pair c h) (t : Scalar c h)

abbrev Reader (c h k : Nat) := Fin k → Band (2^h) (Scalar c h)

abbrev Source (c h k : Nat) := Scalar c h → Reader c h k

def fromCells (v : Fin k → Cells c h) : Reader c h k := fun j a len le =>
  let data := Proof.Segmented.Rows.vector (d := h) (v j)
  Vector.ofFn fun i : Fin len => data[a+i.val]'(by omega)

def view : Reader c h k :=
  fromCells (fun j => Proof.Segmented.Windows.column p (x j) t)

variable (read : Reader c h k)

/-- The concurrent transform budget counts full columns, independently
of the number of rows retained in the final band. At heights 19, 20,
21 the limits are eight, four and two simultaneous projections. -/
def workerDepth (h : Nat) := min 4 (22-h)

theorem concurrent (h : Nat) :
    2^workerDepth h * 2^h ≤ 2^max 22 h := by
  rw [← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  unfold workerDepth
  omega

@[noinline] private def columns (a len : Nat) (le : a+len ≤ 2^h) :=
  let pack := decide (2^25 < k*len)
  distribute (workerDepth h) fun j : Fin k =>
    Window.save (w := (FieldAt c h).width) pack (read j a len le)

/-- Pack a large coset one row at a time, including inside each band.
Only a quotient calculation needs to materialize a full column. -/
structure Scores (c h s : Nat) where
  rows : Vector (Window.Block (FieldAt c h).width s) (2^h)

def Scores.save (v : Vector (Scalar c h) s) :=
  Window.save (w := (FieldAt c h).width) (decide (2^20 < s*2^h)) v

@[noinline] def Scores.get (x : Scores c h s) (j : Fin s) : Cells c h :=
  Coset.fill (d := h) fun i => x.rows[i.val].get j

theorem Scores.get_save (f : Fin (2^h) → Vector (Scalar c h) s) (j : Fin s) :
    (Scores.mk (c := c) (h := h) (Vector.ofFn fun i => Scores.save (f i))).get j =
      Coset.fill (d := h) fun i => (f i)[j.val] := by
  simp only [Scores.get,Vector.getElem_ofFn,Scores.save]
  apply congrArg
  funext i
  exact Window.load (w := (FieldAt c h).width) _ (f i) j

theorem Scores.bytes (v : Vector (Scalar c h) s) (large : 2^20 < s*2^h) :
    (Scores.save v).payloadBytes = s*(8*(((FieldAt c h).width+63)/64)) := by
  rw [Scores.save,decide_eq_true large]
  exact Window.packed_size (w := (FieldAt c h).width) v

/-- Producing all shift equations for the same point shares one closure. -/
abbrev RowFold (c h k s : Nat) :=
  Scalar c h → (Fin s → (Fin k → Scalar c h) → (Fin k → Scalar c h) → Scalar c h) × Unit

/-- A row reduction evaluates the specified polynomial combination at each
slot. The implementation may distribute powers over groups of gates. -/
structure Reducer {c h k s : Nat} {slots : Fin s → Row h} (g : Air (grid c slots) (Fin k))
    (z : Scalar c h) where
  row : RowFold c h k s
  correct : ∀ i t r u, (row t).1 i r u = fold z (g.run i t r u)

def plain {slots : Fin s → Row h} (g : Air (grid c slots) (Fin k)) (plan : Evaluation z) :
    Reducer g z :=
  ⟨fun t => (fun i r u => plan.run (g.run i t r u), ()),fun _ _ _ _ => plan.correct _⟩

theorem Reducer.eq_plain {slots : Fin s → Row h} {g : Air (grid c slots) (Fin k)}
    (f : Reducer g z) : f = plain z g (OctetProduct.prepare z) := by
  have h : f.row = (plain z g (OctetProduct.prepare z)).row := by
    funext t
    refine Prod.ext ?_ rfl
    funext i r u
    exact (f.correct i t r u).trans ((OctetProduct.prepare z).correct _).symm
  cases f
  simp only [plain] at h ⊢
  cases h
  rfl

abbrev Method (v : Circuit n c h k l s) :=
  (a z : Scalar c h) → Reducer (v.gates a) z

private def evaluate (slots : Fin s → Row h)
    (plan : RowFold c h (k+l) s) (aux : Coset.Sample c h l) (r : Vector (Scalar c h) (k+l))
    (i : Fin (2^h)) :=
  let run := (plan aux.points[i.val]).1
  (fun a =>
    let j := Coset.shift (Adjacent.index (slots a)) i
    run a r.get (Fin.append (r.get ∘ Fin.castAdd l) aux.rows[j.val].get) * aux.den, ())

private def band (slots : Fin s → Row h)
    (plan : RowFold c h (k+l) s) (aux : Coset.Sample c h l) : Band (2^h) (Window.Block (FieldAt c h).width s) :=
  fun a len le =>
    let data := columns read a len le
    distribute 4 fun i : Fin len =>
      let j : Fin (2^h) := ⟨a+i.val,by omega⟩
      let r := (Vector.ofFn (α := Scalar c h) fun b : Fin k => data[b.val].get i) ++ aux.rows[j.val]
      Scores.save (Vector.ofFn (evaluate slots plan aux r j).1)

private theorem full_row (layout : Windows.Layout c h) (aux : Vector (Scalar c h) l)
    (i : Fin (2^h)) :
    Proof.Segmented.Windows.row layout (Proof.Segmented.Windows.prepare layout p x t) aux i =
      (Vector.ofFn fun j : Fin k =>
        (Proof.Segmented.Windows.column p (x j) t).get (Coset.addr h i)) ++ aux := by
  simp only [Proof.Segmented.Windows.row,Proof.Segmented.Windows.prepare,
    distribute_eq,Vector.getElem_ofFn,Windows.Layout.correct]

private theorem band_eq (layout : Windows.Layout c h) {slots : Fin s → Row h} (g : Air (grid c slots) (Fin (k+l)))
    (plan : Evaluation z) (aux : Coset.Sample c h l) :
    band (view p x t) slots (plain z g plan).row aux = portion fun i : Fin (2^h) =>
      Scores.save (Vector.ofFn (Proof.Segmented.Windows.evaluate z g plan aux
        (Proof.Segmented.Windows.row layout (Proof.Segmented.Windows.prepare layout p x t)
          aux.rows[i.val] i) i)) := by
  funext a len le
  simp only [band,portion,columns,view,fromCells,full_row,distribute_eq,Vector.getElem_ofFn]
  apply congrArg Vector.ofFn
  funext i
  have get := fun j : Fin k => Proof.Segmented.Rows.vector_get (d := h)
    (Proof.Segmented.Windows.column p (x j) t) (⟨a+i.val,by omega⟩ : Fin (2^h))
  apply congrArg Scores.save
  apply congrArg Vector.ofFn
  apply congrArg (fun r => Proof.Segmented.Windows.evaluate z g plan aux r
    (⟨a+i.val,by omega⟩ : Fin (2^h)))
  apply congrArg (· ++ aux.rows[a+i.val]'(by omega))
  apply congrArg Vector.ofFn
  funext j
  erw [Window.load,Vector.getElem_ofFn]
  exact get j

variable (u : Fin (k+l) → Streaming.Pair c h)

/-- Generate row coordinates from the additive basis. This also gives
the boot interpolation cache and the translated rows identical keys. -/
private def auxiliary (xs : Fin l → Streaming.Pair c h) : Coset.Sample c h l :=
  let s := Proof.Constraint.subspace c 0 (h+1)
  let q := p.targets.get (Streaming.target t)
  ⟨Proof.Segmented.Rows.transpose (d := h) fun j =>
      let col := xs j
      wordInverse q.2 q.1 col.1 col.2,
    Proof.Segmented.Gates.Boot.points t,
    (s.vanish (t-Proof.Constraint.outside c 0 (h+1)))⁻¹⟩

theorem auxiliary_eq (xs : Fin l → Streaming.Pair c h) :
    auxiliary p t xs = Rows.cache p xs t := by
  have eq : Proof.Segmented.Gates.Boot.points t = Vector.ofFn (AdjacentAir.BootSlots.atRow t) := by
    apply Vector.ext
    intro i hi
    rw [Vector.getElem_ofFn]
    exact Proof.Segmented.Gates.Boot.points_get t ⟨i,hi⟩
  rw [auxiliary,eq]
  rfl

@[noinline] private def batched (slots : Fin s → Row h)
    (plan : RowFold c h (k+l) s) : Scores c h s :=
  ⟨concat (band read slots plan (auxiliary p t (u ∘ Fin.natAdd k)))
    (tiers h) 0 (2^h) (by omega)⟩

def score {slots : Fin s → Row h} (g : Air (grid c slots) (Fin (k+l))) :=
  batched p t (view p (u ∘ Fin.castAdd l) t) u slots (plain z g (OctetProduct.prepare z)).row

theorem score_eq {slots : Fin s → Row h} (g : Air (grid c slots) (Fin (k+l))) :
    ∀ j : Fin s, (score p z t u g).get j = (Windows.score (Windows.storage c h) p z u t g)[j.val] := by
  intro j
  simp only [score,OctetProduct.prepare_eq,batched,auxiliary_eq,band_eq p z _ t (Windows.storage c h),concat_eq,
    Windows.score,distribute_eq,portion,Nat.zero_add,Vector.getElem_ofFn,Scores.get_save]
  erw [Vector.getElem_ofFn]

open private Proof.Segmented.Gates.residuals from ZKVM.Proof.Segmented.Gates
variable (v : Circuit n c h k l s) (alpha : Scalar c h)

variable (source : Source c h k)

private def residuals (slots : Fin s → Row h)
    (plan : RowFold c h (k+l) s) :
    Vector (DataAt c h) s :=
  let b := second c 0 (h+1)
  let e := third c 0 (h+1)
  let zero := batched p 0 (source 0) u slots plan
  let left := batched p b (source b) u slots plan
  let right := batched p e (source e) u slots plan
  Vector.ofFn fun j a =>
    if a = 0 then zero.get j else if a = b then left.get j else
      if a = e then right.get j else (batched p a (view p (u ∘ Fin.castAdd l) a) u slots plan).get j

def outputs (r : Circuit.Randomness c h k l s) : Outputs c h s :=
  let space := Proof.Constraint.subspace c 0 (h+1)
  let targets := label c 0 (h+1)
  let b := second c 0 (h+1)
  let left := Proof.Segmented.Plan.make space 0 b targets
  let right := Proof.Segmented.Plan.next space b (third c 0 (h+1)) targets left
  let values := residuals p u (view p (u ∘ Fin.castAdd l)) v.slots
    (plain z (v.gates alpha) (OctetProduct.prepare z)).row
  ⟨Stripe.generate (fun j => Engine.fastPieces left right values[j.val] (r.quotient j)),
    wordFreeze p r.left r.right⟩

theorem outputs_eq (r : Circuit.Randomness c h k l s) :
    outputs p z u v alpha r = Gates.outputs p v alpha z u r := by
  simp only [outputs,residuals,← score.eq_def,score_eq,Gates.outputs,Proof.Segmented.Gates.residuals]

end Uxn.ZK.Transparent.Panels
