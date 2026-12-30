import ZKVM.Transparent.Read
import ZKVM.Transparent.Opened

/-! Cache just a basis and one reciprocal per projection for verification.
No table indexed by every execution row is built on this path. -/
namespace Uxn.ZK.Transparent.Path
open Proof.Proximity Proof.Universal Proof.Universal.Geometry Proof.Protocol
open private Fibre.source Fibre.slot from ZKVM.Transparent.Fibre
variable {f : Binary} {m : Nat}

private inductive Basis (K : Type) : Nat → Type where
  | nil : Basis K 0
  | cons {m : Nat} (first : K) (rest : Basis K m) : Basis K (m+1)

private def Basis.get {K : Type} [Zero K] [Add K] :
    {m : Nat} → Basis K m → VectorBits m → K
  | _, .nil, _ => 0
  | _, .cons v rest, x =>
    let a := rest.get (fun i => x i.succ)
    if x 0 then a+v else a

/-- Evaluate a linear map using its images on the unit vectors. -/
private def tabulate {K : Type} : {m : Nat} → (VectorBits m → K) → Basis K m
  | 0, _ => .nil
  | _+1, g =>
    .cons (g (Cube.push true (fun _ => false))) (tabulate (fun x => g (Cube.push false x)))

private theorem tabulate_eq (g : VectorBits m → f.K)
    (add : ∀ x y, g (xorBits x y) = g x + g y) :
    (tabulate g).get = g := by
  induction m with
  | zero =>
    funext i
    have eq := add i i
    rw [Subsingleton.elim (xorBits i i) i] at eq
    exact add_left_cancel (show g i + 0 = g i + g i by rw [add_zero]; exact eq)
  | succ m ih =>
    have next := ih (fun x => g (Cube.push false x)) (fun x y => by
      rw [← add,Cube.push_xor]
      rfl)
    funext x
    obtain ⟨⟨b,y⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (m+1) => Bool)).surjective x
    change (tabulate g).get (Cube.push b y) = g (Cube.push b y)
    have left : (fun i : Fin m => Cube.push b y i.succ) = y := by simp [Cube.push]
    have head : Cube.push b y 0 = b := by simp [Cube.push]
    simp only [tabulate,Basis.get,next,left,head]
    cases b
    · rfl
    · rw [if_pos rfl,← add,Cube.push_xor]
      rw [show xorBits y (fun _ => false) = y by funext i; simp [xorBits]]
      rfl

variable (c h j : Nat) (le : j < h+1)

private structure Line (c h j : Nat) where
  offsets : Basis (Scalar c h) (j+3)
  reciprocal : Scalar c h
  challenge : Scalar c h

private def Line.atPoint {c h j : Nat} (l : Line c h j) (i : Fri.Point j) (a b : Scalar c h) :=
  a + (l.challenge-l.offsets.get i)*((b-a)*l.reciprocal)

private def line (z : Scalar c h) : Line c h j :=
  let q := Fibre.source c h j le
  ⟨tabulate (fun i => q.point (Cube.push false i)),q.delta⁻¹,z⟩

private theorem line_eq (z : Scalar c h) :
    (line c h j le z).atPoint =
      fun x a b => ((layers c h).project j le).interpolate x a b z := by
  let q := Fibre.source c h j le
  have low := tabulate_eq (f := FieldAt c h) (fun i => q.point (Cube.push false i))
    (fun x y => by rw [← q.add,Cube.push_xor]; rfl)
  have pts : (layers c h).points (j+1) = q.point := dif_pos le
  funext x a b
  simp only [line,Line.atPoint,Projection.interpolate,Fibre.slot,pts,low,Cube.other,add_sub_cancel_left,div_eq_mul_inv,q]

private theorem split (i : Fri.Point (j+1)) :
    ((layers c h).project j le).slots i =
      ((fun k => i k.succ), i 0) := by
  let q := (layers c h).project j le
  have hslot := Fibre.slot c h j le (q.slots i).1 (q.slots i).2
  rw [show q.slot (q.slots i).1 (q.slots i).2 = i from q.slots.symm_apply_apply i] at hslot
  refine Prod.ext ?_ ?_
  · funext k
    simpa [Cube.push] using (congrFun hslot k.succ).symm
  · simpa [Cube.push] using (congrFun hslot 0).symm

inductive Levels (c h : Nat) : Nat → Type where
  | start (value : Scalar c h) : Levels c h 0
  | extend {j : Nat} (previous : Levels c h j) (step : Line c h j) : Levels c h (j+1)

def Levels.read {c h : Nat} (get : Fri.Fetch) :
    {j : Nat} → Levels c h j → Fri.Point j → Option (Scalar c h)
  | _, .start v, _ => some v
  | j+1, .extend previous step, i => do
    let x : Fri.Point j := fun k => i k.succ
    let low := Fri.read (FieldAt c h) (← get (Proof.Proximity.address (b := 0) (j+1) (Cube.push false x)))
    let high := Fri.read (FieldAt c h) (← get (Proof.Proximity.address (b := 0) (j+1) (Cube.push true x)))
    let value ← previous.read get x
    if step.atPoint x low high = value then
      return if i 0 then high else low
    else none

/-- Decode each FRI symbol once, directly from the addressed bytes. -/
def Levels.packed {c h : Nat} (get : Locate.Fetch) :
    {j : Nat} → Levels c h j → Fri.Point j → Option (Scalar c h)
  | _, .start v, _ => some v
  | j+1, .extend previous step, i => do
    let x : Fri.Point j := fun k => i k.succ
    let low := Scale.scalar c h (← get (Proof.Proximity.address (b := 0) (j+1) (Cube.push false x))).packed 0
    let high := Scale.scalar c h (← get (Proof.Proximity.address (b := 0) (j+1) (Cube.push true x))).packed 0
    let value ← previous.packed get x
    if step.atPoint x low high = value then
      return if i 0 then high else low
    else none

theorem Levels.packed_eq {c h : Nat} (get : Locate.Fetch) {j : Nat} (p : Levels c h j) :
    p.packed get = p.read (Locate.bits get) := by
  induction p with
  | start => rfl
  | @extend j prior step ih =>
    funext i
    let x : Fri.Point j := fun k => i k.succ
    rw [Levels.packed,Levels.read]
    simp only [Locate.bits,ih]
    cases get (Proof.Proximity.address (b := 0) (j+1) (Cube.push false x)) <;>
      cases get (Proof.Proximity.address (b := 0) (j+1) (Cube.push true x)) <;>
      simp only [Option.map_some, Option.map_none, Option.bind_eq_bind, Option.bind,
        Span.readAt, Circuit.readAt, Nat.zero_mul, List.drop_zero, Fri.read]
    rfl

variable (a : Commit) (z : Nat → Scalar c h)

@[noinline] def build : ∀ j ≤ h+1, Levels c h j
  | 0, _ => .start (Fri.read (FieldAt c h) a.data)
  | j+1, lt => .extend (build j (Nat.le_of_succ_le lt)) (line c h j lt (z j))

theorem build_eq (get : Fri.Fetch) {n k l s : Nat} (v : Circuit n c h k l s)
    (t : Nat) (lt : t ≤ h+1) :
    (build c h a z t lt).read get = v.plan.descend a z get t lt := by
  induction t with
  | zero => funext i; rw [Fri.Plan.descend,build,Levels.read]
  | succ t ih =>
    funext i
    rw [Fri.Plan.descend]
    change _ = (do
      let p := (layers c h).project t lt
      let x := (p.slots i).1
      let low := Fri.read (FieldAt c h) (← get (Proof.Proximity.address (t+1) (p.slot x false)))
      let high := Fri.read (FieldAt c h) (← get (Proof.Proximity.address (t+1) (p.slot x true)))
      let value ← v.plan.descend a z get t (Nat.le_of_succ_le lt) x
      if p.interpolate x low high (z t) = value then
        return if (p.slots i).2 then high else low
      else none)
    simp only [build,Levels.read,line_eq,ih,split c h t lt,Fibre.slot]

end Uxn.ZK.Transparent.Path
