import ZKVM.Proof.Universal.Streaming.Quotient

/-! Group the final requests by coset. An isolated coordinate needs
one scalar evaluation per column. For many coordinates in one coset,
run one whole inverse per column, then retain only the requested cells. -/
namespace Uxn.ZK.Proof.Universal.Streaming
open Proximity Geometry Circuit Transform Uxn.ZK.Proof.Additive
variable {c h k : Nat}

structure Opening (p : Setup c h) (x : Coefficients c h k) where
  point : Point h
  cells : Vector (Scalar c h) k
  exactAt : ∀ j : Fin k, cells[j.val] = board (dense p x) j point

variable (p : Setup c h) (x : Coefficients c h k)

def single (i : Point h) : Opening p x :=
  ⟨i, projected p x i, projected_get p x i⟩

private def selector (i : Point h) := Adjacent.index (h := 4) (select i)

/-- Each worker releases a column after copying out the wanted cells.
Even if all cosets are touched, only one inverse per worker is live. -/
@[noinline] private def collect (b : Label) (indices : List (Point h)) :
    Vector (Vector (Scalar c h) indices.length) k :=
  let q := p.targets.get b
  let positions := indices.toArray
  Stripe.generate fun j =>
    let v := wordInverse q.2 q.1 x[j.val].1 x[j.val].2
    Vector.ofFn fun a => v.get (localIndex (positions[a.val]'(by simp [positions])))

private theorem collect_get (b : Label) (indices : List (Point h)) (i : Fin indices.length)
    (j : Fin k) (eq : select indices[i.val] = b) :
    (collect p x b indices)[j.val][i.val] = board (dense p x) j indices[i.val] := by
  simp only [collect,Stripe.generate_eq,Vector.getElem_ofFn,List.getElem_toArray,wordInverse_eq,
    board,dense,Table.get_build,eq,transform]

@[noinline] def openCoset (indices : List (Point h)) (label : Fin (2^4)) :
    List (Opening p x) :=
  let wanted := indices.filter (fun i => selector i == label)
  if wanted.length * 4 ≤ h+2 then wanted.map (single p x)
  else
    let b := Adjacent.row 4 label
    let batch := collect p x b wanted
    let positions := wanted.toArray
    List.ofFn fun i : Fin wanted.length =>
      let a := positions[i.val]'(by simp [positions])
      ⟨a, Vector.ofFn (fun j => batch[j.val][i.val]), by
        intro j
        have hit : selector wanted[i.val] = label :=
          eq_of_beq (List.mem_filter.mp (List.getElem_mem i.isLt)).2
        have eq : select wanted[i.val] = b :=
          (Adjacent.row_index (h := 4) (select wanted[i.val])).symm.trans
            (congrArg (Adjacent.row 4) hit)
        simp only [a,positions,List.getElem_toArray,Vector.getElem_ofFn]
        exact collect_get p x b wanted i j eq⟩

/-- The base commitment is the oldest layer. Match requests by position
instead of relying on a particular sequence of FRI or shifted lookups. -/
def openRows (requests : List Address) (position : Nat) : List (Opening p x) :=
  let indices := requests.filterMap fun a =>
    if a.position = position then some (resize (h+4) a.index) else none
  (List.finRange (2^4)).flatMap (openCoset p x indices)

abbrev Bank := Vector (Option (Opening p x)) (2^(h+4))

def store (rows : List (Opening p x)) : Bank p x :=
  rows.foldl (fun v o => v.set (Adjacent.index (h := h+4) o.point) (some o))
    (Vector.replicate _ none)

private def retrieve (i : Point h) : Option (Opening p x) → Vector (Scalar c h) k
  | none => projected p x i
  | some o =>
    if Adjacent.index (h := h+4) o.point = Adjacent.index (h := h+4) i then
      o.cells
    else projected p x i

def find (bank : Bank p x) (i : Point h) : Vector (Scalar c h) k :=
  retrieve p x i bank[(Adjacent.index (h := h+4) i).val]

theorem find_get (bank : Bank p x) (i : Point h) (j : Fin k) :
    (find p x bank i)[j.val] = board (dense p x) j i := by
  suffices ∀ t, (retrieve p x i t)[j.val] = board (dense p x) j i from this _
  rintro (_ | o)
  · exact projected_get ..
  · by_cases eq : Adjacent.index (h := h+4) o.point = Adjacent.index (h := h+4) i
    · have same : o.point = i := (Adjacent.order (h+4)).symm.injective eq
      rw [retrieve,if_pos eq,o.exactAt,same]
    · rw [retrieve,if_neg eq]
      exact projected_get ..

def unpack (bank : Bank p x) (salt : Point h → Bits) (i : Point h) : Bits :=
  let cells := find p x bank i
  Columns.encodeRow (FieldAt c h) cells.get (salt i)

theorem unpack_eq (bank : Bank p x) (salt : Point h → Bits) (i : Point h) :
    unpack p x bank salt i =
      Columns.encodeRow (FieldAt c h) (fun j => board (dense p x) j i) (salt i) := by
  unfold unpack
  have eq : (find p x bank i).get = fun j => board (dense p x) j i := by
    funext j
    exact find_get p x bank i j
  simp only [eq]

end Uxn.ZK.Proof.Universal.Streaming
