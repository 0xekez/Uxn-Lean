import ZKVM.Proof.Universal.Family

/-!
Compute the byte limit on the verifier machine from the public shape
alone. Each division is a unary shift by a fixed number of bits.
-/
namespace Uxn.ZK.Proof.Universal.Checker
open Compute Geometry Fri.Budget
variable {I : Type} {u : Env I} {n c h k s w l d m : I → Nat}

theorem fixedCount (level : Count u h) (leaf : Count u l) :
    Count u (fun i => fixed (h i) (l i)) :=
  ((level.add (Count.const _ 3)).add (Count.const _ 4)).add
    leaf.chunkCost

theorem depthCount (num : Count u n) : Count u (fun i => perDepth (n i)) :=
  ((Count.const _ 3).mul num).chunkCost.add (.const _ 2)

theorem rowCount (num : Count u n) (level : Count u h) (width : Count u w) (cols : Count u k) :
    Count u (fun i => rowCost (n i) (h i) (w i) (k i)) :=
  (fixedCount level ((cols.mul width).add ((Count.const _ 3).mul num))).add
    ((level.add (Count.const _ 3)).mul (depthCount num))

theorem pointCount (num : Count u n) (level : Count u h) (width : Count u w)
    (cols : Count u k) (aux : Count u l) (shifts : Count u s) :
    Count u (fun i => pointCost (n i) (h i) (w i) (k i) (l i) (s i)) := by
  let two := Count.const u 2
  have scalar := level.mul ((two.mul (fixedCount level width)).add
    ((level.add (Count.const _ 7)).mul (depthCount num)))
  have pairs := (rowCount num level width cols).add
    (shifts.succ.mul (rowCount num level width aux))
  exact (scalar.add pairs).add (rowCount num level width (shifts.mul two).succ)

theorem headerCount (num : Count u n) (data : Count u d) (extra : Count u m) :
    Count u (fun i => header (n i) (d i) (m i)) :=
  (Count.const _ 1).add (((extra.add ((Count.const _ 2).mul data.succ)).add
    ((Count.const _ 2).mul ((Count.const _ 3).mul num))).add (Count.const _ 3))

theorem byteCount (num : Count u n) (level : Count u h) (width : Count u w)
    (cols : Count u k) (aux : Count u l) (shifts : Count u s) :
    Count u (fun i => bytes (n i) (h i) (w i) (k i) (l i) (s i)) := by
  let two := Count.const u 2
  have height := level.succ
  have salt := (Count.const u 3).mul num
  have tag := headerCount num (Count.const _ 0) ((width.mul ((cols.add aux).add (shifts.mul two))).sub salt)
  have prefixCost := tag.add (two.mul (headerCount num (Count.const _ 0) (width.sub salt)))
  have depth := height.add (Count.const _ 3)
  have perLayer := height.mul (headerCount num (Count.const _ 0) (depth.sub (two.mul num)))
  have queries := (Count.const u 4).mul num
  have terminal := headerCount num width ((depth.mul queries).sub salt)
  have total := two.add ((prefixCost.add perLayer).add terminal)
  have openings := queries.mul (pointCount num height width cols aux shifts)
  exact ((total.add openings).add (Count.const _ 7)).shr (Count.const _ 3)

theorem cap (num : Count u n) (capacity : Count u c) (level : Count u h)
    (cols : Count u k) (aux : Count u l) (shifts : Count u s) :
    Count u (fun i => bytes (n i) (h i) (FieldAt (c i) (h i)).width (k i) (l i) (s i)) :=
  byteCount num level (Arithmetic.field capacity (Count.const _ 0) level.succ.succ).width cols aux shifts

end Uxn.ZK.Proof.Universal.Checker
