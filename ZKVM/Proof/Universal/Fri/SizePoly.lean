import ZKVM.Proof.Universal.Fri.Size
import ZKVM.Proof.Size.Chunk

/-!
The byte cap grows polynomially whenever the field capacity, trace
height, column count and number of translations are polynomial. No
hypothesis on the length of the public statement is needed.
-/
namespace Uxn.ZK.Proof.Universal.Fri.Budget
open Size Proximity Geometry

private theorem polyFixed {H leaf : Quantity} (height : Poly H) (small : Poly leaf) :
    Poly (fun n x y => fixed (H n x y) (leaf n x y)) :=
  ((height.add (.const 3)).add (.const 4)).add small.chunkCost

private theorem polyDepth : Poly (fun n _ _ => perDepth n) :=
  ((Poly.const 3).mul Poly.security).chunkCost.add (.const 2)

private theorem polyRow {H w k : Quantity} (height : Poly H) (width : Poly w)
    (cols : Poly k) : Poly (fun n x y => rowCost n (H n x y) (w n x y) (k n x y)) :=
  (polyFixed height ((cols.mul width).add ((Poly.const 3).mul Poly.security))).add
    ((height.add (.const 3)).mul polyDepth)

private theorem polyPoint {H w k l s : Quantity} (height : Poly H) (width : Poly w)
    (cols : Poly k) (aux : Poly l) (slots : Poly s) :
    Poly (fun n x y => pointCost n (H n x y) (w n x y) (k n x y) (l n x y) (s n x y)) := by
  have scalar := height.mul (((Poly.const 2).mul (polyFixed height width)).add
    ((height.add (.const 7)).mul polyDepth))
  have pairs := (polyRow height width cols).add
    ((slots.add (.const 1)).mul (polyRow height width aux))
  exact (scalar.add pairs).add (polyRow height width ((slots.mul (.const 2)).add (.const 1)))

private theorem polyHeader {w e : Quantity} (data : Poly w) (extra : Poly e) :
    Poly (fun n x y => header n (w n x y) (e n x y)) :=
  (Poly.const 1).add (((extra.add ((Poly.const 2).mul (data.add (.const 1)))).add
    ((Poly.const 2).mul ((Poly.const 3).mul Poly.security))).add (.const 3))

variable {h w k l s c : Quantity}

theorem polynomial (height : Poly h) (width : Poly w) (cols : Poly k) (aux : Poly l) (slots : Poly s) :
    Poly (fun n x y => bytes n (h n x y) (w n x y) (k n x y) (l n x y) (s n x y)) := by
  have H := height.add (.const 1)
  have tag := polyHeader (.const 0) ((width.mul ((cols.add aux).add (slots.mul (.const 2)))).sub
    (fun n _ _ => 3*n))
  have initialCost := tag.add ((Poly.const 2).mul
    (polyHeader (.const 0) (width.sub (fun n _ _ => 3*n))))
  have level := H.mul (polyHeader (.const 0)
    ((H.add (.const (0+3))).sub (fun n _ _ => 2*n)))
  have terminal := polyHeader width
    (((H.add (.const (0+3))).mul ((Poly.const 4).mul Poly.security)).sub (fun n _ _ => 3*n))
  have total := (Poly.const 2).add ((initialCost.add level).add terminal)
  have queries := ((Poly.const 4).mul Poly.security).mul (polyPoint H width cols aux slots)
  exact ((total.add queries).add (.const 7)).mono (fun _ _ _ => Nat.div_le_self _ 8)

theorem fieldWidth (capacity : Poly c) (height : Poly h) :
    Poly (fun n x y => (FieldAt (c n x y) (h n x y)).width) := by
  have sec := capacity.add (((Poly.const 2).mul capacity).add (.const (Proximity.foldExtra 0)))
  have depth := (((height.add (.const 1)).add (.const 1)).add (.const (0+3))).add (.const 1)
  exact ((Poly.const 2).mul (sec.sup depth)).mono
    (fun _ _ _ => (Proximity.capacity _ _ _).2)

theorem succinct (capacity : Poly c) (height : Poly h) (cols : Poly k) (aux : Poly l) (slots : Poly s) :
    Poly (fun n x y =>
      bytes n (h n x y) (FieldAt (c n x y) (h n x y)).width (k n x y) (l n x y) (s n x y)) :=
  polynomial height (fieldWidth capacity height) cols aux slots

end Uxn.ZK.Proof.Universal.Fri.Budget
