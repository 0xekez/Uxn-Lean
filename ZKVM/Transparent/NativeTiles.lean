import ZKVM.Transparent.Cosets

/-! Hold the two transformed columns in machine words across all active
cosets. Pass eight little-endian lanes directly to the row hasher. -/
namespace Uxn.ZK.Transparent.NativeTiles
open Proof.Universal Proof.Universal.Transform Proof.Universal.Wide
open Proof.Additive (Table Label)
open Proof.Segmented (Columns)
open Proof.Segmented.Gates (distribute distribute_eq)
open private WideColumn.Column WideColumn.Column.one WideColumn.Column.pair
  WideColumn.read WideColumn.write WideColumn.inverse WideColumn.inverse_eq WideColumn.write_read
  from ZKVM.Proof.Universal.Wide.Transform
open private Proof.Segmented.Packed.put64 Proof.Segmented.Packed.write
  from ZKVM.Proof.Segmented.Coefficients.Packed
open private Proof.Segmented.Rows.vector Proof.Segmented.Rows.vector_get from ZKVM.Proof.Segmented.Rows
open private Proof.Seed.Octets.absorb from ZKVM.Transparent.Feed
open private Tiles.parallel Tiles.parallel_eq Tiles.entries Tiles.entry Tiles.transform
  from ZKVM.Transparent.Tiles

private theorem lo {n : Nat} (x y : BitVec n) : (x ++ y).extractLsb' 0 n = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i lt
  simp [BitVec.getLsbD_append,lt]

private theorem hi {n : Nat} (x y : BitVec n) : (x ++ y).extractLsb' n n = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i lt
  rw [BitVec.getLsbD_extractLsb',BitVec.getLsbD_append]
  simp [lt,show ¬n+i < n by omega]

private theorem recover (x : W512) : W512.unpack x.bits = x := by
  rw [← W512.unpack_eq]
  simp only [W512.ofBits,W512.bits,W256.ofBits,W256.bits,W128.ofBits,W128.bits,lo,hi]
  rfl

open Proof.Segmented
@[inline] private def emit (x : W512) (b : ByteArray) :=
  Proof.Segmented.Packed.put64 x.x7 (Proof.Segmented.Packed.put64 x.x6 (Proof.Segmented.Packed.put64 x.x5 (Proof.Segmented.Packed.put64 x.x4
    (Proof.Segmented.Packed.put64 x.x3 (Proof.Segmented.Packed.put64 x.x2 (Proof.Segmented.Packed.put64 x.x1 (Proof.Segmented.Packed.put64 x.x0 b)))))))

theorem emit_eq (x : W512) (b : ByteArray) :
    emit x b = Proof.Segmented.Packed.write 8 x.bits.toNat b := by
  have eq (y : BitVec 512) : emit (W512.unpack y) b = Proof.Segmented.Packed.write 8 y.toNat b := by
    simp only [emit,W512.unpack,Proof.Segmented.Packed.write,← Nat.shiftRight_add]
  simpa only [recover] using eq x.bits

private def cells : {d : Nat} → WideColumn.Column d → Table W512 d
  | _, WideColumn.Column.one a => .one a
  | _, WideColumn.Column.pair a b => .pair (cells a) (cells b)

variable {t d m : Nat}
private theorem cells_eq (x : WideColumn.Column d) (i : Proof.Proximity.VectorBits d) :
    ((cells x).get i).bits = (WideColumn.write x).get i := by
  induction x with
  | one => rfl
  | pair _ _ l r =>
    simp only [cells,WideColumn.write,Table.get]
    cases i 0 <;> simp only [Bool.false_eq_true,if_false,if_true,l,r] <;> rfl

private abbrev Field (t : Nat) := (Proof.Proximity.Binary.Packed.binary
  (Proof.Proximity.Binary.Packed.correct t)).K
private abbrev Pairs (t d m : Nat) := Fin m → Tree (Field t) d × Tree (Field t) d

local instance : Zero W512 := ⟨W512.embed 0⟩

variable (p : Mix (Field 9) d) (x : Pairs 9 d m)

@[noinline] private def prepare :=
  Tiles.parallel fun j =>
    let ab := x j
    (WideColumn.read ab.1, WideColumn.read ab.2)

@[noinline] private def convert (l : Label)
    (data : Vector (WideColumn.Column d × WideColumn.Column d) m) :=
  let target := p.targets.get l
  Tiles.parallel fun j : Fin m =>
    let ab := data[j.val]
    Proof.Segmented.Rows.vector (cells (WideColumn.inverse target.2 target.1 ab.1 ab.2))

private def atIndex (p : Mix (Field t) d) (v : Pairs t d m) (l : Label)
    (i : Fin (2^d)) (j : Fin m) : Field t :=
  let target := p.targets.get l
  (normalizedInverse target.2 target.1 (v j).1 (v j).2).get (Geometry.Coset.addr d i)

private theorem convert_eq (l : Label) (i : Fin (2^d)) (j : Fin m) :
    (convert p l (prepare x))[j.val][i.val].bits = atIndex p x l i j := by
  simp only [convert,prepare,Tiles.parallel_eq,Vector.getElem_ofFn,atIndex]
  erw [Proof.Segmented.Rows.vector_get _ i,cells_eq]
  rw [WideColumn.inverse_eq,WideColumn.write_read,WideColumn.write_read]

private def row (xs : Vector (Vector W512 (2^d)) m) (i : Fin (2^d)) :=
  (List.finRange m).foldl (fun b j => emit xs[j.val][i.val] b)
    (ByteArray.emptyWithCapacity (m*8*8))

private def bytes (p : Mix (Field t) d) (v : Pairs t d m) (l : Label) (i : Fin (2^d)) :=
  (List.finRange m).foldl
    (fun b j => Proof.Segmented.Packed.write 8 (atIndex p v l i j).toNat b)
    (ByteArray.emptyWithCapacity (m*8*8))

private theorem row_eq (l : Label) (i : Fin (2^d)) :
    row (convert p l (prepare x)) i = bytes p x l i := by
  simp only [row,emit_eq,bytes,convert_eq]
  rfl

variable (active : Label → Bool) (old : Tiles.Buffers d)

private def absorb (u : Vector (WideColumn.Column d × WideColumn.Column d) m) : Tiles.Buffers d :=
  Cosets.traverse m d fun l =>
    let prior := old.get l
    if !active l then prior else
    let data := convert p l u
    distribute 4 fun i => Proof.Seed.Octets.absorb prior[i.val] (row data i)

private def execute : Tiles.Buffers d :=
  absorb p active old (prepare x)

private def reference (p : Mix (Field t) d) (v : Pairs t d m) : Tiles.Buffers d :=
  Table.build fun l =>
    if !active l then old.get l else
    Vector.ofFn fun i => Proof.Seed.Octets.absorb (old.get l)[i.val] (bytes p v l i)

private theorem execute_eq : execute p x active old = reference active old p x := by
  simp only [execute,absorb,Cosets.traverse_eq,distribute_eq,row_eq,reference]

private def engine (t : Nat) (p : Mix (Field t) d) (v : Pairs t d m) :=
  if ht : t = 9 then by subst t; exact execute p v active old
  else reference active old p v

private theorem engine_eq (t : Nat) (p : Mix (Field t) d) (v : Pairs t d m) :
    engine active old t p v = reference active old p v := by
  unfold engine
  split
  · subst t
    exact execute_eq ..
  · rfl

open Geometry
variable {c h k : Nat} (s : Streaming.Setup c h) (u : Columns c h k)
  (js : List (Fin k)) (prior : Tiles.Buffers h)

def update :=
  let t := (Proof.Proximity.required c 0 (h+1+1)-1).log2+1
  if t = 9 ∧ (FieldAt c h).width/64 = 8 then
    let ids := js.toArray
    engine active prior t s (fun j : Fin js.length => u.get ids[j.val])
  else Tiles.update s u js active prior

theorem update_eq : update active s u js prior = Tiles.update s u js active prior := by
  unfold update
  dsimp only
  split
  · rename_i ht
    erw [engine_eq]
    simp only [reference,bytes,atIndex,Tiles.update,Tiles.transform,Tiles.parallel_eq,Tiles.entry,
      Compact.words,distribute_eq,Vector.getElem_ofFn,ht.2, List.getElem_toArray]
    apply congrArg Table.build
    funext l
    split
    · rfl
    apply congrArg Vector.ofFn
    funext i
    apply congrArg (Proof.Seed.Octets.absorb (prior.get l)[i.val])
    apply congrArg (fun f => (List.finRange js.length).foldl f
      (ByteArray.emptyWithCapacity (js.length*8*8)))
    funext b j
    have get {A : Type} {n : Nat} (f : Fin n → A) (a : Fin n) :
        (Vector.ofFn f).get a = f a := Vector.getElem_ofFn a.isLt
    erw [get,Proof.Segmented.Rows.vector_get _ i,wordInverse_eq]
    rfl
  · rfl

end Uxn.ZK.Transparent.NativeTiles
