import ZKVM.Proof.Universal.Indexed
import ZKVM.Proof.Universal.Fri.Test

/-! The three commitments preceding scalar FRI store the chronological
and sorted witness columns, their running products, and the composed
quotients with a random blinder. All three layers have the same address
space. -/
namespace Uxn.ZK.Proof.Universal
open Geometry Proximity Protocol

def scalarExtra (n c h : Nat) := (FieldAt c h).width - 3*n

structure Circuit (n c h k l s : Nat) where
  slots : Fin s → Row h
  gates : Scalar c h → Air (grid c slots) (Fin (k+l))
  /-- The only values needed from a translated row are auxiliary cells.
  All base cells are authenticated once, at the query itself. -/
  localRight : ∀ a j x r (b b' : Fin k → Scalar c h) (t : Fin l → Scalar c h),
    (gates a).run j x r (Fin.append b t) = (gates a).run j x r (Fin.append b' t)
  wide : n + (2*n + FriSupport.foldExtra n 0 (h+1)) ≤ (FieldAt c h).width
  mix : MixFits n c h (k+l) s
  size : ∀ a, (gates a).count ≤ 2^(2*n + scalarExtra n c h)

namespace Circuit
variable {n c h k l s : Nat} (v : Circuit n c h k l s)

include v in
theorem width : n + (2*n + scalarExtra n c h) = (FieldAt c h).width := by
  have := v.wide
  unfold scalarExtra
  omega

def readAt (f : Binary) (d : Bits) (j : Nat) := f.read (d.drop (j*f.width))

private def readFast (f : Binary) (d : Bits) : Nat → f.K :=
  let a := d.toArray
  fun j => f.encode fun i => a[j*f.width + i.val]?.getD false

@[csimp] theorem read_eq : readAt = readFast := by
  funext f d j
  simp only [readAt,Binary.read,List.getElem?_drop,readFast,List.getElem?_toArray]

theorem read_encode (f : Binary) (value : Fin k → f.K) (salt : Bits) (j : Fin k) :
    readAt f (Columns.encodeRow f value salt) j.val = value j := by
  obtain ⟨_,eq⟩ := Columns.segment (fun i => f.write (value i)) (fun i => f.write_length _) j salt
  exact (congrArg f.read eq).trans (f.read_first _ _)

def unpack (f : Binary) (m : Nat) (d : Bits) : Fin m → f.K :=
  let a := readAt f d
  fun j => a j.val

def join (f : Binary) (k l : Nat) (base aux : Bits) :=
  Fin.append (unpack f k base) (unpack f l aux)

def full (f : Binary) (k l s : Nat) (base aux proof : Bits) : Key (k+l) s → f.K :=
  let a := join f k l base aux
  let q := readAt f proof
  fun j => match j with
    | .inl i => a i
    | .inr (i,b) => q (i.val*2 + b.toNat)

def blinder (f : Binary) (s : Nat) (proof : Bits) := readAt f proof (s*2)

def readMatrix (c h k : Nat) (rows : Protocol.Rows) : Mat (Fin k) (Point h) (Scalar c h) :=
  fun j i => unpack (FieldAt c h) k (rows i) j

def matrix (c h k l s : Nat) (base aux proof : Protocol.Rows) :
    Mat (Key (k+l) s) (Point h) (Scalar c h) :=
  fun j i => full (FieldAt c h) k l s (base i) (aux i) (proof i) j

def mask (c h s : Nat) (proof : Protocol.Rows) : Point h → Scalar c h :=
  fun i => blinder (FieldAt c h) s (proof i)

/-- Three current leaves and just the narrow auxiliary leaf at each translation. -/
def addr (p : Nat) (i : Point h) : Address := ⟨p,h+1+(0+3),i⟩

def ask (i : Point h) :=
  addr 2 i :: addr 1 i :: addr 0 i ::
    List.ofFn (fun a => addr 1 ((grid c v.slots).shift a i))

def atShift (f : Binary) (k l s : Nat) (data : List Bits) :
    Fin s → Fin (k+l) → f.K :=
  let a := data.toArray
  fun j => join f k l [] (a[j.val]?.getD [])

def evalRow (a z : Scalar c h) (w : Key (k+l) s → Scalar c h)
    (i : Point h) (u : Scalar c h) (base aux proof : Bits) (data : List Bits) : Bool :=
  let f := FieldAt c h
  let d := grid c v.slots
  let x := d.publicPoint i
  let cols := full f k l s base aux proof
  let shifted := atShift f k l s data
  decide (blinder f s proof + ∑ j, w j * cols j = u) &&
    (List.finRange s).all fun j =>
      decide (fold z ((v.gates a).run j x (fun t => cols (.inl t)) (shifted j)) =
        d.zero x * (cols (.inr (j,false)) - d.splitter x * cols (.inr (j,true))))

def eval (ms : Prefix) (i : Point h) (u : Scalar c h) (items : List Bits) : Bool :=
  match ms,items with
  | [proof,aux,base], b :: a :: q :: rest =>
    base.commit.extra == scalarExtra n c h && aux.commit.extra == scalarExtra n c h &&
    proof.commit.extra == mixExtra n c h (k+l) s &&
    v.evalRow ((FieldAt c h).read base.reply) ((FieldAt c h).read aux.reply)
      (weight (FieldAt c h) proof.reply) i u b a q rest
  | _,_ => false

/-- Row decoding is shared across all references to the same column.
The wire representation is still the specified little-endian bit list. -/
@[noinline] def load (f : Binary) (m : Nat) (bs : Bits) : Vector f.K m :=
  let a := bs.toArray
  Vector.ofFn fun i => f.encode fun t => a[i.val*f.width+t.val]?.getD false

private theorem getOfFn {m : Nat} (f : Fin m → α) (i : Fin m) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn ..

theorem load_eq (f : Binary) (m : Nat) (bs : Bits) :
    (load f m bs).get = unpack f m bs := by
  funext i
  simp only [load,getOfFn,unpack,read_eq,readFast]

@[noinline] def loadRow (f : Binary) (k l : Nat) (b a : Bits) : Vector f.K (k+l) :=
  let base := load f k b
  let aux := load f l a
  Vector.ofFn (Fin.append base.get aux.get)

theorem loadRow_eq (f : Binary) (k l : Nat) (b a : Bits) :
    (loadRow f k l b a).get = join f k l b a := by
  simp only [loadRow,load_eq,join]
  funext i
  exact Vector.getElem_ofFn ..

@[noinline] def neighbors (f : Binary) (k l s : Nat) (data : List Bits) :
    Vector (Fin (k+l) → f.K) s :=
  let a := data.toArray
  let blank := unpack f k []
  Vector.ofFn fun i => Fin.append blank (load f l (a[i.val]?.getD [])).get

theorem neighbors_eq (f : Binary) (k l s : Nat) (data : List Bits) :
    (neighbors f k l s data).get = atShift f k l s data := by
  funext j
  simp only [neighbors,getOfFn,load_eq,atShift,join]

private def checkRow (a z : Scalar c h) (w : Key (k+l) s → Scalar c h)
    (i : Point h) (u : Scalar c h) (base aux proof : Bits) (data : List Bits) : Bool :=
  let f := FieldAt c h
  let d := grid c v.slots
  let x := d.publicPoint i
  let r := loadRow f k l base aux
  let q := proof.toArray
  let cols : Key (k+l) s → f.K := fun j => match j with
    | .inl t => r.get t
    | .inr (t,b) => f.encode fun y => q[(t.val*2+b.toNat)*f.width+y.val]?.getD false
  let ns := neighbors f k l s data
  let gate := v.gates a
  let dz := d.zero x
  let split := d.splitter x
  decide (blinder f s proof + ∑ j, w j * cols j = u) &&
    (List.finRange s).all fun j =>
      decide (fold z (gate.run j x r.get (ns.get j)) =
        dz * (cols (.inr (j,false)) - split * cols (.inr (j,true))))

private theorem checkRow_eq : @evalRow n c h k l s = @checkRow n c h k l s := by
  funext v a z w i u b y p data
  unfold evalRow checkRow
  simp only [loadRow_eq,full,read_eq,readFast]
  rw [← neighbors_eq]

private def fastEval (ms : Prefix) (i : Point h) (u : Scalar c h) (items : List Bits) : Bool :=
  match ms,items with
  | [proof,aux,base], b :: a :: q :: rest =>
    let f := FieldAt c h
    let weights := load f (k+l+s*2) proof.reply
    base.commit.extra == scalarExtra n c h && aux.commit.extra == scalarExtra n c h &&
    proof.commit.extra == mixExtra n c h (k+l) s &&
    v.checkRow (f.read base.reply) (f.read aux.reply)
      (fun j => weights.get (indexKey _ _ j)) i u b a q rest
  | _,_ => false

@[csimp] theorem eval_eq : @eval = @fastEval := by
  funext n c h k l s v ms i u items
  unfold eval fastEval
  split
  · rw [checkRow_eq]
    simp only [weight,Function.comp_def,load,getOfFn,Interleave.weights,Nat.mul_comm]
  · rfl

def plan : Fri.Plan (FieldAt c h) n 3 (h+1) where
  domain := layers c h
  fits := v.wide
  ask _ := v.ask
  eval := v.eval

end Circuit
end Uxn.ZK.Proof.Universal
