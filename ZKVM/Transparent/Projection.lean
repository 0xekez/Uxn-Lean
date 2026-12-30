import ZKVM.Transparent.Adjoint
import ZKVM.Transparent.Subcube
import ZKVM.Transparent.NativeTiles

/-! Evaluate one band using the transposed high-address stages. The
private side arrives as coefficients, the mask as samples. While row
bits vary, pair one forward and one inverse stage. At the terminal
subtree take two scalar products, skipping zero private coefficients. -/
namespace Uxn.ZK.Transparent.Projection
open Proof.Universal Proof.Universal.Transform Proof.Universal.Wide
open Proof.Additive (Table Label)
open Proof.Proximity (VectorBits)
open Subcube (Cut)
open private OctetProduct.add OctetProduct.load OctetProduct.product from ZKVM.Transparent.OctetProduct
open OctetProduct (value)
open private WideColumn.Column WideColumn.Column.one WideColumn.Column.pair
  WideColumn.read WideColumn.write WideColumn.butterfly WideColumn.forward
  WideColumn.forward_eq WideColumn.write_read from ZKVM.Proof.Universal.Wide.Transform
open private Subcube.sweep Subcube.trim Subcube.last Subcube.trace Subcube.last_eq
  Subcube.projectTree from ZKVM.Transparent.Subcube
open private NativeTiles.recover from ZKVM.Transparent.NativeTiles
open private Proof.Segmented.Rows.vector from ZKVM.Proof.Segmented.Rows

variable {m d : Nat}

open Proof.Proximity.Binary

private theorem selfXor {n : Nat} (x : BitVec n) (h : x.toNat = 0) : x = x ^^^ x := by
  rw [BitVec.xor_self]
  apply BitVec.eq_of_toNat_eq
  simpa using h

private theorem zero_of_code (x : Prune.Field 9) (h : x.toNat = 0) : x = 0 :=
  (selfXor (n := 512) x h).trans ((Packed.binary (Packed.correct 9)).cancel x)

private def term (u v : W512) (x : Prune.Field 9) (y : W512) :=
  let right := v.mul y
  if x.toNat = 0 then right else (u.mul (W512.ofBits x)).xor right

private theorem skip_zero {K W : Type} [Field K] (f : W → K) (test : Prop) [Decidable test]
    (x u v : K) (a b : W) (zero : test → x = 0) (ha : f a = v) (hb : f b = u*x+v) :
    f (if test then a else b) = u*x+v := by
  split
  · rw [zero ‹_›,mul_zero,zero_add,ha]
  · exact hb

private theorem term_eq (u v x : Prune.Field 9) (y : W512) :
    value (term (W512.ofBits u) (W512.ofBits v) x y) = u*x + v*value y := by
  apply skip_zero
  · exact zero_of_code x
  · rw [OctetProduct.product,OctetProduct.load]
  · rw [OctetProduct.add,OctetProduct.product,OctetProduct.product,OctetProduct.load,OctetProduct.load,
      OctetProduct.load]

private def pairDot : {d : Nat} → WideColumn.Column d → WideColumn.Column d → Tree (Prune.Field 9) d →
    WideColumn.Column d → W512
  | _, WideColumn.Column.one u, WideColumn.Column.one v, .one x, WideColumn.Column.one y => term u v x y
  | _, WideColumn.Column.pair a b, WideColumn.Column.pair c e, .pair l r, WideColumn.Column.pair x y =>
    (pairDot a c l x).xor (pairDot b e r y)

private theorem pairDot_eq (u v a : Tree (Prune.Field 9) d) (b : WideColumn.Column d) :
    value (pairDot (WideColumn.read u) (WideColumn.read v) a b) =
      Adjoint.dot u a + Adjoint.dot v (WideColumn.write b) := by
  induction u with
  | one =>
    cases v; cases a; cases b
    simp only [WideColumn.read,pairDot,Adjoint.dot,WideColumn.write,term_eq]
    simp only [value]
  | pair _ _ il ir =>
    cases v; cases a; cases b
    simp only [WideColumn.read,pairDot,WideColumn.write,Adjoint.dot,OctetProduct.add,il,ir]
    rw [add_add_add_comm]

private inductive Stages : Nat → Nat → Type where
  | fixed {d : Nat} (u v : WideColumn.Column d) : Stages 0 d
  | split {m d : Nat} (x : Tree (Prune.Field 9) d) (y : Tree (Prune.Field 9) m) (next : Stages m d) : Stages (m+1) (d+1)

private def prepare (r : Prune.Field 9) : {m d : Nat} → Cut m d → Plan (Prune.Field 9) d → Plan (Prune.Field 9) d → Stages m d
  | _, _, .fix i, p, q =>
    .fixed (WideColumn.read (Adjoint.pull q i (1-r)))
      (WideColumn.read (Adjoint.push p (Adjoint.pull q i r)))
  | _, _, .vary t, .step x _ _ p, .step y _ _ q =>
    .split x (Subcube.projectTree t y) (prepare r t p q)

private def run : {m d : Nat} → Stages m d → Tree (Prune.Field 9) d → WideColumn.Column d → WideColumn.Column m
  | _, _, .fixed u v, a, b => WideColumn.Column.one (pairDot u v a b)
  | _, _, .split x y t, .pair a b, WideColumn.Column.pair u v =>
    let src := WideColumn.butterfly false x u v
    let dst := WideColumn.butterfly true y (run t a src.1) (run t b src.2)
    WideColumn.Column.pair dst.1 dst.2

private theorem injective : Function.Injective value := by
  intro x y h
  exact (NativeTiles.recover x).symm.trans
    ((congrArg W512.unpack (show x.bits = y.bits from h)).trans (NativeTiles.recover y))

private theorem fixed_eq (r : Prune.Field 9) (p q : Plan (Prune.Field 9) d) (j : VectorBits d)
    (a : Tree (Prune.Field 9) d) (b : WideColumn.Column d) :
    pairDot (WideColumn.read (Adjoint.pull q j (1-r)))
      (WideColumn.read (Adjoint.push p (Adjoint.pull q j r))) a b =
      Subcube.last r (Subcube.trace q j) (WideColumn.read a) (WideColumn.forward p b) := by
  apply injective
  rw [pairDot_eq,Adjoint.combined]
  have old := Subcube.last_eq r q j (WideColumn.read a) (WideColumn.forward p b)
  rw [WideColumn.write_read,WideColumn.forward_eq] at old
  exact old.symm

private theorem run_eq (r : Prune.Field 9) (u : Cut m d) (p q : Plan (Prune.Field 9) d)
    (a : Tree (Prune.Field 9) d) (b : WideColumn.Column d) :
    run (prepare r u p q) a b =
      Subcube.sweep r (Subcube.trim u q) (WideColumn.read a) (WideColumn.forward p b) := by
  induction u with
  | fix j =>
    simp only [prepare,run,Subcube.trim,Subcube.sweep,fixed_eq]
  | vary u ih =>
    cases p; cases q; cases a; cases b
    simp only [prepare,run,Subcube.trim,Subcube.sweep,WideColumn.read,WideColumn.forward,ih]

@[noinline] def band (p : Mix (Prune.Field 9) d) (l : Label) (q m : Nat) (le : m ≤ d)
    (x : Tree (Prune.Field 9) d) (b : WideColumn.Column d) :=
  let t := p.targets.get l
  Proof.Segmented.Rows.vector
    (WideColumn.write (run (prepare t.2 (Subcube.choose q m d le) p.right t.1) x b))

theorem band_eq (p : Mix (Prune.Field 9) d) (l : Label) (q m : Nat) (le : m ≤ d)
    (x : Tree (Prune.Field 9) d) (b : WideColumn.Column d) :
    band p l q m le x b = Subcube.transformed p l q m le (WideColumn.read x) b := by
  simp only [band,Subcube.transformed,run_eq]

end Uxn.ZK.Transparent.Projection
