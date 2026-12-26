import ZKVM.Proof.Universal.Checker.Normalize

/-! Decode the current and translated rows at an arbitrary sampled
position. The initial and auxiliary parts occupy separate packets. -/
namespace Uxn.ZK.Proof.Universal.Checker
open Proximity Geometry Protocol Compute Decoding Arithmetic
open Uxn.ZK.Proof.Domain (Known)

variable {I : Type} {u : Env I} {f : I → Binary} {c h k l j : I → Nat}
    {ps : I → List Packet} {x : (i : I) → Point (h i)} {d : I → Bits}

theorem translate {s : I → Nat} (c : I → Nat) (ph : Count u h)
    (places : (i : I) → Fin (s i) → Row (h i)) (t : (i : I) → Fin (s i))
    (slot : Computes u (fun i => List.ofFn (places i (t i))))
    (addr : Computes u (fun i => List.ofFn (x i))) :
    Computes u (fun i => List.ofFn ((grid (c i) (places i)).shift (t i) (x i))) := by
  refine Compute.ofFn (ph.succ.add (Count.const _ 3)) _ ?_
  intro J w g p access idx
  have bit := (addr.pull access).lookup p idx
  refine (bit.binary ((slot.pull access).atBit idx) xor).congr fun i => ?_
  simp only [List.getElem?_ofFn]
  simp only [grid,Cube.flip,Equiv.coe_fn_mk,xorBits,Cube.extend]
  split <;> rfl

theorem fetch (ph : Count u h) (data : Catalog u packet.view ps)
    (addr : Computes u (fun i => List.ofFn (x i))) (n : Nat) :
    Computes u (fun i => Checking.optional (payload (ps i) n (x i))) :=
  Checking.lookup data (ph.succ.succ.add (Count.const _ n)) addr

theorem present (ph : Count u h) (data : Catalog u packet.view ps)
    (addr : Computes u (fun i => List.ofFn (x i))) :
    Bit u (fun i => pair (payload (ps i)) (x i)) := by
  have left : Bit u (fun i => (payload (ps i) 2 (x i)).isSome) := (fetch ph data addr 2).flag
  have right : Bit u (fun i => (payload (ps i) 1 (x i)).isSome) := (fetch ph data addr 1).flag
  exact left.binary right (· && ·)

theorem readAt (w : Width u f) (data : Computes u d) (idx : Count u j) :
    Value u f (fun i => Circuit.readAt (f i) (d i) (j i)) :=
  Value.read w (data.drop (idx.mul w))

theorem unpack (w : Width u f) (pk : Count u k) (data : Computes u d) :
    Known u f (fun i => List.ofFn (Circuit.unpack (f i) (k i) (d i))) := by
  refine Known.ofFn w pk _ ?_
  intro J z g j access idx
  exact readAt (w.pull access) (data.pull access) idx

theorem join (w : Width u f) (pk : Count u k) (pl : Count u l) {a : I → Bits}
    (left : Computes u d) (right : Computes u a) :
    Known u f (fun i => List.ofFn (Circuit.join (f i) (k i) (l i) (d i) (a i))) := by
  simp only [Circuit.join,List.ofFn_fin_append]
  exact (unpack w pk left).append (unpack w pl right)

theorem rowData (w : Width u (fun i => FieldAt (c i) (h i)))
    (ph : Count u h) (pk : Count u k) (pl : Count u l)
    (data : Catalog u packet.view ps) (addr : Computes u (fun i => List.ofFn (x i))) :
    Known u (fun i => FieldAt (c i) (h i))
      (fun i => List.ofFn (row (c i) (k i) (l i) (payload (ps i)) (x i))) :=
  join w pk pl (fetch ph data addr 2).tail (fetch ph data addr 1).tail

end Uxn.ZK.Proof.Universal.Checker
