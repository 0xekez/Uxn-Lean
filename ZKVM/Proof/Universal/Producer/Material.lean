import ZKVM.Proof.Universal.Producer.Entropy

/-! Recover columns and row salts by stream selection. All column
indices have polynomial-size unary counters. A private or public row
index is represented in binary and stays inside the table operations. -/
namespace Uxn.ZK.Proof.Universal.Producer
open Compute Uxn.ZK.Proof.Stream Geometry Proximity Arithmetic Drawing
variable {I J : Type} {e : Source I} {a : Source J} {u : Env I} {z : Env J}
    {n c h k l s : I → Nat} {r : I → Coins}

abbrev Bank (e : Source I) (u : Env I) (c h : I → Nat) {m : I → Nat}
    (v : (i : I) → Fin (m i) → Cells (c i) (h i)) :=
  Cosets.Bank (n := c) (b := fun _ => 0) (h := fun i => h i+1) e u v

abbrev Cache (e : Source I) (u : Env I) (c h : I → Nat) {m : I → Nat}
    (v : (i : I) → Fin (m i) → DataAt (c i) (h i)) :=
  Cosets.Cache (n := c) (b := fun _ => 0) (h := fun i => h i+1) e u v

abbrev Randomness (c h k l s : I → Nat) :=
  (i : I) → Circuit.Randomness (c i) (h i) (k i) (l i) (s i)

structure Material (e : Source I) (u : Env I) (c h k l s : I → Nat)
    (m : Randomness c h k l s) : Prop where
  base : Bank e u c h (fun i => (m i).base)
  aux : Bank e u c h (fun i => (m i).aux)
  quotient : Bank e u c h (fun i => (m i).quotient)
  left : Batch.Stored e (F c h) (fun i => (m i).left)
  right : Batch.Stored e (F c h) (fun i => (m i).right)
  salt : ∀ j : Fin 3, Batch.Table e (fun i => (m i).salt j)

theorem Material.pull {m : Randomness c h k l s} (data : Material e u c h k l s m)
    {f : J → I} (link : Link e a f) (access : Compute.Access u z f) :
    Material a z (c ∘ f) (h ∘ f) (k ∘ f) (l ∘ f) (s ∘ f) (fun j => m (f j)) :=
  ⟨data.base.pull link access,data.aux.pull link access,data.quotient.pull link access,
    data.left.pull link,data.right.pull link,fun j => (data.salt j).pull link⟩

def Supplied (e : Source I) (n c h k l s : I → Nat) (r : I → Coins) :=
  Stream.Produces e (fun i => Entropy.data (n i) (c i) (h i) (k i) (l i) (s i) (r i))

namespace Supplied
variable (d : Supplied e n c h k l s r)
include d

theorem pull {f : J → I} (link : Link e a f) :
    Supplied a (n ∘ f) (c ∘ f) (h ∘ f) (k ∘ f) (l ∘ f) (s ∘ f) (r ∘ f) :=
  Stream.Produces.pull d link

theorem column (p : Shape e u n c h k l s)
    (j : (i : I) → Fin (k i+l i+s i+2)) (idx : Count u (fun i => (j i).val)) :
    Batch.Stored e (F c h) (fun i => Circuit.sample (c i) (h i) (r i) (j i).val) := by
  have out := Drawing.select (Stream.Produces.first d) j (p.params.counter idx)
  exact ⟨p.params.counter p.height,
    ⟨_,p.params.size p.ready.width.bound,fun _ _ => (Binary.write_length ..).le⟩,out⟩

theorem material (p : Shape e u n c h k l s) :
    Material e u c h k l s (fun i => Circuit.random (n i) (c i) (h i) (k i) (l i) (s i) (r i)) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro J a z f j link sub access idx
    exact (d.pull link).column (p.pull link sub access)
      (fun i => ⟨(j i).val,by simp only [Function.comp_apply]; have := (j i).isLt; omega⟩) idx
  · intro J a z f j link sub access idx
    exact (d.pull link).column (p.pull link sub access)
      (fun i => ⟨k (f i)+(j i).val,by simp only [Function.comp_apply]; have := (j i).isLt; omega⟩)
      ((p.base.pull access).add idx)
  · intro J a z f j link sub access idx
    exact (d.pull link).column (p.pull link sub access)
      (fun i => ⟨k (f i)+l (f i)+(j i).val,by simp only [Function.comp_apply]; have := (j i).isLt; omega⟩)
      (((p.base.add p.aux).pull access).add idx)
  · exact d.column p (fun i => ⟨k i+l i+s i,by omega⟩) ((p.base.add p.aux).add p.shifts)
  · exact d.column p (fun i => ⟨k i+l i+s i+1,by omega⟩) ((p.base.add p.aux).add p.shifts).succ
  · intro j
    exact ⟨p.params.counter p.dim,⟨_,p.params.size p.saltWidth.bound,fun _ _ => List.length_ofFn.le⟩,
      Drawing.select (Stream.Produces.second d).first (fun _ => j)
        (p.params.counter (Count.const _ j.val))⟩

theorem challenge : Stream.Produces e (fun i =>
    Privacy.choose (n i) (c i) (h i) (k i) (l i) (s i) (r i)) :=
  (Stream.Produces.second d).second

end Supplied

theorem supplied (p : Shape e u n c h k l s) :
    Supplied (Entropy.plan p).source (n ∘ Prod.fst) (c ∘ Prod.fst) (h ∘ Prod.fst)
      (k ∘ Prod.fst) (l ∘ Prod.fst) (s ∘ Prod.fst) (fun j => j.2.1) :=
  (Entropy.plan p).result.congr fun _ => Entropy.layout ..

end Uxn.ZK.Proof.Universal.Producer
