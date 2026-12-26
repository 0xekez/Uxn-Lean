import ZKVM.Proof.Universal.GateMachine.Interpolate

/-! Cache the statement-dependent quantities common to all rows of
a coset. Only the boot interpolant still depends on the query point. -/
namespace Uxn.ZK.Proof.Universal
open Compute Arithmetic Geometry AdjacentAir Sources Uxn.ZK.Proof.Stream

namespace GateMachine
open Uxn.ZK.Proof.Domain (Known symbols)

variable {I J : Type} {u : Env I} {w : Env J} {e : Source I} {g : J → I}
    {n c h : I → Nat} {x : I → PublicInput} {y : I → PublicOutput}
    {j : (i : I) → Fin (h i+1)} {a t : (i : I) → Scalar (c i) (h i)}

structure Terms (u : Env I) (n c h : I → Nat) (x : I → PublicInput) (y : I → PublicOutput)
    (a : (i : I) → Scalar (c i) (h i)) : Prop extends Statement u n x y where
  alpha : Value u (Producer.F c h) a
  valid : Bit u (fun i => decide ((x i).rom.size ≤ 0xff00))
  short : Bit u (fun i => decide ((y i).writes.length ≤ 2^h i))
  arguments : Value u (Producer.F c h)
    (fun i => ArgumentSlots.terminal (Producer.F c h i) (x i) (h i) (a i))
  writes : Value u (Producer.F c h)
    (fun i => Writes.digest (Producer.F c h i) (a i) (y i).writes)

theorem Terms.pull (p : Terms u n c h x y a) (b : Compute.Access u w g) :
    Terms w (n ∘ g) (c ∘ g) (h ∘ g) (x ∘ g) (y ∘ g) (fun i => a (g i)) :=
  ⟨p.toStatement.pull b,p.alpha.pull b,p.valid.pull b,p.short.pull b,
    p.arguments.pull b,p.writes.pull b⟩

theorem cacheTerms (q : Params e u) (head : Header e n x)
    (out : Stream.Produces e (fun i => Code.bits (y i)))
    (cap : Count u c) (height : Count u h) (z : Value u (Producer.F c h) a)
    (size : ∀ i, (Arguments.table (x i)).length ≤ 2^h i) :
    ∃ w, Params e w ∧ Compute.Access u w id ∧ Terms w n c h x y a := by
  have f : Ready u (Producer.F c h) := Arithmetic.field cap (.const _ 0) height.succ.succ
  have len := q.size f.width.bound
  obtain ⟨_,r,b,info⟩ := statement (y := y) q head out
  obtain ⟨_,v,k,valid⟩ := r.extend (rom head) (.const 1)
  obtain ⟨_,s,l,short⟩ := v.extend (fits (y := y) q height out) (.const 1)
  obtain ⟨_,d,m,args⟩ := s.extend (argument q height head f z size) (by
    simp only [Proximity.Binary.write_length]; exact len)
  obtain ⟨_,t,o,writes⟩ := d.extend (digest (y := y) q f z out) (by
    simp only [Proximity.Binary.write_length]; exact len)
  have tail := m.trans o
  have more := l.trans tail
  have init := k.trans more
  have access := b.trans init
  exact ⟨_,t,access,info.pull init,z.pull access,valid.pull more,short.pull tail,args.pull o,writes⟩

theorem bootKnown (q : Params e u) (p : Site u c h j t)
    (data : Stream.Produces e (fun i => Code.bits (x i).rom))
    (empty : Bit u (fun i => (x i).args.isEmpty)) :
    ∃ w, Params e w ∧ Compute.Access u w id ∧ Known w (Producer.F c h) (BootValues c h x t) := by
  have stream := interpolate q p (bootData (x := x) data (q.get empty))
  obtain ⟨_,r,l,known⟩ := q.extend stream (by
    simp only [BootValues,Uxn.ZK.Proof.Domain.length,List.length_ofFn]
    exact (Poly.const 34).mul (q.size p.ready.width.bound))
  exact ⟨_,r,l,(Count.const _ 34).congr (fun _ => by simp [BootValues]),known⟩

private def source (u : Env I) : Source I :=
  ⟨⟨u.scale,fun _ => 1,fun _ => Nat.one_pos⟩,u.data,.small u.small⟩

theorem bootShort (p : Site u c h j t) (data : Computes u (fun i => Code.bits (x i).rom))
    (empty : Bit u (fun i => (x i).args.isEmpty)) :
    Known u (Producer.F c h) (BootValues c h x t) := by
  have q : Params (source u) u := ⟨.data _,Poly.base⟩
  obtain ⟨a,z,⟨_,poly,le⟩,run⟩ :=
    interpolate q p (bootData (x := x) (q.get data) (q.get empty))
  exact ⟨(Count.const _ 34).congr (fun _ => by simp [BootValues]),
    a,z,poly.mono (fun i => by simpa [source] using le i),run⟩

end GateMachine

namespace Processor
open GateMachine
open Uxn.ZK.Proof.Domain (Known)

def Local (p : Processor) := ∀ {I : Type} {u : Env I} {n : I → Nat}
    {x : I → PublicInput} {y : I → PublicOutput},
    let c := fun i => p.cap (n i) (x i) (y i)
    let h := fun i => Limits.depth (n i) (x i)
    let v := fun i => p.build (n i) (c i) (x i) (y i)
    ∀ {j : (i : I) → Fin (h i+1)} {t : (i : I) → Scalar (c i) (h i)}
      (site : Site u c h j t), Statement u n x y →
      Count u (fun i => p.columns (n i) (x i) (y i)) →
      Checked site (fun i => (v i).layout) ∧ Producer.Peripherals.Ports u v

def Residuals (p : Processor) := ∀ {I : Type} {u : Env I} {n : I → Nat}
    {x : I → PublicInput} {y : I → PublicOutput},
    let c := fun i => p.cap (n i) (x i) (y i)
    let h := fun i => Limits.depth (n i) (x i)
    ∀ {j : (i : I) → Fin (h i+1)} {a t : (i : I) → Scalar (c i) (h i)}
      (site : Site u c h j t), Terms u n c h x y a →
      Count u (fun i => p.width (n i) (x i) (y i)) →
      Known u (Producer.F c h) (BootValues c h x t) →
      Checked site (fun i => (p.circuit (n i) (x i) (y i)).gates (a i))

end Processor
end Uxn.ZK.Proof.Universal
