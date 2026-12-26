import ZKVM.Proof.Universal.Checker.Layout

/-! The application checks are compiled for all slots of the public
layout. Three message widths are checked even when there are no slots. -/
namespace Uxn.ZK.Proof.Universal.Checker
open Geometry Proximity Protocol Compute Decoding Checking Uxn.ZK.Proof.Stream
open Arithmetic (Value)

variable {I : Type} {u : Env I} {e : Source I} {n c h k l s : I → Nat}
    {v : (i : I) → Circuit (n i) (c i) (h i) (k i) (l i) (s i)}
    {ps : I → List Packet} {x : (i : I) → Point (h i)} {y : (i : I) → Scalar (c i) (h i)}
    {base aux proof : I → Message}

theorem one (q : Params e u) (pc : Count u c) (ph : Count u h)
    (pk : Count u k) (pl : Count u l) (p : Layout e u v)
    (data : Catalog u packet.view ps) (addr : Computes u (fun i => List.ofFn (x i)))
    (j : (i : I) → Fin (s i)) (idx : Count u (fun i => (j i).val))
    (baseBits : Computes u (fun i => (base i).reply)) (auxBits : Computes u (fun i => (aux i).reply)) :
    Flag e (fun i => (payload (ps i) 1 ((grid (c i) (v i).slots).shift (j i) (x i))).isSome &&
      gate (v i) (payload (ps i)) (x i) (base i) (aux i) (j i)) := by
  have slot := p.slot id j (Link.id _) q (Compute.Access.id _) idx
  obtain ⟨_,r,a,raw⟩ := q.extend slot ((q.size ph.bound).mono fun i =>
    by rw [List.length_ofFn]; exact le_rfl)
  have other := translate c (ph.pull a) (fun i => (v i).slots) j raw (addr.pull a)
  have got : Bit _ (fun i => (payload (ps i) 1 ((grid (c i) (v i).slots).shift (j i) (x i))).isSome) :=
    (fetch (ph.pull a) (data.pull a) other 1).flag
  have valid := equation (base := base) (aux := aux) r (pc.pull a) (ph.pull a)
    (pk.pull a) (pl.pull a) (p.pull (Link.id _) a) (data.pull a) (addr.pull a) j
    (idx.pull a) other (baseBits.pull a) (auxBits.pull a)
  exact Flag.binary (r.get got) valid (· && ·)

theorem application (q : Params e u) (pn : Count u n) (pc : Count u c) (ph : Count u h)
    (pk : Count u k) (pl : Count u l) (places : Count u s) (p : Layout e u v)
    (data : Catalog u packet.view ps) (addr : Computes u (fun i => List.ofFn (x i)))
    (top : Value u (fun i => FieldAt (c i) (h i)) y)
    (b : Piece e u base) (a : Piece e u aux) (z : Piece e u proof) :
    Flag e (fun i => checkLocal (v i).plan [proof i,aux i,base i]
      (Fri.openings ((ps i).map Packet.answer)) (x i) (y i)) := by
  have width := (Arithmetic.field pc (Count.const _ 0) ph.succ.succ).width
  have salt := (Count.const u 3).mul pn
  have extra := width.sub salt
  have total := (pk.add pl).add (places.mul (Count.const u 2))
  have wide := (width.mul total).sub salt
  have ok := ((sameCount b.extra extra).binary (sameCount a.extra extra) (· && ·)).binary
    (sameCount z.extra wide) (· && ·)
  have quotient : Bit u (fun i => (payload (ps i) 0 (x i)).isSome) := (fetch ph data addr 0).flag
  have current := (ok.binary (present ph data addr) (· && ·)).binary quotient (· && ·)
  have result := mix (proof := proof) pc ph pk pl places data addr z.reply
  have first := current.binary (result.equal top) (· && ·)
  let test := fun i j => (payload (ps i) 1 ((grid (c i) (v i).slots).shift j (x i))).isSome &&
    gate (v i) (payload (ps i)) (x i) (base i) (aux i) j
  have all : Flag e (fun i => (List.finRange _).all (test i)) := by
    refine q.all places test ?_
    intro J d w g j link r key idx
    exact one (base := fun i => base (g i)) (aux := fun i => aux (g i))
      r (pc.pull key) (ph.pull key) (pk.pull key) (pl.pull key) (p.pull link key)
      (data.pull key) (addr.pull key) j idx (b.reply.pull key) (a.reply.pull key)
  refine (Flag.binary (q.get first) all (· && ·)).congr fun i => ?_
  exact congrArg (fun b => [b]) (normalized (v i) (ps i) (x i) (y i) (base i) (aux i) (proof i))

private theorem three (ms : Prefix) (len : ms.length = 3) :
    [ms[0]'(by omega),ms[1]'(by omega),ms[2]'(by omega)] = ms := by
  obtain ⟨_, _, _, rfl⟩ := List.length_eq_three.mp len
  rfl

theorem Layout.localTest (p : Layout e u v) (pn : Count u n) (pc : Count u c)
    (ph : Count u h) (pk : Count u k) (pl : Count u l) (places : Count u s) :
    Local e u v := by
  intro J d w g x y older ps link q key msgs len data addr top
  let j := fun (t : Fin 3) i => (⟨t.val,by rw [len]; exact t.isLt⟩ : Fin (older i).length)
  have piece := fun t => msgs.atIndex q (j t) (Count.const w t.val)
  refine (application q (pn.pull key) (pc.pull key) (ph.pull key) (pk.pull key) (pl.pull key)
    (places.pull key) (p.pull link key) data addr top (piece 2) (piece 1) (piece 0)).congr fun i => ?_
  exact congrArg (fun ms => [checkLocal (v (g i)).plan ms
    (Fri.openings ((ps i).map Packet.answer)) (x i) (y i)]) (three _ (len i))

end Uxn.ZK.Proof.Universal.Checker
