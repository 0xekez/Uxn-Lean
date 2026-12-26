import ZKVM.Proof.Universal.GateMachine.Physical
import ZKVM.Proof.Universal.Relay.Read
import ZKVM.Proof.Universal.Relay.Bundle
import ZKVM.Proof.Universal.Relay.Machine

/-! Compute the old zero-shift checks, the six Horner pins, and the
compressed successor checks from the opened cells. -/
namespace Uxn.ZK.Proof.Universal.GateMachine
open Compute Arithmetic Geometry AdjacentAir
open AdjacentAir.Peripherals (coreWire)
open Uxn.ZK.Proof.Domain (Known)
variable {I : Type} {u : Env I} {c h k l : I → Nat}
    {j : (i : I) → Fin (h i+1)} {t z : (i : I) → Scalar (c i) (h i)}
    {site : Site u c h j t}

private theorem filtered {g : Codes c h k} (ok : Checked site g)
    (keep : (i : I) → Fin (h i+1) → Bool) (test : Bit u (fun i => keep i (j i))) :
    Checked site (fun i => Relay.restrict (g i) (keep i)) := by
  intro r s left right
  refine Known.cases test ?_ ?_
  · refine ((ok r s left right).pull ((Compute.Access.id u).on _)).eq ?_
    intro i
    simp only [Relay.restrict,i.property,if_true]
  · refine (Known.none _ _).eq ?_
    intro i
    simp only [Relay.restrict,i.property,Bool.false_eq_true,if_false]

private theorem current {g : Codes c h (fun i => k i+8)} (ok : Checked site g)
    (cols : Count u k) : Checked site (fun i => Relay.current (g i)) := by
  refine (filtered ok (fun _ a => decide (a.val = 0)) (site.index.eq (.const _ 0))).rewire
    (fun i => Relay.old (k i)) ?_
  intro r data
  refine Vec.pick data site.ready.width (cols.add (.const _ 8)) _ (.const _ 0) ?_
  intro i a
  cases a using Fin.addCases <;> simp [Relay.old,Relay.eight,Relay.front,Relay.aux]

private theorem auxCell (site : Site u c h j t) (cols : Count u k)
    {r : Rows c h (fun i => k i+14)} (data : Read u c h r) (a : Fin 14) :
    Value u (Producer.F c h) (fun i => r i (Relay.aux (k i) a)) :=
  (Vec.right data site.ready.width cols).lookup site.ready.width (fun _ => a) (.const _ a.val)

private theorem edge {v : (i : I) → Relay.Pair (c i) (h i) (k i) (l i)}
    (site : Site u c h j t) (cols : Count u k) (alpha : Value u (Producer.F c h) z)
    (read : ReadPair u v) (a b : Fin 14) :
    Evaluated site (fun i => Relay.edge (v i) (z i) a b) where
  body r data := by
    have front := Vec.left data site.ready.width cols
    have left := (read.1 _ front).horner site.ready alpha
    have right := (read.2 _ front).horner site.ready alpha
    simp only [Relay.edge,Block.append,Relay.pin,Relay.digest_eq]
    exact (Known.singleton ((auxCell site cols data a).sub left)).append
      (Known.singleton ((auxCell site cols data b).sub right))
  entry _ _ := Known.none _ _
  exit _ _ := Known.none _ _
  input _ data := Vec.singleton (auxCell site cols data a)
  output _ data := Vec.singleton (auxCell site cols data b)

private theorem check {v : (i : I) → Relay.Pair (c i) (h i) (k i) (l i)}
    (site : Site u c h j t) (cols : Count u k) (alpha : Value u (Producer.F c h) z)
    (read : ReadPair u v) (a b : Fin 14) (page : Bool) :
    Checked site (fun i => Relay.check (v i) (z i) a b page) :=
  filtered (edge site cols alpha read a b).air (fun _ => Relay.routeAt page)
    ((site.index.le (.const _ 4)).unary (fun bit => !page || bit))

private theorem scanLayout {v : (i : I) → Relay.Pair (c i) (h i) 8 4}
    (site : Site u c h j t) (cols : Count u k) (read : ReadPair u v) :
    Evaluated site (fun i => Relay.scan (v i) (k i)) where
  body _ _ := Known.none _ _
  entry _ _ := Known.none _ _
  exit _ _ := Known.none _ _
  input _ data := read.1 _ (Vec.left (m := fun _ => 8) (n := fun _ => 6)
    (Vec.right data site.ready.width cols) site.ready.width (.const _ 8))
  output _ data := read.2 _ (Vec.left (m := fun _ => 8) (n := fun _ => 6)
    (Vec.right data site.ready.width cols) site.ready.width (.const _ 8))

private theorem pullCore {v : (i : I) → Relay.Pair (c i) (h i) (k i) (l i)}
    (site : Site u c h j t) (cols : Count u k) (read : ReadPair u v) :
    ReadPair u (fun i => (v i).pull (coreWire (h i) (k i))) :=
  ⟨fun _ data => read.1 _ (Vec.left data site.ready.width cols),
    fun _ data => read.2 _ (Vec.left data site.ready.width cols)⟩

theorem checkedBundle {x : I → PublicInput} {y : I → PublicOutput} {m n : I → Nat}
    {v : (i : I) → Peripherals.Core (c i) (h i) (k i) (x i)}
    {p : (i : I) → Relay.Routing (v i) (m i) (n i)}
    (site : Site u c h j t) (cols : Count u k) (alpha : Value u (Producer.F c h) z)
    (cpu : ReadPair u (fun i => (p i).page)) (host : ReadPair u (fun i => (p i).host))
    (ok : Checked site (fun i => Peripherals.layout (v i) (y i) (z i))) :
    Checked site (fun i => Relay.gates (p i) (y i) (z i)) := by
  have num := widthCount site.height cols
  exact (current ok num).append <|
    (check site num alpha (pullCore site cols cpu) 8 9 true).append <|
    (check site num alpha (pullCore site cols host) 10 11 false).append <|
    (check site num alpha (memPair site cols) 12 13 false).append
      (scanLayout site num (scanPair site)).air

end Uxn.ZK.Proof.Universal.GateMachine
