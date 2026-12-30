import ZKVM.Transparent.Path

/-! Prepare the verifier once outside the parallel loop. The plan
contains the challenge-dependent gate evaluator and all column weights. -/
namespace Uxn.ZK.Transparent.Sample
open Proof.Universal Proof.Universal.Geometry Proof.Protocol
open Proof.Segmented.Gates (distribute distribute_eq)
open Proof.Universal.Circuit
open private Circuit.readFast from ZKVM.Proof.Universal.Wire
open private Proof.Segmented.Verify.check Proof.Segmented.Verify.plan Proof.Segmented.Verify.Plan.sample
  Proof.Segmented.Verify.samples Proof.Segmented.Verify.test
  Proof.Segmented.Verify.parallel_eq from ZKVM.Proof.Segmented.Verify
open private Lanes.pack from ZKVM.Transparent.Lanes
open private Fri.shaped from ZKVM.Proof.Universal.Fri.Test

variable {n c h k l s : Nat} (v : Circuit n c h k l s)

@[noinline] private def row (c h k l : Nat) (base aux : Span) :=
  let a := base.packed
  let b := aux.packed
  let x := Vector.ofFn fun j : Fin k => Scale.scalar c h a j.val
  let y := Vector.ofFn fun j : Fin l => Scale.scalar c h b j.val
  Vector.ofFn (Fin.append x.get y.get)

private theorem row_eq (c h k l : Nat) (base aux : Span) :
    row c h k l base aux = Circuit.loadRow (FieldAt c h) k l base.bits aux.bits := by
  rw [← Lanes.row_eq,row,Span.packed_eq,Span.packed_eq]
  rfl

@[noinline] private def check (gate : Air (grid c v.slots) (Fin (k+l)))
    (mix : List (Scalar c h) → Scalar c h) (weights : Key (k+l) s → Scalar c h)
    (i : Point h) (u : Scalar c h) (base aux : Span) (proof : Span) (data : List Span) : Bool :=
  let f := FieldAt c h
  let d := grid c v.slots
  let x := d.publicPoint i
  let r := row c h k l base aux
  let q := proof.packed
  let cols : Key (k+l) s → f.K := fun j => match j with
    | .inl t => r.get t
    | .inr (t,b) => Scale.scalar c h q (t.val*2+b.toNat)
  let ns := Span.translate c h k l s data
  let dz := d.zero x
  let split := d.splitter x
  decide (Scale.scalar c h q (s*2) + ∑ j, weights j * cols j = u) &&
    (List.finRange s).all fun j =>
      decide (mix (gate.run j x r.get (ns.get j)) =
        dz * (cols (.inr (j,false)) - split * cols (.inr (j,true))))

private theorem check_eq (gate : Air (grid c v.slots) (Fin (k+l)))
    (mix : List (Scalar c h) → Scalar c h) (weights : Key (k+l) s → Scalar c h)
    (i : Point h) (u : Scalar c h) (base aux : Span) (proof : Span) (data : List Span) :
    check v gate mix weights i u base aux proof data =
      Proof.Segmented.Verify.check v gate mix weights i u base.bits aux.bits proof.bits (data.map Span.bits) := by
  simp only [check,row_eq,Span.translate_eq,Span.readAt,Proof.Segmented.Verify.check,blinder,
    Circuit.read_eq,Circuit.readFast]
  rfl

private structure Plan (c h : Nat) where
  sample : Point h → Scalar c h → List Span → Bool

@[noinline] private def prepare (ms : Prefix) : Plan c h :=
  match ms with
  | [proof,aux,base] =>
    let f := FieldAt c h
    let weights := Lanes.load c h (k+l+s*2) proof.reply
    let gate := v.gates (f.read base.reply)
    let mix := OctetProduct.prepare (f.read aux.reply)
    let ok := base.commit.extra == scalarExtra n c h && aux.commit.extra == scalarExtra n c h &&
      proof.commit.extra == mixExtra n c h (k+l) s
    ⟨fun i u items => match items with
      | b::t::q::rest =>
        ok && check v gate mix.run (fun j => weights.get (indexKey _ _ j)) i u b t q rest
      | _ => false⟩
  | _ => ⟨fun _ _ _ => false⟩

private theorem prepare_eq (ms : Prefix) (i : Point h) (u : Scalar c h) (items : List Span) :
    (prepare v ms).sample i u items =
      Proof.Segmented.Verify.Plan.sample (Proof.Segmented.Verify.plan v ms) i u (items.map Span.bits) := by
  rcases ms with _ | ⟨_,_|⟨_,_|⟨_,_|_⟩⟩⟩ <;>
    simp only [prepare,Proof.Segmented.Verify.plan,Lanes.load_eq,OctetProduct.prepare_eq]
  rcases items with _ | ⟨_,_|⟨_,_|⟨_,_⟩⟩⟩ <;> simp only [List.map_cons,List.map_nil,check_eq]

private theorem fetch_eq (m : Nat) (get : Locate.Fetch) (xs : List Proof.Proximity.Address) :
    (xs.mapM (get ∘ Fri.shift m)).map (List.map Span.bits) =
      xs.mapM (Locate.bits get ∘ Fri.shift m) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.mapM_cons,List.mapM_cons,← ih]
    simp only [Function.comp_apply,Locate.bits]
    cases get (Fri.shift m a) <;> cases xs.mapM (get ∘ Fri.shift m) <;> rfl

@[noinline] private def batch (older : Prefix) (path : Point h → Option (Scalar c h))
    (draw : FriSupport.Queries n 0 (h+1)) (get : Locate.Fetch)
    (check : Point h → Scalar c h → List Span → Bool) :=
  (distribute 3 fun j =>
    let i := draw j
    match path i,
        (v.plan.ask older i).mapM (get ∘ Fri.shift (h+1+1)) with
    | some u, some ds => check i u ds
    | _,_ => false).toList.all id

private def run (m : Message) (ms : Prefix) (get : Locate.Fetch) :=
  let older := ms.drop (h+1)
  let path := Path.build c h m.commit (Fri.cached (FieldAt c h) ms) (h+1) le_rfl
  batch v older (path.packed get) (FriSupport.draw n 0 (h+1) m.reply) get (prepare v older).sample

private theorem run_eq (m : Message) (ms : Prefix) (get : Locate.Fetch) :
    run v m ms get = Proof.Segmented.Verify.samples v m ms (Locate.bits get) := by
  simp only [run,batch,Path.Levels.packed_eq,Path.build_eq c h _ _ _ v,distribute_eq,Vector.toList_ofFn,List.ofFn_eq_map,List.all_map,
    Function.id_comp,Proof.Segmented.Verify.samples,Proof.Segmented.Verify.parallel_eq,
    ← fetch_eq]
  apply congrArg (List.all (List.finRange (4*n)))
  funext j
  cases v.plan.descend m.commit (Fri.cached (FieldAt c h) ms) (Locate.bits get) (h+1) le_rfl
    (FriSupport.draw n 0 (h+1) m.reply j) <;>
    cases (v.plan.ask (ms.drop (h+1)) (FriSupport.draw n 0 (h+1) m.reply j)).mapM
      (get ∘ Fri.shift (h+1+1)) <;> simp [prepare_eq]

def test (label : Bits) (ms : Prefix) (ps : List Locate.Packet) : Bool :=
  (ms.getLast?.map (fun m => m.commit.data)) == some label &&
    match ms with
    | [] => false
    | m::tail => m.commit.extra == FriSupport.extra n 0 (h+1) && Fri.shaped n 3 (h+1) tail &&
        run v m tail (Locate.directory ps).lookup

theorem test_eq (label : Bits) (ms : Prefix) (ps : List Locate.Packet) :
    test v label ms ps = Proof.Segmented.Verify.test v label ms (ps.map Locate.Packet.expand) := by
  cases ms <;> simp only [test,Proof.Segmented.Verify.test,run_eq,Locate.lookup_eq]

end Uxn.ZK.Transparent.Sample
