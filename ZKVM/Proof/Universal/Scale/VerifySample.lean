import ZKVM.Proof.Universal.Pinned

/-! The sampling challenges and all column weights are shared across
the sampled points. Decode the reply vector once. -/
namespace Uxn.ZK.Proof.Universal.Scale.Inspect
open Protocol Geometry
open private Circuit.fastEval Circuit.checkRow from ZKVM.Proof.Universal.Wire
variable {n c h k l s : Nat} (v : Circuit n c h k l s)

open Circuit Proximity

/-- Decode each auxiliary row into a vector before constructing any
column accessor. A function-valued table can otherwise decode the
entire row on every call of the accessor. -/
@[noinline] private def translated (f : Binary) (k l s : Nat) (data : List Bits) :
    Vector (Fin (k+l) → f.K) s :=
  let a := data.toArray
  let rows := Vector.ofFn fun i : Fin s => load f l (a[i.val]?.getD [])
  let blank := unpack f k []
  Vector.ofFn fun i => Fin.append blank (rows.get i).get

private theorem translated_eq (f : Binary) (k l s : Nat) (data : List Bits) :
    translated f k l s data = neighbors f k l s data := by
  apply Vector.ext
  intro i hi
  have get {α : Type} (g : Fin s → α) (j : Fin s) : (Vector.ofFn g).get j = g j :=
    Vector.getElem_ofFn ..
  simp only [translated,neighbors,Vector.getElem_ofFn,get]

private def check (a z : Scalar c h) (w : Key (k+l) s → Scalar c h)
    (i : Point h) (u : Scalar c h) (base aux proof : Bits) (data : List Bits) : Bool :=
  let f := FieldAt c h
  let d := grid c v.slots
  let x := d.publicPoint i
  let r := loadRow f k l base aux
  let q := proof.toArray
  let cols : Key (k+l) s → f.K := fun j => match j with
    | .inl t => r.get t
    | .inr (t,b) => f.encode fun y => q[(t.val*2+b.toNat)*f.width+y.val]?.getD false
  let ns := translated f k l s data
  let gate := v.gates a
  let dz := d.zero x
  let split := d.splitter x
  decide (blinder f s proof + ∑ j, w j * cols j = u) &&
    (List.finRange s).all fun j =>
      decide (fold z (gate.run j x r.get (ns.get j)) =
        dz * (cols (.inr (j,false)) - split * cols (.inr (j,true))))

private theorem check_eq : @check n c h k l s = @Circuit.checkRow n c h k l s := by
  funext v a z w i u b t q items
  simp only [check,Circuit.checkRow,translated_eq]
  rfl

private structure Prepared (c h : Nat) where
  check : Point h → Scalar c h → List Bits → Bool

@[noinline] private def prepare (ms : Prefix) : Prepared c h :=
  match ms with
  | [proof,aux,base] =>
    let f := FieldAt c h
    let weights := Circuit.load f (k+l+s*2) proof.reply
    let a := f.read base.reply
    let z := f.read aux.reply
    let ok := base.commit.extra == scalarExtra n c h && aux.commit.extra == scalarExtra n c h &&
      proof.commit.extra == mixExtra n c h (k+l) s
    ⟨fun i u items => match items with
      | b::t::q::rest =>
        ok && check v a z (fun j => weights.get (indexKey _ _ j)) i u b t q rest
      | _ => false⟩
  | _ => ⟨fun _ _ _ => false⟩

private theorem prepare_eq (ms : Prefix) : (prepare v ms).check = v.eval ms := by
  funext i u items
  rw [Circuit.eval_eq]
  simp only [prepare,check_eq]
  rcases ms with _ | ⟨p,_|⟨a,_|⟨b,_|_⟩⟩⟩ <;>
    rcases items with _ | ⟨x,_|⟨y,_|⟨z,rest⟩⟩⟩ <;> rfl

def samples (m : Message) (ms : Prefix) (get : Fri.Fetch) : Bool :=
  let older := ms.drop (h+1)
  let e := prepare v older
  let z := Fri.cached (FieldAt c h) ms
  let draw := FriSupport.draw n 0 (h+1) m.reply
  (List.finRange (4*n)).all fun k =>
    let i := draw k
    match v.plan.descend m.commit z get (h+1) (le_refl _) i,
        (v.plan.ask older i).mapM (get ∘ Fri.shift (h+1+1)) with
    | some u, some ds => e.check i u ds
    | _,_ => false

theorem samples_eq (m : Message) (ms : Prefix) (get : Fri.Fetch) :
    samples v m ms get = v.plan.samples m ms get := by
  simp only [samples,prepare_eq,Fri.Plan.samples,Fri.Plan.probe]
  apply congrArg (List.all _)
  funext i
  split <;> simp_all only [Circuit.plan]
  rename_i miss
  split
  · next first second => exact False.elim (miss _ _ first second)
  · rfl

end Uxn.ZK.Proof.Universal.Scale.Inspect
