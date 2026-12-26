import ZKVM.Proof.Universal.Materialize

/-! Whole-matrix prover. The second assignment may depend on the
memory challenge. Each mask and salt is an explicit argument, so
completeness cannot exclude an unlucky draw or oracle response. -/
namespace Uxn.ZK.Proof.Universal.Circuit
open Geometry Protocol Proximity Uxn.ZK.Proof.Additive

abbrev PrivateRows (c h k : Nat) := Mat (Fin k) (Row h) (Scalar c h)

structure Witness (c h k l : Nat) where
  before : PrivateRows c h k
  after : Scalar c h → PrivateRows c h l

structure Randomness (c h k l s : Nat) where
  base : Fin k → Cells c h
  aux : Fin l → Cells c h
  quotient : Fin s → Cells c h
  left : Cells c h
  right : Cells c h
  salt : Fin 3 → Point h → Bits

variable {n c h k l s : Nat} (v : Circuit n c h k l s)
    (label : Bits) (t : Witness c h k l) (r : Randomness c h k l s)

def Honest := ∀ a, (v.gates a).Valid (Fin.append t.before (t.after a))

def blindWord (r : Randomness c h k l s) :=
  expand (Uxn.ZK.Proof.Additive.extend (Constraint.subspace c 0 (h+1))
    (Constraint.outside c 0 (h+1)) 0 r.left r.right)

def commitThen (n : Nat) (older : List Layer) (d : Draft) (next : Layer → RO.Read Transcript) :
    RO.Read Transcript :=
  fun g =>
    let u := send n older d g
    next u.1 u.2

def transmit (b a : Layer) (all : Words c h (k+l) s) (blind : Point h → Scalar c h)
    (salt : Point h → Bits) : RO.Read Transcript :=
  commitThen n [a,b] (draft 2 (mixExtra n c h (k+l) s) [] (pack all blind) salt)
    (fun q => v.plan.prove [q,a,b] (Fri.buffer (compressed all blind q.reply)))

def lastStage (b a : Layer) (x : Storage c h k) (y : Storage c h l) : RO.Read Transcript :=
  let f := FieldAt c h
  let all := materialize (v.gates (f.read b.reply)) (f.read a.reply) (together x y) r.quotient
  v.transmit b a all (blindWord r) (r.salt 2)

def secondStage (b : Layer) (x : Storage c h k) : RO.Read Transcript :=
  let y := prepare (t.after ((FieldAt c h).read b.reply)) r.aux
  commitThen n [b] (draft 1 (scalarExtra n c h) [] (board y) (r.salt 1))
    (fun a => v.lastStage r b a x y)

def prove : RO.Read Transcript :=
  let x := prepare t.before r.base
  commitThen n [] (draft 0 (scalarExtra n c h) label (board x) (r.salt 0))
    (fun b => v.secondStage t r b x)

def Accepts (result : Transcript × Oracle) :=
  Protocol.verify n (v.check label) result.1 result.2 = (true,result.2)

variable {v label t r}

private theorem continueWith {m : Nat} {older : List Layer} {g : Oracle}
    (ready : Ready n g older) (id extra : Nat) (tag : Bits) (cells : Board c h m)
    (salt : Point h → Bits) (next : Layer → RO.Read Transcript)
    (step : ∀ layer g', Ready n g' (layer :: older) → Stored layer cells extra tag →
      v.Accepts label (next layer g')) :
    v.Accepts label (commitThen n older (draft id extra tag cells salt) next g) :=
  step _ _ (send_ready ready _) (stored n older id extra tag cells salt g)

private theorem finishBuffer {b a q : Layer} {g : Oracle}
    {before : Board c h k} {after : Board c h l}
    {all : Words c h (k+l) s} {noise : Point h → Scalar c h}
    (ready : Ready n g [q,a,b])
    (hb : Stored b before (scalarExtra n c h) label)
    (ha : Stored a after (scalarExtra n c h) [])
    (hq : Stored q (pack all noise) (mixExtra n c h (k+l) s) [])
    (orig : ∀ j, all (.inl j) = Fin.append before after j)
    (code : ∀ j, all j ∈ (grid c v.slots).code)
    (masked : noise ∈ (grid c v.slots).code)
    (ok : ∀ i t, (v.gates ((FieldAt c h).read b.reply)).check
      ((FieldAt c h).read a.reply) all i t) :
    v.Accepts label (v.plan.prove [q,a,b] (Fri.buffer (compressed all noise q.reply)) g) := by
  rw [Fri.buffer_eq]
  unfold Accepts
  exact v.finish ready hb ha hq orig code masked ok

private theorem columns_ok {x : Storage c h k} {y : Storage c h l}
    {alpha z : Scalar c h} (left : x = prepare t.before r.base)
    (right : y = prepare (t.after alpha) r.aux)
    (valid : v.Honest t) :
    let all := materialize (v.gates alpha) z (together x y) r.quotient
    (∀ j, all j ∈ (grid c v.slots).code) ∧
      ∀ i j, (v.gates alpha).check z all i j := by
  rw [left,right,together_eq,materialize_eq]
  exact Geometry.complete _ (valid _) _ _ _

theorem last_ok {b a : Layer} {g : Oracle} (ready : Ready n g [a,b])
    {x : Storage c h k} {y : Storage c h l}
    (hb : Stored b (board x) (scalarExtra n c h) label)
    (ha : Stored a (board y) (scalarExtra n c h) [])
    (left : x = prepare t.before r.base)
    (right : y = prepare (t.after ((FieldAt c h).read b.reply)) r.aux)
    (valid : v.Honest t) :
    v.Accepts label (v.lastStage r b a x y g) := by
  let f := FieldAt c h
  let alpha := f.read b.reply
  let z := f.read a.reply
  let all := materialize (v.gates alpha) z (together x y) r.quotient
  let blind := blindWord r
  have good := columns_ok (z := z) (r := r) (t := t) left right valid
  refine continueWith (v := v) (label := label) ready 2 (mixExtra n c h (k+l) s) [] (pack all blind) (r.salt 2)
    (fun q => v.plan.prove [q,a,b] (Fri.buffer (compressed all blind q.reply))) ?_
  intro q g' done hq
  exact finishBuffer (v := v) (all := all) (noise := blind) done hb ha hq
    (materialize_original (g := v.gates alpha) x y z r.quotient) good.1
    (expand_mask c v.slots r.left r.right) good.2

theorem second_ok {b : Layer} {g : Oracle} (ready : Ready n g [b])
    (hb : Stored b (board (prepare t.before r.base)) (scalarExtra n c h) label)
    (valid : v.Honest t) :
    v.Accepts label (v.secondStage t r b (prepare t.before r.base) g) := by
  let y := prepare (t.after ((FieldAt c h).read b.reply)) r.aux
  refine continueWith (v := v) (label := label) ready 1 (scalarExtra n c h) [] (board y) (r.salt 1)
    (fun a => v.lastStage r b a (prepare t.before r.base) y) ?_
  exact fun _ _ done ha => last_ok (t := t) (r := r) done hb ha rfl rfl valid

theorem complete (valid : v.Honest t) (label : Bits) (r : Randomness c h k l s) (g : Oracle) :
    v.Accepts label (v.prove label t r g) := by
  let x := prepare t.before r.base
  refine continueWith (v := v) (label := label) (ready_nil n g) 0 (scalarExtra n c h) label (board x) (r.salt 0)
    (fun b => v.secondStage t r b x) ?_
  exact fun _ _ ready hb => second_ok (r := r) ready hb valid

end Uxn.ZK.Proof.Universal.Circuit
