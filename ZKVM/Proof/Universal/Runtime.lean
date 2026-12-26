import ZKVM.Proof.Universal.Random

/-! Keep materialized evaluation tables in data structures. Lean
eta-expands a function-valued cache, which otherwise rebuilds the
whole table at each lookup. The compiler substitution is proved for
every witness, every random tape and every starting oracle. -/
namespace Uxn.ZK.Proof.Universal.Circuit
open Geometry Proximity Protocol Uxn.ZK.Proof.Additive
variable {n c h k l s : Nat}

abbrev Buffer (c h : Nat) := Uxn.ZK.Proof.Additive.Table (Cells c h) 4

@[noinline] def freeze (w : DataAt c h) : Buffer c h :=
  Table.build fun t => w (label c 0 (h+1) t)

def symbol (t : Buffer c h) (p : Point h) :=
  (t.get (select p)).get (localIndex p)

structure Outputs (c h s : Nat) where
  pairs : Vector (Buffer c h × Buffer c h) s
  blind : Buffer c h

@[noinline] def outputs {slots : Fin s → Row h} (gate : Air (grid c slots) (Fin (k+l)))
    (z : Scalar c h) (cells : Storage c h (k+l)) (r : Randomness c h k l s) : Outputs c h s :=
  ⟨Vector.ofFn fun j =>
    let pair := Geometry.solve gate z (atCosets cells) r.quotient j
    (freeze pair.1,freeze pair.2),
   freeze (Uxn.ZK.Proof.Additive.extend (Constraint.subspace c 0 (h+1))
     (Constraint.outside c 0 (h+1)) 0 r.left r.right)⟩

def outputsBoard (a : Storage c h k) (out : Outputs c h s) : Words c h k s
  | .inl i => board a i
  | .inr (j,false) => symbol out.pairs[j.val].1
  | .inr (j,true) => symbol out.pairs[j.val].2

theorem outputs_eq {slots : Fin s → Row h} (gate : Air (grid c slots) (Fin (k+l)))
    (z : Scalar c h) (cells : Storage c h (k+l)) (r : Randomness c h k l s) :
    outputsBoard cells (outputs gate z cells r) = Geometry.materialize gate z cells r.quotient := by
  funext j
  rcases j with i|⟨i,_|_⟩
  · rfl
  · simp only [outputsBoard,outputs,Vector.getElem_ofFn,Geometry.materialize]
    rfl
  · simp only [outputsBoard,outputs,Vector.getElem_ofFn,Geometry.materialize]
    rfl

variable (v : Circuit n c h k l s) (r : Randomness c h k l s)

@[noinline] def compressedFast (all : Words c h k s) (blind : Point h → Scalar c h)
    (d : Bits) : Fri.Cached (Scalar c h) (h+4) :=
  let aBits := d.toArray
  let f := FieldAt c h
  let weights := Vector.ofFn fun j : Fin (k+s*2) =>
    f.encode fun i => aBits[f.width*j.val + i.val]?.getD false
  Fri.cache (Interleave.mix blind all (fun t => weights.get (indexKey _ _ t)))

theorem compressed_eq (all : Words c h (k+l) s) (blind : Point h → Scalar c h) (d : Bits) :
    (compressedFast all blind d).get = Fri.buffer (compressed all blind d) := by
  let f := FieldAt c h
  let w : Fin (k+l+s*2) → f.K := Interleave.weights f _ d
  have eq : (fun t => (Vector.ofFn w).get (indexKey (k+l) s t)) = weight f d := by
    funext t
    change (Vector.ofFn w)[(indexKey _ _ t).val] = _
    rw [Vector.getElem_ofFn]
    rfl
  exact congrArg (fun u => (Fri.cache (Interleave.mix blind all u)).get) eq

def transmitFast (b a : Layer) (all : Words c h (k+l) s) (blind : Point h → Scalar c h)
    (salt : Point h → Bits) : RO.Read Transcript :=
  commitThen n [a,b] (draft 2 (mixExtra n c h (k+l) s) [] (pack all blind) salt)
    fun q => v.plan.prove [q,a,b] (compressedFast all blind q.reply).get

theorem transmit_eq : v.transmit = v.transmitFast := by
  funext b a all blind salt
  simp only [transmit,transmitFast,compressed_eq]

def fastStage (b a : Layer) (x : Storage c h k) (y : Storage c h l) : RO.Read Transcript :=
  let f := FieldAt c h
  let cells := together x y
  let out := outputs (v.gates (f.read b.reply)) (f.read a.reply) cells r
  v.transmitFast b a (outputsBoard cells out) (symbol out.blind) (r.salt 2)

theorem lastStage_eq : v.lastStage r = v.fastStage r := by
  funext b a x y
  simp only [lastStage,fastStage,outputs_eq,transmit_eq]
  rfl

def fast (label : Bits) (t : Witness c h k l) (r : Randomness c h k l s) : RO.Read Transcript :=
  let x := prepare t.before r.base
  commitThen n [] (draft 0 (scalarExtra n c h) label (board x) (r.salt 0)) fun b =>
    let y := prepare (t.after ((FieldAt c h).read b.reply)) r.aux
    commitThen n [b] (draft 1 (scalarExtra n c h) [] (board y) (r.salt 1)) fun a =>
      v.fastStage r b a x y

@[csimp] theorem prove_fast : @prove = @fast := by
  funext n c h k l s v label t r
  simp only [prove,fast,secondStage,lastStage_eq]

end Uxn.ZK.Proof.Universal.Circuit
