import ZKVM.Proof.Universal.Privacy.Disclosure
import ZKVM.Proof.Universal.Runtime

/-!
The first two rounds send independent masked zero columns. This lets
both challenges use the unchanged read-only oracle. Only the weighting
challenge needs programming. Hiding.program uses Oracle.answer, which
preserves the chooser's answers whenever a key already exists.
-/
namespace Uxn.ZK.Proof.Universal
open Geometry Proximity Protocol
open Uxn.ZK.Proof.Additive (board cache)

variable {n c h k l s : Nat}

namespace Privacy

def mixBits (n c h k s : Nat) := n + (2*n + mixExtra n c h k s)

def choose (n c h k l s : Nat) (bits : Coins) :=
  List.ofFn fun i : Fin (mixBits n c h (k+l) s) =>
    bits (Circuit.tapeLength n c h k l s + i.val)

def program (n : Nat) (older : List Layer) (d : Draft) (reply : Bits) : RO.Read Layer := do
  let tree ← RO.Merkle.build (3*n) d.id d.height d.rows
  let m : Layer := ⟨d.height,d.id,tree,d.data,d.extra,reply⟩
  Hiding.program (Protocol.frame n m.commit (older.map Layer.message)) reply
  return m

variable (v : Circuit n c h k l s) (r : Circuit.Randomness c h k l s)

/-- For the simulated witness, cache all public cosets of the masked zero columns. -/
def blanks : Storage c h (k+l) :=
  prepare (fun _ _ => 0) (Fin.append r.base r.aux)

def fakeRows (alpha z : Scalar c h) (x : Storage c h (k+l)) (hi : Storage c h s) :
    Circuit.Words c h (k+l) s :=
  fun key => match key with
  | .inl j => board x j
  | .inr (j,false) => low (v.gates alpha) z (board x) (board hi) j
  | .inr (j,true) => board hi j

@[noinline] def draw (x : Storage c h (k+l)) (alpha z : Scalar c h) (d : Bits) :
    View c h (k+l) s :=
  let hi := cache (fun j => Hiding.short (r.quotient j))
  let y := fakeRows v alpha z x hi
  let top := Circuit.freeze (Uxn.ZK.Proof.Additive.extend (Constraint.subspace c 0 (h+1))
    (Constraint.outside c 0 (h+1)) 0 r.left r.right)
  let scalar := Circuit.symbol top
  let contribution := Circuit.compressedFast y (fun _ => 0) d
  ⟨y,fun i => scalar i - contribution.get i,scalar⟩

theorem draw_eq (alpha z : Scalar c h) (d : Bits) :
    draw v r (blanks r) alpha z d = simulated v alpha z d r := by
  simp only [draw,Circuit.compressed_eq,Fri.buffer_eq,Circuit.compressed,Interleave.mix,zero_add]
  have eq : fakeRows v alpha z (blanks r) (cache (fun j => Hiding.short (r.quotient j))) =
      simulateRows (v.gates alpha) z (coins r).1.1 := by
    funext j
    rcases j with i|⟨i,_|_⟩ <;> rfl
  rw [eq]
  rfl

def first (x : Storage c h (k+l)) (j : Fin k) := board x (Fin.castAdd l j)
def second (x : Storage c h (k+l)) (j : Fin l) := board x (Fin.natAdd k j)

theorem first_eq (alpha z : Scalar c h) (d : Bits) :
    base k l (simulated v alpha z d r) = first (blanks r) := rfl

theorem second_eq (alpha z : Scalar c h) (d : Bits) :
    aux k l (simulated v alpha z d r) = second (blanks r) := rfl

def final (salt : Point h → Bits) (b a : Layer) (d : Bits) (x : View c h (k+l) s) : RO.Read Transcript := do
  let q ← program n [a,b]
    (Circuit.draft 2 (mixExtra n c h (k+l) s) [] (Circuit.pack x.columns x.mask) salt) d
  v.plan.prove [q,a,b] x.top

def simulateWith (label d : Bits) : RO.Read Transcript :=
  let x := blanks r
  Circuit.commitThen n [] (Circuit.draft 0 (scalarExtra n c h) label (first x) (r.salt 0))
    fun b => Circuit.commitThen n [b]
      (Circuit.draft 1 (scalarExtra n c h) [] (second x) (r.salt 1)) fun a =>
        let f := FieldAt c h
        final v (r.salt 2) b a d (draw v r x (f.read b.reply) (f.read a.reply) d)

end Privacy

def Circuit.simulate (v : Circuit n c h k l s) (label : Bits) (bits : Coins) :
    RO.Read Transcript :=
  Privacy.simulateWith v (Circuit.random n c h k l s bits)
    label (Privacy.choose n c h k l s bits)

end Uxn.ZK.Proof.Universal
