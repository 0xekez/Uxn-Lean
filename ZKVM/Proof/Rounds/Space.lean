import ZKVM.Proof.Rounds.Log

/-! Bound the working transcript including uncompressed public data. -/
namespace Uxn.ZK.Proof.Rounds
open Compiler Compute Uxn.ZK.Proof.Stream Protocol Traversal

structure Bounded (c : Size.Cap) (n : Nat) (label : Bits) (l : Layer) : Prop
    extends c.Fits n label l where
  reply : l.reply.length ≤ 3*n+c.extra

def gridSize (c : Size.Cap) := 2^c.depth * (2*(2*c.depth+1+c.leaf)+1)

def room (c : Size.Cap) (n : Nat) (label : Bits) :=
  2*gridSize c + 4*c.id + 4*c.depth + 18*n + 4*c.extra + 4*c.data + 2*label.length + 20

def capacity (c : Size.Cap) (n : Nat) (label : Bits) (count : Nat) :=
  2*(1+count*room c n label)+2*count+3

variable {c : Size.Cap} {n : Nat} {label : Bits} {l : Layer}

theorem reply_length (n : Nat) (ls : List Layer) (d : Draft) (g : Oracle) :
    (send n ls d g).1.reply.length = n+(2*n+d.extra) :=
  digest_length _ _ _

theorem Bounded.sent {ls : List Layer} {d : Draft} {g : Oracle}
    (ok : c.Fits n label (send n ls d g).1) :
    Bounded c n label (send n ls d g).1 := by
  refine ⟨ok,?_⟩
  rw [reply_length]
  have le : d.extra ≤ c.extra := ok.extra
  omega

private theorem raw {h d w : Nat} {p : RO.Merkle.Path h}
    (small : Serial.short p d w) : p.data.length ≤ d := by
  induction p with
  | leaf => exact small
  | next _ _ ih => exact ih small.2

theorem Bounded.leaves (ok : Bounded c n label l) :
    ∀ x, (leavesOf l x).length ≤ c.leaf := fun x => raw (ok.path x)

theorem grid {h : Nat} {v : RO.Merkle.Index h → Bits}
    (depth : h ≤ c.depth) (len : ∀ i, (v i).length ≤ c.leaf) :
    (Batch.encode v).length ≤ gridSize c :=
  (Batch.encode_size len).trans
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) depth) (by omega))

private theorem length_sized (x : Bits) : (sized x).length = 2*x.length+1 :=
  Serial.Form.length_data _

private theorem uncompressed (label x : Bits) :
    x.length ≤ (Serial.compact label x).length + label.length := by
  conv => lhs; rw [← Serial.expand_compact label x]
  generalize Serial.compact label x = u
  cases u with
  | nil => simp [Serial.expand]
  | cons b u =>
    cases b <;> simp [Serial.expand]
    omega

private theorem increment (ok : Bounded c n label l) :
    1+(sized l.reply).length+l.commit.encode.length+
      (frame (item l)).length+((Serial.commit label).put l.commit).length ≤ room c n label := by
  have len := grid ok.height ok.leaves
  have hdr := ok.toFits.commit
  unfold Size.Cap.header at hdr
  rw [Commit.encode,List.length_append,List.length_append,length_sized,length_sized,length_sized,
    show (Code.bits l.commit.extra).length = l.extra+1 from Serial.Form.length_nat _,
    frame_length,item,pair_length,pair_length,unary_length,unary_length,room]
  dsimp only [Layer.commit] at hdr ⊢
  have := ok.reply
  have := ok.root
  have := ok.id
  have := ok.height
  have := ok.data
  have := ok.extra
  have := uncompressed label l.data
  omega

private theorem total (ls : List Layer) (ok : ∀ l ∈ ls, Bounded c n label l) :
    (history (ls.map Layer.message)).length+(pack ls item).length+(commits label ls).length ≤
      1+ls.length*room c n label := by
  induction ls with
  | nil => simp [pack,commits,history]
  | cons l ls ih =>
    have head := increment (ok l (.head _))
    have tail := ih (fun t mem => ok _ (.tail _ mem))
    simp only [List.map_cons,history,Layer.message,List.length_cons,List.length_append,
      pack,commits,List.flatMap_cons,Nat.succ_mul] at tail ⊢
    omega

theorem log_size {ls : List Layer} {k : Nat} (ok : ∀ l ∈ ls, Bounded c n label l)
    (count : ls.length ≤ k) : (log label ls).length ≤ capacity c n label k := by
  have h := total ls ok
  have := Nat.mul_le_mul_right (room c n label) count
  simp only [log,store,pair_length,unary_length,capacity]
  omega

end Uxn.ZK.Proof.Rounds
