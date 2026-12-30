import ZKVM.Proof.Hiding.High
import ZKVM.Proof.Proximity.Pick

/-!
On a fresh frame, a read consumes a contiguous block of tape and
records it. Programming consumes the same number of bits and
records the chosen block. Express both changes in the same form.
-/
namespace Uxn.ZK.Proof.View
open RO

def skip (n : Nat) (r : Coins) : Coins := fun i => r (n+i)
def chunk (n : Nat) (r : Coins) := List.ofFn fun i : Fin n => r i.val

theorem skip_skip (a b : Nat) (r : Coins) :
    skip b (skip a r) = skip (a+b) r := by
  funext i
  simp only [skip,Nat.add_assoc]

def store (s : Bits) (j : Nat) (d : Bits) : History :=
  ((d.zipIdx j).map fun p => (key s p.2,p.1)).reverse

theorem store_cons (s : Bits) (j : Nat) (b : Bool) (d : Bits) :
    store s j (b::d) = store s (j+1) d ++ [(key s j,b)] := by
  simp only [store,List.zipIdx_cons,List.map_cons,List.reverse_cons]

theorem store_frame {s k : Bits} {j : Nat} {d : Bits} {b : Bool}
    (hit : (k,b) ∈ store s j d) : frameOf k = s := by
  obtain ⟨p,_,eq⟩ := List.mem_map.mp (List.mem_reverse.mp hit)
  rw [← show key s p.2 = k from congrArg Prod.fst eq,frameOf_key]

theorem frames_store {s u : Bits} {j : Nat} {d : Bits}
    (hit : u ∈ frames (store s j d)) : u = s := by
  obtain ⟨⟨k,b⟩,mem,rfl⟩ := List.mem_map.mp hit
  exact store_frame mem

variable {s : Bits} {g : Oracle}

private theorem further {j : Nat} (fresh : ∀ i ≥ j, g.table.lookup (key s i) = none)
    (b : Bool) (i : Nat) (le : i ≥ j+1) :
    ((key s j,b)::g.table).lookup (key s i) = none := by
  have ne : key s i ≠ key s j := fun h => (Nat.ne_of_gt le) (key_injective h).1
  simp [List.lookup,beq_eq_false_iff_ne.mpr ne,fresh i (by omega)]

private theorem read (j n : Nat) (fresh : ∀ i ≥ j, g.table.lookup (key s i) = none) :
    Batch.ask (Batch.requests s j n) g =
      (chunk n g.tape,⟨skip n g.tape,store s j (chunk n g.tape) ++ g.table⟩) := by
  induction n generalizing j g with
  | zero =>
    have z : skip 0 g.tape = g.tape := by funext i; simp [skip]
    rw [z]
    rfl
  | succ n ih =>
    let next : Oracle := ⟨g.tape ∘ Nat.succ,(key s j,g.tape 0)::g.table⟩
    have head : bit (key s j) g = (g.tape 0,next) := by
      simp only [bit,Oracle.answer,fresh j le_rfl]; rfl
    have keys : Batch.requests s j (n+1) = key s j :: Batch.requests s (j+1) n := by
      simp [Batch.requests,List.range_succ_eq_map,Function.comp_def,Nat.add_assoc,Nat.add_comm 1]
    have tail : skip (n+1) g.tape = skip n next.tape := by
      funext i
      change g.tape (n+1+i) = g.tape (n+i+1)
      rw [Nat.add_right_comm]
    have vals : chunk (n+1) g.tape = g.tape 0 :: chunk n next.tape := List.ofFn_succ
    rw [keys,Batch.ask]
    simp only [bind,StateT.bind,head,ih (j+1) (g := next) (further fresh _),
      pure,StateT.pure,vals,tail,store_cons,List.append_assoc,List.singleton_append]
    rfl

theorem digest (fresh : s ∉ frames g.table) (n : Nat) :
    Block.digest n s g = (chunk n g.tape,⟨skip n g.tape,store s 0 (chunk n g.tape) ++ g.table⟩) :=
  read 0 n fun i _ => untouched fresh i

private theorem write (j : Nat) (d : Bits) (fresh : ∀ i ≥ j, g.table.lookup (key s i) = none) :
    (d.zipIdx j).foldl (fun (o : Oracle) p => (o.answer (key s p.2) (some p.1)).2) g =
      ⟨skip d.length g.tape,store s j d ++ g.table⟩ := by
  induction d generalizing j g with
  | nil =>
    have z : skip 0 g.tape = g.tape := by funext i; simp [skip]
    rw [List.length_nil,z]
    rfl
  | cons b d ih =>
    let next : Oracle := ⟨g.tape ∘ Nat.succ,(key s j,b)::g.table⟩
    have head : (g.answer (key s j) (some b)).2 = next := by
      rw [Oracle.answer,fresh j le_rfl]; rfl
    have tail : skip (d.length+1) g.tape = skip d.length next.tape := by
      funext i
      change g.tape (d.length+1+i) = g.tape (d.length+i+1)
      rw [Nat.add_right_comm]
    simp only [List.zipIdx_cons,List.foldl_cons,head,ih (j+1) (g := next) (further fresh _),
      List.length_cons,tail,store_cons,List.append_assoc,List.singleton_append]
    rfl

theorem program (fresh : s ∉ frames g.table) (d : Bits) :
    (Hiding.program s d g).2 = ⟨skip d.length g.tape,store s 0 d ++ g.table⟩ :=
  write 0 d fun i _ => untouched fresh i

end Uxn.ZK.Proof.View
