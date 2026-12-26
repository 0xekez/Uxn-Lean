import ZKVM.Proof.Universal.PublicData.Walk

/-! The walk's two coordinates saturate at the execution limit.
One more argument than that limit is distinguishable, since the
last retained argument might have another argument after it. -/
namespace Uxn.ZK.Proof.Universal.PublicData
open Compute Compiler Sources Arguments AdjacentAir Uxn.ZK.Proof.Stream

def key (d : Nat) (p : Arguments.Packet) :=
  List.ofFn (ArgumentSlots.lanes.symm (ArgumentSlots.raw d p))

def octets (b : UInt8) := List.ofFn fun i : Fin 8 => b.toBitVec.getLsbD i.val

theorem key_eq (d : Nat) (p : Arguments.Packet) :
    key d p = true :: (digits d p.index ++ (digits d p.offset ++ (octets p.cell.value ++
      [p.cell.final]))) := by
  change List.ofFn (Fin.append (fun _ : Fin 1 => true)
    (Fin.append (Routing.bits d p.index) (Fin.append (Routing.bits d p.offset)
      (Fin.append (fun i : Fin 8 => p.cell.value.toBitVec.getLsbD i.val)
        (fun _ : Fin 1 => p.cell.final))))) = _
  simp only [List.ofFn_fin_append]
  rfl

def reg (d : Nat) (x : Cursor) :=
  pair (digits (d+2) (min (2^d) x.1)) (digits (d+2) (min (2^d) x.2))

theorem room (d : Nat) : 2^d+1 < 2^(d+2) := by
  rw [Nat.pow_add]
  have := Nat.two_pow_pos d
  omega

variable {I : Type} {u : Env I} {d n k : I → Nat} {x : I → Cursor} {b : I → Option UInt8}

theorem low (num : Count u d)
    (pos : Digits u (fun i => d i+2) (fun i => min (2^d i) (k i))) :
    Bit u (fun i => decide (k i < 2^d i)) := by
  have flag := (pos.low num.succ).below num (fun i => by
    rw [Nat.pow_succ]
    have := Nat.two_pow_pos (d i)
    omega)
  exact flag.congr fun _ => by simp

theorem process (num : Count u d)
    (args : Digits u (fun i => d i+2) (fun i => min (2^d i+1) (n i)))
    (prev : Computes u (fun i => reg (d i) (x i))) (data : Computes u (fun i => token (b i))) :
    Computes u (fun i => pair (pack (step (2^d i) (n i) (x i) (b i)).2 (key (d i)))
      (reg (d i) (step (2^d i) (n i) (x i) (b i)).1)) := by
  have lim := Digits.power num.succ.succ num
  have fits (i : I) : 2^d i < 2^(d i+2) := by have := room (d i); omega
  have idx : Digits u (fun i => d i+2) (fun i => min (2^d i) (x i).1) := prev.first
  have off : Digits u (fun i => d i+2) (fun i => min (2^d i) (x i).2) := prev.second
  have tok := Fixed.get (x := b) Register.token data
  have present : Bit u (fun i => (b i).isSome) := tok.compute fun o => [o.isSome]
  have offset := advance lim fits off
  have more := advance lim fits idx
  have next : Computes u (fun i => reg (d i) (step (2^d i) (n i) (x i) (b i)).1) := by
    refine (present.ite (idx.pair offset) (more.pair (Digits.zero num.succ.succ))).congr fun i => ?_
    simp only [step,reg]
    split <;> simp
  have keep := (low num idx).binary (low num off) (· && ·)
  have last := equal args idx.succ (fun i => (min_le_left ..).trans_lt (room (d i)))
    (fun i => (Nat.succ_le_succ (min_le_left ..)).trans_lt (room (d i)))
  have value := tok.compute (fun o => octets (o.getD 0))
  have packet := (((idx.low num.succ).low num).append
    (((off.low num.succ).low num).append (value.append last))).cons true
  refine Computes.pair ((keep.ite (framed packet) (Computes.const _ [])).congr ?_) next
  intro i
  simp only [step,Bool.and_eq_true,decide_eq_true_eq]
  split
  · next yes =>
    simp only [pack,List.flatMap_cons,List.flatMap_nil,List.append_nil,key_eq,
      min_eq_right yes.1.le,min_eq_right yes.2.le]
  · rfl

end Uxn.ZK.Proof.Universal.PublicData
