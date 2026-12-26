import ZKVM.Proof.DecoderMachine.Parts

/-! Decode before the first oracle access. Long labels can be cut
one bit past the longest stored field for the canonicity test. -/
namespace Uxn.ZK.Proof.Decoding
open Compiler Compute Uxn.ZK.Proof.Stream Protocol
variable {I A : Type} {u : Env I} {e : Source I} {x label : I → Bits}

theorem length_field {xs : List A} {x : A} (f : A → Bits) (m : x ∈ xs) :
    (f x).length ≤ (xs.flatMap f).length := by
  induction xs with
  | nil => cases m
  | cons y ys ih =>
    rw [List.flatMap_cons,List.length_append]
    rcases List.mem_cons.mp m with rfl|mem
    · exact Nat.le_add_right ..
    · exact (ih mem).trans (Nat.le_add_left ..)

theorem normalize (a : Computes u label) (b : Computes u x) :
    Computes u (fun i => Serial.compact (label i) (Serial.expand (label i) (x i))) := by
  refine ((b.head (fun o => o.getD false)).ite b (a.compact b.tail)).congr fun i => ?_
  cases x i with
  | nil => rfl
  | cons z s =>
    cases z
    · rfl
    · simp [Serial.expand]

private theorem compact_long (x l : Bits) (lt : x.length < l.length) :
    Serial.compact l x = false :: x := by
  have diff : x ≠ l := fun h => lt.ne (congrArg List.length h)
  simp [Serial.compact,Nat.sub_eq_zero_of_le lt.le,diff]

theorem limited (l x : Bits) (n : Nat) (le : x.length ≤ n) :
    Serial.compact (l.take (n+1)) (Serial.expand (l.take (n+1)) x) =
    Serial.compact l (Serial.expand l x) := by
  by_cases ok : l.length ≤ n+1
  · rw [List.take_of_length_le ok]
  have bigger : n < (l.take (n+1)).length := by rw [List.length_take]; omega
  match x with
  | true::x => simp [Serial.expand]
  | false::x | [] =>
    simp only [Serial.expand]
    rw [compact_long,compact_long] <;> simp only [List.length_cons,List.length_nil] at * <;> omega

theorem reencode {r : I → ReceiptData} {n : I → Nat}
    (cs : Catalog u raw.view (fun i => (r i).1))
    (ps : Catalog u packet.view (fun i => (r i).2))
    (field : Computes u (fun i => (label i).take (n i+1)))
    (le : ∀ i, ∀ c ∈ (r i).1, c.2.1.length ≤ n i) :
    Computes u (fun i => (Serial.transcript (label i)).put (expand (label i) (r i))) := by
  have commits : Computes u (fun i => Code.bits (r i).1.length ++
      (r i).1.flatMap (fun c => raw.put (reduce (label i) (restore (label i) c)))) := by
    refine cs.length.code.append ?_
    refine (Decoding.gather (v := fun i j => raw.put
      (reduce (label i) (restore (label i) ((r i).1.get j)))) cs.length ?_).congr ?_
    · intro J v g j l idx
      let c := fun k => (r (g k)).1.get (j k)
      have input : Computes v (fun k => pair (unary (c k).1) (pair (c k).2.1 (c k).2.2)) :=
        cs.read g j l idx
      have tag := normalize (field.pull l) input.second.first
      refine ((Count.code input.first).append
        ((sizedBits tag).append (sizedBits input.second.second))).congr fun k => ?_
      rw [limited _ _ _ (le (g k) (c k) (List.get_mem ..))]
      rfl
    · intro i
      let f := fun c => raw.put (reduce (label i) (restore (label i) c))
      change blocks (f ∘ (r i).1.get) = _
      rw [blocks,← List.map_ofFn,List.ofFn_get,List.flatMap_def]
  have packets := putList (g := Serial.packet.put) ps (fun _ _ _ a => put_packet a)
  refine (commits.append packets).congr fun i => ?_
  rw [transcript_put]
  change _ = Code.listBits raw.put (((r i).1.map (restore _)).map (reduce _)) ++
    Code.listBits Serial.packet.put (r i).2
  simp only [Code.listBits,List.length_map,List.flatMap_map]

theorem check {b : I → ByteArray} (p : Params e u) (l : Stream.Produces e label)
    (bits : Computes u (fun i => Code.bits (b i))) :
    Flag e (fun i => canonical (label i) (b i)) := by
  obtain ⟨cs,ps⟩ := parsed bits
  let n := fun i => ((parse (b i)).1.flatMap (fun c => c.2.1)).length
  have size : Count u n :=
    (cs.concat (fun c => c.2.1) fun _ _ _ h => h.second.first).length
  have take := l.take (p.counter size.succ)
  obtain ⟨v,q,a,s⟩ := p.extend take
    ((p.size size.succ.bound).mono (fun _ => List.length_take_le ..))
  have packed := reencode (r := fun i => parse (b i)) (cs.pull a) (ps.pull a)
    s (fun _ _ h => length_field (fun c : Raw => c.2.1) h)
  exact q.get ((Openings.bytes packed).equal (bits.pull a))

end Uxn.ZK.Proof.Decoding
