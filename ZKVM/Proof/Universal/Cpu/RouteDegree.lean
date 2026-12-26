import ZKVM.Proof.Universal.Cpu.Projected

namespace Uxn.ZK.Proof.Universal.Cpu.Wires
open Air Lanes Polynomial Plan
variable {R : Type} [CommRing R] {d : Nat}

structure Small (d : Nat) (q : Wires R[X]) : Prop where
  r : q.r.Small d
  b : ∀ i, Bounded d (q.b i)
  aux : q.aux.Small d
  product : Bounded d q.product

variable {q : Wires R[X]}

private theorem extended_degree {x : Lane R[X] 8} (h : Bounded d x) :
    Bounded d (extended x) :=
  cat_degree (x := fun _ : Fin 8 => (0:R[X])) (fun _ => by simp) h

theorem word_degree (h : q.Small d) (x : W) : Bounded d (q.word x) := by
  cases x with
  | pc => exact h.r.pc
  | vector => exact h.r.vector
  | name => exact h.r.name
  | length => exact h.r.length
  | zero => intro i; simp [word]
  | byte => exact extended_degree (h.b _)
  | little | pair => exact cat_degree (h.b _) (h.b _)
  | alu => exact Alu.portResult_degree h.aux.a h.aux.b h.aux.alu h.product _
  | zeroNext => exact extended_degree (Address.next_degree h.b h.aux.address)
  | _ => rw [word]; exact Address.value_degree h.r.pc h.b h.aux.address _

theorem byte_degree (h : q.Small d) (x : B) : Bounded d (q.byte x) := by
  cases x with
  | old => exact h.b _
  | high w | low w => exact fun _ => word_degree h w _
  | constant => exact bits_degree _
  | nextPort => exact Address.next_degree h.b h.aux.address

private theorem ram_degree {x : Lane R[X] 16} (h : Bounded d x) : Bounded d (ram x) :=
  cat_degree (x := fun _ : Fin 1 => (0:R[X])) (fun _ => by simp) h

private theorem bank_degree {r : R[X]} {x : Lane R[X] 8}
    (hr : r.natDegree ≤ d) (h : Bounded d x) : Bounded d (bank r x) := by
  unfold bank
  apply cat_degree _ h
  intro i
  dsimp only
  split
  · exact hr
  · exact bits_degree _ _

theorem address_degree (h : q.Small d) (p : Plan) (x : Plan.Address) :
    Bounded d (q.address p x) := by
  cases x with
  | ram w => exact ram_degree (word_degree h w)
  | port b => exact cat_degree (bits_degree _) (byte_degree h b)
  | pop i => exact bank_degree (h.b _ _) (Stack.pop_degree h.aux.stack i)
  | push i => exact bank_degree (h.b _ _) (Stack.push_degree h.aux.stack p.pops i)
  | other i =>
    exact bank_degree (degree_sub (x := 1) (by simp) (h.b 0 6))
      (Stack.opposite_degree h.r h.aux.stack i)

theorem events_degree (h : q.Small d) (p : Plan) (xs : List Call) (i : Nat) :
    ∀ e ∈ q.events p xs i, e.Small d := by
  induction xs generalizing i with
  | nil => simp [events]
  | cons a xs ih =>
    cases a with
    | read x =>
      rw [events,List.forall_mem_cons]
      exact ⟨⟨by simp,address_degree h p x,h.b i,h.b i⟩,ih _⟩
    | write x y =>
      rw [events,List.forall_mem_cons]
      exact ⟨⟨by simp,address_degree h p x,h.b i,byte_degree h y⟩,ih _⟩

theorem slots_degree (h : q.Small d) (p : Plan) (i : Fin 13) : (q.slots p i).Small d := by
  have h' : ∀ e ∈ q.fetch :: q.events p p.calls 1, e.Small d := by
    rw [List.forall_mem_cons]
    exact ⟨⟨by simp [fetch],ram_degree h.r.pc,h.b _,h.b _⟩,events_degree h _ _ _⟩
  unfold slots
  cases he : (q.fetch :: q.events p p.calls 1)[i.val]? with
  | none =>
    exact ⟨by simp [Slot.encode],fun _ => by simp [Slot.encode],
      fun _ => by simp [Slot.encode],fun _ => by simp [Slot.encode]⟩
  | some e => exact h' e (List.mem_of_getElem? he)

theorem state_degree (h : q.Small d) (p : Plan) : (q.state p).Small d := by
  refine ⟨word_degree h _,Stack.push_degree h.aux.stack _ _,
    Stack.opposite_degree h.r h.aux.stack _,word_degree h _,?_,?_,word_degree h _⟩
  · simp only [state]
    split
    · simp
    · exact h.r.named
  · simp only [state]
    split
    · exact word_degree h _
    · exact h.r.name

theorem after_degree (h : q.Small d) (p : Plan) : (q.after p).Small d := by
  have flag : (liftBit (R := R[X]) p.brk).natDegree ≤ d := by
    unfold liftBit
    split <;> simp
  unfold after
  split
  · exact ⟨state_degree h _,flag,by simp,by simp,fun _ => by simp⟩
  · exact ⟨state_degree h _,flag,by simp,by simp,byte_degree h _⟩
  · exact ⟨state_degree h _,flag,by simp,by simp,byte_degree h _⟩

end Uxn.ZK.Proof.Universal.Cpu.Wires
