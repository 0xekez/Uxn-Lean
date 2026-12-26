import ZKVM.Proof.Universal.Relay.Gates

namespace Uxn.ZK.Proof.Universal.Relay
open Cpu.Air AdjacentAir Geometry
variable {c h k l : Nat}

theorem valid_iff (g : Gates c h k) (m : Matrix c h k) :
    g.Valid m ↔ (∀ a, Vanish (g.values m 0 a)) ∧ (∀ (i : Fin h) a, Vanish (g.values m i.succ a)) := by
  exact ⟨fun ok => ⟨ok 0,fun i => ok i.succ⟩,fun ⟨a,b⟩ i => Fin.cases a b i⟩

def summary (p : Port (Scalar c h) k l) (z : Scalar c h) (b : Matrix c h k) :=
  fun a => digest p z (line b a)

abbrev lower {K : Type} (a : Fin 14 → K) := a ∘ Fin.castAdd 6 (n:=8)

theorem left {K : Type} (b : Fin k → K) (a : Fin 14 → K) :
    Fin.append b a ∘ front k = b := funext (Fin.append_left _ _)

theorem right {K : Type} (b : Fin k → K) (a : Fin 14 → K) :
    Fin.append b a ∘ eight k = lower a := funext fun _ => Fin.append_right _ _ _

theorem readPin (b : Matrix c h k) (a : Matrix c h 14) (i : Row h) (j : Fin 14) :
    line (Fin.append b a) i (aux k j) = a j i := by
  unfold line aux
  rw [Fin.append_right]

theorem readBase (b : Matrix c h k) (a : Matrix c h 14) (i : Row h) :
    line (Fin.append b a) i ∘ front k = line b i := by
  funext j
  simp only [line,Function.comp_apply,front,Fin.append_left]

theorem readScan (b : Matrix c h k) (a : Matrix c h 14) (i : Row h) :
    line (Fin.append b a) i ∘ eight k = line (lower a) i := by
  funext j
  simp only [line,Function.comp_apply,eight,aux,lower,Fin.append_right]

theorem check_iff (p : Pair c h k l) (z : Scalar c h) (u v : Fin 14) (page : Bool)
    (b : Matrix c h k) (a : Matrix c h 14) :
    (check p z u v page).Valid (Fin.append b a) ↔
      a u = summary p.input z b ∧ a v = summary p.output z b ∧
      Pair.At b (active page) (p.Test z) := by
  rw [valid_iff]
  have e (j : Fin (h+1)) (i : Row h) :
      (check p z u v page).values (Fin.append b a) j i =
        (check p z u v page).run j ((zone c h).privatePoint i)
          (line (Fin.append b a) i) (line (Fin.append b a) ((zone c h).source j i)) := rfl
  have enabled (i : Fin h) : routeAt page i.succ = true ↔ active page i := by
    cases page <;> simp [routeAt,active]
  simp only [e,check_zero,check_succ,readPin,readBase,Vanish,List.mem_cons,
    List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,sub_eq_zero,forall_and]
  constructor
  · rintro ⟨⟨x,y⟩,h⟩
    have X : a u = summary p.input z b := funext fun i => (x i).trans (congrFun (digest_eq _ _) _).symm
    have Y : a v = summary p.output z b := funext fun i => (y i).trans (congrFun (digest_eq _ _) _).symm
    refine ⟨X,Y,fun i on t => ?_⟩
    specialize h i t
    simp only [if_pos ((enabled i).mpr on),Y,X,summary,digest_eq] at h
    exact h _ (List.mem_singleton_self _)
  · rintro ⟨X,Y,h⟩
    simp only [X,Y,summary,digest_eq]
    refine ⟨⟨fun _ => trivial,fun _ => trivial⟩,fun i t x mem => ?_⟩
    split at mem
    · obtain rfl := List.mem_singleton.mp mem
      exact h i ((enabled i).mp (by assumption)) t
    · contradiction

theorem scan_iff (p : Pair c h 8 4) (b : Matrix c h k) (a : Matrix c h 14) :
    (scan p k).air.Valid (Fin.append b a) ↔ Pair.At (lower a) (fun _ => True) p.Links := by
  rw [valid_iff]
  have e (j : Fin (h+1)) (i : Row h) :
      (scan p k).air.values (Fin.append b a) j i =
        (scan p k).air.run j ((zone c h).privatePoint i)
          (line (Fin.append b a) i) (line (Fin.append b a) ((zone c h).source j i)) := rfl
  simp only [e,scan_zero,scan_succ,readScan,Vanish,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,true_and,List.mem_ofFn,forall_exists_index,Pair.At,
    forall_const,Pair.Links,gate]
  aesop

end Uxn.ZK.Proof.Universal.Relay
