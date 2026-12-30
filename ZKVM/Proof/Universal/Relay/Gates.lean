import ZKVM.Proof.Universal.Relay.Links
import ZKVM.Proof.Universal.Wide.Evaluation

/-! Six auxiliary cells hold masked summaries of the incoming and
outgoing page, host and memory ports. The original eight scan cells
are already auxiliary. Only these fourteen cells cross a translation. -/
namespace Uxn.ZK.Proof.Universal.Relay
open Cpu.Air AdjacentAir Geometry Polynomial
variable {c h k l : Nat}

abbrev Gates (c h k : Nat) := Air (zone c h) (Fin k)

def restrict (g : Gates c h k) (take : Fin (h+1) → Bool) : Gates c h k where
  run i x r s := if take i then g.run i x r s else []
  count := g.count
  bounded i x r s := by split; exact g.bounded ..; exact Nat.zero_le _
  degree i p low := by
    by_cases yes : take i
    · simp only [yes,if_true]
      exact g.degree i p low
    · exact ⟨[],by simp,by simp [yes]⟩

abbrev front (k : Nat) := Fin.castAdd 14 (n:=k)
abbrev aux (k : Nat) := Fin.natAdd k (m:=14)
abbrev eight (k : Nat) := aux k ∘ Fin.castAdd 6 (n:=8)
abbrev old (k : Nat) := Fin.append (front k) (eight k)

def digest (p : Port (Scalar c h) k l) (z : Scalar c h) (r : Lane (Scalar c h) k) :=
  (Evaluation.prepare z).run (List.ofFn (p.run r))

theorem digest_eq (p : Port (Scalar c h) k l) (z : Scalar c h) :
    digest p z = sumAt p z := funext fun _ => Evaluation.correct _ _

def pin (p : Port (Scalar c h) k l) (z : Scalar c h) (j : Fin 14) :
    Block (Scalar c h) (k+14) (budget h) 2 where
  run _ r := [r (aux k j) - digest p z (r ∘ front k)]
  count := 1
  bounded _ _ := Nat.le_refl _
  degree v low := by
    obtain ⟨q,b,e⟩ := sumAt_degree p z (v ∘ front k) (fun i => low (front k i))
    refine ⟨[v (aux k j) - q],?_,?_⟩
    · simp only [List.mem_singleton,forall_eq]
      exact natDegree_sub_le .. |>.trans (by have := low (aux k j); omega)
    · intro t
      simp only [List.map_cons,List.map_nil,eval_sub]
      rw [digest_eq,← e]
      rfl

def routeAt (page : Bool) (i : Fin (h+1)) := !page || decide (i.val ≤ 4)

def edge (p : Pair c h k l) (z : Scalar c h) (a b : Fin 14) :
    Layout c h (k+14) 1 where
  body := (pin p.input z a).append (pin p.output z b)
  entry := Block.empty
  exit := Block.empty
  input := Port.pick (fun _ => aux k a)
  output := Port.pick (fun _ => aux k b)

def check (p : Pair c h k l) (z : Scalar c h) (a b : Fin 14) (page : Bool) :=
  restrict (edge p z a b).air (routeAt page)

def active (page : Bool) (i : Fin h) := page = true → i.val < 4

theorem check_zero (p : Pair c h k l) (z : Scalar c h) (a b : Fin 14) (page : Bool)
    (t : Scalar c h) (r s) :
    (check p z a b page).run 0 t r s =
      [r (aux k a) - sumAt p.input z (r ∘ front k),
       r (aux k b) - sumAt p.output z (r ∘ front k)] := by
  change (if routeAt page 0 then (edge p z a b).run 0 t r s else []) = _
  simp only [routeAt,Fin.val_zero,Nat.zero_le,decide_true,Bool.or_true,if_true,
    Layout.run,Fin.cases_zero,Layout.same,edge,Block.append,Block.empty,pin,digest_eq,List.map_nil,
    List.append_nil,List.cons_append,List.nil_append]

theorem check_succ (p : Pair c h k l) (z : Scalar c h) (a b : Fin 14) (page : Bool)
    (i : Fin h) (t : Scalar c h) (r s) :
    (check p z a b page).run i.succ t r s =
      if routeAt page i.succ then [Adjacent.carry c i t * (r (aux k b) - s (aux k a))]
      else [] := by
  change (if routeAt page i.succ then (edge p z a b).run i.succ t r s else []) = _
  simp only [Layout.run,Fin.cases_succ,Layout.link,edge,Port.pick,Function.comp_apply,
    List.ofFn_succ,List.ofFn_zero]

def scan (p : Pair c h 8 4) (k : Nat) : Layout c h (k+14) 4 where
  body := Block.empty
  entry := Block.empty
  exit := Block.empty
  input := (p.pull (eight k)).input
  output := (p.pull (eight k)).output

theorem scan_zero (p : Pair c h 8 4) (k : Nat) (t : Scalar c h) (r s) :
    (scan p k).air.run 0 t r s = [] := by
  change (scan p k).run 0 t r s = []
  simp [Layout.run,Layout.same,scan,Block.empty]

theorem scan_succ (p : Pair c h 8 4) (k : Nat) (i : Fin h) (t : Scalar c h) (r s) :
    (scan p k).air.run i.succ t r s = List.ofFn (fun j => Adjacent.carry c i t *
      (p.output.run (r ∘ eight k) j - p.input.run (s ∘ eight k) j)) := by
  change (scan p k).run i.succ t r s = _
  simp only [Layout.run,Fin.cases_succ,Layout.link]
  rfl

end Uxn.ZK.Proof.Universal.Relay
