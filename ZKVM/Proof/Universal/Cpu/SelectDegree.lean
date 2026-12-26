import ZKVM.Proof.Universal.Cpu.Select
import ZKVM.Proof.Universal.Cpu.TreeLayout

namespace Uxn.ZK.Proof.Universal.Cpu.Select
open Air Polynomial Layout
variable {R S : Type} {d : Nat}

def testLayout : Layout R 120 (Tests.Columns R) :=
  (block 15 (word 8)).trans (Equiv.arrowCongr Tests.index.symm (Equiv.refl _))

def decodeLayout : Layout R 76 (Decode.Columns R) :=
  (pair (Air.Tree.layout 5) (Air.Tree.layout 3)).trans
    ⟨fun ⟨u,v⟩ => ⟨u,v⟩,fun w => (w.opcode,w.escape),fun _ => rfl,fun _ => rfl⟩

def layout : Layout R 281 (Columns R) :=
  (pair decodeLayout (pair testLayout Shape.layout)).trans
    ⟨fun ⟨u,t,e⟩ => ⟨u,t,e⟩,fun w => (w.decode,w.tests,w.enabled),fun _ => rfl,fun _ => rfl⟩

def Columns.map (g : R → S) (w : Columns R) : Columns S :=
  ⟨w.decode.map g,Tests.map g w.tests,g ∘ w.enabled⟩

def Small [CommRing R] (d : Nat) (w : Columns R[X]) :=
  Decode.Columns.Bounded d w.decode ∧ (∀ k, Bounded d (w.tests k)) ∧
  ∀ s, (w.enabled s).natDegree ≤ d

theorem layout_small [CommRing R] {p : Lane R[X] 281} (h : Bounded d p) : Small d (layout p) := by
  refine ⟨⟨?_,?_⟩,fun _ _ => h _,fun _ => h _⟩
  · exact Air.Tree.layout_degree (n := 5) (p := fun i => p (Fin.castAdd 205 (Fin.castAdd 14 i)))
      (fun _ => h _)
  · exact Air.Tree.layout_degree (n := 3) (p := fun i => p (Fin.castAdd 205 (Fin.natAdd 62 i)))
      (fun _ => h _)

theorem layout_map (g : R → S) (p : Lane R 281) : layout (g ∘ p) = (layout p).map g := by
  apply congrArg (fun u => Columns.mk u ((layout p).map g).tests ((layout p).map g).enabled)
  exact congrArg₂ Decode.Columns.mk
    (Air.Tree.layout_map g 5 (fun i => p (Fin.castAdd 205 (Fin.castAdd 14 i))))
    (Air.Tree.layout_map g 3 (fun i => p (Fin.castAdd 205 (Fin.natAdd 62 i))))

theorem req_degree [CommRing R] {s : R[X]} {u : Decode.Columns R[X]} {t : Tests.Columns R[X]}
    (hs : s.natDegree ≤ d) (hu : Decode.Columns.Bounded d u) (ht : ∀ k, Bounded d (t k))
    (k : Shape) : ∀ p ∈ req s u t k, p.natDegree ≤ d := by
  have one : (1:R[X]).natDegree ≤ d := by simp
  have lit (b : Bool) : (liftBit (R := R[X]) b).natDegree ≤ d := by cases b <;> simp [liftBit]
  have op (i) : (Decode.primary u i).natDegree ≤ d := hu.1 _ i
  have esc (i) : (Decode.secondary u i).natDegree ≤ d := hu.2 _ i
  have test (i) : (Tests.read t i).natDegree ≤ d := ht i _
  cases k with
  | ordinary o b =>
    simp only [req,List.forall_mem_append,List.forall_mem_cons]
    refine ⟨⟨degree_sub (op _) one,degree_sub hs (lit _),by simp⟩,?_⟩
    split
    · exact fun _ h => List.mem_singleton.mp h ▸ one
    · split
      · intro x h
        obtain rfl := List.mem_singleton.mp h
        exact degree_sub (test _) one
      · simp
  | deo b a =>
    simp only [req,List.forall_mem_append,List.forall_mem_cons]
    refine ⟨⟨degree_sub (op _) one,degree_sub hs (lit _),by simp⟩,?_⟩
    cases a with
    | plain =>
      simp only [Tests.deviceReq,List.forall_mem_cons]
      exact ⟨test _,test _,test _,test _,test _,test _,by simp⟩
    | _ =>
      simp only [Tests.deviceReq,List.forall_mem_singleton]
      exact degree_sub (test _) one
  | jcnTaken =>
    simp only [req,List.forall_mem_cons]
    exact ⟨degree_sub (op _) one,degree_sub hs (lit _),test _,by simp⟩
  | jci =>
    simp only [req,List.forall_mem_cons]
    exact ⟨degree_sub (esc _) one,degree_sub (test _) (lit _),by simp⟩
  | literal =>
    simp only [req,List.forall_mem_singleton]
    exact degree_sub (degree_add (esc _) (esc _)) one
  | _ =>
    simp only [req,List.forall_mem_singleton]
    exact degree_sub (esc _) one

theorem degree [CommRing R] {b : Tests.Bytes R[X]} {w : Columns R[X]}
    (hb : ∀ i, Bounded d (b i)) (hw : Small d w) : Quadratic d (residuals b w) := by
  rw [residuals,quadratic_append,quadratic_append]
  exact ⟨⟨Decode.degree (hb 0) hw.1,Tests.degree hb hw.2.1⟩,
    Shape.degree (req_degree (hb 0 5) hw.1 hw.2.1) hw.2.2⟩

theorem eval_req [CommRing R] (x : R) (s : R[X]) (u : Decode.Columns R[X])
    (t : Tests.Columns R[X]) (k : Shape) :
    (req s u t k).map (eval x) = req (eval x s) (u.map (eval x)) (Tests.map (eval x) t) k := by
  have bit (b : Bool) : eval x (liftBit b) = liftBit b := by cases b <;> simp [liftBit]
  cases k with
  | deo b a =>
    cases a <;> simp only [req,List.map_append,Tests.deviceReq,List.map_cons,List.map_nil,
      eval_sub,eval_one,bit] <;> rfl
  | _ =>
    simp only [req,List.map_append,List.map_cons,List.map_nil,eval_sub,eval_one,eval_add,
      bit,apply_ite (List.map (eval x))]
    rfl

theorem eval_residuals [CommRing R] (x : R) (b : Tests.Bytes R[X]) (w : Columns R[X]) :
    (residuals b w).map (eval x) =
      residuals (fun i => eval x ∘ b i) (w.map (eval x)) := by
  simp only [residuals,List.map_append,Decode.eval_residuals,Tests.eval_residuals,
    Shape.eval_residuals,eval_req]
  rfl

end Uxn.ZK.Proof.Universal.Cpu.Select
