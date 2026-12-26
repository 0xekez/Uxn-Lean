import ZKVM.Proof.Universal.Cpu.Port

/-! A selector schedule is static. Combine the weights of all opcode
templates using an identical source before multiplying by that source.
A missing source contributes zero and is omitted. This transformation
is valid at arbitrary field openings, not just at Boolean selectors. -/
namespace Uxn.ZK.Proof.Universal.Cpu
open Air

deriving instance DecidableEq for Alu.Kind
deriving instance DecidableEq for Plan.W
deriving instance DecidableEq for Plan.B
deriving instance DecidableEq for Plan.Address
deriving instance DecidableEq for Plan.Print

namespace Groups
variable {A R : Type} {n : Nat}

abbrev Table (A : Type) := List (A × List Shape)

def insert [DecidableEq A] (a : A) (s : Shape) : Table A → Table A
  | [] => [(a,[s])]
  | (b,ys) :: more =>
    if b = a then (b,s::ys)::more else (b,ys)::insert a s more

def collect [DecidableEq A] (key : Shape → Option A) : List Shape → Table A
  | [] => []
  | s :: ss =>
    let rest := collect key ss
    match key s with
    | none => rest
    | some a => insert a s rest

def compile [DecidableEq A] (key : Shape → Option A) := collect key Shape.all

variable [CommRing R]

def sum (w : Shape → R) (ss : List Shape) : R :=
  ss.foldl (fun r s => r + w s) 0

theorem sum_eq (w : Shape → R) (ss : List Shape) : sum w ss = (ss.map w).sum := by
  rw [List.sum_eq_foldl,List.foldl_map,sum]

def scalar (w : Shape → R) (p : Table A) (v : A → R) : R :=
  p.foldl (fun r g => r + sum w g.2 * v g.1) 0

/-- Staging the sources in a record shares each opcode weight across
every bit of a word. The projection is still a lane at all indices. -/
structure Prepared (R : Type) (n : Nat) where
  get : Lane R n

@[noinline] def prepare (w : Shape → R) (p : Table A) (v : A → Lane R n) : Prepared R n :=
  let sources := p.map fun g => (sum w g.2,v g.1)
  ⟨fun i => sources.foldl (fun r g => r + g.1 * g.2 i) 0⟩

def lane (w : Shape → R) (p : Table A) (v : A → Lane R n) : Lane R n :=
  (prepare w p v).get

theorem lane_scalar (w : Shape → R) (p : Table A) (v : A → Lane R n) (i : Fin n) :
    lane w p v i = scalar w p (fun a => v a i) := by
  simp only [lane,prepare,List.foldl_map,scalar]

private theorem scalar_eq (w : Shape → R) (p : Table A) (v : A → R) :
    scalar w p v = (p.map fun g => sum w g.2 * v g.1).sum := by
  rw [List.sum_eq_foldl,List.foldl_map,scalar]

private theorem inserted [DecidableEq A] (w : Shape → R) (p : Table A) (v : A → R)
    (s : Shape) (a : A) : scalar w (insert a s p) v = w s * v a + scalar w p v := by
  simp only [scalar_eq,sum_eq]
  induction p with
  | nil => simp [insert]
  | cons g p ih =>
    obtain ⟨b,x⟩ := g
    rw [insert]
    split
    · subst b
      simp [add_mul,add_assoc]
    · simp only [List.map_cons,List.sum_cons,ih,add_left_comm]

theorem scalar_eq_blend [DecidableEq A] (w : Shape → R) (key : Shape → Option A)
    (v : A → R) (f : Shape → R)
    (h : ∀ s, f s = ((key s).map v).getD 0) :
    scalar w (compile key) v = blend w f := by
  have all : Finset.univ = Shape.all.toFinset := by
    ext s
    simp [Shape.mem]
  rw [blend,all,List.sum_toFinset _ Shape.distinct,compile]
  suffices ∀ ss, scalar w (collect key ss) v = (ss.map fun s => w s * f s).sum from this _
  intro ss
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.map_cons,List.sum_cons,collect]
    rw [h s]
    cases key s <;> simp [inserted,ih]

theorem lane_eq_mix [DecidableEq A] (w : Shape → R) (key : Shape → Option A)
    (v : A → Lane R n) (f : Shape → Lane R n)
    (h : ∀ s, f s = ((key s).map v).getD (fun _ => 0)) :
    lane w (compile key) v = mix w f := by
  funext i
  rw [lane_scalar,mix]
  apply scalar_eq_blend
  intro s
  rw [h]
  cases key s <;> rfl

end Groups
end Uxn.ZK.Proof.Universal.Cpu
