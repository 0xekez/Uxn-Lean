import ZKVM.Transparent.Branch

/-! Retain the leaf digests of a short Merkle subtree as one byte array.
For an opening, regenerate just the internal nodes in that page. No
unopened row needs to be evaluated a second time. -/
namespace Uxn.ZK.Transparent.Crown
open Proof.Universal
open Proof.RO.Merkle (Index Path)
open Compact (Nodes)
open Branch (Digest Plan)
open private Compact.branch Compact.store Compact.read Compact.read_store from ZKVM.Transparent.Tree
open private Compact.Heap.cut Compact.Heap.cut_eq from ZKVM.Transparent.Heap

variable {n id d : Nat}

structure Level (n d : Nat) where
  root : Digest n
  path : Index d → Bits → Path d

def Level.nodes (x : Level n d) : Nodes d := ⟨Scale.shrink x.root.bits,x.path⟩

variable (p : Plan n id)

@[noinline] private def parent (a b : Level n d) : Level n (d+1) :=
  ⟨p.hash a.root b.root,fun i row =>
    let j := fun k => i k.succ
    if i 0 then .next (b.path j row) a.root.bits
    else .next (a.path j row) b.root.bits⟩

private theorem parent_eq (a b : Level n d) :
    (parent p a b).nodes = Compact.parent publicHash n id a.nodes b.nodes := by
  simp only [Level.nodes,parent,p.same,Compact.parent,Scale.expand_shrink]
  congr 1
  funext i row
  simp only [Compact.branch,Compact.read_store]

private inductive Page (n : Nat) : Nat → Type where
  | leaf (x : Digest n) : Page n 0
  | fork {d : Nat} (a b : Page n d) : Page n (d+1)

private def Page.grow : {d : Nat} → Page n d → Level n d
  | _, .leaf x => ⟨x,fun _ row => .leaf row⟩
  | _, .fork a b => parent p (grow a) (grow b)

private def Page.pack : {d : Nat} → Page n d → ByteArray
  | _, .leaf x => x.data
  | _, .fork a b => a.pack ++ b.pack

private theorem Page.size (s : Page n d) : s.pack.size = (n/8)*2^d := by
  induction s with
  | leaf x =>
    rw [pack,pow_zero,Nat.mul_one]
    have := x.size
    omega
  | fork _ _ l r =>
    rw [pack,ByteArray.size_append,l,r,pow_succ,← Nat.mul_assoc,Nat.mul_two]

private def parse (n : Nat) : (d : Nat) → ByteArray → Option (Page n d)
  | 0, buf => if h : buf.size*8 = n then some (.leaf ⟨buf,h⟩) else none
  | d+1, buf => do
    let children := Compact.Heap.cut (n/8*2^d) buf
    return .fork (← parse n d children.1) (← parse n d children.2)

private theorem parse_pack (s : Page n d) : parse n d s.pack = some s := by
  induction s with
  | leaf x => rw [Page.pack,parse,dif_pos x.size]
  | fork a b l r =>
    rw [Page.pack,parse,Compact.Heap.cut_eq _ _ _ a.size]
    simp [l,r]

/-- Both arguments of the closure are compact. In particular the
closure must not retain an expanded tree through a cached projection. -/
@[noinline] private def access (d : Nat) (buf : ByteArray) (i : Index d) (row : Bits) : Path d :=
  match parse n d buf with
  | some s => (s.grow p).path i row
  | none => empty d row
where
  empty : (h : Nat) → Bits → Path h
    | 0, data => .leaf data
    | h+1, data => .next (empty h data) []

@[noinline] private def save (s : Page n d) : Level n d :=
  ⟨(s.grow p).root,access p d s.pack⟩

private theorem save_eq (s : Page n d) : save p s = s.grow p := by
  unfold save
  have same : access p d s.pack = (s.grow p).path := by
    funext i row
    rw [access,parse_pack]
  rw [same]

open private Compact.walk Compact.walk_eq from ZKVM.Transparent.Tree

variable (f : Index d → Digest n)

private def page : (h : Nat) → Nat → Nat → Page n h
  | 0, a, _ => .leaf (f fun j => a.testBit j.val)
  | h+1, a, s => .fork (page h a (s*2)) (page h (a+s) (s*2))

private theorem page_eq (h a s : Nat) :
    ((page f h a s).grow p).nodes =
      Compact.walk publicHash n id (fun i => Scale.shrink (f i).bits) h a s := by
  induction h generalizing a s with
  | zero => rw [page,Page.grow,Compact.walk]; rfl
  | succ h ih =>
    simp only [page,Page.grow,parent_eq,ih,Compact.walk,Task.spawn,ite_self]

/-- A large tree keeps one array per 64 adjacent leaves in tree order.
The underlying row numbers are interleaved. -/
private def build : (h : Nat) → Nat → Nat → Level n h
  | 0, a, s => save p (page f 0 a s)
  | h+1, a, s =>
    if h < 6 then save p (page f (h+1) a s)
    else if s < 16 then
      let right := Task.spawn fun _ => build h (a+s) (s*2)
      parent p (build h a (s*2)) right.get
    else parent p (build h a (s*2)) (build h (a+s) (s*2))

private theorem build_eq (h a s : Nat) :
    (build p f h a s).nodes =
      Compact.walk publicHash n id (fun i => Scale.shrink (f i).bits) h a s := by
  induction h generalizing a s with
  | zero => rw [build,save_eq,page_eq]
  | succ h ih =>
    rw [build]
    split
    · rw [save_eq,page_eq]
    · simp only [Compact.walk,Task.spawn,parent_eq,ih,ite_self]

def collect := (build p f d 0 1).nodes

theorem collect_eq :
    collect p f =
      Compact.collect publicHash n id d (fun i => Scale.shrink (f i).bits) := by
  rw [collect,build_eq]
  exact Compact.walk_eq _ _ _ _ _ _ _ _ (by intro i; simp; rfl)

namespace Frontier

/-- FRI already retains every scalar word. Regenerate a small subtree
directly from that word instead of storing a second copy as leaf digests.
A depth-first root calculation keeps one left digest per recursion level. -/
private def root : Nat → Nat → Nat → Digest n
  | 0, a, _ => f (fun j => a.testBit j.val)
  | h+1, a, s => p.hash (root h a (s*2)) (root h (a+s) (s*2))

private theorem root_eq (h a s : Nat) :
    root p f h a s = ((page f h a s).grow p).root := by
  induction h generalizing a s with
  | zero => rfl
  | succ h ih => simp only [root,page,Page.grow,parent,ih]

@[noinline] private def descend : (h : Nat) → Nat → Nat → Index h → Bits → Path h
  | 0, _, _, _, row => .leaf row
  | h+1, a, s, i, row =>
    let j := fun k => i k.succ
    if i 0 then .next (descend h (a+s) (s*2) j row) (root p f h a (s*2)).bits
    else .next (descend h a (s*2) j row) (root p f h (a+s) (s*2)).bits

private theorem descend_eq (h a s : Nat) :
    descend p f h a s = ((page f h a s).grow p).path := by
  induction h generalizing a s with
  | zero => rfl
  | succ h ih =>
    funext i row
    rw [descend,page,Page.grow,parent]
    simp only [root_eq,ih]

private def segment (h a s : Nat) : Level n h :=
  ⟨root p f h a s,descend p f h a s⟩

private theorem segment_eq (h a s : Nat) :
    segment p f h a s = (page f h a s).grow p := by
  rw [segment,root_eq,descend_eq]

/-- Retain at most fourteen levels of the tree and their frontier
digests, regardless of the word length. -/
private def build : (h : Nat) → Nat → Nat → Level n h
  | 0, a, s => segment p f 0 a s
  | h+1, a, s =>
    if s ≥ 2^14 then segment p f (h+1) a s
    else if s < 16 then
      let right := Task.spawn fun _ => build h (a+s) (s*2)
      parent p (build h a (s*2)) right.get
    else parent p (build h a (s*2)) (build h (a+s) (s*2))

private theorem build_eq (h a s : Nat) :
    (build p f h a s).nodes =
      Compact.walk publicHash n id (fun i => Scale.shrink (f i).bits) h a s := by
  induction h generalizing a s with
  | zero => rw [build,segment_eq,page_eq]
  | succ h ih =>
    rw [build]
    split
    · rw [segment_eq,page_eq]
    · simp only [Compact.walk,Task.spawn,parent_eq,ih,ite_self]

def collect := (build p f d 0 1).nodes

theorem collect_eq :
    collect p f = Compact.collect publicHash n id d (fun i => Scale.shrink (f i).bits) := by
  rw [collect,build_eq]
  exact Compact.walk_eq _ _ _ _ _ _ _ _ (by intro i; simp; rfl)

/-- Only the siblings of the selected path are reconstructed. -/
def extra : Nat → Nat
  | 0 => 0
  | h+1 => Proof.RO.Merkle.nodeCount h + extra h

theorem extra_eq (h : Nat) : extra h + h + 2 = 2^(h+1) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    have step := Proof.RO.Merkle.count_eq h
    rw [extra,pow_succ _ (h+1)]
    omega

end Frontier

def usePages (n d : Nat) := decide (n ≤ 512 ∧ n%8 = 0 ∧ 20 ≤ d)

variable (g : Index d → ByteArray) (data : Index d → Bits)
  (eq : g = Compact.leaf publicHash n id ∘ data)

private theorem bitLength (n id : Nat) (x : Bits) :
    (Scale.expand (Compact.leaf publicHash n id x)).length = n := by
  rw [Compact.leaf,Scale.expand_shrink,Branch.count]

def nodes : Nodes d :=
  if h : n ≤ 512 ∧ n%8 = 0 ∧ 20 ≤ d then
    collect (Branch.plan n id h.1 h.2.1) fun i =>
      Branch.ofBits (Scale.expand (g i)) (by rw [eq,Function.comp_apply,bitLength]) h.2.1
  else Compact.collect publicHash n id d g

include eq in
theorem nodes_eq :
    nodes g data eq = Compact.collect publicHash n id d g := by
  subst g
  simp only [nodes,collect_eq,Branch.ofBits_eq,Function.comp_def,Compact.leaf,Scale.expand_shrink,
    ite_self,dite_eq_ite]

open Proof.Protocol
open Proof.Universal.Geometry

private def wordTree (n id : Nat) (x : Index d → Bits) : Nodes d :=
  if h : n ≤ 512 ∧ n%8 = 0 ∧ 20 ≤ d then
    Frontier.collect (Branch.plan n id h.1 h.2.1) fun i =>
      Branch.ofBits (publicHash.batch n (Proof.RO.Merkle.frame n id (.leaf (x i))))
        (Branch.count ..) h.2.1
  else Compact.collect publicHash n id d (Compact.leaf publicHash n id ∘ x)

private theorem wordTree_eq (n id : Nat) (x : Index d → Bits) :
    wordTree n id x = Compact.collect publicHash n id d (Compact.leaf publicHash n id ∘ x) := by
  simp only [wordTree,Frontier.collect_eq,Branch.ofBits_eq,Function.comp_def,Compact.leaf,
    dite_eq_ite,ite_self]

private def send (n : Nat) (ls : List Layer) (a : Draft) :=
  let t := wordTree (3*n) a.id a.rows
  Compact.publish publicHash n a.id t a.rows a.extra a.data ls

private theorem send_eq (n : Nat) (ls : List Layer) (a : Draft) :
    send n ls a = Compact.send publicHash n ls a := by
  rw [send,wordTree_eq]
  rfl

variable (n c h : Nat)

def fold : ∀ j ≤ h+1, List Layer → (Fri.Point j → Scalar c h) → Proof.Proximity.Batch
  | 0, _, ls, w => ⟨send n ls (Fri.terminalWord (FieldAt c h) n (h+1) ls.length w),ls⟩
  | j+1, le, ls, w =>
    let a := send n ls (Fri.draft (FieldAt c h) n (h+1) ls.length (j+1) w)
    fold j (Nat.le_of_succ_le le) (a::ls)
      (Compact.scalarCache (Fibre.reduce c h j le w (Fri.read (FieldAt c h) a.reply)).get).get

theorem fold_eq (j : Nat) (le : j ≤ h+1) (ls : List Layer) (w : Fri.Point j → Scalar c h) :
    fold n c h j le ls w = Compact.foldLayers publicHash n c h j le ls w := by
  induction j generalizing ls with
  | zero => rw [fold,Compact.foldLayers,send_eq]
  | succ j ih =>
    rw [fold,Compact.foldLayers,send_eq]
    exact ih ..

end Uxn.ZK.Transparent.Crown
