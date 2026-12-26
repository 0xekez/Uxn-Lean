import ZKVM.Proof.Universal.Privacy.Fresh

/-!
A single commitment and challenge on the postorder tape. Both kinds
of challenge advance the same number of coordinates when fresh.
-/
namespace Uxn.ZK.Proof.Universal.Privacy
open Geometry Protocol RO
open Uxn.ZK.Proof.View (tag skip chunk skip_skip build_eq run_bind)

variable {n c h k l s j : Nat} {t t' : History}

def cost (n h : Nat) := Merkle.nodeCount (h+4)*(3*n)

def width (n extra : Nat) := n + (2*n + extra)

def readReply (n h start extra : Nat) (r : Coins) :=
  chunk (width n extra) (skip (start + cost n h) r)

def batch (h j : Nat) (label : Bits) (extra : Nat) (row : Point h → Bits) : Draft :=
  ⟨h+4,j,row,label,extra⟩

def issue (n : Nat) (ls : List Layer) (d : Draft) : Option Bits → RO.Read Layer
  | none => send n ls d
  | some reply => program n ls d reply

def update (n : Nat) (m : Commit) (ms : Prefix) : Option Bits → RO.Read Bits
  | none => request n m ms
  | some reply => fun g => (reply,(Hiding.program (Protocol.frame n m ms) reply g).2)

theorem issue_eq (n : Nat) (ls : List Layer) (d : Draft) (g : Oracle) (choice : Option Bits) :
    let tree := Merkle.build (3*n) d.id d.height d.rows g
    let reply := update n ⟨d.data,tree.1.root,d.extra⟩ (ls.map Layer.message) choice tree.2
    issue n ls d choice g = (⟨d.height,d.id,tree.1,d.data,d.extra,reply.1⟩,reply.2) := by
  cases choice <;> rfl

theorem update_eq (g : Oracle) (m : Commit) (ms : Prefix) (choice : Option Bits)
    (fresh : Protocol.frame n m ms ∉ frames g.table)
    (len : ∀ d, choice = some d → d.length = m.width n) :
    let d := choice.getD (chunk (m.width n) g.tape)
    update n m ms choice g =
      (d,⟨skip (m.width n) g.tape,
        Uxn.ZK.Proof.View.store (Protocol.frame n m ms) 0 d ++ g.table⟩) := by
  cases choice with
  | none => exact Uxn.ZK.Proof.View.digest fresh _
  | some b =>
    simp only [update,Uxn.ZK.Proof.View.program fresh,len b rfl,Option.getD]

def round (n h start extra : Nat) (label : Bits) (r : Coins) (choice : Option Bits) : Round :=
  ⟨tag (3*n) (skip start r),label,extra,choice.getD (readReply n h start extra r)⟩

def cursor (r : Coins) (start : Nat) (t : History) : Oracle := ⟨skip start r,t⟩

def step (n h start extra : Nat) := start + cost n h + width n extra

def result (n j start : Nat) (r : Coins) (m : Round) (ms : Prefix) (row : Point h → Bits)
    (t' : History) :=
  (m.layer j (some ∘ row),cursor r (step n h start m.extra)
    (m.history n j ms (some ∘ row) t'))

theorem round_eq (r : Coins) (start extra : Nat) (label : Bits) (choice : Option Bits)
    (ls : List Layer) (ms : Prefix) (older : ls.map Layer.message = ms)
    (num : ms.length = j) (prev : Prior t j t') {salt : Point h → Bits}
    (ok : Fresh n h t (round n h start extra label r choice) salt)
    (size : ∀ i, (salt i).length = 3*n) (row : Point h → Bits)
    (encoded : ∀ i, ∃ d, row i = d ++ salt i)
    (len : ∀ d, choice = some d → d.length = width n extra) :
    issue n ls (batch h j label extra row) choice (cursor r start t') =
      result n j start r (round n h start extra label r choice) ms row t' := by
  let m := round n h start extra label r choice
  let history := Uxn.ZK.Proof.View.records (3*n) j m.tags (h+4) 0 (some ∘ row) ++ t'
  let g := cursor r (start + cost n h) history
  have tree := build_eq (cursor r start t') (ok.available prev size encoded)
  have reply := update_eq (n := n) g (m.msg h).commit ms choice
    (ok.request prev ms num (some ∘ row)) len
  rw [issue_eq]
  dsimp only [batch]
  rw [tree,older,Uxn.ZK.Proof.View.root]
  simp only [cursor,skip_skip]
  dsimp only [g,cursor,history,m,Round.msg,round,cost] at reply
  rw [reply]
  simp only [result,Round.layer,Function.comp_def,Option.getD_some,step,cost,round,readReply,
    cursor,Round.history,Round.msg,Commit.width,width,skip_skip]

end Uxn.ZK.Proof.Universal.Privacy
