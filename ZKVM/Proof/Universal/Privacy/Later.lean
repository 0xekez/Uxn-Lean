import ZKVM.Proof.Universal.Privacy.Schedule

/-!
The only differences between observer oracles come from the leaves
of the three earlier trees. All scalar FRI messages use later tree
identifiers, including the constant terminal.
-/
namespace Uxn.ZK.Proof.Universal.Privacy
open RO Proximity Protocol
open Uxn.ZK.Proof.View (Agree Paired run_bind)

def Earlier (P : Bits → Prop) :=
  ∀ s, P s → ∃ n id row, id < 3 ∧ s = Merkle.frame n id (.leaf row)

variable {P : Bits → Prop} {g h : Oracle}

private theorem build (avoid : Earlier P) (a : Agree P g h) (n id j : Nat) (fresh : 3 ≤ id)
    (row : Merkle.Index j → Bits) :
    (Merkle.build n id j row g).1 = (Merkle.build n id j row h).1 ∧
      Agree P (Merkle.build n id j row g).2 (Merkle.build n id j row h).2 := by
  have out (node : Merkle.Node) : ¬ P (Merkle.frame n id node) := by
    intro hit
    obtain ⟨_,_,_,lt,eq⟩ := avoid _ hit
    exact (Nat.not_lt_of_le fresh) ((Merkle.frame_inj eq).2.1.symm ▸ lt)
  induction j generalizing g h with
  | zero =>
    obtain ⟨eq,after⟩ := a.digest n _ (out (.leaf (row Fin.elim0)))
    rw [Merkle.build]
    change (⟨(Block.digest n _ g).1,_⟩ : Merkle.Tree 0) = ⟨(Block.digest n _ h).1,_⟩ ∧ _
    rw [eq]
    exact ⟨rfl,after⟩
  | succ j ih =>
    obtain ⟨left,mid⟩ := ih a (Merkle.subtree row false)
    obtain ⟨right,done⟩ := ih mid (Merkle.subtree row true)
    rw [Merkle.build]
    simp only [run_bind,pure,StateT.pure,left,right,Merkle.hash]
    have final := done.digest n _ (out (.branch
      (Merkle.build n id j (Merkle.subtree row false) h).1.root
      (Merkle.build n id j (Merkle.subtree row true)
        (Merkle.build n id j (Merkle.subtree row false) h).2).1.root))
    rw [final.1]
    exact ⟨rfl,final.2⟩

private theorem later (avoid : Earlier P) (a : Agree P g h) (n : Nat) {xs ys : List Layer}
    (older : xs.map Layer.message = ys.map Layer.message)
    (d : Draft) (fresh : 3 ≤ d.id) :
    (send n xs d g).1 = (send n ys d h).1 ∧
      Agree P (send n xs d g).2 (send n ys d h).2 := by
  obtain ⟨eq,next⟩ := build avoid a (3*n) _ _ fresh d.rows
  let c : Commit := ⟨d.data,(Merkle.build (3*n) d.id d.height d.rows h).1.root,d.extra⟩
  have out : ¬ P (Protocol.frame n c (ys.map Layer.message)) := by
    intro hit
    obtain ⟨_,_,_,_,bad⟩ := avoid _ hit
    exact Protocol.separated _ _ _ _ _ _ bad
  obtain ⟨reply,after⟩ := next.digest (c.width n) _ out
  simp only [send,run_bind,pure,StateT.pure,older,eq,request]
  unfold c at reply
  rw [reply]
  exact ⟨rfl,after⟩

variable {f : Binary} {n j m : Nat} (a : Fri.Plan f n 3 m)

private theorem cons {x y : Layer} {xs ys : List Layer} {z z' : Proximity.Batch × Oracle}
    (eq : x = y) (prev : Paired P j (x::xs) (y::ys) z z') :
    Paired P (j+1) xs ys z z' := by
  obtain ⟨agree,final,ls,count,left,right⟩ := prev
  refine ⟨agree,final,ls ++ [x],by simp [count],?_,?_⟩
  · rw [left,List.append_assoc,List.singleton_append]
  · rw [right,List.append_assoc,List.singleton_append,eq]

theorem paired (avoid : Earlier P) (le : j ≤ m) (agree : Agree P g h)
    {xs ys : List Layer} (enough : 3 ≤ xs.length)
    (older : xs.map Layer.message = ys.map Layer.message) (w : Fri.Point j → f.K) :
    Paired P j xs ys (a.emit j le xs w g) (a.emit j le ys w h) := by
  unfold Fri.Plan.emit
  have len : ys.length = xs.length := by simpa using congrArg List.length older.symm
  induction j generalizing xs ys g h with
  | zero =>
    have sent := later avoid agree n older (Fri.terminalWord f n m xs.length w) enough
    rw [Fri.Plan.emitWith,Fri.Plan.emitWith,len]
    exact ⟨sent.2,sent.1,[],rfl,rfl,rfl⟩
  | succ j ih =>
    let d := Fri.draft f n m xs.length (j+1) w
    let x := send n xs d g
    let y := send n ys d h
    have sent : x.1 = y.1 ∧ Agree P x.2 y.2 := later avoid agree n older d enough
    have before : (x.1::xs).map Layer.message = (y.1::ys).map Layer.message := by
      rw [List.map_cons,List.map_cons,sent.1,older]
    let next := (Fri.cache ((a.domain.project j le).reduce w (Fri.read f x.1.reply))).get
    have lower := ih (Nat.le_of_succ_le le)
      sent.2 (xs := x.1::xs) (ys := y.1::ys) (Nat.le.step enough) before next (by simp only [List.length_cons,len])
    rw [Fri.Plan.emitWith,Fri.Plan.emitWith,len]
    simp only [run_bind]
    have step : (Fri.cache ((a.domain.project j le).reduce w (Fri.read f y.1.reply))).get = next := by
      rw [← sent.1]
    have result := cons sent.1 lower
    dsimp only [next,x,y,d] at step result
    rw [step]
    exact result

end Uxn.ZK.Proof.Universal.Privacy
