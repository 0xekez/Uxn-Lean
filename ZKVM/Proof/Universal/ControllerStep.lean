import ZKVM.Proof.Universal.ControllerAction

namespace Uxn.ZK.Proof.Universal.Controller.Capture
open Console

theorem tag_erase (s : Console.State) : tagOf (erase s).mode = tagOf s.mode := by
  rcases s with ⟨r,_|k|⟨v,t,k⟩|k⟩
  · rfl
  all_goals cases k <;> rfl

theorem complete_erase (quiet eof skip : Bool) (m : Store) (a : Item) (r : Console.Result) :
    complete quiet eof skip m a (eraseResult r) = complete quiet eof skip m a r := by
  cases r with
  | move s w =>
    simp only [eraseResult,complete,pack,tag_erase]
    rfl
  | _ => rfl

theorem token_erase (a : Item) (r : Console.Result) :
    token a (eraseResult r) = token a r := by cases r <;> rfl

private theorem behavior (args : List String) (s : Console.State) (a : Item)
    (vis : Visible args a s.mode) (tok : Option UInt8) (m : Store) :
    take (erase s).mode = take s.mode ∧ skipping m a (erase s).mode = skipping m a s.mode ∧
    observes a tok (erase s).mode = cell args s tok := by
  rcases s with ⟨r,_|k|⟨v,t,k⟩|⟨⟨i,j⟩|_|_⟩⟩ <;> first | exact ⟨rfl,rfl,rfl⟩ | exact ⟨rfl,rfl,vis⟩

theorem execute (x : PublicInput) (s : Console.State) (m : Store) (eof : Bool) (a : Item)
    (vis : Visible x.args a s.mode) :
    let p := action x.args s
    let u := p.run m
    let t : Tick := ⟨s,eof,⟨p.record m,token a u.1⟩,u.1⟩
    step (pack m s x.args.isEmpty eof false) a =
      ⟨complete x.args.isEmpty eof (skipping m a s.mode) u.2 a u.1,
        take s.mode,[Compact.pageWord x (some t)]⟩ := by
  let p := localOp x.args.isEmpty a s
  let q := action x.args s
  have eq : step (pack m s x.args.isEmpty eof false) a =
      ⟨complete x.args.isEmpty eof (skipping m a (erase s).mode)
        (p.run m).2 a (eraseResult (p.run m).1),
       take (erase s).mode,[print x.args.isEmpty (erase s) eof (p.record m)
        (token a (eraseResult (p.run m).1)) (observes a (token a (eraseResult (p.run m).1))
          (erase s).mode)]⟩ := by
    rw [pack,step,store_frame]
    rfl
  have h : p.record m = q.record m ∧ (p.run m).2 = (q.run m).2 ∧
      eraseResult (p.run m).1 = eraseResult (q.run m).1 := local_op _ _ _ _ vis
  obtain ⟨t,k,b⟩ := behavior x.args s a vis (token a (q.run m).1) m
  rw [eq,h.1,h.2.1,h.2.2,token_erase,complete_erase,t,k,b,emit x s eof _ _ (q.run m).1]

theorem skip (m : Store) (s : Console.State) (q eof final : Bool) (bs : Stdin) {tail : List Item}
    {ys : List Bits}
    (rest : Runs step (pack m s q eof false) tail ys) :
    Runs step (pack m s q eof true) (block final bs ++ tail) ys := by
  induction bs with
  | nil =>
    exact Runs.take (a := (final,none)) (q := pack m s q eof true) (step := step) rfl rest
  | cons b bs ih =>
    exact Runs.take (a := (final,some b)) (q := pack m s q eof true) (step := step) rfl ih

end Uxn.ZK.Proof.Universal.Controller.Capture
