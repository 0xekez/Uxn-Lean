import ZKVM.Proof.Universal.ControllerHolding

namespace Uxn.ZK.Proof.Universal.Controller.Capture
open Console

def All (x : PublicInput) (s : Console.State) (m : Store) (eof : Bool) (w : Stdin)
    (ys : List Tick) :=
  ∀ bs, Ready x.args w bs s → observed x s m eof bs ys

theorem argument (x : PublicInput) (r : Regs) (m : Store) (eof : Bool) (i j : Nat)
    (w : Stdin) (ys : List Tick)
    (next : All x ⟨r,Console.argument i j (lookup x.args i j) (m (.port Host.Port.System.state))⟩
      m eof w ys) :
    All x ⟨r,.poll (.arg i j)⟩ m eof w
      (event x.args m ⟨r,.poll (.arg i j)⟩ eof none (.move
        ⟨r,Console.argument i j (lookup x.args i j) (m (.port Host.Port.System.state))⟩ []) :: ys) := by
  intro bs cur
  let tail := tape (x.args.drop (i+1)) w
  let last := (x.args.drop (i+1)).isEmpty
  let status := m (.port Host.Port.System.state)
  let s : Console.State := ⟨r,.poll (.arg i j)⟩
  let u : Console.State := ⟨r,Console.argument i j (lookup x.args i j) status⟩
  have eq : (action x.args s).run m = (.move u [],m) := rfl
  have e : bs = block last ((Console.current x.args i).drop j) ++ tail := cur.2
  subst bs
  have head : (Console.current x.args i)[j]? = ((Console.current x.args i).drop j).head? := by simp
  have finish (b : Option UInt8) (hh : (Console.current x.args i)[j]? = b)
      (stop : (status == 0 && b.getD 0 != 0) = false) : Ready x.args w tail u := by
    refine ⟨tape_ne _ _,?_⟩
    simp only [u,Console.argument,lookup,hh,stop,Bool.false_eq_true,↓reduceIte,awaits]
    exact first_ready x.args w (i+1)
  cases h : (Console.current x.args i).drop j with
  | nil =>
    have vis : Visible x.args (last,none) s.mode := by
      simp [s,Visible,value,lookup,head,h,last]
    refine external (ys := ys) (x := x) (eof := eof) (last,none) rfl vis eq ?_
    exact next tail (finish none (by rw [head,h]; rfl) (by simp))
  | cons b bs =>
    have vis : Visible x.args (last,some b) s.mode := by
      simp [s,Visible,value,lookup,head,h,last]
    refine external (ys := ys) (bs := block last bs ++ tail) (x := x) (eof := eof)
      (last,some b) rfl vis eq ?_
    have byte : (Console.current x.args i)[j]? = some b := by rw [head,h]; rfl
    have sk : skipping m (last,some b) s.mode = !(status == 0 && b != 0) := rfl
    rw [sk]
    cases go : (status == 0 && b != 0) with
    | false =>
      exact skip m u _ _ last bs (next tail (finish (some b) byte go))
    | true =>
      have ht := congrArg List.tail h
      simp only [List.tail_drop,List.tail_cons] at ht
      apply next
      refine ⟨by simp [block],?_⟩
      unfold status at go
      simp only [Console.argument,lookup,byte,Option.getD_some,go,↓reduceIte,awaits,
        remaining,ht]
      rfl

end Uxn.ZK.Proof.Universal.Controller.Capture
