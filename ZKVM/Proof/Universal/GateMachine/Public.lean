import ZKVM.Proof.Universal.GateMachine.Arguments

/-! Clip public length counters before moving results to the short tape.
The ROM itself is not assumed well formed on the verifier side. -/
namespace Uxn.ZK.Proof.Universal.GateMachine
open Compute Compiler Arithmetic Proximity AdjacentAir Sources Uxn.ZK.Proof.Stream
variable {I : Type} {e : Source I} {u : Env I} {d m n h : I → Nat}
    {x : I → PublicInput} {y : I → PublicOutput} {f : I → Binary} {a : (i : I) → (f i).K}

theorem within (q : Params e u) (max : Digits u d m) (room : ∀ i, m i+1 < 2^d i)
    (size : Stream.Produces e (fun i => unary (n i))) :
    Flag e (fun i => decide (n i ≤ m i)) := by
  have read := PublicData.count q max.succ room size
  obtain ⟨v,r,g,val⟩ := q.extend read (by simpa using q.size max.size.bound)
  have over := PublicData.equal val (max.succ.pull g)
    (fun i => (min_le_left ..).trans_lt (room i)) room
  refine (r.get (over.unary (!·))).congr ?_
  intro i
  simp only [List.cons.injEq,and_true]
  exact Bool.eq_iff_iff.mpr (by simp)

theorem empty (head : Header e n x) : Flag e (fun i => (x i).args.isEmpty) := by
  have args := Parses.nat.split (x := fun i => (x i).args.length)
    (s := fun i => (x i).args.flatMap arg) head.program.second
  have count := natural (n := fun i => (x i).args.length) args.first
  have test := within (Params.empty e) (Digits.zero (.const _ 1)) (fun _ => by decide) count
  exact test.congr fun i => by dsimp only; cases (x i).args <;> rfl

theorem rom (head : Header e n x) : Flag e (fun i => decide ((x i).rom.size ≤ 0xff00)) :=
  within (Params.empty e) (PublicData.binary (.const _ 16) (.const _ 0xff00))
    (fun _ => by decide) (PublicData.length head)

theorem fits (q : Params e u) (height : Count u h)
    (out : Stream.Produces e (fun i => Code.bits (y i))) :
    Flag e (fun i => decide ((y i).writes.length ≤ 2^h i)) := by
  have num := Parses.nat.split (x := fun i => (y i).writes.length)
    (s := fun i => (y i).writes.flatMap Code.writeBits ++ Sources.exit (y i).exitCode)
    (out.congr (fun _ => List.append_assoc ..))
  exact within q (Digits.power height.succ.succ height) (fun _ => PublicData.room _)
    (natural num.first)

theorem write {w : I → Host.Write} (width : Width u f)
    (code : Computes u (fun i => Code.writeBits (w i))) :
    Value u f (fun i => Writes.encode (f i) (w i)) := by
  have data := (Fixed.get (x := w) Register.write code).compute
    (fun w => digits 9 (Writes.pack w))
  refine (Value.read width data).eq fun i => ?_
  unfold Writes.encode Binary.read digits
  apply congrArg (f i).encode
  funext j
  simp only [List.getElem?_ofFn,Routing.bits]
  split
  · rfl
  · next hi =>
    rw [Nat.testBit_lt_two_pow ((Writes.pack_lt _).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hi)))]
    rfl

theorem digest (q : Params e u) (ready : Ready u f) (z : Value u f a)
    (out : Stream.Produces e (fun i => Code.bits (y i))) :
    Stream.Produces e (fun i => (f i).write (Writes.digest (f i) (a i) (y i).writes)) := by
  refine aggregate (xs := fun i => (y i).writes) (enc := fun _ => Code.writeBits)
    q (output (y := y) out).1 ⟨_,Poly.const 9,fun _ _ _ => (Circuits.write_size _).le⟩
    ready.one (fun i => Writes.push (f i) (a i)) ?_
  intro J b g j prev access acc data
  have r := ready.pull access
  exact (r.mul (z.pull access) acc).add (write (w := j) r.width data)

theorem statement (q : Params e u) (head : Header e n x)
    (out : Stream.Produces e (fun i => Code.bits (y i))) :
    ∃ v, Params e v ∧ Compute.Access u v id ∧ Statement v n x y := by
  obtain ⟨_,q₁,a,sec⟩ := q.more head.security
  obtain ⟨_,q₂,b,log⟩ := q₁.more head.log
  obtain ⟨_,q₃,c,flag⟩ := q₂.extend (empty head) (.const 1)
  obtain ⟨_,q₄,d,code⟩ := q₃.extend (output (y := y) out).2 (by simpa using
    (Poly.const 32 : Poly e.scale _))
  have l := c.trans d
  have k := b.trans l
  exact ⟨_,q₄,a.trans k,sec.pull k,log.pull l,flag.pull d,code⟩

end Uxn.ZK.Proof.Universal.GateMachine
