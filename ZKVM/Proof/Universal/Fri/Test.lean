import ZKVM.Proof.Universal.Fri.Rule
import ZKVM.Proof.Universal.Fri.Path

/-!
The verifier reads only the openings at the sampled paths and the local
addresses supplied by the application. Soundness recovers one codeword
and the application predicate on a common subset of at least 3/4 of the
top layer. The earlier rule still holds on the p older entries.
-/
namespace Uxn.ZK.Proof.Universal.Fri
open Proximity Protocol
variable {f : Binary} {n p h : Nat}

private def shaped (n p h : Nat) (ms : Prefix) :=
  let arr := ms.toArray
  ms.length == p+h && (List.range h).all fun j =>
    match arr[j]? with
    | some m => m.commit.extra == FriSupport.foldExtra n 0 h
    | none => false

private theorem shaped_iff (n p h : Nat) (ms : Prefix) :
    shaped n p h ms = true ↔ Layout n p h ms := by
  simp only [shaped,Layout,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range,
    List.getElem?_toArray]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro j
  apply forall_congr'
  intro _
  cases ms[j]? <;> simp

private theorem covered_of_map {get : Fetch} {qs : List Address} {ds : List Bits}
    (hit : qs.mapM get = some ds) : Covered get qs := by
  induction qs generalizing ds with
  | nil => simp [Covered]
  | cons a qs ih =>
    rw [List.mapM_cons] at hit
    cases ha : get a with
    | none => simp [ha] at hit
    | some d =>
      cases ht : qs.mapM get with
      | none => simp [ht,ha] at hit
      | some tail =>
        intro b mem
        rcases List.mem_cons.mp mem with rfl|rest
        · simp [ha]
        · exact ih ht _ rest

namespace Plan
variable (a : Plan f n p h)

def query (older : Prefix) (i : Point h) :=
  a.siblings h (le_refl _) i ++ (a.ask older i).map (shift (h+1))

def requests (ms : Prefix) (d : Bits) :=
  let draw := FriSupport.draw n 0 h d
  let older := ms.drop h
  (List.finRange (4*n)).flatMap fun k => a.query older (draw k)

def probe (c : Commit) (z : Nat → f.K) (older : Prefix) (get : Fetch) (i : Point h) :=
  match a.descend c z get h (le_refl _) i, (a.ask older i).mapM (get ∘ shift (h+1)) with
  | some v, some ds => a.eval older i v ds
  | _,_ => false

def samples (m : Message) (ms : Prefix) (get : Fetch) :=
  let check := a.probe m.commit (cached f ms) (ms.drop h) get
  let draw := FriSupport.draw n 0 h m.reply
  (List.finRange (4*n)).all fun k => check (draw k)

def test : Test
  | [], _ => false
  | m::ms, as => m.commit.extra == FriSupport.extra n 0 h && shaped n p h ms &&
      a.samples m ms (byIndex as)

variable {e : Protocol.Entry} {xs : Entries} {get : Fetch}

private theorem cover_query (ms : Prefix) (i : Point h) :
    Covered get (a.query ms i) ↔
      Covered get (a.siblings h (le_refl _) i) ∧ Covered (get ∘ shift (h+1)) (a.ask ms i) := by
  unfold Covered query
  rw [List.forall_mem_append,List.forall_mem_map]
  rfl

theorem probe_iff (ok : Valid (e::xs) get) (i : Point h) :
    let ms := xs.map Protocol.Entry.message
    a.probe e.message.commit (scalars f ms) (ms.drop h) get i = true ↔
      Covered get (a.query (ms.drop h) i) ∧ a.Good xs e.message.commit i := by
  intro ms
  have prior : Valid (xs.drop h) (get ∘ shift (h+1)) := ok.drop (h+1)
  rw [a.cover_query]
  constructor
  · intro yes
    unfold probe at yes
    split at yes
    · next v ds scalar data =>
      obtain ⟨both,pass,eq⟩ := (a.descend_iff ok _ _ _ _ _).mp scalar
      refine ⟨⟨both,covered_of_map data⟩,pass,?_⟩
      rw [Holds,List.map_drop,eq]
      rw [prior.read_all data]
      exact yes
    · contradiction
  · rintro ⟨⟨both,all⟩,pass,check⟩
    have top := (a.descend_iff ok (scalars f ms) h (le_refl _) i _).mpr ⟨both,pass,rfl⟩
    rw [probe,top,all.read_all prior]
    simpa only [Holds,List.map_drop] using check

theorem samples_iff (ok : Valid (e::xs) get) :
    let ms := xs.map Protocol.Entry.message
    a.samples e.message ms get = true ↔
      Covered get (a.requests ms e.message.reply) ∧
      ∀ k, a.Good xs e.message.commit (FriSupport.draw n 0 h e.message.reply k) := by
  simp only [samples,← scalars_eq,List.all_eq_true,List.mem_finRange,forall_const,a.probe_iff ok]
  constructor
  · intro yes
    refine ⟨?_,fun k => (yes k).2⟩
    intro q mem
    obtain ⟨k,_,hit⟩ := List.mem_flatMap.mp mem
    exact (yes k).1 _ hit
  · rintro ⟨all,good⟩ k
    exact ⟨fun q mem => all q (List.mem_flatMap.mpr ⟨k,List.mem_finRange _,mem⟩),good k⟩

theorem test_iff {as : List Answer} (ok : ∀ x ∈ as, Answer.Valid (e::xs) x) :
    let ms := xs.map Protocol.Entry.message
    a.test ((e::xs).map Protocol.Entry.message) as = true ↔
      (e.message.commit.extra = FriSupport.extra n 0 h ∧ Layout n p h ms) ∧
      Covered (openings as) (a.requests ms e.message.reply) ∧
      ∀ k, a.Good xs e.message.commit (FriSupport.draw n 0 h e.message.reply k) := by
  simp only [List.map_cons,test,← openings_eq,Bool.and_eq_true,beq_iff_eq,shaped_iff,a.samples_iff (valid ok)]

theorem sound {prior : Rule n} {as : List Answer}
    (safe : (a.rule prior).safe (e::xs)) (ok : ∀ x ∈ as, Answer.Valid (e::xs) x)
    (yes : a.test ((e::xs).map Protocol.Entry.message) as = true) :
    Layout n p h (xs.map Protocol.Entry.message) ∧
      prior.safe (xs.drop h) ∧ a.Supports xs e.message.commit := by
  obtain ⟨⟨width,shape⟩,_,pass⟩ := (a.test_iff ok).mp yes
  exact ⟨shape,prior_safe safe shape,sampled safe shape width pass⟩

end Plan
end Uxn.ZK.Proof.Universal.Fri
