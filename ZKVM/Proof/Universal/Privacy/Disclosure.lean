import ZKVM.Proof.Universal.Privacy.Receipt

/-!
Disclose just the requested payloads to the comparison oracle. They
agree on the coupled tapes. Hidden leaves can only be queried by
supplying their salt, including when previously asked keys are reused.
-/
namespace Uxn.ZK.Proof.Universal.Privacy
open Geometry Proximity
open Uxn.ZK.Proof.View (Agree suffix suffix_leaf)
open scoped Classical

abbrev Salts (h : Nat) := Fin 3 → Point h → Bits

variable {n c h k l s : Nat}

def row (k l : Nat) (x : View c h (k+l) s) (salt : Salts h) (id : Fin 3) (i : Point h) :=
  let f := FieldAt c h
  match id.val with
  | 0 => Columns.encodeRow f (fun j => base k l x j i) (salt id i)
  | 1 => Columns.encodeRow f (fun j => aux k l x j i) (salt id i)
  | _ => Columns.encodeRow f (fun j => Circuit.pack x.columns x.mask j i) (salt id i)

def full (k l : Nat) (x : View c h (k+l) s) (salt : Salts h) : Banks h :=
  fun id i => some (row k l x salt id i)

variable (v : Circuit n c h k l s)
    (q : FriSupport.Queries n 0 (h+1)) (x y : View c h (k+l) s) (salt : Salts h)

noncomputable def disclose : Banks h :=
  fun id i => if Seen v q id i then some (row k l x salt id i) else none

theorem covered : Covered v q (full k l x salt) (disclose v q x salt) :=
  fun id i hit => by rw [disclose,if_pos hit]; rfl

theorem Same.disclosed (same : Same v.slots (sampled q) x y) :
    disclose v q x salt = disclose v q y salt := by
  funext id i
  rw [disclose,disclose]
  split
  · next seen =>
    fin_cases id <;> simp [Seen] at seen
    · change some (Columns.encodeRow _ (fun j => base k l x j i) (salt 0 i)) =
        some (Columns.encodeRow _ (fun j => base k l y j i) (salt 0 i))
      simp only [base,fun j => same.columns.2 j i seen]
    · change some (Columns.encodeRow _ (fun j => aux k l x j i) (salt 1 i)) =
        some (Columns.encodeRow _ (fun j => aux k l y j i) (salt 1 i))
      simp only [aux,fun j => same.columns.2 j i seen]
    · have eq : (fun j => Circuit.pack x.columns x.mask j i) =
          fun j => Circuit.pack y.columns y.mask j i := by
        funext j
        unfold Circuit.pack
        split
        · exact same.columns.1 _ _ seen
        · exact same.mask _ seen
      change some (Columns.encodeRow _ (fun j => Circuit.pack x.columns x.mask j i) (salt 2 i)) =
        some (Columns.encodeRow _ (fun j => Circuit.pack y.columns y.mask j i) (salt 2 i))
      rw [eq]
  · rfl

theorem disclose_eq {salt' : Salts h}
    (eq : ∀ id i, Seen v q id i → salt id i = salt' id i) :
    disclose v q x salt = disclose v q x salt' := by
  funext id i
  unfold disclose
  split
  · next hit => simp only [row,eq id i hit]
  · rfl

def Except (f : Bits) :=
  ∃ id i, ¬ Seen v q id i ∧ f = RO.Merkle.frame (3*n) id.val (.leaf (row k l x salt id i))

theorem except_earlier : Earlier (Except v q x salt) :=
  fun _ ⟨id,_,_,eq⟩ => ⟨_,_,_,id.isLt,eq⟩

theorem except_diff :
    Stage.Diff n (Except v q x salt) (full k l x salt) (disclose v q x salt) := by
  intro id i
  rw [disclose]
  split
  · exact .inl rfl
  · next hidden =>
    refine .inr ⟨?_,fun _ bad => by contradiction⟩
    rintro d eq
    obtain rfl := Option.some.inj eq
    exact ⟨id,i,hidden,rfl⟩

theorem row_encoded (id : Fin 3) (i : Point h) :
    ∃ d, row k l x salt id i = d ++ salt id i := by
  unfold row
  split <;> simp only [Columns.encodeRow] <;> exact ⟨_,rfl⟩

theorem except_suffix (len : ∀ id i, (salt id i).length = 3*n) {f : Bits}
    (hit : Except v q x salt f) :
    ∃ i : Leaf h, ¬ Seen v q i.1 i.2 ∧ suffix (3*n) f = salt i.1 i.2 := by
  obtain ⟨id,i,hidden,rfl⟩ := hit
  refine ⟨(id,i),hidden,?_⟩
  obtain ⟨d,eq⟩ := row_encoded x salt id i
  rw [eq]
  exact suffix_leaf (len id i) id.val d

namespace Stage
variable (b : Stage)

noncomputable def visible := b.output v x.top (disclose v (b.schedule v x.top) x salt)

def genuine := b.output v x.top (full k l x salt)

theorem matched (same : Same v.slots (sampled (b.schedule v x.top)) x y) :
    visible v x salt b = visible v y salt b := by
  rw [visible,visible,Same.disclosed v _ x y salt same,same.top]

theorem comparison (len : ∀ id i, (salt id i).length = 3*n) :
    (genuine v x salt b).1 = (visible v x salt b).1 ∧
    Agree (fun f => ∃ i : Leaf h, ¬ Seen v (b.schedule v x.top) i.1 i.2 ∧
      suffix (3*n) f = salt i.1 i.2) (genuine v x salt b).2 (visible v x salt b).2 := by
  obtain ⟨eq,agree⟩ := b.equal v x.top (except_earlier v _ x salt) (except_diff v _ x salt)
    (covered v _ x salt)
  exact ⟨eq,agree.tape,fun k out => agree.table k (fun hit =>
    out (except_suffix v _ x salt len hit))⟩

end Stage
end Uxn.ZK.Proof.Universal.Privacy
