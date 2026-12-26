import ZKVM.Proof.Universal.Stream

/-! A Merkle leaf can contain thousands of field elements. The first
few give the exact same hash table bucket as the whole row. Keep the
indexed preimage available, so a collision or an opening can demand
the entire row. Only the representation of the oracle journal changes. -/
namespace Uxn.ZK.Proof.Universal.Stream
open RO Protocol Journal Proximity Geometry Circuit

private def preview (f : Binary) (salt : Bits) :
    {k : Nat} → (Fin k → f.K) → Nat → Bits
  | 0, _, _ => salt
  | _+1, w, length =>
    if length = 0 then [] else
      f.write (w 0) ++ preview f salt (w ∘ Fin.succ) (length-f.width)

private theorem preview_eq (f : Binary) (salt : Bits) {k : Nat} (w : Fin k → f.K) (m : Nat) :
    (preview f salt w m).take m = (Columns.encodeRow f w salt).take m := by
  induction k generalizing m with
  | zero => simp [preview,Columns.encodeRow,Columns.block]
  | succ k ih =>
    rw [preview]
    split
    · subst m; simp
    · rw [Columns.encodeRow,Columns.block,List.finRange_succ,List.flatMap_cons,List.flatMap_map,
        List.append_assoc,List.take_append,List.take_append,f.write_length,ih]
      rfl

private structure Deferred where
  data : Unit → Bits
  short : Bits
  ok : short.take 640 = (data ()).take 640

private def defer (f : Binary) {k : Nat} (w : Fin k → f.K) (salt : Bits) : Deferred :=
  ⟨fun _ => Columns.encodeRow f w salt,preview f salt w 640,preview_eq ..⟩

private def framed (n id : Nat) (x : Deferred) : Frame :=
  ⟨fun _ => Merkle.frame n id (.leaf (x.data ())),leafIndex id x.short,by
    rw [bucket_leaf]
    simp only [leafIndex,x.ok]⟩

private theorem unpacked (a : Frame) : Journal.frame a.get = a := by
  rcases a with ⟨f,_,rfl⟩
  rfl

private def group (n : Nat) (a : Frame) : Run Bits := fun s =>
  match s.groups[(n,a)]? with
  | some v => (v,s)
  | none =>
    let z := fetch n a s
    (z.1,save z.2 (n,a) z.1 (by
      have ok := settled n a.get s
      simp only [request,unpacked] at ok
      exact ok))

private theorem group_eq (n : Nat) (a : Frame) :
    group n a = delayed n a.get := by
  funext s
  simp only [group,delayed,request,unpacked]
  cases s.groups[(n,a)]? <;> rfl


private def tree (n id : Nat) :
    (h : Nat) → (Merkle.Index h → Deferred) → Run (Merkle.Tree h)
  | 0, rows => do
    let d := rows Fin.elim0
    let root ← group n (framed n id d)
    return ⟨root,fun _ => .leaf (d.data ())⟩
  | h+1, rows => do
    let a ← tree n id h (fun i => rows (prepend false i))
    let b ← tree n id h (fun i => rows (prepend true i))
    return Merkle.parent a b (← digest n (Merkle.frame n id (.branch a.root b.root)))

private theorem tree_eq (n id h : Nat) (rows : Merkle.Index h → Deferred) :
    tree n id h rows = build n id h (fun i => (rows i).data ()) := by
  induction h with
  | zero =>
    rw [tree,build,leaf,group_eq]
    rfl
  | succ h ih =>
    rw [tree,build,ih,ih]

variable {c h k : Nat}

private def deferredRows (v : Board c h k) (salt : Point h → Bits) (i : Point h) : Deferred :=
  let bits := Vector.ofFn i
  defer (FieldAt c h) (fun j => v j bits.get) (salt bits.get)

private theorem rows_eq (v : Board c h k) (salt : Point h → Bits) (i : Point h) :
    (deferredRows v salt i).data () =
      Columns.encodeRow (FieldAt c h) (fun j => v j i) (salt i) := by
  have eq : (Vector.ofFn i).get = i := by
    funext j
    exact Vector.getElem_ofFn ..
  simp only [deferredRows,defer,eq]

def sendBoard (n : Nat) (ls : List Layer) (id extra : Nat) (label : Bits)
    (v : Board c h k) (salt : Point h → Bits) : Run Layer := do
  let t ← tree (3*n) id (h+1+3) (deferredRows v salt)
  let c : Commit := ⟨label,t.root,extra⟩
  let reply ← digest (c.width n) (Protocol.frame n c (ls.map Layer.message))
  return ⟨h+1+3,id,t,label,extra,reply⟩

theorem sendBoard_eq (n : Nat) (ls : List Layer) (id extra : Nat) (label : Bits)
    (v : Board c h k) (salt : Point h → Bits) :
    sendBoard n ls id extra label v salt = send n ls (draft id extra label v salt) := by
  simp only [sendBoard,tree_eq,rows_eq,send,draft]

end Uxn.ZK.Proof.Universal.Stream
