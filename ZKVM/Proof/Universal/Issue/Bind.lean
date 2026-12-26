import ZKVM.Proof.Universal.Issue.Tower

/-! A matrix commitment exposes its reply as a bounded parameter
to the next computation on an extended source. The continuation
sees all prior leaves and the exact Fiat–Shamir history. -/
namespace Uxn.ZK.Proof.Universal.Issue
open Compute Uxn.ZK.Proof.Stream Protocol Proximity Geometry Traversal

def Fits (p : Job) (d : Draft) :=
  ∀ ls g, p.cap.Fits p.n p.label (send p.n ls d g).1

theorem programmed (p : Job) {ls : List Layer} {g : Oracle} {d : Draft} {reply : Bits}
    (valid : p.Valid ls g) (fits : Fits p d) (length : reply.length = p.n + (2*p.n + d.extra)) :
    let out := Privacy.program p.n ls d reply g
    p.Valid (out.1 :: ls) out.2 := by
  let tree := RO.Merkle.build (3*p.n) d.id d.height d.rows g
  let key := Protocol.frame p.n ⟨d.data,tree.1.root,d.extra⟩ (ls.map Layer.message)
  have ext := program_extends tree.2 key reply
  intro out l mem
  rcases List.mem_cons.mp mem with rfl|old
  · have b := fits ls g
    have le : d.extra ≤ p.cap.extra := b.extra
    have size : reply.length ≤ 3*p.n+p.cap.extra := by omega
    exact ⟨⟨⟨b.id,b.height,b.root,b.path,b.data,b.extra⟩,size⟩,
      rebuild (n := p.n) (id := d.id) (g := g) (v := d.rows) _ _ _ ext⟩
  · have start := ((RO.Merkle.build_reads (3*p.n) d.id d.height d.rows).stable g).1
    exact ⟨(valid _ old).1,(valid _ old).2.extend (start.trans ext)⟩

variable {I : Type} {e : Source I} {u : Env I} {p : I → Job}
    {ls : I → List Layer} {d : I → Draft}

def Continue (e : Source I) (u : Env I) (p : I → Job) (mode : Cost.Access)
    (ls : I → List Layer) (next : I → Layer → RO.Read Transcript) :=
  ∀ {J : Type} {a : Source J} {z : Env J} (f : J → I) (l : J → Layer) (g : J → Oracle),
    Link e a f → Params a z → Compute.Access u z f →
    (∀ i, (p (f i)).Valid (l i :: ls (f i)) (g i)) →
    Stream.Produces a (fun i => Rounds.log (p (f i)).label (l i :: ls (f i))) →
    Computes z (fun i => (l i).reply) →
    Drawing.Issued a mode g (fun i => (p (f i)).label) (fun i => next (f i) (l i) (g i))

theorem bind (mode : Cost.Access) (g : I → Oracle) (h : Inputs e u p)
    (ready : Prepared e (fun i => (p i).label) ls d)
    (valid : ∀ i, (p i).Valid (ls i) (g i)) (fits : ∀ i, Fits (p i) (d i))
    (next : I → Layer → RO.Read Transcript) (run : Continue e u p mode ls next) :
    Drawing.Issued e mode g (fun i => (p i).label) (fun i =>
      Circuit.commitThen (p i).n (ls i) (d i) (next i) (g i)) := by
  let out := fun i => send (p i).n (ls i) (d i) (g i)
  have width := h.shape.params.counter h.shape.security
  have small : Poly e.scale (fun i => (out i).1.reply.length) :=
    (width.add (((Counter.const _ 2).mul width).add ready.extra)).poly.mono
      (fun i => (Rounds.reply_length (p i).n (ls i) (d i) (g i)).le)
  unfold Drawing.Issued Circuit.commitThen
  refine (ready.commit mode g width).bind ?_
  intro J a f link result
  obtain ⟨z,q,key,bits⟩ := (h.shape.params.pull link).extend result.first (small.comp f link.scale)
  have ok (i : J) := (p (f i)).extend (valid (f i)) (d (f i)) (fits (f i) _ _)
  exact run f (fun i => (out (f i)).1) (fun i => (out (f i)).2) link q
    ((Compute.Access.map u f).trans key) ok result.second bits

theorem program (g : I → Oracle) (h : Inputs e u p)
    (ready : Prepared e (fun i => (p i).label) ls d)
    (valid : ∀ i, (p i).Valid (ls i) (g i)) (fits : ∀ i, Fits (p i) (d i))
    {choice : I → Bits} (bits : Computes u choice)
    (length : ∀ i, (choice i).length = (p i).n + (2*(p i).n + (d i).extra))
    (next : I → Layer → RO.Read Transcript) (run : Continue e u p .simulation ls next) :
    Drawing.Issued e .simulation g (fun i => (p i).label) (fun i =>
      (Privacy.program (p i).n (ls i) (d i) (choice i) >>= next i) (g i)) := by
  let out := fun i => Privacy.program (p i).n (ls i) (d i) (choice i) (g i)
  have width := h.shape.params.counter h.shape.security
  have eq (i : I) : (Privacy.program (p i).n (ls i) (d i) (choice i) >>= next i) (g i) =
      next i (out i).1 (out i).2 := by
    unfold out
    generalize Privacy.program (p i).n (ls i) (d i) (choice i) = f
    rfl
  simp only [Drawing.Issued,eq]
  refine (ready.program g width h.shape.params bits).bind ?_
  intro J a f link result
  have ok (i : J) := programmed _ (valid (f i)) (fits (f i)) (length (f i))
  exact run f (fun i => (out (f i)).1) (fun i => (out (f i)).2) link
    (h.shape.params.pull link) (Compute.Access.map u f) ok result.second (bits.map f)

end Uxn.ZK.Proof.Universal.Issue
