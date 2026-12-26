import ZKVM.Proof.Executable.Timing

/-! Each scan draws one bit every five ticks. Cache just the address
of its first bit. This avoids unrolling the tree of machine loops for
each individual draw, including columns of masks. -/
namespace Uxn.ZK.Proof.Executable.Timing

/-- Every copy of a block has exactly the relative read positions
of the first copy. Apply this at the granularity of a single scan
and again to split a large table of scan starts into two smaller ones. -/
private theorem block_offset (b m p d q r δ : Nat)
    (hr : r < (blocks b m p).count) (hq : q < (b+1)^d)
    (base : (blocks b m p).slot r = (blocks b m p).slot 0 + δ) :
    (blocks b m (p+d)).slot ((blocks b m p).count*q+r) =
      (blocks b m (p+d)).slot ((blocks b m p).count*q)+δ := by
  induction d generalizing q with
  | zero =>
    rw [pow_zero] at hq
    have : q = 0 := by omega
    simpa only [this,Nat.mul_zero,Nat.add_zero,Nat.zero_add] using base
  | succ d ih =>
    let w := (blocks b m p).count
    let u := (b+1)^d
    have wpos : 0 < w := (Nat.zero_le _).trans_lt hr
    have upos : 0 < u := by unfold u; positivity
    have count : (blocks b m (p+d)).count = w*u := by
      rw [amount,pow_add,← Nat.mul_assoc,← amount]
    rw [← Nat.add_assoc p d 1]
    change (blocks b m (p+d+1)).slot (w*q+r) = (blocks b m (p+d+1)).slot (w*q) + δ
    rw [pow_succ,Nat.mul_succ] at hq
    by_cases step : q < u
    · have a : w*q+r < w*u := calc
        _ < w*(q+1) := by rw [Nat.mul_succ]; exact Nat.add_lt_add_left hr _
        _ ≤ w*u := Nat.mul_le_mul_left w step
      simp only [blocks,thenDo,count,if_pos a,if_pos (show w*q < w*u by omega)]
      exact ih _ step
    have le : u ≤ q := Nat.le_of_not_lt step
    let k := q-u
    have part : w*k = w*u*(k/u)+w*(k%u) := by
      rw [Nat.mul_assoc,← Nat.mul_add,Nat.div_add_mod]
    have below : w*(k%u)+r < w*u := calc
      _ < w*(k%u+1) := by rw [Nat.mul_succ]; exact Nat.add_lt_add_left hr _
      _ ≤ w*u := Nat.mul_le_mul_left _ (Nat.mod_lt k upos)
    have split (s : Nat) (hs : s ≤ r) :
        (w*q+s - w*u) / (w*u) = k/u ∧ (w*q+s - w*u) % (w*u) = w*(k%u)+s := by
      have eq : w*q+s-w*u = w*u*(k/u)+(w*(k%u)+s) := by
        rw [← Nat.add_assoc,← part,show w*k = w*q-w*u from Nat.mul_sub ..]
        have := Nat.mul_le_mul_left w le
        omega
      rw [eq,Nat.mul_add_div (Nat.mul_pos wpos upos),Nat.div_eq_of_lt (show w*(k%u)+s < w*u by omega),
        Nat.mul_add_mod,Nat.mod_eq_of_lt (show w*(k%u)+s < w*u by omega)]
      simp
    have s := split r (le_refl _)
    have z := split 0 (Nat.zero_le _)
    simp only [Nat.add_zero] at z
    have big : w*u ≤ w*q := Nat.mul_le_mul_left w le
    have lt : w*q+r-w*u < w*u*b := by
      have h : w*q+r < w*(u*b+u) := by
        apply lt_of_lt_of_le _ (Nat.mul_le_mul_left w hq)
        rw [Nat.mul_succ]
        exact Nat.add_lt_add_left hr _
      rw [Nat.mul_add,← Nat.mul_assoc] at h
      omega
    simp only [blocks,thenDo,count,if_neg (show ¬w*q+r < w*u by omega),
      if_neg (show ¬w*q < w*u by omega),wait,Nat.not_lt_zero,if_false,Nat.sub_zero,reps,
      if_pos lt,if_pos (show w*q-w*u < w*u*b by omega),s.1,s.2,z.1,z.2]
    rw [show (blocks b m (p+d)).slot (w*(k%u)+r) =
      (blocks b m (p+d)).slot (w*(k%u)) + δ from ih _ (Nat.mod_lt k upos)]
    omega

theorem scan_offset (b m d q r : Nat) (hr : r < width b m)
    (hq : q < (b+1)^d) :
    (blocks b m d).slot (width b m*q+r) =
      (blocks b m d).slot (width b m*q) + 5*r := by
  have eq := block_offset b m 0 d q r (5*r) (by simpa [blocks,batch,scan,wait,thenDo]) hq
    (by simp [blocks,batch,scan,thenDo,wait,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm])
  rw [Nat.zero_add,amount b m 0,pow_zero,Nat.mul_one] at eq
  exact eq

private theorem address (b m j : Nat) (pos : 1 ≤ b) :
    position b m j = position b m (width b m*(j/width b m)) + 5*(j%width b m) := by
  let w := width b m
  let d := j.log2+1
  have hw : 0 < w := by unfold w width; omega
  have lt : j < (b+1)^d :=
    Nat.lt_log2_self.trans_le (Nat.pow_le_pow_left (by omega) _)
  have a : w*(j/w) < (blocks b m d).count := by
    rw [amount]
    exact (Nat.mul_div_le j w).trans_lt (lt.trans_le (Nat.le_mul_of_pos_left _ hw))
  rw [agrees pos a]
  have eq := scan_offset b m d (j/w) (j%w) (Nat.mod_lt j hw) ((Nat.div_le_self ..).trans_lt lt)
  rw [show width b m*(j/w)+j%w = j from Nat.div_add_mod ..] at eq
  exact eq

structure Index where
  atBit : Coins

/-- The first q+1 scans fit inside one shared schedule. Each level
increases its capacity by a factor of b+1. -/
private def depth (b q : Nat) := q.log2 / (b+1).log2 + 1

private theorem cover (b q : Nat) (pos : 1 ≤ b) : q < (b+1)^depth b q := by
  have lower : 0 < (b+1).log2 := (Nat.le_log2 (by omega)).mpr (by simpa)
  have upper := Nat.mod_lt q.log2 lower
  have h := Nat.div_add_mod q.log2 (b+1).log2
  refine Nat.lt_log2_self.trans_le ?_
  refine le_trans ?_ (Nat.pow_le_pow_left (Nat.log2_self_le (by omega : b+1 ≠ 0)) _)
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  rw [depth,Nat.mul_succ]
  omega

private theorem first_read (b m d j : Nat) :
    (blocks b m d).slot 0 ≤ (blocks b m d).slot j := by
  induction d with
  | zero =>
    simp [blocks,batch,scan,thenDo,wait]
  | succ d ih =>
    have pos : 0 < (blocks b m d).count := by
      rw [amount,width]
      positivity
    simp only [blocks,thenDo,if_pos pos]
    split
    · exact ih
    · exact ((valid b m d).small _ pos).le.trans (Nat.le_add_right _ _)

/-- Split the scan number into two digits at a block boundary.
The high digit selects a block start, the low digit an offset
within it. Only those two small tables search the timing tree. -/
private def starts (start b m q : Nat) :=
  let w := width b m
  let d := depth b q
  let p := d / 2
  let u := (b+1)^p
  let outer := blocks b m d
  let inner := blocks b m p
  let origin := inner.slot 0
  let span := w*u
  let base := Array.ofFn fun a : Fin (q/u+1) => start + outer.slot (span*a.val)
  let offset := Array.ofFn fun j : Fin u => inner.slot (w*j.val) - origin
  Array.ofFn fun i : Fin (q+1) =>
    base[i.val/u]'(by
      rw [Array.size_ofFn]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt_succ i.isLt))) +
      offset[i.val%u]'(by rw [Array.size_ofFn]; exact Nat.mod_lt _ (by unfold u; positivity))

private theorem starts_eq (start b m q : Nat) (pos : 1 ≤ b) :
    starts start b m q = Array.ofFn (fun i : Fin (q+1) =>
      start + position b m (width b m * i.val)) := by
  let d := depth b q
  let w := width b m
  let p := d / 2
  let u := (b+1)^p
  have wp : 0 < w := by unfold w width; omega
  have up : 0 < u := by unfold u; positivity
  have le : p ≤ d := Nat.div_le_self ..
  apply Array.ext
  · simp [starts]
  intro i _ hi
  have idx : i < q+1 := by simpa only [Array.size_ofFn] using hi
  simp only [starts, Array.getElem_ofFn]
  have lt : i < (b+1)^d := (Nat.le_of_lt_succ idx).trans_lt (cover b q pos)
  have count : (blocks b m p).count = w*u := amount ..
  have above : i/u < (b+1)^(d-p) := by
    rw [Nat.div_lt_iff_lt_mul up,Nat.mul_comm,← pow_add,Nat.add_sub_of_le le]
    exact lt
  have below : w*(i%u) < (blocks b m p).count := by
    rw [count]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt i up) wp
  have eq := block_offset b m p (d-p) (i/u) (w*(i%u)) _ below above
    (Nat.add_sub_of_le (first_read b m p _)).symm
  rw [Nat.add_sub_of_le le,count,Nat.mul_assoc,← Nat.mul_add,Nat.div_add_mod] at eq
  have fits : width b m * i < (blocks b m d).count := by
    rw [amount]
    exact Nat.mul_lt_mul_of_pos_left lt wp
  rw [Nat.add_assoc,agrees pos fits,eq,Nat.mul_assoc]

private structure Reader where
  tape : Coins
  start : Nat
  b : Nat
  m : Nat
  stride : Nat
  starts : Array Nat

/-- One captured record keeps the coin closure small. The absolute scan
starts already include the setup time. -/
@[noinline] private def Reader.get (a : @& Reader) (j : Nat) : Bool :=
  let q := j / a.stride
  a.tape (if h : q < a.starts.size then a.starts[q] + 5*(j % a.stride)
    else a.start + position a.b a.m j)

/-- Prepare the requested prefix once. Outside it, consult the
unbounded schedule. Both paths read the original tape. -/
@[noinline] def indexed (r : Coins) (start b m length : Nat) (_pos : 1 ≤ b) : Index :=
  let w := width b m
  let q := length / w
  ⟨Reader.get ⟨r,start,b,m,w,starts start b m q⟩⟩

theorem indexed_eq (r : Coins) (start b m length : Nat) (pos : 1 ≤ b) :
    (indexed r start b m length pos).atBit = fun j => r (start + position b m j) := by
  funext j
  simp only [indexed,Reader.get,starts_eq _ _ _ _ pos,Array.size_ofFn]
  split
  · rw [Array.getElem_ofFn,Nat.add_assoc,← address b m j pos]
  · rfl

end Uxn.ZK.Proof.Executable.Timing
