import WyPto.Transfer.BucketRun
import OmegaY.Expansion.ActualHighRows

/-!
# Rows and parent columns at and above the original last top

The first high endpoint may have a fill immediately below it. Its last
copy still belongs to the high suffix. Every subsequent gap is empty.
-/

namespace WyPto.Chain
open OmegaY OmegaY.Canonical OmegaY.Expansion WyPto.Cmp

def lowPart (τ : Row) (c : Column) := c.toList.filter fun x => decide (x.row < τ)
def highPart (τ : Row) (c : Column) := c.toList.filter fun x => decide (τ ≤ x.row)
def codesOf (φ : Nat → Nat) (xs : List Cell) := (xs.map RL).map (parentNumber φ)

variable {f : List Nat} {l j X m : Nat} {p : Preparation f l}
  {c a : Column} {A : Mountain} {τ : Row}

theorem columnRows (hv : ColumnValid A X c) : (c.toList.map Cell.row).Pairwise (· < ·) := by
  rw [List.pairwise_map, List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [Array.length_toList] at hi hj
  simp only [Array.getElem_toList]
  exact hv.rows_strict _ _ _ _ (Array.getElem?_eq_getElem hi)
    (Array.getElem?_eq_getElem hj) hij

theorem low_high (hv : ColumnValid A X c) (τ : Row) :
    lowPart τ c ++ highPart τ c = c.toList := by
  have h := List.pairwise_map.mp (columnRows hv)
  unfold lowPart highPart
  generalize c.toList = xs at h ⊢
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x.row < τ
    · simp [hx, not_le.mpr hx, ih h.of_cons]
    · have hh : ∀ y ∈ xs, τ ≤ y.row :=
        fun y hy => (le_of_not_gt hx).trans (List.pairwise_cons.mp h |>.1 y hy).le
      rw [List.filter_cons_of_neg (by simp [hx]),
        List.filter_cons_of_pos (by simp [le_of_not_gt hx]),
        List.filter_eq_nil_iff.mpr (by simpa using hh),
        List.filter_eq_self.mpr (by simpa using hh)]
      rfl

theorem high_rows {U : Mountain} (hv : ColumnValid A X c) (ha : ColumnValid U j a)
    (h : ∀ row, τ ≤ row → (row ∈ c.toList.map Cell.row ↔ row ∈ a.toList.map Cell.row)) :
    (highPart τ c).map Cell.row = (highPart τ a).map Cell.row := by
  let b := fun r : Row => decide (τ ≤ r)
  have he : (c.toList.map Cell.row).filter b = (a.toList.map Cell.row).filter b := by
    apply ((columnRows hv).filter b).eq_of_mem_iff ((columnRows ha).filter b)
    intro r
    by_cases hr : τ ≤ r
    · simp [b, hr, h r hr]
    · simp [b, hr]
  rw [List.filter_map, List.filter_map] at he
  exact he

private theorem no_high_marker (hl : 1 < l) {low : Row} (hh : p.lastTop.row ≤ low)
    (q : Ref) : markerVia p.reduced p.root j low q = false := by
  apply Bool.eq_false_iff.mpr
  intro ht
  unfold markerVia at ht
  split at ht
  · rename_i hq
    split at ht
    · cases ht
    · rename_i x hx
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range,
        weakReaches_forward_iff hq.le] at ht
      obtain ⟨he, i, hi, hpath⟩ := ht
      obtain ⟨r, hr, hroot⟩ := cellAt_ok_iff.mp p.restored_root
      have hsize := (Array.getElem?_eq_some_iff.mp hroot).1
      have hi' : i < r.size := by omega
      have hy := Array.getElem?_eq_getElem hi'
      have heq := hpath.row_eq ⟨r, hr, hy⟩ (lookup_ok_iff.mp hx)
      have hle : r[i].row ≤ p.rootCell.row := by
        rcases Nat.eq_or_lt_of_le (show i ≤ p.root.index by omega) with he' | hlt
        · subst i
          rw [(Array.getElem?_eq_some_iff.mp hroot).2]
        · exact ((WyPto.Mountain.ColumnCopyData.column_valid_of p.reduced_valid hr).rows_strict
            _ _ _ _ hy hroot hlt).le
      rw [← he, heq] at hh
      exact (not_lt.mpr hh) (hle.trans_lt (p.root_row_lt_top hl))
  · cases ht

private theorem repeat_suffix (φ : Nat → Nat) (g : List Endpoint → Nat)
    (pre xs : List Endpoint) :
    repeatParents φ (fun t => g (pre ++ t)) xs <:+ repeatParents φ g (pre ++ xs) := by
  induction pre generalizing g with
  | nil => simp
  | cons x pre ih =>
    rw [List.cons_append, repeatParents]
    exact (ih (fun t => g (x :: t))).trans (List.suffix_append
      (parentNumber φ x :: List.replicate (g [x]) (parentNumber φ x)) _)

private theorem repeat_after_high (hl : 1 < l) (φ : Nat → Nat) (w : Nat) (refs : List Ref)
    (pre : List Endpoint) (x : Endpoint) (hx : p.lastTop.row ≤ x.1)
    (xs : List Endpoint) (hh : ∀ y ∈ xs, p.lastTop.row ≤ y.1) :
    repeatParents φ (fun t => gapCount p.reduced A p.root w j refs (pre ++ x :: t)) xs =
      xs.map (parentNumber φ) := by
  induction xs generalizing pre x with
  | nil => rfl
  | cons y ys ih =>
    have hz : gapCount p.reduced A p.root w j refs (pre ++ [x,y]) = 0 := by
      obtain ⟨r, left⟩ := y
      cases left <;> simp [gapCount, no_high_marker hl hx]
    rw [repeatParents, hz, List.replicate_zero, List.nil_append, List.map_cons]
    congr 1
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      ih (pre ++ [x]) y (hh _ List.mem_cons_self) (fun z hz => hh _ (List.mem_cons_of_mem _ hz))

private theorem high_codes_suffix (hl : 1 < l) (ha : ColumnValid p.reduced j a)
    (w : Nat) (refs : List Ref) :
    codesOf (shiftParent p.root.column w) (highPart p.lastTop.row a) <:+
      copiedParents p.reduced A p.root w j refs a := by
  let φ := shiftParent p.root.column w
  let g := gapCount p.reduced A p.root w j refs
  let pre := (lowPart p.lastTop.row a).map RL
  unfold copiedParents codesOf
  rw [← low_high ha p.lastTop.row, List.map_append]
  refine List.IsSuffix.trans ?_ (repeat_suffix φ g pre _)
  have hh : ∀ z ∈ (highPart p.lastTop.row a).map RL, p.lastTop.row ≤ z.1 := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  generalize (highPart p.lastTop.row a).map RL = xs at hh ⊢
  cases xs with
  | nil => simp
  | cons x xs =>
    have he := repeat_after_high (j := j) (A := A) hl φ w refs pre x
      (hh _ List.mem_cons_self) xs (fun z hz => hh _ (List.mem_cons_of_mem _ hz))
    rw [repeatParents, he, List.map_cons]
    refine ⟨List.replicate (g (pre ++ [x])) (parentNumber φ x), ?_⟩
    rw [← show [parentNumber φ x] ++ xs.map (parentNumber φ) = parentNumber φ x :: xs.map (parentNumber φ) from rfl, ← List.append_assoc, ← List.replicate_succ',
      List.replicate_succ]
    rfl

private theorem suffix_unique {α : Type} {xs ys zs : List α}
    (hx : xs <:+ zs) (hy : ys <:+ zs) (hl : xs.length = ys.length) : xs = ys := by
  obtain ⟨as, rfl⟩ := hx
  obtain ⟨bs, h⟩ := hy
  have ht := congrArg List.length h
  simp only [List.length_append, hl] at ht
  have hab : as.length = bs.length := by omega
  have hd := congrArg (List.drop as.length) h
  rw [List.drop_left, hab, List.drop_left] at hd
  exact hd.symm

theorem high_source (hl : 1 < l) (ha : p.reduced[j]? = some a) (hu : j ≤ f.length) :
    ∃ b, p.initial[if j = f.length then p.root.column else j]? = some b ∧
      highPart p.lastTop.row a = highPart p.lastTop.row b := by
  rcases hu.eq_or_lt with rfl | hj
  · obtain ⟨b,hb,hr⟩ := cellAt_ok_iff.mp p.initial_root
    refine ⟨b, by simpa using hb, ?_⟩
    have hs : f.length < p.initial.size := by simp [build_size p.initial_build]
    have ht := Array.getElem?_eq_getElem hs
    have hbv := WyPto.Mountain.ColumnCopyData.column_valid_of p.initial_valid hb
    have htv := WyPto.Mountain.ColumnCopyData.column_valid_of p.initial_valid ht
    have he := last_back ht
    rw [Array.back?_eq_getElem?] at he
    let keep := fun x : Cell => decide (p.lastTop.row ≤ x.row)
    have hlow : (decrementPrefix p.initial[f.length].toList).filter keep = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
      rw [List.getElem_dropLast, Array.getElem_toList]
      simp only [List.length_dropLast, Array.length_toList] at hi
      have hlt := htv.rows_strict _ _ _ _ (Array.getElem?_eq_getElem (by omega)) he hi
      simpa [keep, decCell] using hlt
    have hroot : (b.toList.take (p.root.index+1)).filter keep = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      rw [List.getElem_take, Array.getElem_toList]
      simp only [List.length_take, Array.length_toList] at hi
      have hle : b[i].row ≤ p.rootCell.row := by
        rcases Nat.eq_or_lt_of_le (show i ≤ p.root.index by omega) with h | h
        · subst i
          rw [(Array.getElem?_eq_some_iff.mp hr).2]
        · exact (hbv.rows_strict _ _ _ _ (Array.getElem?_eq_getElem _) hr h).le
      simpa [keep] using hle.trans_lt (p.root_row_lt_top hl)
    change a.toList.filter keep = b.toList.filter keep
    rw [reduced_list hl ht ha hb, List.filter_append, hlow, List.nil_append]
    exact (show b.toList.filter keep = _ by
      conv => lhs; rw [← List.take_append_drop (p.root.index+1) b.toList]
      rw [List.filter_append, hroot, List.nil_append]).symm
  · exact ⟨a, by rw [if_neg hj.ne, WyPto.Mountain.initial_eq_reduced_of_lt p hl hj, ha], rfl⟩

theorem high_copy (hl : 1 < l) (hx : f.length < X)
    (hc : (p.spliceMountain hl m)[X]? = some c) :
    ∃ (d : LocalCopy p (p.spliceMountain hl m) X c) (b : Column),
      p.initial[if d.j = f.length then p.root.column else d.j]? = some b ∧
      (highPart p.lastTop.row c).map Cell.row = (highPart p.lastTop.row b).map Cell.row ∧
      codesOf id (highPart p.lastTop.row c) =
        codesOf (shiftParent p.root.column d.shift) (highPart p.lastTop.row b) := by
  obtain ⟨d, _, hpre, ha, _, _, hr⟩ := localCopy_with_high_rows p hl hx (fun _ _ => rfl) hc
  obtain ⟨b,hb,he⟩ := high_source hl ha d.upper
  have hv := WyPto.Mountain.ColumnCopyData.column_valid_of (p.spliceMountain_valid hl m) hc
  have ha' := WyPto.Mountain.ColumnCopyData.column_valid_of p.reduced_valid ha
  have hrow := high_rows hv ha' hr
  refine ⟨d,b,hb,by rw [← he, hrow], ?_⟩
  rw [← he]
  apply suffix_unique (zs := parents c)
  · unfold parents
    rw [← low_high hv p.lastTop.row, List.map_append, List.map_append]
    exact List.suffix_append _ _
  · rw [d.codes, copiedParents, gapCount_congr hpre]
    exact high_codes_suffix hl ha' d.shift d.refs
  · simpa [codesOf] using congrArg List.length hrow

end WyPto.Chain

#print axioms WyPto.Chain.high_copy
