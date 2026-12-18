import WyPto.Transfer.Gaps
import WyPto.Mountain.YCases

/-!
# The parent list of an entire weak copy column

The sorted marker segments occur in increasing order of source index.
Within a segment, the finisher puts the gap before the contour. Follow
the contour until the next marker, then switch to that marker's segment.
-/

namespace WyPto.Chain

open OmegaY OmegaY.Canonical OmegaY.Expansion WyPto.Cmp

namespace ParentScan

variable {A U : Mountain} {r : Ref} {q w i : Nat}
  {marked : Array (List Ref)} {refs : List Ref}

def code (r : Ref) (w : Nat) (x : Cell) := parentNumber (shiftParent r.column w) (RL x)

/-- The gap after x, with the parent number of the next source cell. -/
def inserted (A U : Mountain) (r : Ref) (w q : Nat) (refs : List Ref)
    (x : Cell) : List Cell → List Nat
  | [] => []
  | y :: _ => List.replicate (gapCount A U r w q refs [RL x, RL y]) (code r w y)

def scan (A U : Mountain) (r : Ref) (w q : Nat) (refs : List Ref) : List Cell → List Nat
  | [] => []
  | x :: xs => code r w x :: (inserted A U r w q refs x xs ++ scan A U r w q refs xs)

private theorem rep (n x : Nat) (tail : List Nat) :
    x :: (List.replicate n x ++ tail) = List.replicate n x ++ x :: tail := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append]; rw [ih]

private theorem gap_pair (pre : List Endpoint) (x y : Cell) :
    gapCount A U r w q refs (pre ++ [RL x, RL y]) =
      gapCount A U r w q refs [RL x, RL y] := by
  cases h : y.left <;> simp [gapCount, RL, h]

theorem scan_eq (A U : Mountain) (r : Ref) (w q : Nat) (refs : List Ref) (c : Column) :
    scan A U r w q refs c.toList = copiedParents A U r w q refs c := by
  have aux : ∀ (xs : List Cell) (x : Cell) (pre : List Endpoint),
      repeatParents (shiftParent r.column w) (fun t => gapCount A U r w q refs (pre ++ RL x :: t))
          (xs.map RL) =
        inserted A U r w q refs x xs ++ scan A U r w q refs xs := by
    intro xs
    induction xs with
    | nil => intro x pre; rfl
    | cons y ys ih =>
      intro x pre
      have h := ih y (pre ++ [RL x])
      simp only [List.append_assoc, List.cons_append, List.nil_append] at h
      simp only [List.map_cons, repeatParents, scan, h, gap_pair, inserted, code]
      exact rep _ _ _
  unfold copiedParents
  generalize c.toList = xs
  cases xs with
  | nil => rfl
  | cons x xs =>
    have h := aux xs x []
    simp only [List.nil_append] at h
    simp only [List.map_cons, repeatParents, scan, h, code]
    have hz : gapCount A U r w q refs [RL x] = 0 := by simp [gapCount]
    rw [hz]
    rfl

def codes (xs : List Cell) : List Nat := (xs.map RL).map (parentNumber id)

theorem codes_append (l l' : List Cell) : codes (l ++ l') = codes l ++ codes l' := by
  simp [codes]

variable (d : ColumnCopyData U marked refs q w r.column)

include d in
theorem copy_code {x y : Cell} {row : Row} (hx : d.sources[i]? = some x)
    (hy : copyEdge U ⟨q,i⟩ w r.column row = .ok y) :
    parentNumber id (RL y) = code r w x := by
  have hr : lookup U ⟨q,i⟩ = .ok x := lookup_ok_iff.mpr ⟨d.sources, d.source_column, hx⟩
  by_cases hz : x.row = 0
  · have hi : i = 0 := by
      by_contra hn
      have := d.source_valid.rows_strict 0 i phantom x d.source_valid.phantom hx (by omega)
      simp [phantom, hz] at this
    subst i
    have hx' := Option.some.inj (hx.symm.trans d.source_valid.phantom)
    rw [copyEdge_phantom hr hz, Except.ok.injEq] at hy
    rw [hx', ← hy]
    rfl
  obtain ⟨p, hp, h⟩ := WyPto.Mountain.leftShape_of_copyEdge hy hr (dst := y) rfl hz
  rcases h with ⟨hlt, hy'⟩ | ⟨hle, p', hy', he⟩
  · simp [code, parentNumber, RL, hp, hy', shiftParent, not_le.mpr hlt]
  · simp [code, parentNumber, RL, hp, hy', shiftParent, hle, he]

/-- Sorted marker segments whose source indices are at least i. -/
def remaining (i : Nat) :=
  (d.bucket.reverse.filter (fun m => decide (i ≤ m.index))).flatMap
    (fun m => codes (finishSort (d.segment m)))

theorem remaining_skip (hn : (⟨q,i⟩ : Ref) ∉ d.bucket) :
    remaining d i = remaining d (i+1) := by
  unfold remaining
  congr 1
  apply List.filter_congr
  intro m hm
  have he := d.marker_columns m (List.mem_reverse.mp hm)
  have : m.index ≠ i := by
    rintro rfl
    have heq : (⟨q,m.index⟩ : Ref) = m := by rw [← he]
    rw [heq] at hn
    exact hn (List.mem_reverse.mp hm)
  simp only [decide_eq_decide]
  omega

theorem remaining_start (hi : (⟨q,i⟩ : Ref) ∈ d.bucket) :
    remaining d i = codes (finishSort (d.segment ⟨q,i⟩)) ++ remaining d (i+1) := by
  let ms := d.bucket.reverse.filter (fun m => decide (i ≤ m.index))
  have hs : ms.Pairwise (fun a b => a.index < b.index) :=
    (List.pairwise_reverse.mpr d.marker_order).filter _
  have hmem : (⟨q,i⟩ : Ref) ∈ ms := by simp [ms, hi]
  have hf : d.bucket.reverse.filter (fun m => decide (i+1 ≤ m.index)) =
      ms.filter (fun m => decide (i+1 ≤ m.index)) := by
    unfold ms
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  have hlo : ∀ m ∈ ms, i ≤ m.index := fun m hm => of_decide_eq_true (List.mem_filter.mp hm).2
  unfold remaining
  rw [hf]
  dsimp only [ms] at *
  generalize hms : d.bucket.reverse.filter (fun m => decide (i ≤ m.index)) = ts at *
  cases ts with
  | nil => simp at hmem
  | cons a as =>
    have he : (⟨q,i⟩ : Ref) = a := by
      rcases List.mem_cons.mp hmem with h | h
      · exact h
      · exact False.elim (not_lt_of_ge (hlo a (by simp)) (List.rel_of_pairwise_cons hs h))
    subst a
    have htail : as.filter (fun m => decide (i+1 ≤ m.index)) = as :=
      List.filter_eq_self.mpr (fun m hm => decide_eq_true (List.rel_of_pairwise_cons hs hm))
    rw [List.filter_cons_of_neg (by simp), htail, List.flatMap_cons]


structure Inputs (A : Mountain) : Prop where
  localA : WeakLocal A
  root : ValidRef A r
  markersA : markers A r = .ok marked
  right : r.column < q
  sourceA : A[q]? = some d.sources
  noOne : NoPrematureOne d.sources
  power : ∀ m (hm : m ∈ d.bucket), ColumnPowerSteps (d.marker_data m hm).parentNodes
  low : ∀ m (hm : m ∈ d.bucket), ∃ (j : Nat) (c : Cell),
    (d.marker_data m hm).parentNodes[j]? = some c ∧ c.row = (d.marker_data m hm).current.row

private theorem drop_cons {c : Column} {x : Cell} (h : c[i]? = some x) :
    c.toList.drop i = x :: c.toList.drop (i+1) := by
  have he : c.toList[i]? = some x := by simpa using h
  obtain ⟨hi, heq⟩ := List.getElem?_eq_some_iff.mp he
  rw [List.drop_eq_getElem_cons hi, heq]

variable (H : Inputs d A)

include H in
theorem marker_segment {x : Cell} {xs : List Cell}
    (hi : (⟨q,i⟩ : Ref) ∈ d.bucket) (hx : d.sources[i]? = some x)
    (hxs : d.sources.toList.drop (i+1) = xs) :
    ∃ t path,
      contour U q (d.bucket.map Ref.index) w r.column i t x xs = .ok path ∧
      codes (finishSort (d.segment ⟨q,i⟩)) =
        code r w x :: (inserted A U r w q refs x xs ++ codes path) := by
  let m : Ref := ⟨q,i⟩
  let s := d.marker_data m hi
  have he : x = s.current := Option.some.inj (hx.symm.trans s.current_at)
  subst x
  obtain ⟨j, c, hj, hrow⟩ := H.low m hi
  obtain ⟨copied, path, hcopy, hpath, hsort⟩ :=
    copySegment_sorted_splice d.ambient_valid d.source_column d.source_nonzero d.destination.le
      d.source_top (d.bucket.map Ref.index) s (H.power m hi) hj hrow (d.segment_run hi)
  subst xs
  refine ⟨s.targetCell.row, path, hpath, ?_⟩
  obtain ⟨gap, hfill, _, hcodes⟩ := gapCount_segment H.localA H.root H.markersA H.right
    d H.sourceA hi []
  have heq := Except.ok.inj (hfill.symm.trans (WyPto.Mountain.ColumnCopyData.segment_fill d hi))
  subst gap
  have hp := ((fillCellsAscending_perm s.parentNodes (s.sourceParent.column+w)
    s.current.row s.targetCell.row).map RL).map (parentNumber id)
  have hrep := List.perm_replicate.mp (hp.trans (List.Perm.of_eq hcodes))
  have hcopied := copy_code d s.current_at hcopy
  have hu : d.sources[i+1]? = some s.upper := s.upper_at
  rw [hsort, codes_append, codes_append, drop_cons hu, inserted]
  change [parentNumber id (RL copied)] ++ _ ++ _ = _
  rw [hcopied]
  simp only [List.cons_append, List.nil_append, codes, hrep, code]
  rfl

include H in
private theorem inserted_none {x : Cell} {xs : List Cell}
    (hx : d.sources[i]? = some x) (hxs : d.sources.toList.drop (i+1) = xs)
    (hn : (⟨q,i⟩ : Ref) ∉ d.bucket) :
    inserted A U r w q refs x xs = [] := by
  cases xs with
  | nil => rfl
  | cons y ys =>
    have hy : d.sources[i+1]? = some y := by
      have := congrArg (fun l : List Cell => l[0]?) hxs
      simpa [List.getElem?_drop] using this
    have hz := gapCount_nonmarker (U := U) (w := w) (refs := refs)
      H.localA H.root H.markersA H.right H.sourceA hx hy hn []
    simp only [List.nil_append] at hz
    rw [inserted, hz]
    rfl

theorem remaining_end (he : d.sources.toList.drop i = []) : remaining d i = [] := by
  unfold remaining
  rw [List.filter_eq_nil_iff.mpr]
  · rfl
  intro m hm hh
  have hi : i ≤ m.index := of_decide_eq_true hh
  have hl := (Array.getElem?_eq_some_iff.mp
    (d.marker_data m (List.mem_reverse.mp hm)).current_at).1
  have hlen := congrArg List.length he
  simp only [List.length_drop, Array.length_toList, List.length_nil] at hlen
  omega

include H in
/-- The active contour and all higher marker segments account for exactly
the source cells strictly above i and their gaps. -/
theorem contour_scan (xs : List Cell) {i : Nat} {x : Cell} {t : Row} {path : List Cell}
    (hx : d.sources[i]? = some x) (hxs : d.sources.toList.drop (i+1) = xs)
    (hp : contour U q (d.bucket.map Ref.index) w r.column i t x xs = .ok path) :
    codes path ++ remaining d (i+1) = scan A U r w q refs xs := by
  induction xs generalizing i x t path with
  | nil =>
    rw [contour] at hp
    split at hp
    · cases hp
      rw [remaining_end d hxs]
      rfl
    · cases hp
  | cons y ys ih =>
    have hy : d.sources[i+1]? = some y := by
      have := congrArg (fun l : List Cell => l[0]?) hxs
      simpa [List.getElem?_drop] using this
    rw [drop_cons hy, List.cons.injEq] at hxs
    have hys := hxs.2
    by_cases hm : (⟨q,i+1⟩ : Ref) ∈ d.bucket
    · have hmi : i+1 ∈ d.bucket.map Ref.index := List.mem_map.mpr ⟨_, hm, rfl⟩
      simp [contour, hmi] at hp
      subst path
      obtain ⟨t', path', hp', hs⟩ := marker_segment d H hm hy hys
      rw [remaining_start d hm, hs]
      simp only [show codes [] = [] from rfl, List.nil_append, List.cons_append,
        List.append_assoc, ih hy hys hp', scan]
    · have hmi : i+1 ∉ d.bucket.map Ref.index := by
        intro h
        obtain ⟨m, hmem, heq⟩ := List.mem_map.mp h
        have hcol := d.marker_columns m hmem
        have hme : m = ⟨q,i+1⟩ := by rw [← heq, ← hcol]
        exact hm (hme ▸ hmem)
      have hne := H.noOne i x y hx hy
      have hr := d.source_valid.rows_strict i (i+1) x y hx hy (by omega)
      simp only [contour, hne, hmi, or_self, hr, not_true_eq_false, if_false,
        bind, Except.bind, pure, Except.pure] at hp
      split at hp
      · cases hp
      · rename_i copied hcopy
        split at hp
        · cases hp
        · rename_i path' hp'
          cases hp
          have hcode := copy_code d hy hcopy
          rw [remaining_skip d hm, scan, inserted_none d H hy hys hm, List.nil_append]
          change (parentNumber id (RL copied) :: codes path') ++ _ = _
          rw [List.cons_append, hcode, ih hy hys hp']

include H in
theorem copyColumn_parents {c : Column}
    (hcopy : copyColumn U marked refs q w r.column = .ok c) :
    parents c = copiedParents A U r w q refs d.sources := by
  rw [d.copyColumn_eq_finish] at hcopy
  have hs : ColumnShape (finishSort d.candidates) c := (finish_success_spec hcopy).1
  rw [d.finishSort_candidates_cells H.power H.low H.noOne] at hs
  have he : d.ascendingCells.map RL = c.toList.map RL :=
    WyPto.Mountain.map_rowLeft_of_shape hs
  have h0 : parents c = remaining d 0 := by
    unfold parents
    rw [← he]
    simp [remaining, ColumnCopyData.ascendingCells, List.map_flatMap, codes]
  obtain ⟨t, path, hp, hm⟩ := marker_segment d H d.phantom_marker d.source_valid.phantom rfl
  rw [h0, remaining_start d d.phantom_marker, hm, List.cons_append, List.append_assoc,
    contour_scan d H _ d.source_valid.phantom rfl hp, ← scan_eq]
  have hhead := drop_cons d.source_valid.phantom
  rw [List.drop_zero] at hhead
  conv => rhs; rw [hhead, scan]

end ParentScan
end WyPto.Chain

#print axioms WyPto.Chain.ParentScan.copyColumn_parents
