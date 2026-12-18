import WyPto.Transfer.Compare
import WyPto.Mountain.SegFill

/-!
# A concrete multiplicity for the weak copy

To decide whether a gap is inserted before a node, look at its left
reference and the preceding row. After this first edge all reads are
strictly to the left of the source column. For an actual weak marker the
multiplicity counts exactly the cells produced by `Expansion.fill`.
-/

namespace WyPto.Chain

open OmegaY OmegaY.Canonical OmegaY.Expansion WyPto.Cmp
open WyPto.Mountain.ColumnCopyData

/-- A test for the marker just below the cell with left endpoint `p`. -/
def markerVia (A : Mountain) (r : Ref) (q : Nat) (low : Row) (p : Ref) : Bool :=
  if p.column < q then
    match lookup A p with
    | .error _ => false
    | .ok cp => decide (cp.row = low) &&
      (List.range (r.index + 1)).any fun i =>
        decide (weakReaches A ⟨r.column, i⟩ q p = .ok true)
  else false

variable {A B U : Mountain} {r p : Ref} {q i w : Nat} {low : Row}
  {marked : Array (List Ref)} {refs : List Ref}

private theorem path_congr (h : ∀ j, j < q → A[j]? = B[j]?) (hp : p.column < q)
    (ha : ForwardWeakPath A r p) : ForwardWeakPath B r p := by
  induction ha with
  | root => exact .root
  | @step prev cur _ he ih =>
    obtain ⟨c, x, y, z, hc, hx, hy, hl, hlt, ⟨d, hd, hz⟩, hr⟩ := he
    have hp' := lt_trans hlt hp
    exact .step (ih hp') ⟨c, x, y, z, (h _ hp).symm.trans hc, hx, hy, hl, hlt,
      ⟨d, (h _ hp').symm.trans hd, hz⟩, hr⟩

/-- The source argument may be replaced by any mountain agreeing below q. -/
theorem markerVia_congr (h : ∀ j, j < q → A[j]? = B[j]?) :
    markerVia A r q low p = markerVia B r q low p := by
  unfold markerVia
  split
  · rename_i hp
    have he : lookup A p = lookup B p := by
      unfold lookup
      rw [cellAt_eq_of_column_eq (ref := p) (h _ hp)]
    rw [he]
    have ha : ∀ t : Ref, weakReaches A t q p = .ok true ↔ weakReaches B t q p = .ok true := by
      intro t
      rw [weakReaches_forward_iff hp.le, weakReaches_forward_iff hp.le]
      exact ⟨path_congr h hp, path_congr (fun j hj => (h j hj).symm) hp⟩
    simp only [ha]
  · rfl

/-- On actual adjacent source cells this tests the original marker bucket. -/
theorem markerVia_iff (hloc : WeakLocal A) (hr : ValidRef A r)
    (hm : markers A r = .ok marked) (hq : r.column < q)
    {c : Column} {x y : Cell} (hc : A[q]? = some c)
    (hx : c[i]? = some x) (hy : c[i+1]? = some y) (hl : y.left = some p) :
    markerVia A r q x.row p = true ↔ BucketMem marked q ⟨q, i⟩ := by
  obtain ⟨p', hp', hlt, cp, hcp⟩ := hloc ⟨q,i⟩ c y hc hy (by dsimp; omega)
  have : p' = p := Option.some.inj (hp'.symm.trans hl)
  subst p'
  have hpq : p.column < q := hlt
  rw [markers_member_iff hloc hr hm]
  simp only [markerVia, if_pos hpq, lookup_ok_iff.mpr hcp, Bool.and_eq_true,
    decide_eq_true_eq, List.any_eq_true, List.mem_range, weakReaches_forward_iff hpq.le]
  constructor
  · rintro ⟨heq, j, hj, hpath⟩
    exact ⟨rfl, hq, ⟨x, c, hc, hx⟩, j, by omega,
      .step hpath ⟨c, x, y, cp, hc, hx, hy, hl, hpq, hcp, heq⟩⟩
  · rintro ⟨_, _, _, j, hj, hpath⟩
    have hw := (weakReaches_forward_iff (by simp : (⟨q,i⟩ : Ref).column ≤ q+1)).mpr hpath
    have hn : (⟨q,i⟩ : Ref) ≠ ⟨r.column,j⟩ := by simp; omega
    have hm' : ¬ q ≤ r.column := by omega
    by_cases heq : cp.row = x.row
    · have he : weakParent A ⟨q,i⟩ = .ok (some p) :=
        weakParent_iff_twoLeg.mpr ⟨c, x, y, cp, hc, hx, hy, hl, hpq, hcp, heq⟩
      refine ⟨heq, j, by omega, (weakReaches_forward_iff hpq.le).mp ?_⟩
      simpa [weakReaches, hn, hm', he] using hw
    · have he : weakParent A ⟨q,i⟩ = .ok none := by
        have hx' : lookup A ⟨q,i⟩ = .ok x := lookup_ok_iff.mpr ⟨c, hc, hx⟩
        simp [weakParent, columnAt, hc, hx', hy, leftOf, hl, hpq, lookup_ok_iff.mpr hcp, heq]
      simp [weakReaches, hn, hm', he] at hw

/-- Count the fill before the last endpoint of a nonempty source prefix.
A missing preceding row, missing parent or non-marker contributes no gap. -/
def gapCount (A U : Mountain) (r : Ref) (w q : Nat) (refs : List Ref)
    (xs : List Endpoint) : Nat :=
  match xs.reverse with
  | (_, some p) :: (low, _) :: _ =>
    if markerVia A r q low p then
      match referenceAt U refs low with
      | .ok high => (fillCells (U[p.column+w]?.getD #[]) (p.column+w) low high).length
      | .error _ => 0
    else 0
  | _ => 0

theorem gapCount_congr (h : ∀ j, j < q → A[j]? = B[j]?) :
    gapCount A U r w q refs = gapCount B U r w q refs := by
  funext xs
  unfold gapCount
  simp only [markerVia_congr h]

/-- The concrete rule gives the same function for the two sources in
`CopyAtDifference`. -/
def copiedParents (A U : Mountain) (r : Ref) (w q : Nat) (refs : List Ref) (c : Column) :=
  repeatParents (shiftParent r.column w) (gapCount A U r w q refs) (c.toList.map RL)

theorem commonCopy_of_gaps {a e u e' : Column} (h : ∀ j, j < q → A[j]? = B[j]?)
    (ha : parents u = copiedParents A U r w q refs a)
    (he : parents e' = copiedParents B U r w q refs e) :
    CommonCopy r.column w a e u e' := by
  refine ⟨gapCount A U r w q refs, ha, ?_⟩
  rw [gapCount_congr h]
  exact he

theorem markerVia_root_le (h : markerVia A r q low p = true) : r.column ≤ p.column := by
  unfold markerVia at h
  split at h
  · split at h
    · cases h
    · obtain ⟨j, _, hj⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp h).2
      exact (weakReaches_sound (of_decide_eq_true hj)).column_le
  · cases h

theorem gapCount_nonmarker (hloc : WeakLocal A) (hr : ValidRef A r)
    (hm : markers A r = .ok marked) (hq : r.column < q)
    {c : Column} {x y : Cell} (hc : A[q]? = some c)
    (hx : c[i]? = some x) (hy : c[i+1]? = some y)
    (hn : ¬ BucketMem marked q ⟨q,i⟩) (xs : List Endpoint) :
    gapCount A U r w q refs (xs ++ [RL x, RL y]) = 0 := by
  cases hl : y.left with
  | none => simp [gapCount, RL, hl]
  | some p =>
    have h := mt (markerVia_iff hloc hr hm hq hc hx hy hl).mp hn
    simp [gapCount, RL, hl, h]

/-- All cells inserted between a marker and the next image carry the
shifted parent column of that next source cell. The prefix before this
pair of nodes is immaterial. -/
theorem gapCount_segment (hloc : WeakLocal A) (hr : ValidRef A r)
    (hm : markers A r = .ok marked) (hq : r.column < q)
    (d : ColumnCopyData U marked refs q w r.column) (hc : A[q]? = some d.sources)
    (hi : (⟨q,i⟩ : Ref) ∈ d.bucket) (xs : List Endpoint) :
    let s := d.marker_data ⟨q,i⟩ hi
    let count := gapCount A U r w q refs (xs ++ [RL s.current, RL s.upper])
    ∃ gap, fill U ⟨q,i+1⟩ w s.current.row s.targetCell.row = .ok gap ∧
      gap.length = count ∧
      (gap.map RL).map (parentNumber id) =
        List.replicate count (parentNumber (shiftParent r.column w) (RL s.upper)) := by
  let s := d.marker_data ⟨q,i⟩ hi
  have hvia := (markerVia_iff hloc hr hm hq hc s.current_at s.upper_at s.upper_left).mpr hi
  let gap := fillCells s.parentNodes (s.sourceParent.column+w) s.current.row s.targetCell.row
  have hlen : gap.length = gapCount A U r w q refs (xs ++ [RL s.current, RL s.upper]) := by
    simp [gapCount, RL, s.upper_left, hvia, s.reference, s.parent_nodes, gap]
  refine ⟨gap, segment_fill d hi, hlen, ?_⟩
  change (gap.map RL).map (parentNumber id) =
    List.replicate (gapCount A U r w q refs (xs ++ [RL s.current, RL s.upper]))
      (parentNumber (shiftParent r.column w) (RL s.upper))
  rw [← hlen, List.map_map]
  refine List.ext_getElem (by simp) ?_
  intro j hj hj'
  rw [List.getElem_map, List.getElem_replicate]
  have hmem : gap[j]'(by simpa using hj) ∈ gap := List.getElem_mem _
  have hs : FillRowsStrict s.parentNodes :=
    (column_valid_of d.ambient_valid s.parent_nodes).rows_strict
  obtain ⟨k, _, _, _, _, _, _, _, _, _, hk⟩ :=
    WyPto.Mountain.fillCells_cell hs s.target_at le_rfl hmem
  have hl := congrArg Cell.left hk
  simp only at hl
  simp [RL, parentNumber, hl, s.upper_left, shiftParent, markerVia_root_le hvia]

/-- It suffices to verify two separate parent-list identities. Each
source uses its own marker search, but both use the target prefix in U. -/
theorem copyAtDifference_of_gaps {cr y : Nat} {a e u e' : Dynamics.Expr}
    (h : ∀ q, y < q → q < a.val.length →
      a.val.take q = e.val.take q → u.val.take (q+w) = e'.val.take (q+w) →
      (a.val[q]? ≠ e.val[q]? ∨ u.val[q+w]? ≠ e'.val[q+w]?) →
      ∀ A E U E' : Mountain, build a.val = .ok A → build e.val = .ok E →
        build u.val = .ok U → build e'.val = .ok E' →
      ∀ ca ce cu ce', A[q]? = some ca → E[q]? = some ce →
        U[q+w]? = some cu → E'[q+w]? = some ce' →
      ∃ (r : Ref) (refs : List Ref), r.column = cr ∧
        parents cu = copiedParents A U r w q refs ca ∧
        parents ce' = copiedParents E U r w q refs ce) :
    CopyAtDifference cr w y a e u e' := by
  intro q hy hq hs ht hd A E U E' ha he hu he' ca ce cu ce' hca hce hcu hce'
  obtain ⟨r, refs, rfl, h1, h2⟩ :=
    h q hy hq hs ht hd A E U E' ha he hu he' ca ce cu ce' hca hce hcu hce'
  refine commonCopy_of_gaps (fun j hj => ?_) h1 h2
  apply build_common_prefix (front := a.val.take q) (leftTail := a.val.drop q)
    (rightTail := e.val.drop q)
  · rwa [List.take_append_drop]
  · rwa [hs, List.take_append_drop]
  · simpa [List.length_take, min_eq_left hq.le] using hj

end WyPto.Chain

#print axioms WyPto.Chain.markerVia_iff
#print axioms WyPto.Chain.gapCount_segment
#print axioms WyPto.Chain.commonCopy_of_gaps
#print axioms WyPto.Chain.copyAtDifference_of_gaps
