import WyPto.Mountain.CopyCells
import WyPto.Mountain.ContourCells
import WyPto.Mountain.MarkerUpper

/-!
# Weak-parent steps survive copying at boundary rows (notes/41-lean.md §6, `HypCand` step 4)

Pieces for 11-ss Lemma 10.22 (α): in a copied column, the node at a boundary row `η` of the
window of a marker has its upper neighbour at the successor row `bump η 0`, and the left of that
neighbour is the node of row `η` in the copy of the marker's weak parent.

* `succ_index_of_rows`: in a strictly increasing column, rows `η` and `bump η 0` sit at
  adjacent indices.
* `fillCells_mem_succ`: `fillCells` contains the successor cell of every eligible parent row.
* `contour_head`: the first cell of a non-stopping contour is the `copyEdge` of the next source
  node.
* `lt_bump_zero_le`: every row above `η` is at least `bump η 0`.
-/

namespace WyPto.Mountain

open OmegaY OmegaY.Canonical OmegaY.Expansion

/-- Every row above `η` is at least the successor row `bump η 0`. -/
theorem lt_bump_zero_le {η x : Row} (h : η < x) : Row.bump η 0 ≤ x :=
  (Row.bump_mono_exponent η (Nat.zero_le _)).trans (Row.bump_last_le h)

/-- In a strictly increasing column, the successor row of the node at index `a` can only sit at
index `a + 1`. -/
theorem succ_index_of_rows {nodes : Column}
    (hstrict : ∀ (i j : Nat) (a b : Cell), nodes[i]? = some a → nodes[j]? = some b → i < j →
      a.row < b.row)
    {a b : Nat} {ca cb : Cell} (ha : nodes[a]? = some ca) (hb : nodes[b]? = some cb)
    (hrow : cb.row = Row.bump ca.row 0) : b = a + 1 := by
  have hlt : ca.row < cb.row := hrow ▸ Row.lt_bump ca.row 0
  have hab : a < b := by
    by_contra hn
    rcases Nat.lt_or_ge b a with h | h
    · exact absurd (hstrict b a cb ca hb ha h) (not_lt_of_gt hlt)
    · have : a = b := by omega
      subst this
      rw [ha] at hb
      obtain rfl := Option.some.inj hb
      exact absurd hlt (lt_irrefl _)
  by_contra hne
  have hbsize : b < nodes.size := (Array.getElem?_eq_some_iff.mp hb).1
  obtain ⟨c, hc⟩ : ∃ c, nodes[a + 1]? = some c :=
    ⟨nodes[a + 1]'(by omega), Array.getElem?_eq_getElem (by omega)⟩
  have h1 := hstrict a (a + 1) ca c ha hc (by omega)
  have h2 := hstrict (a + 1) b c cb hc hb (by omega)
  rw [hrow] at h2
  exact absurd (row_le_of_lt_bump_zero h2) (not_le_of_gt h1)

/-- `fillCells` contains the successor cell of each eligible parent row. -/
theorem fillCells_mem_succ {nodes : Column} {column : Nat} {low high : Row} {i : Nat}
    {par up : Cell} (hpar : nodes[i]? = some par) (hup : nodes[i + 1]? = some up)
    (hlt : par.row < up.row) (hlow : low ≤ par.row) (hhigh : par.row < high) :
    (⟨Row.bump par.row 0, 0, some ⟨column, i⟩⟩ : Cell) ∈ fillCells nodes column low high := by
  have hi : i < nodes.size := (Array.getElem?_eq_some_iff.mp hpar).1
  unfold fillCells
  rw [List.mem_flatMap]
  refine ⟨i, List.mem_range.mpr hi, ?_⟩
  have hj : 0 < Row.jump par.row up.row := by
    rcases Nat.eq_zero_or_pos (Row.jump par.row up.row) with h | h
    · exact absurd (Row.jump_eq_zero.mp h) (ne_of_lt hlt)
    · exact h
  simp only [fillChunk, hpar, hup, Option.getD_some, hlow, hhigh, and_self, ↓reduceIte]
  rw [List.mem_map]
  exact ⟨Row.bump par.row 0, Row.mem_fillLadder.mpr ⟨0, hj, rfl⟩, rfl⟩

/-- The first cell of a contour that does not stop at once is the `copyEdge` of the next source
node, placed at `bump target (jump current upper - 1)`. -/
theorem contour_head {mountain : Mountain} {sourceColumn : Nat} {markerIndices : List Nat}
    {shift rootColumn index : Nat} {target : Row} {current upper : Cell} {rest result : List Cell}
    (h : contour mountain sourceColumn markerIndices shift rootColumn index target current
      (upper :: rest) = .ok result)
    (hstop : ¬ (current.value = 1 ∨ index + 1 ∈ markerIndices)) :
    ∃ c tail, result = c :: tail ∧
      copyEdge mountain ⟨sourceColumn, index + 1⟩ shift rootColumn
        (Row.bump target (Row.jump current.row upper.row - 1)) = .ok c := by
  by_cases hrow : current.row < upper.row
  · cases hce : copyEdge mountain ⟨sourceColumn, index + 1⟩ shift rootColumn
        (Row.bump target (Row.jump current.row upper.row - 1)) with
    | error e => simp [contour, hstop, hrow, hce] at h
    | ok copied =>
      cases hrem : contour mountain sourceColumn markerIndices shift rootColumn (index + 1)
          (Row.bump target (Row.jump current.row upper.row - 1)) upper rest with
      | error e => simp [contour, hstop, hrow, hce, hrem] at h
      | ok remaining =>
        refine ⟨copied, remaining, ?_, rfl⟩
        simp [contour, hstop, hrow, hce, hrem] at h
        exact h.symm
  · simp [contour, hstop, hrow] at h

/-- `copyEdge_shifted_exact` when the lower node is the top of the parent column. -/
theorem copyEdge_shifted_top {mountain : Mountain}
    {source : Ref} {sourceCell : Cell} (hSource : lookup mountain source = .ok sourceCell)
    (hReal : sourceCell.row ≠ 0) {oldParent : Ref} (hLeft : sourceCell.left = some oldParent)
    (hLeftward : oldParent.column < source.column) {shift rootColumn : Nat}
    (hMoved : rootColumn ≤ oldParent.column) {nodes : Column}
    (hNodes : mountain[oldParent.column + shift]? = some nodes)
    {top : Cell} (hTop : nodes[nodes.size - 1]? = some top) {target : Row}
    (hLow : top.row < target) :
    copyEdge mountain source shift rootColumn target =
      .ok ⟨target, 0, some ⟨oldParent.column + shift, nodes.size - 1⟩⟩ := by
  have hBelow := below_eq_of_top hNodes hTop hLow
  have hNotFixed : ¬ oldParent.column < rootColumn := Nat.not_lt_of_ge hMoved
  simp [copyEdge, hSource, hReal, leftOf, hLeft, hNotFixed, hBelow, hLeftward]

/-- The copy of the edge from the parent-column node at row `κ`: placed at `bump κ 0`, its left
is that node, whether or not it is the top of the parent column. -/
theorem copyEdge_succ_of_parent_row {mountain : Mountain} (hValid : MountainValid mountain)
    {source : Ref} {sourceCell : Cell} (hSource : lookup mountain source = .ok sourceCell)
    (hReal : sourceCell.row ≠ 0) {oldParent : Ref} (hLeft : sourceCell.left = some oldParent)
    (hLeftward : oldParent.column < source.column) {shift rootColumn : Nat}
    (hMoved : rootColumn ≤ oldParent.column) {nodes : Column}
    (hNodes : mountain[oldParent.column + shift]? = some nodes)
    {k : Nat} {lower : Cell} (hLower : nodes[k]? = some lower) :
    copyEdge mountain source shift rootColumn (Row.bump lower.row 0) =
      .ok ⟨Row.bump lower.row 0, 0, some ⟨oldParent.column + shift, k⟩⟩ := by
  have hks : k < nodes.size := (Array.getElem?_eq_some_iff.mp hLower).1
  have hV : ColumnValid mountain (oldParent.column + shift) nodes := by
    obtain ⟨hc, hEq⟩ := Array.getElem?_eq_some_iff.mp hNodes
    have := hValid _ hc
    rw [hEq] at this
    exact this
  by_cases htop : k + 1 < nodes.size
  · obtain ⟨up, hup⟩ : ∃ up, nodes[k + 1]? = some up :=
      ⟨nodes[k + 1], Array.getElem?_eq_getElem htop⟩
    have hlu := hV.rows_strict k (k + 1) lower up hLower hup (Nat.lt_succ_self k)
    exact copyEdge_shifted_exact hValid hSource hReal hLeft hLeftward hMoved hNodes hLower hup
      (Row.lt_bump _ 0) (lt_bump_zero_le hlu)
  · have hk : k = nodes.size - 1 := by omega
    subst hk
    exact copyEdge_shifted_top hSource hReal hLeft hLeftward hMoved hNodes hLower
      (Row.lt_bump _ 0)

namespace ColumnCopyData

variable {mountain : Mountain} {marked : Array (List Ref)} {references : List Ref}
  {sourceColumn shift rootColumn : Nat}
  (d : ColumnCopyData mountain marked references sourceColumn shift rootColumn)

theorem mem_candidates_of_segment {m : Ref} (hm : m ∈ d.bucket) {c : Cell}
    (hc : c ∈ d.segment m) : c ∈ d.candidates :=
  List.mem_flatMap.mpr ⟨m, hm, hc⟩

/-- **The successor cell in a marker's segment.** Let the node above the marker `m` sit at the
successor row of `m` and have its left at a column not left of the root column. For a row `η`
of the parent column inside the window `[C, κ]` of `m`, the candidates contain the cell at
`bump η 0` whose left is that parent node: from `fill` if `η < κ`, and from the contour (or from
the next marker, when it sits right above `m`) if `η = κ`. -/
theorem segment_succ_cell {m : Ref} (hm : m ∈ d.bucket)
    (hroot : rootColumn ≤ (d.marker_data m hm).sourceParent.column)
    (hupper : (d.marker_data m hm).upper.row = Row.bump (d.marker_data m hm).current.row 0)
    (hnotone : (d.marker_data m hm).current.value ≠ 1)
    {η : Row} (h1 : (d.marker_data m hm).current.row ≤ η)
    (h2 : η ≤ (d.marker_data m hm).targetCell.row)
    {i : Nat} {par : Cell} (hpar : (d.marker_data m hm).parentNodes[i]? = some par)
    (hparrow : par.row = η) :
    (⟨Row.bump η 0, 0, some ⟨(d.marker_data m hm).sourceParent.column + shift, i⟩⟩ : Cell) ∈
      d.candidates := by
  let s := d.marker_data m hm
  have hSV := d.source_valid
  have hParentLeft : s.sourceParent.column < sourceColumn :=
    (hSV.stored_valid _ _ _ s.upper_at s.upper_left).1
  obtain ⟨hp, hParentEq⟩ := Array.getElem?_eq_some_iff.mp s.parent_nodes
  have hPV : ColumnValid mountain (s.sourceParent.column + shift) s.parentNodes := by
    rw [← hParentEq]
    exact d.ambient_valid _ hp
  have hUpperRead : lookup mountain ⟨sourceColumn, m.index + 1⟩ = .ok s.upper :=
    lookup_ok_iff.mpr ⟨d.sources, d.source_column, s.upper_at⟩
  obtain ⟨copied, upperPath, gap, _, _, _, hContour, hFill, hRun, _⟩ :=
    copySegment_total_nodup d.ambient_valid d.source_column d.source_nonzero d.destination.le
      d.source_top references (d.bucket.map Ref.index) s.current_at s.upper_at s.upper_left
      s.parent_nodes s.target_at s.reference s.target_lower (rootColumn := rootColumn)
  have hseg : d.segment m = [copied] ++ upperPath ++ gap := by
    have := d.segment_run hm
    rw [hRun] at this
    exact (Except.ok.inj this).symm
  rcases lt_or_eq_of_le h2 with hlt | heq
  · -- `η < κ`: the cell comes from `fill`
    have hit : i < s.targetIndex := by
      by_contra hn
      rcases Nat.lt_or_ge s.targetIndex i with h | h
      · have := hPV.rows_strict _ _ _ _ s.target_at hpar h
        rw [hparrow] at this
        exact absurd hlt (not_lt_of_gt this)
      · have hi : i = s.targetIndex := by omega
        rw [hi, s.target_at] at hpar
        obtain rfl := Option.some.inj hpar
        exact absurd hparrow (ne_of_gt hlt)
    have hts : s.targetIndex < s.parentNodes.size :=
      (Array.getElem?_eq_some_iff.mp s.target_at).1
    obtain ⟨up, hup⟩ : ∃ up, s.parentNodes[i + 1]? = some up :=
      ⟨s.parentNodes[i + 1], Array.getElem?_eq_getElem (by omega)⟩
    have hpu := hPV.rows_strict i (i + 1) par up hpar hup (Nat.lt_succ_self i)
    obtain ⟨gap', hFill', hGapEq, _, _⟩ :=
      fill_spec_of_valid_column hUpperRead s.upper_left s.parent_nodes hPV s.target_at
        hParentLeft (low := s.current.row)
    have hgg : gap = gap' := Except.ok.inj (hFill.symm.trans hFill')
    have hmem := fillCells_mem_succ (column := s.sourceParent.column + shift) hpar hup hpu
      (hparrow ▸ h1) (hparrow ▸ hlt)
    rw [hparrow] at hmem
    apply mem_candidates_of_segment d hm
    rw [hseg, hgg, hGapEq]
    simp only [List.mem_append]
    exact Or.inr hmem
  · -- `η = κ`: the cell is the copy of the edge above `m`
    have hiT : i = s.targetIndex := by
      by_contra hn
      rcases Nat.lt_or_gt_of_ne hn with h | h
      · have := hPV.rows_strict _ _ _ _ hpar s.target_at h
        rw [hparrow] at this
        exact absurd heq (ne_of_lt this)
      · have := hPV.rows_strict _ _ _ _ s.target_at hpar h
        rw [hparrow] at this
        exact absurd heq.symm (ne_of_lt this)
    have hReal : s.upper.row ≠ 0 := by
      rw [hupper]
      exact ne_of_gt ((Row.zero_le _).trans_lt (Row.lt_bump _ 0))
    have hCE := copyEdge_succ_of_parent_row d.ambient_valid hUpperRead hReal s.upper_left
      hParentLeft hroot s.parent_nodes hpar (rootColumn := rootColumn)
    rw [hparrow] at hCE
    have hsz : m.index + 1 < d.sources.toList.length := by
      simpa using (Array.getElem?_eq_some_iff.mp s.upper_at).1
    have hdrop : d.sources.toList.drop (m.index + 1) =
        s.upper :: d.sources.toList.drop (m.index + 1 + 1) := by
      rw [List.drop_eq_getElem_cons hsz]
      congr 1
      have := (Array.getElem?_eq_some_iff.mp s.upper_at).2
      simpa using this
    by_cases hmk : m.index + 1 ∈ d.bucket.map Ref.index
    · -- the node above `m` is the next marker `m'`: then `κ = C`
      obtain ⟨m', hm', hidx⟩ := List.mem_map.mp hmk
      let s' := d.marker_data m' hm'
      have hcur' : s'.current = s.upper := by
        have e1 : d.sources[m'.index]? = some s'.current := s'.current_at
        have e2 : d.sources[m'.index]? = some s.upper := by
          rw [hidx]
          exact s.upper_at
        rw [e1] at e2
        exact Option.some.inj e2
      obtain ⟨scale, hlo, hhi⟩ := d.reference_caps m hm m' hm' (by omega)
      have hκC : s.targetCell.row ≤ s.current.row := by
        apply row_le_of_lt_bump_zero
        calc s.targetCell.row < Row.bump s.current.row scale := hlo
          _ ≤ s'.current.row := hhi
          _ = Row.bump s.current.row 0 := by rw [hcur', hupper]
      have hηC : η = s.current.row := le_antisymm (heq ▸ hκC) h1
      obtain ⟨copied', _, _, _, _, _, _, _, hRun', _⟩ :=
        copySegment_total_nodup d.ambient_valid d.source_column d.source_nonzero
          d.destination.le d.source_top references (d.bucket.map Ref.index) s'.current_at
          s'.upper_at s'.upper_left s'.parent_nodes s'.target_at s'.reference s'.target_lower
          (rootColumn := rootColumn)
      obtain ⟨copied'', upperPath', gap', hCopy', _, _, _, _, hRun'', _⟩ :=
        copySegment_total_nodup d.ambient_valid d.source_column d.source_nonzero
          d.destination.le d.source_top references (d.bucket.map Ref.index) s'.current_at
          s'.upper_at s'.upper_left s'.parent_nodes s'.target_at s'.reference s'.target_lower
          (rootColumn := rootColumn)
      have hseg' : d.segment m' = [copied''] ++ upperPath' ++ gap' := by
        have := d.segment_run hm'
        rw [hRun''] at this
        exact (Except.ok.inj this).symm
      have hm'col : m'.column = sourceColumn := d.marker_columns m' hm'
      have hsrc : (⟨sourceColumn, m'.index⟩ : Ref) = ⟨sourceColumn, m.index + 1⟩ := by
        rw [hidx]
      rw [hsrc, hcur', hupper, ← hηC] at hCopy'
      rw [hCE] at hCopy'
      obtain rfl := (Except.ok.inj hCopy')
      apply mem_candidates_of_segment d hm'
      rw [hseg']
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton.mpr rfl))
    · -- the contour from `m` starts with the copy of the edge above `m`
      rw [hdrop] at hContour
      have hstop : ¬ (s.current.value = 1 ∨ m.index + 1 ∈ d.bucket.map Ref.index) := by
        rintro (h | h)
        · exact hnotone h
        · exact hmk h
      obtain ⟨c, tail, hpath, hc⟩ := contour_head hContour hstop
      rw [hupper, Row.jump_bump, Nat.add_sub_cancel, ← heq, hCE] at hc
      obtain rfl := Except.ok.inj hc
      apply mem_candidates_of_segment d hm
      rw [hseg, hpath]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons.mpr (Or.inl rfl)))

end ColumnCopyData

/-- **A weak-parent step copied at a row of the window** (the step of 11-ss Lemma 10.22 (α)).
In a state of the copy block `block`, let the marker `m` (row `C`, weak parent `q`, not left of
the root column) be already copied, and let `η ∈ [C, κ]` be a row of both the copy of `m` and
the copy of `q`. Then the node of row `η` in the copy of `m` has a weak-parent step to the node of
row `η` in the copy of `q`. -/
theorem copy_twoLeg {front : List Nat} {last : Nat} (p : Preparation front last)
    (hLast : 1 < last) {block : Nat} {start : Mountain} {references : List Ref} {next : Nat}
    {ambient : Mountain} (state : DynamicBlockState p block start references next ambient)
    (history : CopyRunHistory p block start references next ambient)
    {m q : Ref} (hlt : p.root.column < m.column) (hmn : m.column < next)
    (hbucket : BucketMem p.marked m.column m) (hweak : weakParent p.reduced m = .ok (some q))
    (hq : p.root.column ≤ q.column)
    {cell : Cell} (hcell : CellAt p.reduced m cell) {κ : Row}
    (hκ : referenceAt ambient references cell.row = .ok κ)
    {η : Row} (h1 : cell.row ≤ η) (h2 : η ≤ κ)
    {Ycol Pcol : Column} {a b : Nat} {ya pb : Cell}
    (hY : ambient[m.column + block * (p.reduced.size - 1 - p.root.column)]? = some Ycol)
    (hya : Ycol[a]? = some ya) (hyarow : ya.row = η)
    (hP : ambient[q.column + block * (p.reduced.size - 1 - p.root.column)]? = some Pcol)
    (hpb : Pcol[b]? = some pb) (hpbrow : pb.row = η) :
    TwoLeg ambient ⟨q.column + block * (p.reduced.size - 1 - p.root.column), b⟩
      ⟨m.column + block * (p.reduced.size - 1 - p.root.column), a⟩ := by
  obtain ⟨before, column, d, hrun, hpres, hsrc, hnoprem, _, _, hrefEq, hcolA⟩ :=
    state.prior_column_data history hLast hlt hmn
  rw [hY] at hcolA
  obtain rfl := Option.some.inj hcolA
  have htl := weakParent_iff_twoLeg.mp hweak
  obtain ⟨column0, cell0, upper0, qcell, hcol0, hcell0, hupper0, hleft0, hqm, _, _⟩ := id htl
  have hup0 := twoLeg_upper_row p.reduced_valid (build_steps p.reduced_build) htl hcol0 hcell0
    hupper0
  rw [hcol0] at hsrc
  have hsrcEq : column0 = d.sources := Option.some.inj hsrc
  subst hsrcEq
  obtain ⟨column1, hcol1, hcell1⟩ := hcell
  rw [hcol0] at hcol1
  obtain rfl := Option.some.inj hcol1
  rw [hcell0] at hcell1
  obtain rfl := Option.some.inj hcell1
  have hm : m ∈ d.bucket := hbucket
  have hcur : (d.marker_data m hm).current = cell0 := by
    have := (d.marker_data m hm).current_at
    rw [hcell0] at this
    exact (Option.some.inj this).symm
  have hup : (d.marker_data m hm).upper = upper0 := by
    have := (d.marker_data m hm).upper_at
    rw [hupper0] at this
    exact (Option.some.inj this).symm
  have hsp : (d.marker_data m hm).sourceParent = q := by
    have := (d.marker_data m hm).upper_left
    rw [hup, hleft0] at this
    exact (Option.some.inj this).symm
  have hκ' : (d.marker_data m hm).targetCell.row = κ := by
    have := (d.marker_data m hm).reference
    rw [hrefEq, hcur, hκ] at this
    exact (Except.ok.inj this).symm
  have hpn : (d.marker_data m hm).parentNodes = Pcol := by
    have hpn := (d.marker_data m hm).parent_nodes
    have hlt' : (d.marker_data m hm).sourceParent.column +
        block * (p.reduced.size - 1 - p.root.column) < before.size :=
      (Array.getElem?_eq_some_iff.mp hpn).1
    have hA : ambient[(d.marker_data m hm).sourceParent.column +
        block * (p.reduced.size - 1 - p.root.column)]? = some (d.marker_data m hm).parentNodes := by
      rw [hpres _ (by simp only [Array.size_push]; omega)]
      simp [Array.getElem?_push, Nat.ne_of_lt hlt', hpn]
    rw [hsp, hP] at hA
    exact (Option.some.inj hA).symm
  have hnot1 : (d.marker_data m hm).current.value ≠ 1 := by
    rw [hcur]
    exact hnoprem m.index cell0 upper0 hcell0 hupper0
  have hmem := ColumnCopyData.segment_succ_cell d hm (by rw [hsp]; exact hq) (by rw [hup, hcur]; exact hup0)
    hnot1 (η := η) (by rw [hcur]; exact h1) (by rw [hκ']; exact h2) (i := b) (par := pb)
    (by rw [hpn]; exact hpb) hpbrow
  rw [hsp] at hmem
  obtain ⟨k, c', hk, hrow', hleft'⟩ := ColumnCopyData.copyColumn_cell_of_candidate d hrun hmem
  have hYsize : m.column + block * (p.reduced.size - 1 - p.root.column) < ambient.size :=
    (Array.getElem?_eq_some_iff.mp hY).1
  have hYV : ColumnValid ambient (m.column + block * (p.reduced.size - 1 - p.root.column))
      Ycol := by
    have := state.ambient_valid _ hYsize
    rw [(Array.getElem?_eq_some_iff.mp hY).2] at this
    exact this
  have hka : k = a + 1 := succ_index_of_rows hYV.rows_strict hya hk (by rw [hrow', hyarow])
  subst hka
  refine ⟨Ycol, ya, c', pb, hY, hya, hk, hleft', by simp only; omega, ⟨Pcol, hP, hpb⟩, ?_⟩
  rw [hpbrow, hyarow]

end WyPto.Mountain

#print axioms WyPto.Mountain.lt_bump_zero_le
#print axioms WyPto.Mountain.succ_index_of_rows
#print axioms WyPto.Mountain.fillCells_mem_succ
#print axioms WyPto.Mountain.contour_head
#print axioms WyPto.Mountain.copyEdge_succ_of_parent_row
#print axioms WyPto.Mountain.ColumnCopyData.segment_succ_cell
#print axioms WyPto.Mountain.copy_twoLeg
