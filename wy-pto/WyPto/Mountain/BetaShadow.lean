import OmegaY.Geometry.RowShadow
import OmegaY.Expansion.WeakParentPaths
import OmegaY.Expansion.PreparedMarkers
import WyPto.Mountain.Band

/-!
# Markers below a parent step (11-ss Lemma 10.22 (β), the `P_rowShadow` step)

In the reduced mountain of a preparation, let `P(y, j) = (c', i)` (the canonical parent search
`findParent`), and let `m₂` be a marker of column `c'` whose row is at most the row of `(c', i)`.
Then column `y` has a marker of the same row as `m₂`. For a real `m₂` this is `P_rowShadow` of
Phyrion1343/WO-PTO-Lean (`OmegaY.Geometry.RowShadow`) with the characterization of markers by
parent paths (`markers_real_member_iff_parentPath`); for the phantom marker it is the phantom of
column `y`.
-/

namespace WyPto.Mountain

open OmegaY OmegaY.Canonical OmegaY.Expansion OmegaY.Geometry

theorem rowShadow_marker {front : List Nat} {last : Nat} (p : Preparation front last)
    {y j c' i : Nat} (hP : findParent p.reduced ⟨y, j⟩ = .ok ⟨c', i⟩)
    {u pc : Cell} (hu : CellAt p.reduced ⟨y, j⟩ u) (hpc : CellAt p.reduced ⟨c', i⟩ pc)
    (hy : p.root.column < y)
    {m₂ : Ref} (hm₂ : BucketMem p.marked c' m₂) {mc : Cell} (hmc : CellAt p.reduced m₂ mc)
    (hle : mc.row ≤ pc.row) :
    ∃ v vc, BucketMem p.marked y v ∧ CellAt p.reduced v vc ∧ vc.row = mc.row := by
  let F := Frame.ofMountain p.reduced
  have hN : F.Normal := p.reduced_normal
  have hspec := p.marker_iff.mp hm₂
  obtain ⟨hcol₂, _, _⟩ := hspec
  have hyl : y < p.reduced.size := by
    obtain ⟨col, hcol, _⟩ := hu
    exact (Array.getElem?_eq_some_iff.mp hcol).1
  by_cases hreal : 0 < m₂.index
  · obtain ⟨uF, hrefu, hcellu⟩ := frame_node_of_cellAt hu
    obtain ⟨pF, hrefp, hcellp⟩ := frame_node_of_cellAt hpc
    obtain ⟨wF, hrefw, hcellw⟩ := frame_node_of_cellAt hmc
    have hPF : F.P uF = some pF :=
      (Executable.findParent_ref_iff hN.toOrdered uF pF).mp (by rw [hrefu, hrefp]; exact hP)
    have hRS := Frame.P_rowShadow hN hPF
    have hwReal : Frame.Real wF := by
      show 0 < wF.2.val
      have := congrArg Ref.index hrefw
      simp only [Frame.ref] at this
      omega
    have hwcol : wF.1 = pF.1 := by
      apply Fin.ext
      have h1 := congrArg Ref.column hrefw
      have h2 := congrArg Ref.column hrefp
      simp only [Frame.ref] at h1 h2
      omega
    have hwh : F.height wF ≤ F.height pF := by
      show (F.cell wF).row ≤ (F.cell pF).row
      rw [hcellw, hcellp]; exact hle
    obtain ⟨vF, hvReal, hvcol, _, hvh, hvpath⟩ := hRS wF hwReal hwcol hwh
    obtain ⟨rootF, hrefr, _⟩ := frame_node_of_cellAt (cellAt_ok_iff.mp p.restored_root)
    have hMarkers : markers p.reduced (Frame.ref rootF) = .ok p.marked := by
      rw [hrefr]; exact p.markers_built
    have hLocal := weakLocal_of_ordered p.reduced_valid.toOrdered p.reduced_valid.left_sources
    have hw := (markers_real_member_iff_parentPath hN hLocal hMarkers hwReal).mp (by
      have hc : (Frame.ref wF).column = c' := by rw [hrefw]; exact hcol₂
      rw [hc, hrefw]; exact hm₂)
    obtain ⟨_, low, hlowReal, hlowcol, hlowidx, hwpath, hwlow⟩ := hw
    have hvcolv : (Frame.ref vF).column = y := by
      have h1 := congrArg Ref.column hrefu
      simp only [Frame.ref] at h1 ⊢
      rw [hvcol]; exact h1
    have hv := (markers_real_member_iff_parentPath hN hLocal hMarkers hvReal).mpr
      ⟨by
        have h1 := congrArg Ref.column hrefr
        simp only [Frame.ref] at h1 hvcolv
        omega,
        low, hlowReal, hlowcol, hlowidx, hvpath.trans hwpath, hvh.trans hwlow⟩
    refine ⟨Frame.ref vF, F.cell vF, ?_, frame_ref_cellAt p.reduced vF, ?_⟩
    · rw [hvcolv] at hv; exact hv
    · show F.height vF = mc.row
      rw [hvh]; show (F.cell wF).row = mc.row; rw [hcellw]
  · have hidx : m₂.index = 0 := by omega
    refine ⟨⟨y, 0⟩, phantom, p.phantom_marker hy hyl, ?_, ?_⟩
    · obtain ⟨col, hcol, _⟩ := hu
      obtain ⟨hlt, hcolEq⟩ := Array.getElem?_eq_some_iff.mp hcol
      refine ⟨col, hcol, ?_⟩
      have hV := p.reduced_valid y hlt
      rw [hcolEq] at hV
      exact hV.phantom
    · obtain ⟨col, hcol, hcell⟩ := hmc
      obtain ⟨hlt, hcolEq⟩ := Array.getElem?_eq_some_iff.mp hcol
      have hV := p.reduced_valid m₂.column hlt
      rw [hcolEq] at hV
      rw [hidx, hV.phantom] at hcell
      rw [← Option.some.inj hcell]

/-- **Root-column rows above the root.** In the reduced mountain, every node of the root column
above the root has row at least `τ` (`p.lastTop.row`, the row of the top of the last column). -/
theorem root_column_high_row {front : List Nat} {last : Nat} (p : Preparation front last)
    (hLast : 1 < last) {i : Nat} {c : Cell} (hi : p.root.index < i)
    (hc : CellAt p.reduced ⟨p.root.column, i⟩ c) : p.lastTop.row ≤ c.row := by
  let F := Frame.ofMountain p.reduced
  obtain ⟨rootF, hrefr, _⟩ := frame_node_of_cellAt (cellAt_ok_iff.mp p.restored_root)
  obtain ⟨col, hcol, hci⟩ := hc
  obtain ⟨hlt, hcolEq⟩ := Array.getElem?_eq_some_iff.mp hcol
  have hrc : rootF.1.val = p.root.column := congrArg Ref.column hrefr
  have hri : rootF.2.val = p.root.index := congrArg Ref.index hrefr
  have hisize : i < col.size := (Array.getElem?_eq_some_iff.mp hci).1
  have hlen : rootF.2.val + 1 < F.length rootF.1 := by
    show rootF.2.val + 1 < p.reduced[rootF.1.val].size
    have : p.reduced[rootF.1.val] = col := by
      rw [← hcolEq]; congr 1
    rw [this]; omega
  have hUp := upper_of_index_lt hlen
  have hbound := p.reduced_badRoot_upper_bound hLast hrefr hUp
  have hupcell : F.height ⟨rootF.1, ⟨rootF.2.val + 1, hlen⟩⟩ =
      (col[p.root.index + 1]'(by omega)).row := by
    show (p.reduced[rootF.1.val][rootF.2.val + 1]'_).row = _
    have : p.reduced[rootF.1.val] = col := by
      rw [← hcolEq]; congr 1
    simp only [this, hri]
  rw [hupcell] at hbound
  have hV := p.reduced_valid p.root.column hlt
  rw [hcolEq] at hV
  rcases eq_or_lt_of_le (show p.root.index + 1 ≤ i by omega) with he | hlt'
  · subst he
    rw [Array.getElem?_eq_getElem (by omega)] at hci
    rw [← Option.some.inj hci]
    exact hbound
  · have := hV.rows_strict _ _ _ _ (Array.getElem?_eq_getElem (by omega)) hci hlt'
    exact le_of_lt (lt_of_le_of_lt hbound this)

end WyPto.Mountain

#print axioms WyPto.Mountain.rowShadow_marker
#print axioms WyPto.Mountain.root_column_high_row
