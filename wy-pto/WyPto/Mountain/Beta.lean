import WyPto.Mountain.BetaStep
import WyPto.Mountain.AlphaPath

/-!
# 11-ss Lemma 10.22 (β) (notes/41-lean.md §6, `HypCand` step 5)

Let `p'` be a preparation whose reduced mountain is the result `ambient` of the copy block
`block` of `p`, whose root column is the boundary column `X` of that block, and whose root row is
below `τ = p.lastTop.row`. Then every marker `Z` of `p'` right of `X` has its row in the window
`[C, κ]` of a marker of `p` in the source column `Z.column - block * w` (`beta`).

The proof is the induction on the generation of `Z` along its weak-parent step `Z → Q`
(`beta_step`): either the row is in a window, or `Z` is the unlifted image of a source node
`(y, j)` whose canonical parent `(c', i)` is copied to the column of `Q`. If `Q` is in `X`,
then `c'` is the root column and `(c', i)` is at or below the root (`root_column_high_row`), so
`(y, j)` is a marker of `p`. Otherwise the induction hypothesis puts the row of `Q` in the window
of a marker `m₂` of column `c'`, and `rowShadow_marker` gives a marker of column `y` with the row
of `m₂`; the target `κ` depends only on the row.
-/

namespace WyPto.Mountain

open OmegaY OmegaY.Canonical OmegaY.Expansion

/-- The window of a marker in a state of a copy block: its target exists and is at or above
its row. -/
theorem marker_window {front : List Nat} {last : Nat} (p : Preparation front last)
    (hLast : 1 < last) {block : Nat} {start : Mountain} {references : List Ref} {next : Nat}
    {ambient : Mountain} (state : DynamicBlockState p block start references next ambient)
    (history : CopyRunHistory p block start references next ambient)
    {y : Nat} (hy : p.root.column < y) (hyn : y < next) {m : Ref}
    (hb : BucketMem p.marked y m) {cell : Cell} (hcell : CellAt p.reduced m cell) :
    ∃ κ, referenceAt ambient references cell.row = .ok κ ∧ cell.row ≤ κ := by
  obtain ⟨before, column, d, _, _, hsrc, _, _, _, hrefEq, _⟩ :=
    state.prior_column_data history hLast hy hyn
  have hm : m ∈ d.bucket := hb
  have hmcol : m.column = y := (p.marker_iff.mp hb).1
  have hcur : (d.marker_data m hm).current = cell := by
    apply CellAt.unique ⟨d.sources, by rw [hmcol]; exact hsrc, (d.marker_data m hm).current_at⟩
    exact hcell
  refine ⟨(d.marker_data m hm).targetCell.row, ?_, ?_⟩
  · rw [← hrefEq, ← hcur]; exact (d.marker_data m hm).reference
  · rw [← hcur]; exact (d.marker_data m hm).target_lower

/-- **Lemma 10.22 (β).** Every marker of `p'` right of the boundary column has its row in the
window of a marker of `p` in the corresponding source column. -/
theorem beta {front : List Nat} {last : Nat} (p : Preparation front last)
    (hLast : 1 < last) {front' : List Nat} {last' : Nat} (p' : Preparation front' last')
    {block : Nat} {start : Mountain} {references : List Ref} {ambient : Mountain}
    (state : DynamicBlockState p block start references p.reduced.size ambient)
    (history : CopyRunHistory p block start references p.reduced.size ambient)
    (hD : p'.reduced = ambient)
    (hRt : p'.root.column = p.root.column + block * (p.reduced.size - 1 - p.root.column))
    (hRtRow : p'.rootCell.row < p.lastTop.row) :
    ∀ g Z, MarkerGen p' Z g → p'.root.column < Z.column → ∀ zc, CellAt ambient Z zc →
      ∃ m cell κ, BucketMem p.marked (Z.column - block * (p.reduced.size - 1 - p.root.column)) m ∧
        CellAt p.reduced m cell ∧ referenceAt ambient references cell.row = .ok κ ∧
        cell.row ≤ zc.row ∧ zc.row ≤ κ := by
  have hSteps : MountainSteps ambient := hD ▸ build_steps p'.reduced_build
  intro g Z hgen
  induction hgen with
  | root Z hZ =>
    intro hlt
    omega
  | step Z Q g hlt hbucket hweak hQgen ih =>
    intro _ zc hzc
    have htl : TwoLeg ambient Q Z := hD ▸ weakParent_iff_twoLeg.mp hweak
    -- the row of `Z` is a boundary row at or below the root of `p'`
    obtain ⟨_, _, _, ri, hri, path⟩ := p'.marker_iff.mp hbucket
    obtain ⟨rcol, hrcol, hrcell⟩ := cellAt_ok_iff.mp p'.restored_root
    have hrsize : p'.root.index < rcol.size := (Array.getElem?_eq_some_iff.mp hrcell).1
    obtain ⟨xc, hxc⟩ : ∃ xc, rcol[ri]? = some xc :=
      ⟨rcol[ri]'(by omega), Array.getElem?_eq_getElem _⟩
    have hzrow : zc.row = xc.row :=
      path.row_eq ⟨rcol, hrcol, hxc⟩ (hD ▸ hzc)
    have hrV : ColumnValid p'.reduced p'.root.column rcol := by
      have hlt' := (Array.getElem?_eq_some_iff.mp hrcol).1
      have := p'.reduced_valid p'.root.column hlt'
      rw [(Array.getElem?_eq_some_iff.mp hrcol).2] at this
      exact this
    have hzτ : zc.row < p.lastTop.row := by
      rw [hzrow]
      rcases eq_or_lt_of_le hri with he | hl
      · subst he
        rw [hrcell] at hxc
        rw [← Option.some.inj hxc]
        exact hRtRow
      · exact lt_trans (hrV.rows_strict _ _ _ _ hxc hrcell hl) hRtRow
    have hX : RowIn ambient (p.root.column + block * (p.reduced.size - 1 - p.root.column)) zc.row := by
      refine ⟨rcol, ?_, ri, xc, hxc, hzrow.symm⟩
      rw [← hRt, ← hD]; exact hrcol
    -- the source column
    obtain ⟨Ycol, hYcol, hzcell⟩ := hzc
    have hZsize : Z.column < ambient.size := (Array.getElem?_eq_some_iff.mp hYcol).1
    have hsize := state.size_eq
    have hyZ : Z.column - block * (p.reduced.size - 1 - p.root.column) + block * (p.reduced.size - 1 - p.root.column) = Z.column := by omega
    have hy : p.root.column < Z.column - block * (p.reduced.size - 1 - p.root.column) := by omega
    have hyn : Z.column - block * (p.reduced.size - 1 - p.root.column) < p.reduced.size := by omega
    have hQ : p.root.column + block * (p.reduced.size - 1 - p.root.column) ≤ Q.column := by
      rw [← hRt]; exact MarkerGen.root_le hQgen
    have htl' : TwoLeg ambient Q ⟨Z.column - block * (p.reduced.size - 1 - p.root.column) + block * (p.reduced.size - 1 - p.root.column), Z.index⟩ := by
      rw [hyZ]; exact htl
    have hY' : ambient[Z.column - block * (p.reduced.size - 1 - p.root.column) + block * (p.reduced.size - 1 - p.root.column)]? = some Ycol := by rw [hyZ]; exact hYcol
    rcases beta_step p hLast state history hSteps hy hyn htl' hQ hY' hzcell hX with hW | hU
    · exact hW
    obtain ⟨j, u, c', i, pc, hu, hurow, hTL, hfind, hpc, hpcrow, hc'root, hQcol⟩ := hU
    obtain ⟨tcol, tcell, _, qc, htcol, htcell, _, _, _, hqc, hqcrow⟩ := id htl
    have htz : tcell = zc := CellAt.unique ⟨tcol, htcol, htcell⟩ ⟨Ycol, hYcol, hzcell⟩
    rw [htz] at hqcrow
    rcases eq_or_lt_of_le hc'root with hc'eq | hc'lt
    · -- the parent is in the root column
      by_cases hi : i ≤ p.root.index
      · have hmark : BucketMem p.marked (Z.column - block * (p.reduced.size - 1 - p.root.column)) ⟨Z.column - block * (p.reduced.size - 1 - p.root.column), j⟩ := by
          apply p.marker_iff.mpr
          refine ⟨rfl, hy, ⟨u, hu⟩, i, hi, ?_⟩
          rw [hc'eq]
          exact ForwardWeakPath.step ForwardWeakPath.root (hc'eq ▸ hTL)
        obtain ⟨κ, hκ, hle⟩ := marker_window p hLast state history hy hyn hmark hu
        refine ⟨_, u, κ, hmark, hu, hκ, by rw [hurow], ?_⟩
        rw [← hurow]; exact hle
      · exfalso
        have hhigh := root_column_high_row p hLast (by omega) (hc'eq ▸ hpc)
        rw [hpcrow] at hhigh
        exact absurd hzτ (not_lt_of_ge hhigh)
    · -- the parent is right of the root column: induction and the row shadow
      have hQlt : p'.root.column < Q.column := by rw [hRt, hQcol]; omega
      obtain ⟨m₂, cell₂, κ₂, hm₂, hcell₂, hκ₂, hle₂, hle₂'⟩ := ih hQlt qc hqc
      have hQc' : Q.column - block * (p.reduced.size - 1 - p.root.column) = c' := by rw [hQcol]; omega
      rw [hQc'] at hm₂
      have hqrow : qc.row = pc.row := by rw [hqcrow, hpcrow]
      obtain ⟨v, vc, hv, hvc, hvrow⟩ := rowShadow_marker p hfind hu hpc hy hm₂ hcell₂
        (by rw [← hqrow]; exact hle₂)
      refine ⟨v, vc, κ₂, hv, hvc, by rw [hvrow]; exact hκ₂, ?_, ?_⟩
      · rw [hvrow]; rw [hqcrow] at hle₂; exact hle₂
      · rw [hqcrow] at hle₂'; exact hle₂'

end WyPto.Mountain

#print axioms WyPto.Mountain.marker_window
#print axioms WyPto.Mountain.beta
