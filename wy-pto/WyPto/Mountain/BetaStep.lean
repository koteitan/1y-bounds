import WyPto.Mountain.BetaCells
import WyPto.Mountain.BetaShadow

/-!
# One step of 11-ss Lemma 10.22 (β) (notes/41-lean.md §6, `HypCand` step 5)

In a state of a copy block, let the node `(Y, a)` of a copied column `Y = y + shift` have a
weak-parent step `TwoLeg` from a node `Q` at or right of the boundary column, and let its row `γ`
be a row of the boundary column. Then either `γ` lies in the window `[C, κ]` of a marker of the
source column `y` (`beta_step`, first case), or `(Y, a)` is the unlifted image of a source node
`(y, j)` of row `γ` whose canonical parent `P(y, j) = (c', i)` has row `γ`, lies at or right of
the root column, and is copied to the column of `Q` (second case).
-/

namespace WyPto.Mountain

open OmegaY OmegaY.Canonical OmegaY.Expansion

theorem B_eq_bump_zero {a b : Row} (h : Row.B a b = Row.bump a 0) : b = a :=
  (Row.jump_eq_zero.mp ((Row.bump_strictMono_exponent a).injective h)).symm

theorem below_column {mountain : Mountain} {column : Nat} {ceiling : Row} {r : Ref}
    (h : below mountain column ceiling = .ok r) : r.column = column := by
  cases hc : mountain[column]? with
  | none =>
    have : columnAt mountain column = .error .missingColumn := by simp [columnAt, hc]
    simp [below, this] at h
  | some nodes => exact (below_result hc h).1

/-- The left reference of a `copyEdge`: the old parent when it is left of the root column,
otherwise the node `below` the copy row in the shifted parent column. -/
theorem copyEdge_left_cases {mountain : Mountain} {source : Ref} {shift rootColumn : Nat}
    {row : Row} {c : Cell} (h : copyEdge mountain source shift rootColumn row = .ok c)
    {sc : Cell} (hs : lookup mountain source = .ok sc) (hne : sc.row ≠ 0) {op : Ref}
    (hl : sc.left = some op) :
    (op.column < rootColumn ∧ c.left = some op) ∨
    (rootColumn ≤ op.column ∧ ∃ r, below mountain (op.column + shift) row = .ok r ∧
      c.left = some r) := by
  by_cases hfix : op.column < rootColumn
  · left
    refine ⟨hfix, ?_⟩
    simp only [copyEdge, hs, hne, leftOf, hl, hfix, bind, Except.bind, pure, Except.pure,
      if_true, if_false] at h
    split_ifs at h
    cases h
    rfl
  · right
    refine ⟨Nat.le_of_not_lt hfix, ?_⟩
    cases hb : below mountain (op.column + shift) row with
    | error e =>
      simp [copyEdge, hs, hne, leftOf, hl, hfix, hb, bind, Except.bind] at h
    | ok r =>
      refine ⟨r, rfl, ?_⟩
      simp only [copyEdge, hs, hne, leftOf, hl, hfix, hb, bind, Except.bind, pure, Except.pure,
        if_false] at h
      split_ifs at h
      cases h
      rfl

/-- **One step of 10.22 (β).** In a state of a copy block, let `(Y, a)` (`Y = y + shift`) have a
weak-parent step from `Q` with `Q` at or right of the boundary column `X`, and let the row `γ` of
`(Y, a)` be a row of `X`. Then `γ` lies in the window of a marker of column `y`, or `(Y, a)` is
the unlifted image of a source node `(y, j)` of row `γ` whose canonical parent `(c', i)` has row
`γ`, is at or right of the root column, and `Q` lies in column `c' + shift`. -/
theorem beta_step {front : List Nat} {last : Nat} (p : Preparation front last)
    (hLast : 1 < last) {block : Nat} {start : Mountain} {references : List Ref} {next : Nat}
    {ambient : Mountain} (state : DynamicBlockState p block start references next ambient)
    (history : CopyRunHistory p block start references next ambient)
    (hSteps : MountainSteps ambient)
    {y : Nat} (hy : p.root.column < y) (hyn : y < next)
    {Q : Ref} {a : Nat}
    (htl : TwoLeg ambient Q ⟨y + block * (p.reduced.size - 1 - p.root.column), a⟩)
    (hQ : p.root.column + block * (p.reduced.size - 1 - p.root.column) ≤ Q.column)
    {Ycol : Column} {ya : Cell}
    (hY : ambient[y + block * (p.reduced.size - 1 - p.root.column)]? = some Ycol)
    (hya : Ycol[a]? = some ya)
    (hX : RowIn ambient (p.root.column + block * (p.reduced.size - 1 - p.root.column)) ya.row) :
    (∃ m cell κ, BucketMem p.marked y m ∧ CellAt p.reduced m cell ∧
      referenceAt ambient references cell.row = .ok κ ∧ cell.row ≤ ya.row ∧ ya.row ≤ κ) ∨
    (∃ j u c' i pc, CellAt p.reduced ⟨y, j⟩ u ∧ u.row = ya.row ∧
      TwoLeg p.reduced ⟨c', i⟩ ⟨y, j⟩ ∧ findParent p.reduced ⟨y, j⟩ = .ok ⟨c', i⟩ ∧
      CellAt p.reduced ⟨c', i⟩ pc ∧ pc.row = ya.row ∧ p.root.column ≤ c' ∧
      Q.column = c' + block * (p.reduced.size - 1 - p.root.column)) := by
  obtain ⟨before, column, d, hrun, _, hsrc, _, _, _, hrefEq, hcolA⟩ :=
    state.prior_column_data history hLast hy hyn
  rw [hY] at hcolA
  obtain rfl := Option.some.inj hcolA
  obtain ⟨col0, cell0, upper0, qcell, hcol0, hcell0, hupper0, hleft0, _, _, _⟩ := id htl
  rw [hY] at hcol0
  obtain rfl := Option.some.inj hcol0
  rw [hya] at hcell0
  obtain rfl := Option.some.inj hcell0
  have hupRow := twoLeg_upper_row state.ambient_valid hSteps htl hY hya hupper0
  obtain ⟨c, hc, hcrow, _⟩ := ColumnCopyData.candidate_of_copyColumn_cell d hrun hya
  obtain ⟨cp, hcp, hcprow, hcpleft⟩ := ColumnCopyData.candidate_of_copyColumn_cell d hrun hupper0
  rw [hupRow] at hcprow
  rw [hleft0] at hcpleft
  have hyl : y < p.reduced.size := (Array.getElem?_eq_some_iff.mp hsrc).1
  have hmk : ∀ m (hm : m ∈ d.bucket), BucketMem p.marked y m ∧
      CellAt p.reduced m (d.marker_data m hm).current ∧
      referenceAt ambient references (d.marker_data m hm).current.row =
        .ok (d.marker_data m hm).targetCell.row := by
    intro m hm
    have hb : BucketMem p.marked y m := hm
    have hmcol : m.column = y := (p.marker_iff.mp hb).1
    refine ⟨hb, ⟨d.sources, by rw [hmcol]; exact hsrc, (d.marker_data m hm).current_at⟩, ?_⟩
    rw [← hrefEq]
    exact (d.marker_data m hm).reference
  -- the final step: the node above is the unlifted image of the source successor
  have key : ∀ (j : Nat) (u : Cell), 0 < j → d.sources[j]? = some u → u.row = ya.row →
      ∀ (jp : Nat) (up : Cell), d.sources[jp]? = some up → up.row = Row.bump ya.row 0 →
      copyEdge before ⟨y, jp⟩ (block * (p.reduced.size - 1 - p.root.column)) p.root.column
        up.row = .ok cp →
      ∃ j u c' i pc, CellAt p.reduced ⟨y, j⟩ u ∧ u.row = ya.row ∧
        TwoLeg p.reduced ⟨c', i⟩ ⟨y, j⟩ ∧ findParent p.reduced ⟨y, j⟩ = .ok ⟨c', i⟩ ∧
        CellAt p.reduced ⟨c', i⟩ pc ∧ pc.row = ya.row ∧ p.root.column ≤ c' ∧
        Q.column = c' + block * (p.reduced.size - 1 - p.root.column) := by
    intro j u hj hu hurow jp up hup huprow hcopy
    have hjp : jp = j + 1 := succ_index_of_rows d.source_valid.rows_strict hu hup
      (by rw [huprow, hurow])
    subst hjp
    have hS := build_steps p.reduced_build y hyl
    have hsrcEq : p.reduced[y] = d.sources := (Array.getElem?_eq_some_iff.mp hsrc).2
    rw [hsrcEq] at hS
    obtain ⟨_, parentRef, parent, hplt, hfind, hpcell, hBrow, _, hupleft⟩ := hS j u up hu hup hj
    have hprow : parent.row = u.row :=
      B_eq_bump_zero (by rw [← hBrow, huprow, hurow])
    have hlook : lookup before ⟨y, j + 1⟩ = .ok up :=
      lookup_ok_iff.mpr ⟨d.sources, d.source_column, hup⟩
    have hne : up.row ≠ 0 := by
      rw [huprow]
      exact ne_of_gt (lt_of_le_of_lt (Row.zero_le _) (Row.lt_bump _ 0))
    rcases copyEdge_left_cases hcopy hlook hne hupleft with ⟨hfix, hcl⟩ | ⟨hmov, r, hbelow, hcl⟩
    · rw [hcpleft] at hcl
      have := Option.some.inj hcl
      subst this
      omega
    · rw [hcpleft] at hcl
      have hQr := Option.some.inj hcl
      subst hQr
      refine ⟨j, u, parentRef.column, parentRef.index, parent, ⟨d.sources, hsrc, hu⟩, hurow,
        ⟨d.sources, u, up, parent, hsrc, hu, hup, hupleft, hplt, cellAt_ok_iff.mp hpcell, hprow⟩,
        hfind, cellAt_ok_iff.mp hpcell, by rw [hprow, hurow], hmov, below_column hbelow⟩
  -- classify the candidate of `(Y, a)`
  obtain ⟨m, hm, hcase⟩ := ColumnCopyData.candidate_cases d hc
  obtain ⟨hb, hmc, hκ⟩ := hmk m hm
  have hlow := (d.marker_data m hm).target_lower
  rcases hcase with ⟨hE, _⟩ | ⟨hF1, hF2⟩ | ⟨k, u, hu, hCu, hlift, _⟩
  · left
    exact ⟨m, _, _, hb, hmc, hκ, by rw [← hcrow, hE], by rw [← hcrow, hE]; exact hlow⟩
  · left
    exact ⟨m, _, _, hb, hmc, hκ, by rw [← hcrow]; exact le_of_lt hF1, by rw [← hcrow]; exact hF2⟩
  rcases lift_cases p hLast state hb hmc hκ (le_of_lt hCu) with hid | hgap
  swap
  · left
    have hle : ya.row ≤ (d.marker_data m hm).targetCell.row :=
      hgap ya.row hX (by rw [← hcrow, hlift])
    refine ⟨m, _, _, hb, hmc, hκ, ?_, hle⟩
    rw [← hcrow, hlift]
    exact le_trans hlow (Row.lift_ge_target _ _ _)
  have hγ : u.row = ya.row := by rw [← hcrow, hlift, hid]
  -- classify the candidate of the node above
  obtain ⟨m', hm', hcase'⟩ := ColumnCopyData.candidate_cases d hcp
  obtain ⟨hb', hmc', hκ'⟩ := hmk m' hm'
  have hlow' := (d.marker_data m' hm').target_lower
  rcases hcase' with ⟨hE', hCE'⟩ | ⟨hF1', hF2'⟩ | ⟨k', u', hu', hCu', hlift', hcopy'⟩
  · right
    exact key _ u (by omega) hu hγ m'.index (d.marker_data m' hm').current
      (d.marker_data m' hm').current_at (by rw [← hE', hcprow]) hCE'
  · left
    refine ⟨m', _, _, hb', hmc', hκ', row_le_of_lt_bump_zero (by rw [← hcprow]; exact hF1'), ?_⟩
    exact le_of_lt (lt_of_lt_of_le (Row.lt_bump _ 0) (by rw [← hcprow]; exact hF2'))
  · rcases lift_cases p hLast state hb' hmc' hκ' (le_of_lt hCu') with hid' | hgap'
    · right
      have hu'row : u'.row = cp.row := by rw [hlift', hid']
      refine key _ u (by omega) hu hγ _ u' hu' (by rw [hu'row, hcprow]) ?_
      rw [hu'row]
      exact hcopy'
    · left
      have hγκ : ya.row ≤ (d.marker_data m' hm').targetCell.row :=
        hgap' ya.row hX (by rw [← hlift', hcprow]; exact le_of_lt (Row.lt_bump _ 0))
      have hκlt : (d.marker_data m' hm').targetCell.row < cp.row := by
        rw [hlift']
        have := Row.lift_strictMono (t := (d.marker_data m' hm').targetCell.row)
          (le_refl (d.marker_data m' hm').current.row) hCu'
        rw [Row.lift_at_root] at this
        exact this
      rw [hcprow] at hκlt
      exact ⟨m', _, _, hb', hmc', hκ', le_trans hlow' (row_le_of_lt_bump_zero hκlt), hγκ⟩

end WyPto.Mountain

#print axioms WyPto.Mountain.B_eq_bump_zero
#print axioms WyPto.Mountain.below_column
#print axioms WyPto.Mountain.copyEdge_left_cases
#print axioms WyPto.Mountain.beta_step
