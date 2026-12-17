import WyPto.Total.CandSplit
import WyPto.Mountain.CandLeftAux
import WyPto.Mountain.CopyComp
import WyPto.Mountain.GapMatch

/-!
# `HypCandLeft` from `WLink` (notes/41-lean.md §6, left references)

On a common state `R`, let `cW` be a candidate of the copy of column `Y = y + w` in the copy block
`j + 1` of `W(s)` and `cS` a candidate of the copy of column `y` in the copy block `j + 2` of `s`,
with the same row `γ`. Let `M` be the marker of `W(s)` whose band holds `γ` (row `η`), and `m` the
marker of `s` whose block-`1` window `[C, κ₁]` holds `η` (`wmarker_window`). Then `m` is also the
band of `γ` in `s` (the higher markers of `s` have markers of `W(s)` at their rows), and

* `γ = η = C`: both cells are copies of `m` (`copyEdge_comp`);
* `γ ≤ κ^S`: both left references are `below R Q γ`, `Q = col q + (j+2)w`, `q` the weak parent of
  `m` (`LeftBelow`);
* `γ > κ^S`: then `η = κ₁`, `κ^W(κ₁) = κ^S` (`refW_top`), and both cells are copies of the same
  node `u` above `m` (`lift_comp`, `lift_inj`, `copyEdge_comp`).
-/

namespace WyPto.Chain

open OmegaY OmegaY.Canonical OmegaY.Expansion
open OmegaY.Expansion.Dynamics (Expr)
open WyPto.Mountain

/-- **Same row, same left reference.** -/
theorem candLeft_core {f : List Nat} {l : Nat} (p : Preparation f l) (hl : 1 < l)
    {f' : List Nat} {l' : Nat} (p' : Preparation f' l') (hWL : WLink p hl p')
    {j o : Nat} {R : Mountain} {refsS refsW : List Ref}
    (ho : o < p.reduced.size - 1 - p.root.column)
    (stS : DynamicBlockState p (j + 2) (p.physicalBlock hl (j + 1)) refsS
      (p.root.column + o + 1) R)
    (stW : DynamicBlockState p' (j + 1) (p.physicalBlock hl (j + 1)) refsW
      (p'.root.column + o + 1) R)
    (dS : ColumnCopyData R p.marked refsS (p.root.column + o + 1)
      ((j + 2) * (p.reduced.size - 1 - p.root.column)) p.root.column)
    (dW : ColumnCopyData R p'.marked refsW (p'.root.column + o + 1)
      ((j + 1) * (p'.reduced.size - 1 - p'.root.column)) p'.root.column) :
    ∀ cW ∈ dW.candidates, ∀ cS ∈ dS.candidates, cW.row = cS.row → cW.left = cS.left := by
  intro cW hcW cS hcS hrow
  -- block `1`
  obtain ⟨refs1, _, _, st1', hist1'⟩ := p.physicalBlock_step_history hl 0
  have st1 : DynamicBlockState p 1 (p.physicalBlock hl 0) refs1 p.reduced.size
      (p.physicalBlock hl 1) := st1'
  have hist1 : CopyRunHistory p 1 (p.physicalBlock hl 0) refs1 p.reduced.size
      (p.physicalBlock hl 1) := hist1'
  -- sizes
  have hlow1 := st1.next_lower
  have hsz1 := st1.size_eq
  have hrc : p'.root.column = p.reduced.size - 1 := hWL.root_col
  have hw' : p'.reduced.size - 1 - p'.root.column = p.reduced.size - 1 - p.root.column := by
    rw [hWL.reduced, hsz1, hrc]; omega
  have hx0 : p'.root.column = p.root.column + (p.reduced.size - 1 - p.root.column) := by omega
  have hsh : (j + 1) * (p.reduced.size - 1 - p.root.column) + (p.reduced.size - 1 - p.root.column)
      = (j + 2) * (p.reduced.size - 1 - p.root.column) := by
    simp only [Nat.add_mul, Nat.one_mul]; omega
  have hwle : p.reduced.size - 1 - p.root.column ≤
      (j + 1) * (p.reduced.size - 1 - p.root.column) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hy1 : p.root.column < p.root.column + o + 1 := by omega
  have hy2 : p.root.column + o + 1 < p.reduced.size := by omega
  have hYidx : p.root.column + o + 1 + 1 * (p.reduced.size - 1 - p.root.column) =
      p'.root.column + o + 1 := by omega
  -- the two source columns
  have hsrcS : p.reduced[p.root.column + o + 1]? = some dS.sources := by
    have hs := stS.start_size
    refine sources_eq_reduced stS dS hy2 ?_
    have : (j + 2) * (p.reduced.size - 1 - p.root.column) =
        (j + 1) * (p.reduced.size - 1 - p.root.column) + (p.reduced.size - 1 - p.root.column) :=
      hsh.symm
    omega
  have hsrcW : (p.physicalBlock hl 1)[p.root.column + o + 1 +
      1 * (p.reduced.size - 1 - p.root.column)]? = some dW.sources := by
    have hs := stW.start_size
    rw [hw'] at hs
    have h := sources_eq_reduced stW dW (by rw [hWL.reduced, hsz1]; omega) (by omega)
    have e : p'.reduced[p'.root.column + o + 1]? =
        (p.physicalBlock hl 1)[p'.root.column + o + 1]? := by rw [hWL.reduced]
    rw [hYidx]; exact e.symm.trans h
  have hsrcW' : (p.physicalBlock hl 1)[p'.root.column + o + 1]? = some dW.sources := by
    exact (congrArg (fun i => (p.physicalBlock hl 1)[i]?) hYidx).symm.trans hsrcW
  have hlookS : ∀ i c, dS.sources[i]? = some c → lookup R ⟨p.root.column + o + 1, i⟩ = .ok c :=
    fun i c hc => lookup_ok_iff.mpr ⟨dS.sources, dS.source_column, hc⟩
  have hlookW : ∀ i c, dW.sources[i]? = some c → lookup R ⟨p'.root.column + o + 1, i⟩ = .ok c :=
    fun i c hc => lookup_ok_iff.mpr ⟨dW.sources, dW.source_column, hc⟩
  have hstrictS := dS.source_valid.rows_strict
  have hstrictW := dW.source_valid.rows_strict
  -- the band of `γ` in `W(s)`
  obtain ⟨M, hM, hMlo, hMhi⟩ := ColumnCopyData.exists_band dW cW.row
  have hMcol : M.column = p'.root.column + o + 1 := dW.marker_columns M hM
  have hzc : CellAt (p.physicalBlock hl 1) M (dW.marker_data M hM).current :=
    ⟨dW.sources, by rw [hMcol]; exact hsrcW', (dW.marker_data M hM).current_at⟩
  have hZ : BucketMem p'.marked M.column M := by rw [hMcol]; exact hM
  obtain ⟨m, mcell, κ1, hm0, hmcell, hκ1, hCη, hηκ⟩ :=
    wmarker_window p hl p' hWL st1 hist1 hZ (by omega) hzc
  have hm : BucketMem p.marked (p.root.column + o + 1) m := by
    have : M.column - (p.reduced.size - 1 - p.root.column) = p.root.column + o + 1 := by omega
    rw [this] at hm0; exact hm0
  have hmS : m ∈ dS.bucket := hm
  have hmcolS : m.column = p.root.column + o + 1 := dS.marker_columns m hmS
  have hm' : BucketMem p.marked m.column m := by rw [hmcolS]; exact hm
  have hcurS : (dS.marker_data m hmS).current = mcell := marker_current_eq dS hsrcS hmS hmcell
  have hmc : dS.sources[m.index]? = some mcell := by
    rw [← hcurS]; exact (dS.marker_data m hmS).current_at
  obtain ⟨_, _, _, _, _, _, _, hCτ⟩ := marker_root_row p hl hm hmcell
  have hCx0 := rowIn_of_rootRows p hl (p.reduced_root_rows hl) hm hmcell
  -- the ceiling of `C` and `κ₁`
  obtain ⟨b, hb, hCb, hgap⟩ := exists_ceiling p.boundaries mcell.row
    ⟨p.lastTop.row, by unfold Preparation.boundaries; exact List.mem_cons_self .., hCτ⟩
  have hbτ : b ≤ p.lastTop.row := by
    have hd := boundaries_desc p hl
    unfold Preparation.boundaries at hd hb
    rcases List.mem_cons.mp hb with he | ht
    · rw [he]
    · exact le_of_lt ((List.pairwise_cons.mp hd).1 b ht)
  obtain ⟨κ', hκ', hκ'b, hCκ', hκ'x0, hκ'max⟩ := kappa1 p hl st1 hm hmcell hb hCb hgap
  have hκe : κ1 = κ' := Except.ok.inj (hκ1.symm.trans hκ')
  subst hκe
  have hκtop := hWL.refW_top stS stW hb hCb hgap (hWL.rowIn_boundary stW hCx0 hCτ) hκ'x0 hCκ'
    hκ'b hκ'max
  -- the marker of `W(s)` at `κ₁`
  obtain ⟨Ycol, a, ya, hYcol, hya, hyarow, hMt0⟩ := wmarker_at_row p hl p' hWL st1 hist1 hm'
    hmcell hκ1 hκ'x0 hCκ' (le_refl _) (lt_of_lt_of_le hκ'b hbτ)
  rw [hmcolS, hsrcW] at hYcol
  obtain rfl := Option.some.inj hYcol
  have hMt : (⟨p'.root.column + o + 1, a⟩ : Ref) ∈ dW.bucket := by
    have h := hMt0
    rw [hmcolS, hYidx] at h
    exact h
  have hcurMt : (dW.marker_data _ hMt).current = ya :=
    Option.some.inj ((dW.marker_data _ hMt).current_at.symm.trans hya)
  have hκW : (dW.marker_data _ hMt).targetCell.row = (dS.marker_data m hmS).targetCell.row := by
    have h1 := (dW.marker_data _ hMt).reference
    rw [stW.referenceAt_preserved, hcurMt, hyarow, hκtop, ← stS.referenceAt_preserved,
      ← hcurS] at h1
    exact Except.ok.inj (h1.symm.trans (dS.marker_data m hmS).reference)
  have hκ1S : κ1 ≤ (dS.marker_data m hmS).targetCell.row := by
    have := (dW.marker_data _ hMt).target_lower
    rw [hcurMt, hyarow, hκW] at this; exact this
  -- `η < κ₁` bounds `γ` by `κ₁`; `η = κ₁` makes `M` the marker at `κ₁`
  have hlowκ : (dW.marker_data M hM).current.row < κ1 → cW.row < κ1 := by
    intro h
    have hlt : M.index < a := by
      by_contra hn
      rcases Nat.lt_or_ge a M.index with h' | h'
      · have := hstrictW _ _ _ _ hya (dW.marker_data M hM).current_at h'
        rw [hyarow] at this
        exact absurd (lt_trans this h) (lt_irrefl _)
      · have he : a = M.index := by omega
        subst he
        rw [Option.some.inj (hya.symm.trans (dW.marker_data M hM).current_at)] at hyarow
        rw [hyarow] at h
        exact absurd h (lt_irrefl _)
    have := hMhi _ hMt hlt
    rw [hcurMt, hyarow] at this
    exact this
  have heqM : (dW.marker_data M hM).current.row = κ1 → M = ⟨p'.root.column + o + 1, a⟩ := by
    intro h
    have hidx := index_eq_of_row_eq hstrictW (dW.marker_data M hM).current_at hya
      (by rw [h, hyarow])
    cases M
    simp only at hMcol hidx
    rw [hMcol, hidx]
  -- the higher markers of `s` lie above `γ`
  have hShi0 : ∀ m' (hm'S : m' ∈ dS.bucket), m.index < m'.index →
      cW.row < (dS.marker_data m' hm'S).current.row := by
    intro m' hm'S hlt
    have hm'b : BucketMem p.marked (p.root.column + o + 1) m' := hm'S
    have hm'col : m'.column = p.root.column + o + 1 := dS.marker_columns m' hm'S
    have hc' : CellAt p.reduced m' (dS.marker_data m' hm'S).current :=
      ⟨dS.sources, by rw [hm'col]; exact hsrcS, (dS.marker_data m' hm'S).current_at⟩
    have hκlt := kappa1_lt_marker p hl st1 hist1 hm hm'b hlt hmcell hc' hκ1
    obtain ⟨κ'', hκ'', hc'κ''⟩ := kappa1_of_marker p hl st1 hist1 hm'b hc'
    have hm'' : BucketMem p.marked m'.column m' := by rw [hm'col]; exact hm'b
    obtain ⟨_, _, _, _, _, _, _, hc'τ⟩ := marker_root_row p hl hm'b hc'
    obtain ⟨Ycol', a', ya', hY', hya', hya'row, hM'0⟩ := wmarker_at_row p hl p' hWL st1 hist1
      hm'' hc' hκ'' (rowIn_of_rootRows p hl (p.reduced_root_rows hl) hm'b hc') (le_refl _)
      hc'κ'' hc'τ
    rw [hm'col, hsrcW] at hY'
    obtain rfl := Option.some.inj hY'
    have hM' : (⟨p'.root.column + o + 1, a'⟩ : Ref) ∈ dW.bucket := by
      have h := hM'0
      rw [hm'col, hYidx] at h
      exact h
    have hcur' : (dW.marker_data _ hM').current = ya' :=
      Option.some.inj ((dW.marker_data _ hM').current_at.symm.trans hya')
    have hlt' : M.index < a' := by
      by_contra hn
      have hle : a' ≤ M.index := by omega
      have hrow' : ya'.row ≤ (dW.marker_data M hM).current.row := by
        rcases Nat.lt_or_ge a' M.index with h' | h'
        · exact le_of_lt (hstrictW _ _ _ _ hya' (dW.marker_data M hM).current_at h')
        · have he : a' = M.index := by omega
          subst he
          rw [Option.some.inj (hya'.symm.trans (dW.marker_data M hM).current_at)]
      rw [hya'row] at hrow'
      exact absurd (lt_of_le_of_lt (le_trans hrow' hηκ) hκlt) (lt_irrefl _)
    have := hMhi _ hM' hlt'
    rw [hcur', hya'row] at this
    exact this
  have hhiY : ∀ r, r ≤ cW.row → ∀ m', BucketMem p.marked (p.root.column + o + 1) m' →
      m.index < m'.index → ∀ c', dS.sources[m'.index]? = some c' → r < c'.row := by
    intro r hr m' hm'b hlt c' hc'
    have := hShi0 m' hm'b hlt
    rw [Option.some.inj ((dS.marker_data m' hm'b).current_at.symm.trans hc')] at this
    exact lt_of_le_of_lt hr this
  -- the weak parent `q` of `m`
  obtain ⟨q, g, hweak, hqgen, hqc⟩ := marker_weak_parent p hm'
  have hspS : (dS.marker_data m hmS).sourceParent = q := sourceParent_eq_weak dS hsrcS hmS hweak
  have hupS := (dS.marker_data m hmS).upper_at
  have hulS : (dS.marker_data m hmS).upper.left = some q := by
    rw [← hspS]; exact (dS.marker_data m hmS).upper_left
  -- a node of `Y` in `(C, κ₁]` has its left reference in column `col q + w`
  have hfillY : ∀ (i : Nat) (v : Cell), dW.sources[i]? = some v → mcell.row < v.row → v.row ≤ κ1 →
      v.row ≤ cW.row → ∃ i', v.left = some ⟨q.column + 1 * (p.reduced.size - 1 - p.root.column), i'⟩ := by
    intro i v hv h1 h2 h3
    rcases ynode_cases p hl st1 hist1 hy1 hy2 hsrcS hm hmc hκ1 hsrcW hv (le_of_lt h1)
      (hhiY v.row h3) with ⟨he, _⟩ | ⟨_, _, hf⟩ | ⟨h4, _⟩
    · rw [he] at h1; exact absurd h1 (lt_irrefl _)
    · exact hf _ _ hupS hulS
    · exact absurd (lt_of_lt_of_le h4 h2) (lt_irrefl _)
  -- the left reference of a copy of such a node
  have hcopyLB : ∀ (i : Nat) (v : Cell) (γ : Row) (c : Cell), dW.sources[i]? = some v → mcell.row < v.row → v.row ≤ κ1 →
      v.row ≤ cW.row →
      copyEdge R ⟨p'.root.column + o + 1, i⟩
        ((j + 1) * (p'.reduced.size - 1 - p'.root.column)) p'.root.column γ = .ok c →
      LeftBelow R (q.column + (j + 2) * (p.reduced.size - 1 - p.root.column)) c := by
    intro i v γ c hv h1 h2 h3 hce
    obtain ⟨i', hl'⟩ := hfillY i v hv h1 h2 h3
    have hne : v.row ≠ 0 := ne_of_gt (lt_of_le_of_lt (Row.zero_le _) h1)
    have h := copyEdge_leftBelow hce (hlookW i v hv) hne hl' (by simp only; omega)
    simp only at h
    rw [hw', show q.column + 1 * (p.reduced.size - 1 - p.root.column) +
      (j + 1) * (p.reduced.size - 1 - p.root.column) =
      q.column + (j + 2) * (p.reduced.size - 1 - p.root.column) by rw [← hsh]; omega] at h
    exact h
  -- the S-fill left reference
  have hfillS : mcell.row < cS.row → cS.row ≤ (dS.marker_data m hmS).targetCell.row →
      LeftBelow R (q.column + (j + 2) * (p.reduced.size - 1 - p.root.column)) cS := by
    intro h1 h2
    have h := (cand_gap_leftBelow dS hmS hcS (by rw [hcurS]; exact h1) h2).1
    rw [hspS] at h
    exact h
  -- the band of `γ` in `s` is `m`
  have hSlo : (dS.marker_data m hmS).current.row ≤ cS.row := by
    rw [hcurS, ← hrow]; exact le_trans hCη hMlo
  have hShi : ∀ m' (hm'S : m' ∈ dS.bucket), m.index < m'.index →
      cS.row < (dS.marker_data m' hm'S).current.row := by
    intro m' hm'S hlt; rw [← hrow]; exact hShi0 m' hm'S hlt
  have hηW := (dW.marker_data M hM).target_lower
  rcases ColumnCopyData.cand_cases dW hM hcW hMlo hMhi with
    ⟨hW1, hW1e⟩ | ⟨hW2a, hW2b, hW2c⟩ | ⟨k, v, hv, hηv, hκv, hvlift, hvce⟩ <;>
  rcases ColumnCopyData.cand_cases dS hmS hcS hSlo hShi with
    ⟨hS1, hS1e⟩ | ⟨hS2a, hS2b, hS2c⟩ | ⟨k', u, hu, hCu, hκu, hulift, huce⟩
  all_goals rw [hcurS] at *
  -- W1 × S1: both are copies of `m`
  · have hηC : (dW.marker_data M hM).current.row = mcell.row := by rw [← hW1, hrow, hS1]
    rcases ynode_cases p hl st1 hist1 hy1 hy2 hsrcS hm hmc hκ1 hsrcW
        (dW.marker_data M hM).current_at hCη (hhiY _ hMlo) with
      ⟨_, hshape⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · have hleft : mcell.row ≠ 0 → ∃ op, mcell.left = some op ∧
          ((op.column < p.root.column ∧ (dW.marker_data M hM).current.left = some op) ∨
            (p.root.column ≤ op.column ∧ ∃ r, (dW.marker_data M hM).current.left = some r ∧
              r.column = op.column + (p.reduced.size - 1 - p.root.column))) := by
        simpa only [LeftShape, Nat.one_mul] using hshape
      have key := copyEdge_comp (γ := mcell.row)
        (shiftW := (j + 1) * (p.reduced.size - 1 - p.root.column))
        (hlookS _ _ hmc) (hlookW _ _ (dW.marker_data M hM).current_at)
        (by omega : p'.root.column + o + 1 = p.root.column + o + 1 +
          (p.reduced.size - 1 - p.root.column)) (by rw [hηC]) hleft
      rw [← hx0, hsh] at key
      rw [hηC] at hW1e
      rw [hw', key] at hW1e
      rw [Except.ok.inj (hW1e.symm.trans hS1e)]
    · rw [hηC] at h1; exact absurd h1 (lt_irrefl _)
    · exact absurd (lt_of_lt_of_le h1 hηκ) (lt_irrefl _)
  -- W1 × S2: both left references are `below R Q γ`
  · have hLW := hcopyLB _ _ _ _ (dW.marker_data M hM).current_at (by rw [← hW1, hrow]; exact hS2a)
      hηκ (le_of_eq hW1.symm) hW1e
    exact LeftBelow.left_eq hLW (hfillS hS2a hS2b) hrow
  -- W1 × S3: impossible
  · exact absurd (lt_of_lt_of_le hκu (by rw [← hrow, hW1]; exact le_trans hηκ hκ1S))
      (lt_irrefl _)
  -- W2 × S1: impossible
  · have h1 : cS.row ≤ (dW.marker_data M hM).current.row := by rw [hS1]; exact hCη
    have h2 : (dW.marker_data M hM).current.row < cS.row := by rw [← hrow]; exact hW2a
    exact absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)
  -- W2 × S2: both are fill cells over the column `Q`
  · obtain ⟨hLW, _⟩ := cand_gap_leftBelow dW hM hcW hW2a hW2b
    obtain ⟨nodes, hX, kx, xc, hk, hxc⟩ := wmarker_row_x0 p hl p' hWL hZ hzc
    have hupW := (dW.marker_data M hM).upper_at
    obtain ⟨bb, hbb⟩ := upper_left_col p hl st1 hist1 hm' hmcell hweak hqgen hqc hκ1 hX hk
      (by rw [hxc]; exact hCη) (by rw [hxc]; exact hηκ) (by rw [hmcolS]; exact hsrcW)
      (dW.marker_data M hM).current_at hxc.symm hupW
    have hspW : (dW.marker_data M hM).sourceParent =
        ⟨q.column + 1 * (p.reduced.size - 1 - p.root.column), bb⟩ := by
      have := (dW.marker_data M hM).upper_left
      rw [hbb] at this
      exact (Option.some.inj this).symm
    rw [hspW, hw'] at hLW
    simp only at hLW
    rw [show q.column + 1 * (p.reduced.size - 1 - p.root.column) +
      (j + 1) * (p.reduced.size - 1 - p.root.column) =
      q.column + (j + 2) * (p.reduced.size - 1 - p.root.column) by rw [← hsh]; omega] at hLW
    exact LeftBelow.left_eq hLW (hfillS hS2a hS2b) hrow
  -- W2 × S3: impossible
  · rcases lt_or_eq_of_le hηκ with hlt | heq
    · exact absurd (lt_trans hκu (by rw [← hrow]; exact lt_of_lt_of_le (hlowκ hlt) hκ1S))
        (lt_irrefl _)
    · have hMe := heqM heq
      subst hMe
      rw [hκW] at hW2b
      exact absurd (lt_of_lt_of_le hκu (by rw [← hrow]; exact hW2b)) (lt_irrefl _)
  -- W3 × S1: impossible
  · have h1 : cS.row ≤ (dW.marker_data M hM).targetCell.row := by
      rw [hS1]; exact le_trans hCη hηW
    have h2 : (dW.marker_data M hM).targetCell.row < cS.row := by rw [← hrow]; exact hκv
    exact absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)
  -- W3 × S2: `η < κ₁`, the source of `cW` is a fill node of `Y`
  · rcases lt_or_eq_of_le hηκ with hlt | heq
    · have hvγ : v.row ≤ cW.row := by
        rw [hvlift]; exact Row.lift_ge_source hηW (le_of_lt hηv)
      have hLW := hcopyLB _ _ _ _ hv (lt_of_le_of_lt hCη hηv)
        (le_of_lt (lt_of_le_of_lt hvγ (hlowκ hlt))) hvγ hvce
      exact LeftBelow.left_eq hLW (hfillS hS2a hS2b) hrow
    · have hMe := heqM heq
      subst hMe
      rw [hκW] at hκv
      exact absurd (lt_of_lt_of_le hκv (by rw [hrow]; exact hS2b)) (lt_irrefl _)
  -- W3 × S3: `η = κ₁`, both are copies of the same node above `m`
  · rcases lt_or_eq_of_le hηκ with hlt | heq
    · exact absurd (lt_trans hκu (by rw [← hrow]; exact lt_of_lt_of_le (hlowκ hlt) hκ1S))
        (lt_irrefl _)
    · have hMe := heqM heq
      subst hMe
      have hvγ : v.row ≤ cW.row := by
        rw [hvlift]; exact Row.lift_ge_source hηW (le_of_lt hηv)
      rw [heq] at hηv hvlift
      rw [hκW] at hvlift
      rcases ynode_cases p hl st1 hist1 hy1 hy2 hsrcS hm hmc hκ1 hsrcW hv
          (le_of_lt (lt_of_le_of_lt hCκ' hηv)) (hhiY _ hvγ) with
        ⟨he, _⟩ | ⟨_, h2, _⟩ | ⟨_, k'', u0, hu0, hCu0, hu0lift, hshape⟩
      · rw [he] at hηv; exact absurd (lt_of_le_of_lt hCκ' hηv) (lt_irrefl _)
      · exact absurd (lt_of_lt_of_le hηv h2) (lt_irrefl _)
      · have hγ0 : cW.row = Row.lift mcell.row (dS.marker_data m hmS).targetCell.row u0.row := by
          rw [hvlift, hu0lift, lift_comp (le_of_lt hCu0)]
        have huu : u0.row = u.row := by
          apply lift_inj (le_of_lt hCu0) (le_of_lt hCu)
          rw [← hγ0, hrow, hulift]
        have hidx := index_eq_of_row_eq hstrictS hu0 hu huu
        have hkk : k'' = k' := by omega
        subst hkk
        obtain rfl := Option.some.inj (hu0.symm.trans hu)
        have hleft : u0.row ≠ 0 → ∃ op, u0.left = some op ∧
            ((op.column < p.root.column ∧ v.left = some op) ∨
              (p.root.column ≤ op.column ∧ ∃ r, v.left = some r ∧
                r.column = op.column + (p.reduced.size - 1 - p.root.column))) := by
          simpa only [LeftShape, Nat.one_mul] using hshape
        have hne1 : v.row ≠ 0 := ne_of_gt (lt_of_le_of_lt (Row.zero_le _) hηv)
        have hne2 : u0.row ≠ 0 := ne_of_gt (lt_of_le_of_lt (Row.zero_le _) hCu0)
        have key := copyEdge_comp (γ := cW.row)
          (shiftW := (j + 1) * (p.reduced.size - 1 - p.root.column))
          (hlookS _ _ hu0) (hlookW _ _ hv)
          (by omega : p'.root.column + o + 1 = p.root.column + o + 1 +
            (p.reduced.size - 1 - p.root.column)) (by simp [hne1, hne2]) hleft
        rw [← hx0, hsh] at key
        rw [hw', key, hrow] at hvce
        rw [Except.ok.inj (hvce.symm.trans huce)]

/-- `W(s)` is linked to `s`: its reduced mountain is the physical block `1` of `s` and its root
column is `x₀` (with the facts of `WLink`). -/
def HypWLink : Prop :=
  ∀ (s : Expr) (f : List Nat) (l : Nat), s.val = f ++ [l] → ∀ (hl : 1 < l)
    (p : Preparation f l) (f' : List Nat) (l' : Nat),
    (stepW s (f.length + (f.length - p.root.column))).val = f' ++ [l'] →
    ∀ (p' : Preparation f' l'), WLink p hl p'

theorem hypRt_of_wlink (h : HypWLink) : HypRt := by
  intro s f l hs hl p f' l' hW p'
  have hWL := h s f l hs hl p f' l' hW p'
  rw [hWL.root_col, p.reduced_size_eq]; omega

theorem hypCandLeft_of_wlink (h : HypWLink) : HypCandLeft := by
  intro s f l hs hl p f' l' hW _ p' j o R refsS refsW ho stS stW _ _ dS dW
  have hWL := h s f l hs hl p f' l' hW p'
  exact candLeft_core p hl p' hWL (by rw [p.reduced_size_eq]; omega) stS stW dS dW

/-- **|official ω-Y| = |weak ω-Y|** from (6.6), `WLink`, the candidate rows and (TR⁺). -/
theorem omegaType_eq_weak_of_66pos_wlink_rows_TR (h66 : Hyp66pos) (hWL : HypWLink)
    (hRows : HypCandRows) (htr : HypTRw) :
    WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_66pos_Rt_rows_left_TR h66 (hypRt_of_wlink hWL) hRows
    (hypCandLeft_of_wlink hWL) htr

end WyPto.Chain

#print axioms WyPto.Chain.candLeft_core
#print axioms WyPto.Chain.hypRt_of_wlink
#print axioms WyPto.Chain.hypCandLeft_of_wlink
#print axioms WyPto.Chain.omegaType_eq_weak_of_66pos_wlink_rows_TR
