import WyPto.Total.TieRest
import WyPto.Mountain.Decrement
import WyPto.Mountain.RowGap
import WyPto.Mountain.Transport
import OmegaY.Expansion.ExactRootCap
import OmegaY.Expansion.ShiftedEdgeInterval
import OmegaY.Expansion.CopiedParentTop

/-!
# The B row of the copy of the top source node (step (β) of notes/42-tie-lean.md)

Let `m = (x₀, k)` be the highest node of the last column `x₀` of the reduced mountain below `τ`,
whose equality search lands at the root `(c_r, C₀)` with `B(row m, C₀) = τ`. Its copy `ψ(m)` in
the first block has `B(row ψ(m), row m) = τ`.

* `B_lift_self`: `B(lift C y y, y) = B(y, C)` for `C ≤ y`.
* `root_row_marker`: if `C₀ < y < τ` for some row `y`, column `x₀` of the reduced mountain has a
  marker at row `C₀` (11-ss Lemma 10.19 at the root row: `root_rows_reached` in the initial
  mountain, carried to the reduced mountain by `decrement_agree`).
-/

namespace WyPto.Chain

open OmegaY OmegaY.Canonical OmegaY.Expansion OmegaY.Geometry
open WyPto.Mountain

theorem B_lift_self {C y : Row} (h : C ≤ y) : Row.B (Row.lift C y y) y = Row.B y C := by
  have hj : Row.jump (Row.lift C y y) y = Row.jump y C := by
    have := Row.jump_lift (t := y) h (le_refl C)
    rw [Row.lift_at_root] at this
    exact this
  unfold Row.B
  rw [hj]
  have hcap : y < Row.bump C (Row.jump y C) :=
    Row.lt_cap_of_jump_le (by rw [Row.jump_comm])
  exact Row.bump_lift_reset h hcap h hcap le_rfl

theorem parentPath_height_le {F : Frame} (hF : F.Ordered) {u z : F.Node}
    (h : Frame.ParentPath F u z) : F.height z ≤ F.height u := by
  induction h with
  | refl _ => exact le_rfl
  | cons hp _ ih => exact ih.trans (Frame.P_height_le hF hp)

theorem parentPath_step {F : Frame} {a b : F.Node} (h : Frame.ParentPath F a b) (hne : a.1 ≠ b.1) :
    ∃ q, F.P a = some q ∧ Frame.ParentPath F q b := by
  cases h with
  | refl => exact absurd rfl hne
  | cons hp rest => exact ⟨_, hp, rest⟩

/-- **The root row is a marker row of the last column.** -/
theorem root_row_marker {f : List Nat} {l : Nat} (p : Preparation f l) (hl : 1 < l) {y : Row}
    (hy0 : p.rootCell.row < y) (hyτ : y < p.lastTop.row) :
    ∃ (col : Column) (i : Nat) (c : Cell), p.reduced[f.length]? = some col ∧ col[i]? = some c ∧
      c.row = p.rootCell.row ∧ BucketMem p.marked f.length ⟨f.length, i⟩ := by
  obtain ⟨g⟩ := p.root_geometry hl
  let Fi := Frame.ofMountain p.initial
  let Fr := Frame.ofMountain p.reduced
  have hNi : Fi.Normal := build_normal_of_success p.initial_build
  have hNr : Fr.Normal := p.reduced_normal
  have hC0 : Fi.height g.rootNode = p.rootCell.row := congrArg Cell.row g.root_cell
  have hτ : Fi.height g.topNode = p.lastTop.row := congrArg Cell.row g.top_cell
  have hC0τ : p.rootCell.row < p.lastTop.row := lt_of_le_of_lt g.root_le_lower g.lower_lt_top
  obtain ⟨v, hvR, hvc, hvh, hvp⟩ := root_rows_reached hNi g.lower_parent g.lower_upper g.root_real
    rfl (by change Fi.height g.rootNode < Fi.height g.topNode; rw [hC0, hτ]; exact hC0τ)
  have hRootCol : g.rootNode.1.val = p.root.column := congrArg Ref.column g.root_ref
  have hRoot := p.root_before_last
  have hvcol : v.1.val = f.length := by rw [hvc]; exact g.lower_column
  -- `v` is neither the lower node nor the top
  obtain ⟨hu1, hu2⟩ := Frame.upper_spec g.lower_upper
  have hvne : v.2.val ≠ g.lower.2.val := by
    intro h
    have hv : v = g.lower := Executable.ref_injective _ (by
      simp only [Frame.ref, Ref.mk.injEq]
      exact ⟨congrArg Fin.val hvc, h⟩)
    rw [hv] at hvh
    have hB : p.lastTop.row = Row.bump p.rootCell.row 0 := by
      rw [g.top_row, hvh, hC0, Row.B_self]
    have hj := Row.jump_le_of_lt_bump hy0.le (hB ▸ hyτ)
    have : p.rootCell.row = y := Row.jump_eq_zero.mp (by omega)
    exact absurd this (ne_of_lt hy0)
  have hvtop : v.2.val ≠ g.topNode.2.val := by
    intro h
    have hv : v = g.topNode := Executable.ref_injective _ (by
      simp only [Frame.ref, Ref.mk.injEq]
      exact ⟨(congrArg Fin.val hvc).trans (congrArg Fin.val hu1).symm, h⟩)
    rw [hv, hτ, hC0] at hvh
    exact absurd hvh (ne_of_gt hC0τ)
  have hvlt : v.2.val + 2 < Fi.length v.1 := by
    have h1 : v.2.val < Fi.length v.1 := v.2.isLt
    have h3 : Fi.length v.1 = Fi.length g.topNode.1 := by rw [hvc, hu1]
    have hlen : Fi.length v.1 = g.topNode.2.val + 1 := h3.trans g.top_last.symm
    have h4 : g.topNode.2.val = g.lower.2.val + 1 := hu2
    have h5 := hvne
    have h6 := hvtop
    omega
  -- the first parent step of `v` and the rest of the path
  obtain ⟨q1, hq1, rest⟩ := parentPath_step hvp (by
    intro h
    have := congrArg Fin.val h
    omega)
  have hq1c : q1.1.val < f.length := by
    have := Frame.P_column_lt hNi.toOrdered hq1
    omega
  obtain ⟨hA, hRaw⟩ := decrement_agree p.initial_build p.reduced_build hl
  -- the node of the reduced mountain at the place of `v`
  obtain ⟨left, oldColumn, newColumn, tail, _, _, _, hb, ha, hsize, hlist, _, _⟩ :=
    build_decrement_columns p.initial_build p.reduced_build hl
  have hOld : p.initial[f.length]? = some oldColumn := by rw [hb, ← hsize]; simp
  have hNew : p.reduced[f.length]? = some newColumn := by rw [ha, ← hsize]; simp
  have hvRead : oldColumn[v.2.val]? = some (Fi.cell v) := by
    obtain ⟨col, hcol, hi⟩ := cellAt_ok_iff.mp (Canonical.cellAt_of_frame_node p.initial v)
    have : (Frame.ref v).column = f.length := hvcol
    rw [this, hOld] at hcol
    obtain rfl := Option.some.inj hcol
    exact hi
  have hOldLen : v.2.val + 2 < oldColumn.size := by
    have : Fi.length v.1 = oldColumn.size := by
      have hcolv : p.initial[v.1.val]? = some oldColumn := by rw [hvcol]; exact hOld
      have h2 := (Array.getElem?_eq_some_iff.mp hcolv).2
      show p.initial[v.1.val].size = oldColumn.size
      exact congrArg Array.size h2
    omega
  have hNewRead : newColumn[v.2.val]? = some (decCell (Fi.cell v)) := by
    rw [← Array.getElem?_toList, hlist, decrementPrefix_append_getElem?
      (by simp only [Array.length_toList]; omega), Array.getElem?_toList, hvRead]
    rfl
  obtain ⟨u', hu'ref, hu'cell⟩ := Canonical.frame_node_of_cellAt (mountain := p.reduced)
    (ref := ⟨f.length, v.2.val⟩) (cellAt_ok_iff.mpr ⟨newColumn, hNew, hNewRead⟩)
  have hrefv : Frame.ref v = ⟨f.length, v.2.val⟩ := by
    change (⟨v.1.val, v.2.val⟩ : Ref) = _
    rw [hvcol]
  have hraw : Official.Reserve.rawParent p.reduced (Frame.ref v) = Official.Reserve.rawParent p.initial (Frame.ref v) := by
    rw [hrefv]
    apply hRaw
    simp only [Official.Reserve.cell?, hOld, Option.bind_eq_bind, Option.bind_some]
    rw [Array.getElem?_eq_getElem (by omega)]
    rfl
  obtain ⟨p', hp'ref, hpath⟩ := ParentPath.transport_first hNi hNr hA hvR hq1 hq1c rest
    (hu'ref.trans hrefv.symm) hraw
  -- `u'` is a marker
  obtain ⟨rootF, hrefr, hcellr⟩ := Canonical.frame_node_of_cellAt p.restored_root
  have hp'root : p' = rootF := Executable.ref_injective _ (hp'ref.trans (g.root_ref.trans hrefr.symm))
  subst hp'root
  have hMarkers : markers p.reduced (Frame.ref p') = .ok p.marked := by
    rw [hrefr]; exact p.markers_built
  have hLocal := weakLocal_of_ordered p.reduced_valid.toOrdered p.reduced_valid.left_sources
  have hu'R : Frame.Real u' := real_of_ref_eq hvR (hu'ref.trans hrefv.symm)
  have hu'col : u'.1.val = f.length := congrArg Ref.column hu'ref
  have hu'h : Fr.height u' = p.rootCell.row := by
    change (Fr.cell u').row = _
    rw [hu'cell, decCell_row]
    exact hvh.trans hC0
  have hp'h : Fr.height p' = p.rootCell.row := congrArg Cell.row hcellr
  have hp'col : p'.1.val = p.root.column := congrArg Ref.column hrefr
  have hmem := (markers_real_member_iff_parentPath hNr hLocal hMarkers hu'R).mpr
    ⟨by omega, p', real_of_ref_eq g.root_real (hrefr.trans g.root_ref.symm), rfl, le_rfl, hpath,
      hu'h.trans hp'h.symm⟩
  rw [hu'ref] at hmem
  exact ⟨newColumn, v.2.val, decCell (Fi.cell v), hNew, hNewRead, by
    rw [decCell_row]; exact hvh.trans hC0, hmem⟩

/-- **(β): the B row of the copy of the top source node.** -/
theorem top_copy_B {f : List Nat} {l : Nat} (hl : 1 < l) (p : Preparation f l)
    {nodesX : Column} {k : Nat} {cX : Cell} (hX : p.reduced[f.length]? = some nodesX)
    (hcX : nodesX[k]? = some cX)
    (hBrow : Row.B cX.row p.rootCell.row = p.lastTop.row)
    (hC0y : p.rootCell.row ≤ cX.row) (hyτ : cX.row < p.lastTop.row)
    (hmax : ∀ (i : Nat) (c : Cell), nodesX[i]? = some c → c.row < p.lastTop.row → i ≤ k)
    (hunm : ¬ BucketMem p.marked f.length ⟨f.length, k⟩)
    (node : (Frame.ofMountain (p.spliceMountain hl 2)).Node)
    (origin : CopiedNodeOrigin p (p.spliceMountain hl 2) node) (execution : ExecutedNodeCopy origin)
    (hs1 : execution.source.1.val = f.length) (hs2 : execution.source.2.val = k)
    (hRef : Frame.ref node = execution.copy.outputRef) (hBlock : origin.block = 1) :
    Row.B ((Frame.ofMountain (p.spliceMountain hl 2)).cell node).row cX.row = p.lastTop.row := by
  have hRed := p.reduced_size_eq
  have hRoot := p.root_before_last
  have hx0 : f.length < p.reduced.size := by omega
  have hValidX := p.reduced_valid f.length hx0
  have hXg : p.reduced[f.length] = nodesX := (Array.getElem?_eq_some_iff.mp hX).2
  have hStrict : ∀ (i j : Nat) (a b : Cell), nodesX[i]? = some a → nodesX[j]? = some b →
      i < j → a.row < b.row := by
    intro i j a b ha hb hij
    rw [← hXg] at ha hb
    exact hValidX.rows_strict i j a b ha hb hij
  -- the copy and its marker
  have hm := execution.copy.read.marker_mem
  have hMarkCol : execution.copy.read.marker.column = execution.source.1.val :=
    execution.copy.data.marker_columns _ hm
  have hSrcRed : p.reduced[execution.source.1.val]? = some execution.copy.data.sources :=
    (execution.copy.state.base_ambient execution.source.1.val execution.source.1.isLt).symm.trans execution.copy.data.source_column
  have hSources : execution.copy.data.sources = nodesX := by
    have h2 : p.reduced[execution.source.1.val]? = some nodesX := by rw [hs1]; exact hX
    exact Option.some.inj (hSrcRed.symm.trans h2)
  have hSrcCell : (Frame.ofMountain p.reduced).cell execution.source = cX := by
    have h1 := Canonical.cellAt_of_frame_node p.reduced execution.source
    have hr : Frame.ref execution.source = ⟨f.length, k⟩ := congrArg₂ Ref.mk hs1 hs2
    rw [hr, cellAt_ok_iff.mpr ⟨nodesX, hX, hcX⟩] at h1
    exact (Except.ok.inj h1).symm
  have hCurAt : nodesX[execution.copy.read.marker.index]? =
      some (execution.copy.data.marker_data _ hm).current := by
    calc nodesX[execution.copy.read.marker.index]?
        = execution.copy.data.sources[execution.copy.read.marker.index]? := by rw [hSources]
      _ = _ := (execution.copy.data.marker_data _ hm).current_at
  have hMarkerRead : Canonical.cellAt p.reduced execution.copy.read.marker =
      .ok (execution.copy.data.marker_data _ hm).current :=
    cellAt_ok_iff.mpr ⟨execution.copy.data.sources, by rw [hMarkCol]; exact hSrcRed,
      (execution.copy.data.marker_data _ hm).current_at⟩
  have hBefore : execution.copy.read.marker.index ≤ k := by
    have := execution.copy.read.marker_before
    omega
  have hMidx : execution.copy.read.marker.index < k := by
    rcases Nat.lt_or_ge execution.copy.read.marker.index k with h | h
    · exact h
    · exfalso
      apply hunm
      have he : execution.copy.read.marker = ⟨f.length, k⟩ := by
        have h1 : execution.copy.read.marker.column = f.length := hMarkCol.trans hs1
        have h2 : execution.copy.read.marker.index = k := by omega
        cases hmk : execution.copy.read.marker
        simp only [hmk] at h1 h2
        rw [h1, h2]
      have := hm
      rw [he] at this
      change ⟨f.length, k⟩ ∈ p.marked[execution.source.1.val]?.getD [] at this
      rw [hs1] at this
      exact this
  have hClt : (execution.copy.data.marker_data _ hm).current.row < cX.row :=
    hStrict _ _ _ _ hCurAt hcX hMidx
  -- the output row
  have hOut : ((Frame.ofMountain (p.spliceMountain hl 2)).cell node) = execution.copy.read.outputCell := by
    have h1 := Canonical.cellAt_of_frame_node (p.spliceMountain hl 2) node
    rw [hRef, execution.copy.output_read] at h1
    exact (Except.ok.inj h1).symm
  have hRow : execution.copy.read.outputCell.row =
      Row.lift (execution.copy.data.marker_data _ hm).current.row
        (execution.copy.data.marker_data _ hm).targetCell.row cX.row :=
    execution.copy.read.output_row.trans (congrArg (Row.lift (execution.copy.data.marker_data _ hm).current.row
        (execution.copy.data.marker_data _ hm).targetCell.row) (congrArg Cell.row hSrcCell))
  rw [hOut, hRow]
  -- the root column
  obtain ⟨rootCol, hRootCol, hRootAt⟩ := cellAt_ok_iff.mp p.restored_root
  obtain ⟨iniCol, hIniCol, hIniAt⟩ := cellAt_ok_iff.mp p.initial_root
  have hRootValid := p.reduced_valid p.root.column (by omega)
  have hRootColG : p.reduced[p.root.column] = rootCol := (Array.getElem?_eq_some_iff.mp hRootCol).2
  -- an actual root interval of the marker row
  have hIntervalRow : ∀ (index : Nat) (a : ActualRootInterval p origin.start execution.copy.before
      origin.references index (execution.copy.data.marker_data _ hm).current.row),
      (index = p.root.index → (execution.copy.data.marker_data _ hm).current.row = p.rootCell.row) ∧
      (index < p.root.index → (execution.copy.data.marker_data _ hm).current.row < p.rootCell.row) := by
    intro index a
    have hread := Canonical.cellAt_of_frame_node p.reduced a.root
    rw [a.root_ref] at hread
    obtain ⟨col', hcol', hat'⟩ := cellAt_ok_iff.mp hread
    have hc' : col' = rootCol := Option.some.inj (hcol'.symm.trans hRootCol)
    subst hc'
    have hrow : ((Frame.ofMountain p.reduced).cell a.root).row =
        (execution.copy.data.marker_data _ hm).current.row := a.root_row
    refine ⟨fun h => ?_, fun h => ?_⟩
    · subst h
      have := Option.some.inj (hat'.symm.trans hRootAt)
      rw [← hrow, this]
    · have := hRootValid.rows_strict index p.root.index _ _ (by rw [hRootColG]; exact hat')
        (by rw [hRootColG]; exact hRootAt) h
      rw [← hrow]; exact this
  by_cases hEq : p.rootCell.row = cX.row
  · -- the top source node lies at the root row: the lift is the identity
    have hlift : Row.lift (execution.copy.data.marker_data _ hm).current.row
        (execution.copy.data.marker_data _ hm).targetCell.row cX.row = cX.row := by
      by_cases hZ : (execution.copy.data.marker_data _ hm).current.row = 0
      · rw [execution.copy.data.target_zero hm hZ, hZ]
        exact Row.lift_identity (Row.zero_le _)
      · have hPos : 0 < (execution.copy.data.marker_data _ hm).current.row :=
          lt_of_le_of_ne (Row.zero_le _) (Ne.symm hZ)
        obtain ⟨index, ⟨a⟩⟩ := execution.copy.state.actual_marker_root_interval hl hm hMarkerRead hPos
        have hTarget : a.target.row = (execution.copy.data.marker_data _ hm).targetCell.row :=
          Except.ok.inj (a.ambient_query.symm.trans (execution.copy.data.marker_data _ hm).reference)
        have hlt : index < p.root.index := by
          rcases Nat.lt_or_ge index p.root.index with h | h
          · exact h
          · have he : index = p.root.index := le_antisymm a.root_prefix h
            have := (hIntervalRow index a).1 he
            rw [this, hEq] at hClt
            exact absurd hClt (lt_irrefl _)
        have hcap := a.higher_prefix_barrier iniCol p.root.index p.rootCell hIniCol hlt le_rfl hIniAt
        rw [← hTarget]
        exact Row.lift_eq_of_ge_cap a.target_lower a.target_below (by rw [← hEq]; exact hcap)
    rw [hlift, ← hBrow, ← hEq]
  · -- the root row is a marker row below the source: the marker of the source is at the root row
    have hlt0 : p.rootCell.row < cX.row := lt_of_le_of_ne hC0y hEq
    obtain ⟨col0, i0, c0, hcol0, hc0, hc0row, hmark0⟩ := root_row_marker p hl hlt0 hyτ
    have hcol0' : col0 = nodesX := Option.some.inj (hcol0.symm.trans hX)
    rw [hcol0'] at hc0
    have hi0k : i0 < k := by
      rcases Nat.lt_or_ge i0 k with h | h
      · exact h
      · exfalso
        rcases Nat.eq_or_lt_of_le h with h' | h'
        · subst h'
          rw [hc0] at hcX
          rw [Option.some.inj hcX] at hc0row
          exact hEq hc0row.symm
        · have := hStrict _ _ _ _ hcX hc0 h'
          rw [hc0row] at this
          exact absurd (lt_of_le_of_lt hC0y this) (lt_irrefl _)
    have hi0m : i0 ≤ execution.copy.read.marker.index := by
      by_contra hne
      have hb := execution.copy.read.no_between i0 (by omega) (by omega)
      apply hb
      apply List.mem_map.mpr
      refine ⟨⟨f.length, i0⟩, ?_, rfl⟩
      change ⟨f.length, i0⟩ ∈ p.marked[execution.source.1.val]?.getD []
      rw [hs1]
      exact hmark0
    have hCge : p.rootCell.row ≤ (execution.copy.data.marker_data _ hm).current.row := by
      rcases Nat.eq_or_lt_of_le hi0m with h | h
      · have h' : nodesX[i0]? = some (execution.copy.data.marker_data _ hm).current :=
          (by rw [h] : nodesX[i0]? = nodesX[execution.copy.read.marker.index]?).trans hCurAt
        rw [hc0] at h'
        rw [← hc0row, Option.some.inj h']
      · rw [← hc0row]
        exact (hStrict _ _ _ _ hc0 hCurAt h).le
    have hC0pos : 0 < p.rootCell.row := by
      obtain ⟨rootF, hrefr, hcellr⟩ := Canonical.frame_node_of_cellAt p.restored_root
      have hRReal : Frame.Real rootF := by
        show 0 < rootF.2.val
        have := congrArg Ref.index hrefr
        have := p.root_index_pos hl
        simp only [Frame.ref] at *
        omega
      have h1 := Frame.one_le_height p.reduced_normal.toOrdered hRReal
      rw [show (Frame.ofMountain p.reduced).height rootF = p.rootCell.row from
        congrArg Cell.row hcellr] at h1
      exact Row.zero_lt_one.trans_le h1
    have hPos : 0 < (execution.copy.data.marker_data _ hm).current.row := hC0pos.trans_le hCge
    obtain ⟨index, ⟨a⟩⟩ := execution.copy.state.actual_marker_root_interval hl hm hMarkerRead hPos
    have hTarget : a.target.row = (execution.copy.data.marker_data _ hm).targetCell.row :=
      Except.ok.inj (a.ambient_query.symm.trans (execution.copy.data.marker_data _ hm).reference)
    have hAtEnd : index = p.root.index := by
      rcases Nat.lt_or_ge index p.root.index with h | h
      · have := (hIntervalRow index a).2 h
        exact absurd (lt_of_lt_of_le this hCge) (lt_irrefl _)
      · exact le_antisymm a.root_prefix h
    have hCeq := (hIntervalRow index a).1 hAtEnd
    obtain ⟨b, _, hbTarget, hMem⟩ := execution.copy.state.with_exact_root_cap hl a
    have hcap := b.cap_eq_lastTop_of_boundary hMem hAtEnd
    have hBelow := b.ambient_below
    rw [hcap] at hBelow
    have hStartSize := execution.copy.state.start_size
    rw [hBlock, Nat.one_mul] at hStartSize
    have hCol : origin.start.size - 1 = f.length := by omega
    rw [hCol] at hBelow
    have hNodesB : execution.copy.before[f.length]? = some nodesX :=
      (execution.copy.state.base_ambient f.length hx0).trans hX
    have hBelowK : below execution.copy.before f.length p.lastTop.row = .ok ⟨f.length, k⟩ := by
      cases hup : nodesX[k + 1]? with
      | none =>
        have hk1 : nodesX.size - 1 = k := by
          have h1 := (Array.getElem?_eq_some_iff.mp hcX).1
          have h2 : ¬ k + 1 < nodesX.size := fun h => by
            rw [Array.getElem?_eq_getElem h] at hup; cases hup
          omega
        have := below_eq_of_top hNodesB (by rw [hk1]; exact hcX) hyτ
        rw [hk1] at this
        exact this
      | some up =>
        have hupτ : p.lastTop.row ≤ up.row := by
          by_contra hn
          have := hmax (k + 1) up hup (lt_of_not_ge hn)
          omega
        exact below_eq_of_adjacent execution.copy.data.ambient_valid hNodesB hcX hup hyτ hupτ
    have hRefEq : b.reference = ⟨f.length, k⟩ := Except.ok.inj (hBelow.symm.trans hBelowK)
    have hbT := b.target_ambient_read
    rw [hRefEq, cellAt_ok_iff.mpr ⟨nodesX, hNodesB, hcX⟩] at hbT
    have hbcell : b.target = cX := (Except.ok.inj hbT).symm
    have hK : (execution.copy.data.marker_data _ hm).targetCell.row = cX.row := by
      rw [← hTarget, ← hbTarget, hbcell]
    rw [hK, B_lift_self (hClt.le), hCeq, hBrow]

/-- **(γ)**: no node of column `L` below `ψ(m)` has an equality. -/
def HypTieBelow : Prop :=
  ∀ (f : List Nat) (l : Nat) (hl : 1 < l) (p : Preparation f l) (nodesX : Column) (ks : Nat)
    (cX : Cell),
    p.reduced[f.length]? = some nodesX → 1 ≤ ks → nodesX[ks]? = some cX →
    EqPattern p.reduced f.length nodesX ks p.root p.rootCell p.lastTop.row →
    ∀ (node : (Frame.ofMountain (p.spliceMountain hl 2)).Node)
      (origin : CopiedNodeOrigin p (p.spliceMountain hl 2) node) (execution : ExecutedNodeCopy origin),
      node.1.val = f.length + (f.length - p.root.column) →
      execution.source.1.val = f.length → execution.source.2.val = ks →
      Frame.ref node = execution.copy.outputRef → origin.block = 1 →
      origin.sourceColumn = f.length →
      ∀ (read : EffectiveCopyRead origin.data ks cX origin.column), read.outputIndex = node.2.val →
      ((Frame.ofMountain (p.spliceMountain hl 2)).cell node).row < p.lastTop.row →
      ∀ (nodes : Column),
        (p.spliceMountain hl 2)[f.length + (f.length - p.root.column)]? = some nodes →
        ∀ (j : Nat) (c : Cell), 1 ≤ j → j < node.2.val → nodes[j]? = some c →
          ¬ EqAt (p.spliceMountain hl 2) (f.length + (f.length - p.root.column)) j c

theorem hypTieRest_of_below (hB : HypTieBelow) : HypTieRest := by
  intro f l hl p nodesX ks cX hX hks hcX h2 hPat node origin execution hL hs1 hs2 hRef hBlock hSC
    read hread
  suffices hβ : Row.B ((Frame.ofMountain (p.spliceMountain hl 2)).cell node).row cX.row =
      p.lastTop.row by
    refine ⟨hβ, hB f l hl p nodesX ks cX hX hks hcX hPat node origin execution hL hs1 hs2 hRef
      hBlock hSC read hread ?_⟩
    rw [← hβ]
    exact Row.lt_B _ _
  obtain ⟨cX', hcX', hf, hqc, hv, hBrow⟩ := hPat.2
  have hcc : cX' = cX := Option.some.inj (hcX'.symm.trans hcX)
  subst hcc
  -- maximality of `ks`
  obtain ⟨nodes', k, hX', hk, hPat', hmax⟩ := source_eqPattern_max p hl
  have hn : nodes' = nodesX := Option.some.inj (hX'.symm.trans hX)
  rw [hn] at hPat' hmax
  have hkk : k = ks := eqPattern_unique hPat' hPat hk hks
  subst hkk
  -- the source node in the frame
  let F := Frame.ofMountain p.reduced
  have hNormal : F.Normal := build_normal_of_success p.reduced_build
  have hmRef : Frame.ref execution.source = ⟨f.length, k⟩ := congrArg₂ Ref.mk hs1 hs2
  have hmCell : F.cell execution.source = cX' := by
    have h1 := Canonical.cellAt_of_frame_node p.reduced execution.source
    rw [hmRef, cellAt_ok_iff.mpr ⟨nodesX, hX, hcX⟩] at h1
    exact (Except.ok.inj h1).symm
  have hmValue : F.value execution.source = cX'.value := congrArg Cell.value hmCell
  have hmHeight : F.height execution.source = cX'.row := congrArg Cell.row hmCell
  obtain ⟨parent, hParent⟩ := hNormal.parent_exists (by rw [hmValue]; omega)
  have hf' : findParentAux p.reduced (F.value execution.source + 1) execution.source.1.val
      (Frame.ref execution.source) = .ok p.root := by
    rw [hmValue, hmRef, hs1]
    exact hf
  obtain ⟨q, z, hQ, hpath, hzr, _, hPz⟩ := eqAt_frame_path hNormal.toOrdered execution.source parent
    hParent hf' hqc (by rw [hmValue]; exact hv)
  have hzCell : F.cell z = p.rootCell := by
    have h1 := Canonical.cellAt_of_frame_node p.reduced z
    rw [hzr, p.restored_root] at h1
    exact (Except.ok.inj h1).symm
  have hC0y : p.rootCell.row ≤ cX'.row := by
    have h1 := parentPath_height_le hNormal.toOrdered hpath
    have h2 := Frame.Q_height_le hNormal.toOrdered hQ
    rw [← hmHeight, ← congrArg Cell.row hzCell]
    exact h1.trans h2
  have hunm : ¬ BucketMem p.marked f.length ⟨f.length, k⟩ := by
    have hzc : z.1.val = p.root.column := congrArg Ref.column hzr
    have hFixed : parent.1.val < p.root.column := by
      have := Frame.P_column_lt hNormal.toOrdered hPz
      omega
    have := p.fixed_parent_not_marked hParent hFixed
    rw [hs1, hmRef] at this
    exact this
  have hyτ : cX'.row < p.lastTop.row := by rw [← hBrow]; exact Row.lt_B _ _
  exact top_copy_B hl p hX hcX hBrow hC0y hyτ hmax hunm node origin execution hs1 hs2 hRef hBlock

/-- **Top theorem with the leaves `HypTieBelow` and `HypTieOne`.** -/
theorem omegaType_eq_weak_of_66pos_below_TR (h66 : Hyp66pos) (hB : HypTieBelow)
    (h1 : HypTieOne) (htr : HypTRw) : WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_66pos_rest_TR h66 (hypTieRest_of_below hB) h1 htr

end WyPto.Chain

#print axioms WyPto.Chain.B_lift_self
#print axioms WyPto.Chain.root_row_marker
#print axioms WyPto.Chain.top_copy_B
#print axioms WyPto.Chain.hypTieRest_of_below
#print axioms WyPto.Chain.omegaType_eq_weak_of_66pos_below_TR
