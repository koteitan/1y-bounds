import WyPto.Transfer.FirstTie

/-!
# Roots detected at a marker

A physical marker stays at its source height. All lower output cells
are either fills or come from strictly lower source cells. This makes
the first equality at such a marker stable under the frame step.
-/

namespace WyPto.Chain

open OmegaY OmegaY.Canonical OmegaY.Expansion OmegaY.Geometry

variable {f : List Nat} {l k y : Nat} {p : Preparation f l} {R : Mountain}
    {s : (Frame.ofMountain p.reduced).Node} {u : (Frame.ofMountain R).Node}

theorem origin_first (o : CopiedNodeOrigin p R u) (hy' : y ≤ f.length)
    (hc : u.1.val = y + (f.length - p.root.column)) :
    o.block = 1 ∧ o.sourceColumn = y := by
  have hd := o.target_column
  have hs := o.state.size_eq
  have hr := o.source_right
  have hb := o.source_bound
  have hp := o.block_pos
  rw [p.reduced_block_width] at hs
  rw [p.reduced_size_eq] at hb
  have h1 : o.block = 1 := by
    by_contra hn
    have hm := Nat.mul_le_mul_right (f.length - p.root.column) (show 2 ≤ o.block by omega)
    rw [Nat.two_mul] at hm
    omega
  rw [h1, Nat.one_mul] at hs
  exact ⟨h1, by omega⟩

private theorem parent_below {F : Frame} (hF : F.Normal) {a b : F.Node}
    (hc : a.1.val = b.1.val) (hr : Frame.Real a) (hi : a.2.val < b.2.val) :
    ∃ v, F.P a = some v := by
  have hh : a.2.val + 1 < F.length a.1 := by
    exact Nat.lt_of_le_of_lt hi (b.2.isLt.trans_eq (congrArg F.length (Fin.ext hc.symm)))
  let w : F.Node := ⟨a.1, ⟨a.2.val + 1, hh⟩⟩
  have hup : F.upper a = some w := Frame.upper_of_refs (column := a.1.val)
    (index := a.2.val) rfl rfl
  obtain ⟨v, hv, _⟩ := hF.upper_step a w hr hup
  exact ⟨v, hv⟩

/-- In the first block, the source index is strictly below the first
tie whenever the output height is below the source tie height. -/
theorem below_source_noeq (hl : 1 < l) {n : Nat} (hn : 0 < n)
    (hRun : expandDiagram (f ++ [l]) n = .ok R)
    (ht : FirstTie p.reduced s k) (hr : p.root.column < s.1.val) (hx : s.1.val ≤ f.length)
    (hu : u.1.val = s.1.val + (f.length - p.root.column)) (hReal : Frame.Real u)
    (hLow : (Frame.ofMountain R).height u < p.lastTop.row)
    (hBelow : (Frame.ofMountain R).height u < (Frame.ofMountain p.reduced).height s) :
    NoEqAt R u := by
  have hN := build_normal_of_success p.reduced_build
  have hValid := expandDiagram_valid_of_success (build_success_legal p.initial_build) hRun
  have hnew : p.reduced.size ≤ u.1.val := by rw [p.reduced_size_eq]; omega
  obtain ⟨o⟩ := p.copied_node_origin hl hn hRun hnew
  cases o.origin with
  | referenceGap marker hm gap original hFill hMember hShape _ _ =>
    exact o.reference_gap_noEq hl hRun hm hFill hMember hShape
  | physicalMarker marker hm copied _ hrow hshape =>
    obtain ⟨o', ex, physical, hsr, hmk, href⟩ :=
      o.physical_occurrence hl hValid hReal hm (hshape.1.symm.trans hrow)
    have hcol := ex.source_column.trans (origin_first o' hx hu).2
    have he : (Frame.ofMountain R).cell u = physical.cell := by
      have hc := cellAt_frame_node R u
      rw [href, physical.output_read] at hc
      exact (Except.ok.inj hc).symm
    have he' : (Frame.ofMountain R).height u = (Frame.ofMountain p.reduced).height ex.source :=
      (congrArg Cell.row he).trans physical.source_row
    have hi := (index_lt_iff_height_lt hN.toOrdered hcol).mpr (he'.symm.trans_lt hBelow)
    exact ex.physical_noeq hl hRun physical hsr hmk href (ht.below _ hcol hsr hi)
  | effective i x read hout _ hunm =>
    obtain ⟨ex, hidx, href⟩ := o.effective_execution read hout
    have hcol := ex.source_column.trans (origin_first o hx hu).2
    have he : (Frame.ofMountain R).cell u = ex.copy.read.outputCell := by
      have hc := cellAt_frame_node R u
      rw [href, ex.copy.output_read] at hc
      exact (Except.ok.inj hc).symm
    have hle : (Frame.ofMountain p.reduced).height ex.source ≤ (Frame.ofMountain R).height u :=
      ex.copy.read.source_row_le_output.trans_eq (congrArg Cell.row he.symm)
    have hi := (index_lt_iff_height_lt hN.toOrdered hcol).mpr (hle.trans_lt hBelow)
    have hsr : Frame.Real ex.source := by
      change 0 < ex.source.2.val
      change 0 < u.2.val at hReal
      cases i with
      | zero => have := read.output_index_zero; omega
      | succ => omega
    have hnot : ¬ BucketMem p.marked ex.source.1.val (Frame.ref ex.source) := by
      intro h
      apply hunm
      refine List.mem_map.mpr ⟨Frame.ref ex.source, ?_, hidx⟩
      change Frame.ref ex.source ∈ p.marked[o.sourceColumn]?.getD []
      rw [← ex.source_column]
      exact h
    obtain ⟨par, hp⟩ := parent_below hN hcol hsr hi
    exact ex.nonmarker_noeq hl hn hRun hnot hp hLow href (ht.below _ hcol hsr hi)

/-- Recover the execution of any chosen source in a copied column.
The node indexing the origin is only used to identify the column. -/
theorem source_execution (hl : 1 < l) (o : CopiedNodeOrigin p R u)
    (hs : s.1.val = o.sourceColumn) : ∃ ex : ExecutedNodeCopy o, ex.source = s := by
  obtain ⟨⟨i, hi⟩, j⟩ := s
  change i = o.sourceColumn at hs
  subst i
  let s : (Frame.ofMountain p.reduced).Node := ⟨⟨o.sourceColumn, hi⟩, j⟩
  obtain ⟨nodes, hn, hread⟩ := cellAt_ok_iff.mp (cellAt_frame_node p.reduced s)
  have he : nodes = o.data.sources := Option.some.inj (hn.symm.trans o.source_read)
  subst nodes
  obtain ⟨hNo, hPP, hPL⟩ := o.state.column_data_parent_inputs hl o.source_bound o.data
  obtain ⟨read⟩ := o.data.effective_copy_read hPP hPL hNo o.copy_run hread
  let copy : EffectiveCopyOccurrence p o.block o.start o.references s R :=
    ⟨o.before, o.column, o.state, o.data, read, o.preserved⟩
  exact ⟨⟨s, rfl, copy, rfl, rfl⟩, rfl⟩

theorem origin_exists (hl : 1 < l) {n : Nat} (hn : 0 < n)
    (hRun : expandDiagram (f ++ [l]) n = .ok R)
    (hr : p.root.column < y) (hx : y ≤ f.length)
    (hsize : y + (f.length - p.root.column) < R.size) :
    ∃ (u : (Frame.ofMountain R).Node) (o : CopiedNodeOrigin p R u),
      u.1.val = y + (f.length - p.root.column) ∧ o.block = 1 ∧ o.sourceColumn = y := by
  have hV := expandDiagram_valid_of_success (build_success_legal p.initial_build) hRun
  let j := y + (f.length - p.root.column)
  have h0 : 0 < R[j].size := lt_of_lt_of_le (by decide) (hV j hsize).size_ge_two
  let u : (Frame.ofMountain R).Node := ⟨⟨j, hsize⟩, ⟨0, h0⟩⟩
  have hnew : p.reduced.size ≤ u.1.val := by rw [p.reduced_size_eq]; change _ ≤ j; unfold j; omega
  obtain ⟨o⟩ := p.copied_node_origin hl hn hRun hnew
  exact ⟨u, o, rfl, origin_first o hx rfl⟩

theorem marker_firstTie (hl : 1 < l) {n : Nat} (hn : 0 < n)
    (hRun : expandDiagram (f ++ [l]) n = .ok R)
    (ht : FirstTie p.reduced s k) (hr : p.root.column < s.1.val) (hx : s.1.val ≤ f.length)
    (hsize : s.1.val + (f.length - p.root.column) < R.size)
    (hm : BucketMem p.marked s.1.val (Frame.ref s)) :
    p.root.column < k ∧ ∃ v : (Frame.ofMountain R).Node,
      v.1.val = s.1.val + (f.length - p.root.column) ∧
      FirstTie R v (k + (f.length - p.root.column)) := by
  obtain ⟨u, o, hu, hb, hs⟩ := origin_exists hl hn hRun hr hx hsize
  obtain ⟨ex, he⟩ := source_execution hl o hs.symm
  obtain ⟨physical⟩ := ex.copy.physical_marker_read (by rw [he]; exact hm)
  obtain ⟨v, href, hv⟩ := Canonical.frame_node_of_cellAt physical.output_read
  have hcol : v.1.val = u.1.val :=
    (congrArg Ref.column href).trans ((congrArg Array.size ex.before_eq).trans o.target_column)
  let ov := o.retarget v (Fin.ext hcol)
  let ev : ExecutedNodeCopy ov := ⟨ex.source, ex.source_column, ex.copy, ex.before_eq, ex.column_eq⟩
  have hreal : Frame.Real ev.source := he.symm ▸ ht.real
  have hmk : BucketMem p.marked ev.source.1.val (Frame.ref ev.source) := by
    change BucketMem p.marked ex.source.1.val (Frame.ref ex.source)
    rw [he]; exact hm
  have hland : Lands p.reduced ev.source k := he.symm ▸ ht.lands
  obtain ⟨hrk, hcopy⟩ := (ev.physical_tie hl hRun physical hreal hmk href).2 k hland
  rw [show ov.block = 1 from hb, Nat.one_mul, p.reduced_block_width] at hcopy
  refine ⟨hrk, v, hcol.trans hu, physical.frame_real hreal href, hcopy, ?_⟩
  intro w hw hwreal hi
  have hV := expandDiagram_valid_of_success (build_success_legal p.initial_build) hRun
  have hlt := (index_lt_iff_height_lt hV.toOrdered hw).mp hi
  have hrow : (Frame.ofMountain R).height v = (Frame.ofMountain p.reduced).height s := by
    rw [← he]
    exact (congrArg Cell.row hv).trans physical.source_row
  have hbelow := hlt.trans_eq hrow
  obtain ⟨cell, hc, hle⟩ := p.marker_cell_row_bound hm
  rw [cellAt_frame_node] at hc
  have hlow : (Frame.ofMountain p.reduced).height s < p.lastTop.row := by
    rw [Frame.height, Except.ok.inj hc]
    exact hle.trans_lt (p.root_row_lt_top hl)
  exact below_source_noeq hl hn hRun ht hr hx (hw.trans (hcol.trans hu)) hwreal
    (hbelow.trans hlow) hbelow

end WyPto.Chain

#print axioms WyPto.Chain.marker_firstTie
