import WyPto.Transfer.FixedTie

/-!
# First equality at an unmarked source

A marker later in the source cannot precede the effective image of
the tie. In particular only earlier source indices can yield earlier
ties. Every earlier source has a father. The no-equality theorem for
unmarked copies applies at arbitrary heights.
-/

namespace WyPto.Chain

open OmegaY OmegaY.Canonical OmegaY.Expansion OmegaY.Geometry

private theorem before_later_marker {A : Mountain} {marked : Array (List Ref)}
    {refs : List Ref} {j w cr i : Nat} {d : ColumnCopyData A marked refs j w cr}
    {x : Cell} {c : Column} (r : EffectiveCopyRead d i x c)
    {m : Ref} (hm : m ∈ d.bucket) (hi : i < m.index) :
    r.outputCell.row < (d.marker_data m hm).current.row := by
  let lo := d.marker_data r.marker r.marker_mem
  let up := d.marker_data m hm
  have hlt := d.source_valid.rows_strict _ _ _ _ r.source_at up.current_at hi
  obtain ⟨_, ht, hc⟩ :=
    d.reference_caps r.marker r.marker_mem m hm (r.marker_before.trans_lt hi)
  have hfix : Row.lift lo.current.row lo.targetCell.row up.current.row = up.current.row :=
    Row.lift_eq_of_ge_cap lo.target_lower ht hc
  rw [r.output_row, ← hfix]
  exact Row.lift_strictMono r.source_lower hlt

variable {f : List Nat} {l k n : Nat} {p : Preparation f l} {R : Mountain}
    {s : (Frame.ofMountain p.reduced).Node} {u : (Frame.ofMountain R).Node}

theorem effective_below (hl : 1 < l) (hn : 0 < n)
    (hRun : expandDiagram (f ++ [l]) n = .ok R)
    (ht : FirstTie p.reduced s k)
    (hm : ¬ BucketMem p.marked s.1.val (Frame.ref s))
    (o : CopiedNodeOrigin p R u) (hb : o.block = 1) (hs : o.sourceColumn = s.1.val)
    (read : EffectiveCopyRead o.data s.2.val ((Frame.ofMountain p.reduced).cell s) o.column)
    (hread : read.outputIndex = u.2.val)
    (v : (Frame.ofMountain R).Node) (hc : v.1.val = u.1.val) (hv : Frame.Real v)
    (hi : v.2.val < u.2.val) : NoEqAt R v := by
  have hV := expandDiagram_valid_of_success (build_success_legal p.initial_build) hRun
  have hN := build_normal_of_success p.reduced_build
  have hlt := (index_lt_iff_height_lt hV.toOrdered hc).mp hi
  let ov := o.retarget v (Fin.ext hc)
  cases ov.origin with
  | referenceGap m h gap x hf hmem hshape _ _ =>
    exact ov.reference_gap_noEq hl hRun h hf hmem hshape
  | physicalMarker m h copied _ hrow hshape =>
    have hx : (Frame.ofMountain R).height v = (o.data.marker_data m h).current.row :=
      hshape.1.symm.trans hrow
    have hu : (Frame.ofMountain R).cell u = read.outputCell := by
      have h := read.output_at
      rw [hread, o.node_read] at h
      exact Option.some.inj h
    have hbefore : m.index < s.2.val := by
      rcases lt_trichotomy m.index s.2.val with h1 | h1 | h1
      · exact h1
      · have he : m = Frame.ref s := congrArg₂ Ref.mk ((o.data.marker_columns m h).trans hs) h1
        apply False.elim
        apply hm
        change Frame.ref s ∈ p.marked[s.1.val]?.getD []
        rw [← he, ← hs]; exact h
      · rw [hx, Frame.height, hu] at hlt
        exact False.elim (lt_asymm hlt (before_later_marker read h h1))
    have hvs : (Frame.ofMountain R).height v < (Frame.ofMountain p.reduced).height s := by
      rw [hx]
      exact o.data.source_valid.rows_strict _ _ _ _ (o.data.marker_data m h).current_at
        read.source_at hbefore
    have hsrc : cellAt p.reduced m = .ok (o.data.marker_data m h).current := by
      apply cellAt_ok_iff.mpr
      exact ⟨o.data.sources, by rw [o.data.marker_columns m h]; exact o.source_read,
        (o.data.marker_data m h).current_at⟩
    obtain ⟨x, hxm, hle⟩ := p.marker_cell_row_bound (show BucketMem p.marked o.sourceColumn m from h)
    rw [← Except.ok.inj (hxm.symm.trans hsrc)] at hx
    have hlow := hx.trans_le hle |>.trans_lt (p.root_row_lt_top hl)
    have hsc := o.source_right.trans_eq hs
    have hsize := o.source_bound
    rw [hs, p.reduced_size_eq] at hsize
    have hvc := hc.trans (o.target_column.symm.trans o.state.size_eq)
    rw [hb, Nat.one_mul, p.reduced_block_width, hs] at hvc
    exact below_source_noeq hl hn hRun ht hsc (by omega) hvc hv hlow hvs
  | effective i x r hout _ hunm =>
    let r' : EffectiveCopyRead o.data i x o.column := r
    have hri : r'.outputIndex < read.outputIndex := hout.trans_lt (hi.trans_eq hread.symm)
    have hbefore : i < s.2.val := by
      rcases lt_trichotomy i s.2.val with h | h | h
      · exact h
      · subst i
        have he := Option.some.inj (r'.source_at.symm.trans read.source_at)
        subst x
        exact False.elim (hri.ne (r'.unique read).2.1)
      · exact False.elim (lt_asymm hri (read.output_index_lt r' h))
    obtain ⟨ex, hidx, href⟩ := ov.effective_execution r hout
    have hsr : Frame.Real ex.source := by
      change 0 < ex.source.2.val
      change 0 < v.2.val at hv
      cases i with
      | zero => have := r.output_index_zero; omega
      | succ => omega
    have hnot : ¬ BucketMem p.marked ex.source.1.val (Frame.ref ex.source) := by
      intro h
      apply hunm
      refine List.mem_map.mpr ⟨Frame.ref ex.source, ?_, hidx⟩
      change Frame.ref ex.source ∈ p.marked[ov.sourceColumn]?.getD []
      rw [← ex.source_column]
      exact h
    have hcol : ex.source.1.val = s.1.val := ex.source_column.trans hs
    have hidx' := hidx.trans_lt hbefore
    obtain ⟨q, hq, hqk⟩ := candidate_of_lands hN.toOrdered ht.lands
    obtain ⟨par, hp, _⟩ := parent_bound_of_candidate hN hq hqk hcol hsr hidx'
    have hno := ht.below _ hcol hsr hidx'
    exact noeq_unmarked_copy ex hl hn hRun hnot hp href hno

/-- The destination may depend on the height of the effective copy. -/
theorem effective_firstTie_some (hl : 1 < l) (hn : 0 < n)
    (hRun : expandDiagram (f ++ [l]) n = .ok R)
    (ht : FirstTie p.reduced s k) (hr : p.root.column < s.1.val) (hx : s.1.val ≤ f.length)
    (hsize : s.1.val + (f.length - p.root.column) < R.size)
    (hm : ¬ BucketMem p.marked s.1.val (Frame.ref s))
    {P : Nat → Prop}
    (hit : ∀ (v : (Frame.ofMountain R).Node) (ov : CopiedNodeOrigin p R v)
      (ex : ExecutedNodeCopy ov), ov.block = 1 → ex.source = s →
        Frame.ref v = ex.copy.outputRef → ∃ j, P j ∧ Lands R v j) :
    ∃ v : (Frame.ofMountain R).Node,
      v.1.val = s.1.val + (f.length - p.root.column) ∧ ∃ j, P j ∧ FirstTie R v j := by
  obtain ⟨u, o, hu, hb, hs⟩ := origin_exists hl hn hRun hr hx hsize
  have hsource : o.data.sources[s.2.val]? = some ((Frame.ofMountain p.reduced).cell s) := by
    obtain ⟨nodes, hnodes, hcell⟩ := cellAt_ok_iff.mp (cellAt_frame_node p.reduced s)
    have he : nodes = o.data.sources :=
      Option.some.inj (hnodes.symm.trans (by change p.reduced[s.1.val]? = _; rw [← hs]; exact o.source_read))
    subst nodes
    exact hcell
  obtain ⟨hNo, hPP, hPL⟩ := o.state.column_data_parent_inputs hl o.source_bound o.data
  obtain ⟨read⟩ := o.data.effective_copy_read hPP hPL hNo o.copy_run hsource
  have hcell : cellAt R ⟨u.1.val, read.outputIndex⟩ = .ok read.outputCell :=
    cellAt_ok_iff.mpr ⟨o.column, o.column_read, read.output_at⟩
  obtain ⟨v, hv, _⟩ := Canonical.frame_node_of_cellAt hcell
  have hcol : v.1.val = u.1.val := congrArg Ref.column hv
  have hi : v.2.val = read.outputIndex := congrArg Ref.index hv
  let ov := o.retarget v (Fin.ext hcol)
  obtain ⟨ex, idx, href⟩ := ov.effective_execution read hi.symm
  have he : ex.source = s :=
    Executable.ref_injective _ (congrArg₂ Ref.mk (ex.source_column.trans hs) idx)
  have hreal : Frame.Real v := (read.output_real ht.real).trans_eq hi.symm
  obtain ⟨j, hj, hit'⟩ := hit v ov ex hb he href
  exact ⟨v, hcol.trans hu, j, hj, hreal, hit',
    effective_below hl hn hRun ht hm ov hb hs read hi.symm⟩

theorem effective_firstTie (hl : 1 < l) (hn : 0 < n)
    (hRun : expandDiagram (f ++ [l]) n = .ok R)
    (ht : FirstTie p.reduced s k) (hr : p.root.column < s.1.val) (hx : s.1.val ≤ f.length)
    (hsize : s.1.val + (f.length - p.root.column) < R.size)
    (hm : ¬ BucketMem p.marked s.1.val (Frame.ref s))
    {j : Nat}
    (hit : ∀ (v : (Frame.ofMountain R).Node) (ov : CopiedNodeOrigin p R v)
      (ex : ExecutedNodeCopy ov), ov.block = 1 → ex.source = s →
        Frame.ref v = ex.copy.outputRef → Lands R v j) :
    ∃ v : (Frame.ofMountain R).Node,
      v.1.val = s.1.val + (f.length - p.root.column) ∧ FirstTie R v j := by
  obtain ⟨v, hv, _, rfl, ht'⟩ := effective_firstTie_some hl hn hRun ht hr hx hsize hm
    (P := fun i => i = j) (fun v ov ex hb he href => ⟨j, rfl, hit v ov ex hb he href⟩)
  exact ⟨v, hv, ht'⟩

/-- All nonterminal ties landing to the right of the frame root.
This includes high rows and both moving and fixed fathers. -/
theorem firstTie_right (hl : 1 < l) (hn : 0 < n)
    (hRun : expandDiagram (f ++ [l]) n = .ok R)
    (ht : FirstTie p.reduced s k) (hr : p.root.column < s.1.val) (hx : s.1.val ≤ f.length)
    (hsize : s.1.val + (f.length - p.root.column) < R.size)
    (hk : p.root.column < k) (hv : 1 < (Frame.ofMountain p.reduced).value s) :
    ∃ v : (Frame.ofMountain R).Node,
      v.1.val = s.1.val + (f.length - p.root.column) ∧
      FirstTie R v (k + (f.length - p.root.column)) := by
  by_cases hm : BucketMem p.marked s.1.val (Frame.ref s)
  · exact (marker_firstTie hl hn hRun ht hr hx hsize hm).2
  apply effective_firstTie hl hn hRun ht hr hx hsize hm
  intro v ov ex hb he href
  obtain ⟨par, hp⟩ := (build_normal_of_success p.reduced_build).parent_exists hv
  have hlnd := lands_right ex hl hRun (by rw [he]; exact hm)
    (par := par) (by rw [he]; exact hp) href (by rw [he]; exact ht.lands) hk
  rw [hb, Nat.one_mul, p.reduced_block_width] at hlnd
  exact hlnd

end WyPto.Chain

#print axioms WyPto.Chain.effective_firstTie
#print axioms WyPto.Chain.firstTie_right
