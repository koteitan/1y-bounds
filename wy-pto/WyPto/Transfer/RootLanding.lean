import WyPto.Transfer.BoundaryCut

/-!
# Destinations of a tie at or left of the frame root

In the root column the source and the boundary node at the cut
either have equal values or are joined by a path. Thus a tie has
only two possible destinations, also at high cuts.
-/

namespace WyPto.Chain

open OmegaY OmegaY.Canonical OmegaY.Expansion OmegaY.Geometry OmegaY.Geometry.Frame

variable {f : List Nat} {l n k : Nat} {p : Preparation f l} {R : Mountain}
    {v : (Frame.ofMountain R).Node} {o : CopiedNodeOrigin p R v}

theorem lands_left (ex : ExecutedNodeCopy o) (hl : 1 < l) (hn : 0 < n)
    (hRun : expandDiagram (f ++ [l]) n = .ok R)
    (hr : Real ex.source) (hm : ¬ BucketMem p.marked ex.source.1.val (Frame.ref ex.source))
    (href : Frame.ref v = ex.copy.outputRef)
    (h : Lands p.reduced ex.source k) (hk : k < p.root.column) : Lands R v k := by
  have hV := expandDiagram_valid_of_success (build_success_legal p.initial_build) hRun
  have pres := p.expandDiagram_reduced_preserved hl hn hRun
  obtain ⟨q, z, hq, path, hzc, hz, hv⟩ := fixed_tie_path ex hl hRun hr href h hk.le
  have hpos := (build_normal_of_success p.reduced_build).real_positive ex.source hr
  have hvr := Frame.real_of_value_pos hV.toOrdered (u := v) (hpos.trans_eq hv.symm)
  obtain ⟨a, ha, path'⟩ := path_into_left ex hl hRun hr hm href hvr pres hq path (hzc.trans_lt hk)
  have hval := (congrArg Cell.value (pres.mapNode_cell z)).trans hz
  have hit := lands_of_path hV.toOrdered ha path' (hpos.trans_eq hval.symm) (hval.trans hv.symm)
  rwa [pres.mapNode_column, hzc] at hit

private theorem first_boundary (hl : 1 < l) {start : Mountain}
    (he : start = p.reduced) (hs : MountainValid start)
    {cut : Row} (hcut : (1 : Row) ≤ cut) (ht : cut < p.lastTop.row)
    {z : (Frame.ofMountain p.reduced).Node} (hz : Frame.ref z = p.root)
    (hzf : frontierAt p.reduced_valid.toOrdered cut hcut z.1 = z)
    {b : (Frame.ofMountain start).Node} (hb : b.1.val = start.size - 1)
    (hbf : frontierAt hs.toOrdered cut hcut b.1 = b)
    (ps : PreservesColumns start R) (pres : PreservesColumns p.reduced R)
    (hV : MountainValid R) :
    ParentPath (Frame.ofMountain R) (ps.mapNode b) (pres.mapNode z) ∨
      (Frame.ofMountain start).value b = (Frame.ofMountain p.reduced).value z := by
  subst start
  rw [p.reduced_size_eq, Nat.add_sub_cancel] at hb
  rcases root_front_low hl hcut ht hz hzf hb hbf with path | hv
  · exact .inl (pres.mapNode_parentPath hs.toOrdered hV.toOrdered path)
  · exact .inr hv

theorem lands_root (ex : ExecutedNodeCopy o) (hl : 1 < l) (hn : 0 < n)
    (hRun : expandDiagram (f ++ [l]) n = .ok R) (hblock : o.block = 1)
    (hr : Real ex.source) (hm : ¬ BucketMem p.marked ex.source.1.val (Frame.ref ex.source))
    (href : Frame.ref v = ex.copy.outputRef)
    (h : Lands p.reduced ex.source p.root.column) :
    Lands R v p.root.column ∨ Lands R v f.length := by
  have hV := expandDiagram_valid_of_success (build_success_legal p.initial_build) hRun
  have pres := p.expandDiagram_reduced_preserved hl hn hRun
  obtain ⟨q, z, hq, path, hzc, hz, hv⟩ := fixed_tie_path ex hl hRun hr href h le_rfl
  have hpos := (build_normal_of_success p.reduced_build).real_positive ex.source hr
  have fixed : ∀ a, (Frame.ofMountain R).Q v = some a →
      ParentPath (Frame.ofMountain R) a (pres.mapNode z) → Lands R v p.root.column := by
    intro a ha hp
    have hval := (congrArg Cell.value (pres.mapNode_cell z)).trans hz
    have hit := lands_of_path hV.toOrdered ha hp (hpos.trans_eq hval.symm) (hval.trans hv.symm)
    rwa [pres.mapNode_column, hzc] at hit
  by_cases hi : z.2.val < p.root.index
  · obtain ⟨a, ha, hp⟩ := path_through_root ex hl hRun hr hm href pres hq path hzc
      (.refl _) (.inl hi)
    exact .inl (fixed a ha hp)
  obtain ⟨a, b, cut, ha, hb, hfront, ab, hzf⟩ :=
    path_to_root_front ex hl hRun hr hm href hq path hzc
  let ps := o.state.start_preserved.trans ((PreservesColumns.push o.before o.column).trans o.preserved)
  have he : o.start = p.reduced := by
    have hh := o.start_run
    rw [hblock] at hh
    simp only [Nat.sub_self, List.range_zero, List.forIn_nil] at hh
    exact (Except.ok.inj hh).symm
  have cases' : ParentPath (Frame.ofMountain R) (ps.mapNode b) (pres.mapNode z) ∨
      (Frame.ofMountain o.start).value b = (Frame.ofMountain p.reduced).value z := by
    rcases lt_or_ge ((Frame.ofMountain R).height v) p.lastTop.row with hlo | hhi
    · have hi' : z.2.val = p.root.index := by
        by_contra hn'
        have hle : (Frame.ofMountain p.reduced).height z ≤ (Frame.ofMountain R).height v := by
          simpa only [hzf] using (frontierAt_spec p.reduced_valid.toOrdered cut z.1).2.2.1
        exact not_lt_of_ge (p.root_node_after_badRoot_is_high hl hzc (by omega)) (hle.trans_lt hlo)
      exact first_boundary hl he o.state.start_valid cut hlo (congrArg₂ Ref.mk hzc hi')
        hzf hb hfront ps pres hV
    · exact .inr (p.blocks_root_value_at_frontiers hl o.start_run o.state.start_valid
        cut hhi hzc hzf hb hfront)
  rcases cases' with hp | hval
  · exact .inl (fixed a ha (ab.trans hp))
  · have hvb := (congrArg Cell.value (ps.mapNode_cell b)).trans (hval.trans hz)
    have hit := lands_of_path hV.toOrdered ha ab (hpos.trans_eq hvb.symm) (hvb.trans hv.symm)
    right
    have hb' : b.1.val = f.length := hb.trans (by rw [he, p.reduced_size_eq]; omega)
    change Lands R v (ps.mapNode b).1.val at hit
    rwa [ps.mapNode_column, hb'] at hit

end WyPto.Chain

#print axioms WyPto.Chain.lands_left
#print axioms WyPto.Chain.lands_root
