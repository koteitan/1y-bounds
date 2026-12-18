import WyPto.Transfer.TopFixed

/-!
# Fixed fathers at arbitrary heights

At a high cut the last column and the root column have corresponding
frontiers with equal values and the same father. If a search passes
through the root column, it therefore rejoins the original path on
its next step.
-/

namespace WyPto.Chain

open OmegaY OmegaY.Canonical OmegaY.Expansion OmegaY.Geometry OmegaY.Geometry.Frame

variable {f : List Nat} {l n k : Nat} {p : Preparation f l} {R : Mountain}
    {v : (Frame.ofMountain R).Node} {o : CopiedNodeOrigin p R v}

theorem fixed_copy_value (ex : ExecutedNodeCopy o) (hl : 1 < l)
    (hRun : expandDiagram (f ++ [l]) n = .ok R)
    {par : (Frame.ofMountain p.reduced).Node}
    (hp : (Frame.ofMountain p.reduced).P ex.source = some par) (hfix : par.1.val < p.root.column)
    (href : Frame.ref v = ex.copy.outputRef) :
    (Frame.ofMountain R).value v = (Frame.ofMountain p.reduced).value ex.source := by
  have hread := cellAt_frame_node R v
  rw [href, ex.copy.output_read] at hread
  exact (congrArg Cell.value (Except.ok.inj hread).symm).trans
    (ex.copy.value_of_fixed_parent_expansion hl (build_success_legal p.initial_build) hRun hp hfix)

theorem fixed_tie_path (ex : ExecutedNodeCopy o) (hl : 1 < l)
    (hRun : expandDiagram (f ++ [l]) n = .ok R)
    (hr : Real ex.source) (href : Frame.ref v = ex.copy.outputRef)
    (h : Lands p.reduced ex.source k) (hk : k ≤ p.root.column) :
    let F := Frame.ofMountain p.reduced
    ∃ q z : F.Node, F.Q ex.source = some q ∧ ParentPath F q z ∧ z.1.val = k ∧
      F.value z = F.value ex.source ∧ (Frame.ofMountain R).value v = F.value ex.source := by
  have hN := build_normal_of_success p.reduced_build
  obtain ⟨r, c, hf, hc, hv, rfl⟩ := h
  by_cases hlarge : 1 < (Frame.ofMountain p.reduced).value ex.source
  · obtain ⟨par, hp⟩ := hN.parent_exists hlarge
    obtain ⟨q, z, hq, path, hz, hzv, hpz⟩ := eqAt_frame_path hN.toOrdered ex.source par hp hf hc hv
    have hzc : z.1.val = r.column := congrArg Ref.column hz
    have hfix := ((Frame.P_column_lt hN.toOrdered hpz).trans_eq hzc).trans_le hk
    exact ⟨q, z, hq, path, hzc, hzv, fixed_copy_value ex hl hRun hp hfix href⟩
  have h1 := le_antisymm (le_of_not_gt hlarge) (hN.real_positive ex.source hr)
  rw [h1] at hf
  obtain ⟨q, z, hq, path, hz, hz1⟩ := source_two_path hN.toOrdered ex.source hr hf
  exact ⟨q, z, hq, path, congrArg Ref.column hz, hz1.trans h1.symm,
    (copy_one ex.copy hl hr h1 href).trans h1.symm⟩

theorem noeq_unmarked_copy (ex : ExecutedNodeCopy o) (hl : 1 < l) (hn : 0 < n)
    (hRun : expandDiagram (f ++ [l]) n = .ok R)
    (hm : ¬ BucketMem p.marked ex.source.1.val (Frame.ref ex.source))
    {par : (Frame.ofMountain p.reduced).Node}
    (hp : (Frame.ofMountain p.reduced).P ex.source = some par)
    (href : Frame.ref v = ex.copy.outputRef) (hno : NoEqAt p.reduced ex.source) :
    NoEqAt R v := by
  by_cases hge : p.root.column ≤ par.1.val
  · exact noeq_of_parent_ge ex hl hRun hm hp hge href hno
  by_cases hlow : (Frame.ofMountain R).height v < p.lastTop.row
  · exact ex.nonmarker_noeq hl hn hRun hm hp hlow href hno
  by_cases hd : (Frame.ofMountain p.reduced).Q ex.source = some par
  · exact WyPto.Tie.nonmarker_direct_noeq ex hl hRun hm hp hd href
  have hfix := lt_of_not_ge hge
  have hF := p.reduced_valid.toOrdered
  rcases WyPto.Tie.fixed_nondirect_eq_cases ex hl hRun hp hd hfix href with
    ⟨_, _, ⟨_, hq, path⟩, hpz, _, _, hne⟩ | ⟨packet, hle⟩
  · exact hne (fun h => ne_of_noEqAt hF hno hp hq path hpz h.symm)
  let G := Frame.ofMountain R
  have hLegal := build_success_legal p.initial_build
  have hV := expandDiagram_valid_of_success hLegal hRun
  have pres := p.expandDiagram_reduced_preserved hl hn hRun
  let final := packet.extend o.preserved
  have hcur : final.pair.u = v := Executable.ref_injective _
    (final.pair.u_ref.trans ((final.pair.uCopy.unique ex.copy).1.trans href.symm))
  have hpar : Frame.ref final.pair.parent = Frame.ref par := by
    rcases final.pair.parent_origin with ⟨_, he, _⟩ | ⟨he, _⟩ | ⟨hr, _⟩
    · exact he
    · exact False.elim (ne_of_lt hfix he)
    · exact False.elim (lt_asymm hr hfix)
  have he : final.pair.parent = pres.mapNode par :=
    Executable.ref_injective _ (hpar.trans (pres.mapNode_ref par).symm)
  have hvr : Real v := hcur ▸ final.pair.u_real
  have hpv : G.P v = some (pres.mapNode par) := by
    rw [← expandDiagram_rawParent_eq_P hLegal hRun hvr, ← hcur, ← he]
    exact final.pair.u_parent
  have hr := Frame.real_of_value_pos hF ((Frame.P_value hF hp).1.trans (Frame.P_value hF hp).2)
  have hlt := lt_of_le_of_ne packet.source_value
    (Ne.symm (ne_of_noEqAt hF hno hp packet.source_candidate packet.source_path packet.source_last_parent))
  have hv := fixed_copy_value ex hl hRun hp hfix href
  rcases eq_or_lt_of_le hle with hroot | hleft
  · obtain ⟨a, b, cut, ha, hb, hf, path, hz⟩ := path_to_root_front ex hl hRun hr hm href
      packet.source_candidate packet.source_path hroot
    let ps := o.state.start_preserved.trans ((PreservesColumns.push o.before o.column).trans o.preserved)
    have hh := le_of_not_gt hlow
    have hedge := high_front_edge (o := o) hl cut hh hroot hz hb hf packet.source_last_parent
    have hknown : ∀ a b : G.Node, a.1.val < o.start.size → Real a →
        G.rawParent a = some b → G.P a = some b := by
      intro a b _ hreal hraw
      rw [← expandDiagram_rawParent_eq_P hLegal hRun hreal]
      exact hraw
    have hs := p.blocks_normal_of_left_recognition hl o.start_run ps hV.toOrdered hknown
    have hbr : Real b := hf ▸ (frontierAt_spec o.state.start_valid.toOrdered cut b.1).2.1
    have hbp : (Frame.ofMountain o.start).P b = some (o.state.base_preserved.mapNode par) :=
      (hs.rawParent_eq_P hbr).symm.trans (hedge.rawParent rfl (o.state.base_preserved.mapNode_ref par))
    have heq : ps.mapNode (o.state.base_preserved.mapNode par) = pres.mapNode par :=
      Executable.ref_injective _ ((ps.mapNode_ref _).trans
        ((o.state.base_preserved.mapNode_ref par).trans (pres.mapNode_ref par).symm))
    have edge := ps.mapNode_P hs.toOrdered hV.toOrdered hbp
    rw [heq] at edge
    have hval := p.blocks_root_value_at_frontiers hl o.start_run o.state.start_valid cut hh
      hroot hz hb hf
    exact fun _ _ => no_eq_of_record hV.toOrdered hvr hpv ha path edge
      ((hv.trans_lt hlt).trans_eq ((congrArg Cell.value (ps.mapNode_cell b)).trans hval).symm)
  · obtain ⟨a, ha, path⟩ := path_into_left ex hl hRun hr hm href hvr pres
      packet.source_candidate packet.source_path hleft
    have edge := pres.mapNode_P hF hV.toOrdered packet.source_last_parent
    exact fun _ _ => no_eq_of_record hV.toOrdered hvr hpv ha path edge
      ((hv.trans_lt hlt).trans_eq (congrArg Cell.value (pres.mapNode_cell _)).symm)

end WyPto.Chain

#print axioms WyPto.Chain.noeq_unmarked_copy
