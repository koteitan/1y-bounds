import OmegaY.Expansion.ActualHighRootValue
import WyPto.Transfer.TopBoundary

/-!
# Following a search into the fixed part

A path entering the root column must leave it if its endpoint lies
strictly to the left. Even at the highest root, the boundary path
therefore rejoins the original path at the root node's father.
-/

namespace WyPto.Chain

open OmegaY OmegaY.Canonical OmegaY.Expansion OmegaY.Geometry OmegaY.Geometry.Frame

variable {f : List Nat} {l n k : Nat} {p : Preparation f l} {R : Mountain}
    {s : (Frame.ofMountain p.reduced).Node}
    {v : (Frame.ofMountain R).Node} {o : CopiedNodeOrigin p R v}

theorem path_to_root_front (ex : ExecutedNodeCopy o) (hl : 1 < l)
    (hRun : expandDiagram (f ++ [l]) n = .ok R)
    (hr : Frame.Real ex.source) (hm : ¬ BucketMem p.marked ex.source.1.val (Frame.ref ex.source))
    (href : Frame.ref v = ex.copy.outputRef)
    {q x : (Frame.ofMountain p.reduced).Node}
    (hq : (Frame.ofMountain p.reduced).Q ex.source = some q)
    (part : ParentPath (Frame.ofMountain p.reduced) q x)
    (hx : x.1.val = p.root.column) :
    let ps := o.state.start_preserved.trans ((PreservesColumns.push o.before o.column).trans o.preserved)
    ∃ (a : (Frame.ofMountain R).Node) (b : (Frame.ofMountain o.start).Node)
      (cut : (1 : Row) ≤ (Frame.ofMountain R).height v),
      (Frame.ofMountain R).Q v = some a ∧ b.1.val = o.start.size - 1 ∧
      frontierAt o.state.start_valid.toOrdered ((Frame.ofMountain R).height v) cut b.1 = b ∧
      ParentPath (Frame.ofMountain R) a (ps.mapNode b) ∧
      frontierAt p.reduced_valid.toOrdered ((Frame.ofMountain R).height v) cut x.1 = x := by
  let F := Frame.ofMountain p.reduced
  let G := Frame.ofMountain R
  have hN := build_normal_of_success p.reduced_build
  have hF := hN.toOrdered
  have hLegal := build_success_legal p.initial_build
  have hV := expandDiagram_valid_of_success hLegal hRun
  have raw : ∀ a b : G.Node, Real a → G.rawParent a = some b → G.P a = some b := by
    intro a b ha h
    rw [← expandDiagram_rawParent_eq_P hLegal hRun ha]
    exact h
  obtain ⟨a, b, cut, ha, hb, hfront, ab⟩ := ex.top_root_boundary_path hl hRun hr
    (ex.unmarked_indices hm) hq part hx href (fun a b _ => raw a b)
  have hread := cellAt_frame_node R v
  rw [href, ex.copy.output_read] at hread
  have hrow : G.height v = ex.copy.read.outputCell.row :=
    congrArg Cell.row (Except.ok.inj hread).symm
  have hcut := Frame.one_le_height hF hr
  have hqf : frontierAt hF (F.height ex.source) hcut q.1 = q :=
    frontierAt_eq_of_upper_barrier hF hcut (Frame.Q_height_le hF hq)
      (fun _ hu => Frame.Q_upper_gt hF hq hu)
  have hxf := part.frontierAt_of_source_frontier hN hcut hqf
  have spec := frontierAt_spec hF hcut x.1
  have hlo : F.height x ≤ F.height ex.source := by simpa only [hxf] using spec.2.2.1
  have hhi : ∀ up, F.upper x = some up → F.height ex.source < F.height up := by
    simpa only [hxf] using spec.2.2.2.2
  have hxlo := (hlo.trans ex.copy.read.source_row_le_output).trans_eq hrow.symm
  refine ⟨a, b, cut, ha, hb, hfront, ab, frontierAt_eq_of_upper_barrier hF cut hxlo ?_⟩
  intro up hu
  exact hrow.trans_lt (ex.copy.row_lt_root_height hl
    ((congrArg Fin.val (Frame.upper_spec hu).1).trans hx) (hhi up hu))

theorem high_front_edge (hl : 1 < l) {cut : Row} (hc : (1 : Row) ≤ cut)
    (hi : p.lastTop.row ≤ cut) {x par : (Frame.ofMountain p.reduced).Node}
    (hx : x.1.val = p.root.column)
    (hxf : frontierAt p.reduced_valid.toOrdered cut hc x.1 = x)
    {b : (Frame.ofMountain o.start).Node}
    (hb : b.1.val = o.start.size - 1)
    (hf : frontierAt o.state.start_valid.toOrdered cut hc b.1 = b)
    (hp : (Frame.ofMountain p.reduced).P x = some par) :
    RawRefEdge o.start (Frame.ref b) (Frame.ref par) := by
  obtain ⟨_, t, ht, _, htf, _, edge, _⟩ :=
    p.blocks_reduced_root_frontier_correspondence hl o.start_run hc hi hx hxf
  have he : b.1 = t.1 := Fin.ext (hb.trans ht.symm)
  rw [he, htf] at hf
  rw [← hf]
  exact (edge par hp).2.1

theorem path_through_root (ex : ExecutedNodeCopy o) (hl : 1 < l)
    (hRun : expandDiagram (f ++ [l]) n = .ok R)
    (hr : Frame.Real ex.source) (hm : ¬ BucketMem p.marked ex.source.1.val (Frame.ref ex.source))
    (href : Frame.ref v = ex.copy.outputRef)
    (pres : PreservesColumns p.reduced R)
    {q x z : (Frame.ofMountain p.reduced).Node}
    (hq : (Frame.ofMountain p.reduced).Q ex.source = some q)
    (part : ParentPath (Frame.ofMountain p.reduced) q x)
    (hx : x.1.val = p.root.column) (tail : ParentPath (Frame.ofMountain p.reduced) x z)
    (hcase : x.2.val < p.root.index ∨
      z.1.val < p.root.column) :
    ∃ a, (Frame.ofMountain R).Q v = some a ∧
      ParentPath (Frame.ofMountain R) a (pres.mapNode z) := by
  let F := Frame.ofMountain p.reduced
  let G := Frame.ofMountain R
  have hN := build_normal_of_success p.reduced_build
  have hF := hN.toOrdered
  have hLegal := build_success_legal p.initial_build
  have hV := expandDiagram_valid_of_success hLegal hRun
  have raw : ∀ a b : G.Node, Real a → G.rawParent a = some b → G.P a = some b := by
    intro a b ha h
    rw [← expandDiagram_rawParent_eq_P hLegal hRun ha]
    exact h
  let ps := o.state.start_preserved.trans ((PreservesColumns.push o.before o.column).trans o.preserved)
  have hknown : ∀ a b : G.Node, a.1.val < o.start.size → Real a →
      G.rawParent a = some b → G.P a = some b := fun a b _ => raw a b
  have hs := p.blocks_normal_of_left_recognition hl o.start_run ps hV.toOrdered hknown
  obtain ⟨a, b, cut, ha, hb, hfront, ab, hxf⟩ :=
    path_to_root_front ex hl hRun hr hm href hq part hx
  refine ⟨a, ha, ab.trans ?_⟩
  have width : 0 < o.start.size := by have := o.state.start_size; omega
  have hb' : frontierAt o.state.start_valid.toOrdered (G.height v) cut
      ⟨o.start.size - 1, by change o.start.size - 1 < o.start.size; omega⟩ = b := by
    have hc : (⟨o.start.size - 1, by change o.start.size - 1 < o.start.size; omega⟩ :
        Fin (Frame.ofMountain o.start).width) = b.1 := Fin.ext hb.symm
    simpa only [hc] using hfront
  have spec := frontierAt_spec hF cut x.1
  have hxr : Real x := hxf ▸ spec.2.1
  have hxlo : F.height x ≤ G.height v := by simpa only [hxf] using spec.2.2.1
  have hhi : ∀ up, F.upper x = some up → G.height v < F.height up := by
    simpa only [hxf] using spec.2.2.2.2
  by_cases hi : x.2.val < p.root.index
  · obtain ⟨up, hu⟩ := p.root_upper_of_before_badRoot hx hi
    have hxhi := hhi up hu
    obtain ⟨orig, he, _, hp⟩ := p.blocks_low_root_frontier_path_of_left_recognition hl
      o.start_run ps hV.toOrdered hknown hxr hx hi hu o.state.start_valid width cut hxlo hxhi
    rw [hb'] at hp
    have mapped := ps.mapNode_parentPath hs.toOrdered hV.toOrdered hp
    have heq : ps.mapNode orig = pres.mapNode x := Executable.ref_injective G
      ((ps.mapNode_ref orig).trans (he.trans (pres.mapNode_ref x).symm))
    rw [heq] at mapped
    exact mapped.trans (pres.mapNode_parentPath hF hV.toOrdered tail)
  have hz := hcase.resolve_left hi
  obtain ⟨par, hp, rest⟩ : ∃ par, F.P x = some par ∧ ParentPath F par z := by
    cases tail with
    | refl _ => exact False.elim (ne_of_lt hz hx)
    | cons h rest => exact ⟨_, h, rest⟩
  by_cases hvlo : G.height v < p.lastTop.row
  · have hi' : x.2.val = p.root.index := by
      by_contra h
      exact not_lt_of_ge (p.root_node_after_badRoot_is_high hl hx (by omega)) (hxlo.trans_lt hvlo)
    obtain ⟨orig, last, he, _, hpath, hedge, _⟩ := p.blocks_highest_root_records_at_cut hl
      o.start_run ps hV.toOrdered hknown (congrArg₂ Ref.mk hx hi') hp o.state.start_valid
      width cut hxlo hvlo
    rw [hb'] at hpath
    have mapped := ps.mapNode_parentPath hs.toOrdered hV.toOrdered hpath
    have edge := ps.mapNode_P hs.toOrdered hV.toOrdered hedge
    have heq : ps.mapNode orig = pres.mapNode par := Executable.ref_injective G
      ((ps.mapNode_ref orig).trans (he.trans (pres.mapNode_ref par).symm))
    rw [heq] at edge
    exact mapped.trans (.cons edge (pres.mapNode_parentPath hF hV.toOrdered rest))
  have hedge := high_front_edge (o := o) hl cut (le_of_not_gt hvlo) hx hxf hb hfront hp
  let par' := o.state.base_preserved.mapNode par
  have hraw : (Frame.ofMountain o.start).rawParent b = some par' :=
    hedge.rawParent rfl (o.state.base_preserved.mapNode_ref par)
  have hreal : Real b := hfront ▸ (frontierAt_spec o.state.start_valid.toOrdered cut b.1).2.1
  have edge := ps.mapNode_P hs.toOrdered hV.toOrdered ((hs.rawParent_eq_P hreal).symm.trans hraw)
  have heq : ps.mapNode par' = pres.mapNode par := Executable.ref_injective G
    ((ps.mapNode_ref par').trans ((o.state.base_preserved.mapNode_ref par).trans (pres.mapNode_ref par).symm))
  rw [heq] at edge
  exact .cons edge (pres.mapNode_parentPath hF hV.toOrdered rest)

theorem path_into_left (ex : ExecutedNodeCopy o) (hl : 1 < l)
    (hRun : expandDiagram (f ++ [l]) n = .ok R)
    (hr : Real ex.source) (hm : ¬ BucketMem p.marked ex.source.1.val (Frame.ref ex.source))
    (href : Frame.ref v = ex.copy.outputRef) (hvr : Real v)
    (pres : PreservesColumns p.reduced R) {q z : (Frame.ofMountain p.reduced).Node}
    (hq : (Frame.ofMountain p.reduced).Q ex.source = some q)
    (path : ParentPath (Frame.ofMountain p.reduced) q z)
    (hzl : z.1.val < p.root.column) :
    ∃ a, (Frame.ofMountain R).Q v = some a ∧
      ParentPath (Frame.ofMountain R) a (pres.mapNode z) := by
  have hF := p.reduced_valid.toOrdered
  have hLegal := build_success_legal p.initial_build
  have hV := expandDiagram_valid_of_success hLegal hRun
  rcases lt_trichotomy q.1.val p.root.column with hlt | he | hgt
  · obtain ⟨u, hu, _, hQ, _⟩ := ex.copy.candidate_eq_fixed hl hV pres hr hq hlt
    have heq : u = v := Executable.ref_injective _ (hu.trans href.symm)
    subst u
    exact ⟨_, hQ, pres.mapNode_parentPath hF hV.toOrdered path⟩
  · exact path_through_root ex hl hRun hr hm href pres hq (.refl _) he path (.inr hzl)
  obtain ⟨lastBad, x, pre, edge, tail, hright, hout⟩ :=
    path.first_exit (inside := fun x => p.root.column < x.1.val) hgt (not_lt_of_ge hzl.le)
  by_cases hgood : x.1.val < p.root.column
  · have hbefore : q.1.val < o.sourceColumn + 1 := by
      rw [← ex.source_column]
      exact (Frame.Q_column_lt hF hq).trans (Nat.lt_succ_self _)
    obtain ⟨qc⟩ := o.after_state.prior_effective_occurrence o.after_history hl hgt hbefore
    have hqm := p.unmarked_before_fixed_exit pre edge hright hgood
    obtain ⟨u, a, hu, ha, hQ, _⟩ := ex.copy.candidate_eq_unmarked_top hl hV
      (ex.unmarked_indices hm) (qc.extend o.preserved) hr hq hqm
    have heq : u = v := Executable.ref_injective _ (hu.trans href.symm)
    subst u
    have raw := (o.after_state.recorded_effective_path_to_fixed o.after_history hl
      pre edge hright hbefore hgood qc).1.preserve o.preserved
    have copied := raw.toParentPath_of_recognition hV.toOrdered
      (fun a b _ hReal h => by
        rw [← expandDiagram_rawParent_eq_P hLegal hRun hReal]
        exact h)
      ha (pres.mapNode_ref x) (Frame.Q_real hV.toOrdered hvr hQ)
      (Frame.Q_column_lt hV.toOrdered hQ)
    exact ⟨a, hQ, copied.trans (pres.mapNode_parentPath hF hV.toOrdered tail)⟩
  exact path_through_root ex hl hRun hr hm href pres hq
    (pre.trans (.cons edge (.refl _))) (by omega) tail (.inr hzl)

end WyPto.Chain

#print axioms WyPto.Chain.path_into_left
