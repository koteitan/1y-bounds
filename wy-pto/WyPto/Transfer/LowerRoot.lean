import WyPto.Transfer.RootShift

/-!
# A tie strictly below the frame root in the same column

The boundary path rejoins the original root column at the tie itself.
The search can stop there since its value is unchanged.
-/

namespace WyPto.Chain

open OmegaY OmegaY.Canonical OmegaY.Expansion OmegaY.Geometry
open OmegaY.Expansion.Dynamics (Expr)

private theorem hit_succ_path {F : Frame} (hF : F.Ordered) {q z : F.Node}
    (path : Frame.ParentPath F q z) (hp : 0 < F.value z) :
    Frame.Hit F (F.value z + 1) q z := by
  induction path with
  | refl _ => exact .here hp (Nat.lt_succ_self _)
  | cons edge tail ih =>
    obtain ⟨a, ha, hit⟩ := (Frame.P_iff hF).mp edge
    have := tail.value_le hF
    have := Frame.P_value hF edge
    refine .next (by omega) ha ?_
    exact hit_trans_le (by omega) hit (ih hp)

theorem lands_of_path {M : Mountain} (hF : (Frame.ofMountain M).Ordered)
    {u q z : (Frame.ofMountain M).Node} (hq : (Frame.ofMountain M).Q u = some q)
    (path : Frame.ParentPath (Frame.ofMountain M) q z) (hp : 0 < (Frame.ofMountain M).value z)
    (hv : (Frame.ofMountain M).value z = (Frame.ofMountain M).value u) :
    Lands M u z.1.val := by
  refine ⟨_, _, ?_, cellAt_frame_node M z, hv, rfl⟩
  have hit := hit_succ_path hF path hp
  rw [hv] at hit
  have h := Executable.findParentAux_toOption hF ((Frame.ofMountain M).value u + 1) u.1.val u
  rw [hq] at h
  simp only [Option.bind_some, hit.run hF u.1.val (Frame.Q_column_lt hF hq), Option.map_some] at h
  cases hx : findParentAux M ((Frame.ofMountain M).value u + 1) u.1.val (Frame.ref u) with
  | error e => rw [hx] at h; simp [Except.toOption] at h
  | ok x => rw [hx] at h; simp only [Except.toOption, Option.some.injEq] at h; rw [h]

theorem lands_lower_root {f : List Nat} {l n : Nat} {p : Preparation f l}
    {R : Mountain} {v : (Frame.ofMountain R).Node} {o : CopiedNodeOrigin p R v}
    (ex : ExecutedNodeCopy o) (hl : 1 < l) (hn : 0 < n)
    (hRun : expandDiagram (f ++ [l]) n = .ok R)
    (hr : Frame.Real ex.source) (hm : ¬ BucketMem p.marked ex.source.1.val (Frame.ref ex.source))
    (href : Frame.ref v = ex.copy.outputRef)
    (h : Lands p.reduced ex.source p.root.column)
    {r : Ref} (hfind : findParentAux p.reduced ((Frame.ofMountain p.reduced).value ex.source + 1)
      ex.source.1.val (Frame.ref ex.source) = .ok r) (hi : r.index < p.root.index) :
    Lands R v p.root.column := by
  have hN := build_normal_of_success p.reduced_build
  have hF := hN.toOrdered
  have hLegal := build_success_legal p.initial_build
  have hV := expandDiagram_valid_of_success hLegal hRun
  have pres := p.expandDiagram_reduced_preserved hl hn hRun
  obtain ⟨r', c, hf, hc, hv, hcol⟩ := h
  obtain rfl := Except.ok.inj (hf.symm.trans hfind)
  obtain ⟨z, hz, hcell⟩ := Canonical.frame_node_of_cellAt hc
  have hzc : z.1.val = p.root.column := (congrArg Ref.column hz).trans hcol
  have hzi : z.2.val < p.root.index := (congrArg Ref.index hz).trans_lt hi
  have hzv : (Frame.ofMountain p.reduced).value z = (Frame.ofMountain p.reduced).value ex.source :=
    (congrArg Cell.value hcell).trans hv
  have hpos := hzv.symm ▸ hN.real_positive ex.source hr
  have hzr := Frame.real_of_value_pos hF (u := z) hpos
  obtain ⟨up, hu⟩ := p.root_upper_of_before_badRoot hzc hzi
  have hlarge := hN.upper_nontrivial z up hzr hu
  obtain ⟨par, hp⟩ := hN.parent_exists (hlarge.trans_eq hzv)
  obtain ⟨q, z', hq, path, hz', _, hpz⟩ := eqAt_frame_path hF ex.source par hp hf hc hv
  have heq : z' = z := Executable.ref_injective _ (hz'.trans hz.symm)
  subst z'
  have hfix := (Frame.P_column_lt hF hpz).trans_eq hzc
  obtain ⟨a, ha, path'⟩ := path_through_root ex hl hRun hr hm href pres hq path hzc
    (.refl _) (.inl hzi)
  have hread := cellAt_frame_node R v
  rw [href, ex.copy.output_read] at hread
  have hv' : (Frame.ofMountain R).value v = (Frame.ofMountain p.reduced).value ex.source :=
    (congrArg Cell.value (Except.ok.inj hread).symm).trans
      (ex.copy.value_of_fixed_parent_expansion hl hLegal hRun hp hfix)
  have hz' := congrArg Cell.value (pres.mapNode_cell z)
  have hlnd := lands_of_path hV.toOrdered ha path' (hpos.trans_eq hz'.symm)
    (hz'.trans (hzv.trans hv'.symm))
  rwa [pres.mapNode_column, hzc] at hlnd

variable {cr w y : Nat} {a u : Expr} (b : LinkedFrames cr w a u)
    {ha : y < a.val.length} {hu : y+w < u.val.length}
    (t : Preparation (a.val.take y) (a.val[y]+1))
    (t' : Preparation (u.val.take (y+w)) (u.val[y+w]+1))

theorem LinkedFrames.root_fixed_lower (hcy : cr < y) (hy : y+1 < a.val.length)
    (hk : t.root.column = cr) (hi : t.root.index < b.p.root.index) :
    t'.root.column = cr := by
  obtain ⟨s, v, hs, ht, _, hv, ht', _, hf⟩ := b.bump_ties t t' hy
  have hsize := v.1.isLt
  let R := b.p.spliceMountain b.hl 2
  change v.1.val < R.size at hsize
  have hrun : expandDiagram (b.f ++ [b.l]) 2 = .ok R :=
    b.p.expandDiagram_eq_spliceMountain b.hl (by decide)
  have hr : b.p.root.column < s.1.val := by rw [hs, b.root]; exact hcy
  have hx : s.1.val ≤ b.f.length := by
    simp only [b.ha, List.length_append, List.length_singleton] at hy
    omega
  have hsize' : s.1.val + (b.f.length - b.p.root.column) < R.size := by
    rw [hs, b.width, ← hv]; exact hsize
  have heq := hk.trans b.root.symm
  rw [heq] at ht
  have hm : ¬ BucketMem b.p.marked s.1.val (Frame.ref s) := fun h =>
    lt_irrefl _ (marker_firstTie b.hl (by decide) hrun ht hr hx hsize' h).1
  have hit := effective_firstTie b.hl (by decide) hrun ht hr hx hsize' hm
    (j := b.p.root.column) (fun _ _ ex _ he href =>
      lands_lower_root ex b.hl (by decide) hrun (by rw [he]; exact ht.real)
        (by rw [he]; exact hm) href (by rw [he]; exact ht.lands) (r := t.root)
        (by rw [he]; exact hf) hi)
  obtain ⟨z, hz, htz⟩ := hit
  rw [hs, b.width] at hz
  exact (ht'.unique htz (hv.trans hz.symm)).2.trans b.root

end WyPto.Chain

#print axioms WyPto.Chain.LinkedFrames.root_fixed_lower
