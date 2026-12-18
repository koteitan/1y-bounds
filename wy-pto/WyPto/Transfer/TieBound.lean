import WyPto.Transfer.MarkerRoot

/-!
# The destination of a tie bounds all earlier fathers from the left

The first candidate is in the column of the preceding cell's father.
All further searches move left. Thus if the equality is found at or
to the right of the frame root, every earlier father is in the moving
part, even for rows at or above the old top.
-/

namespace WyPto.Chain

open OmegaY OmegaY.Canonical OmegaY.Expansion OmegaY.Geometry

variable {M : Mountain} {u : (Frame.ofMountain M).Node} {k : Nat}

theorem candidate_of_lands (hF : (Frame.ofMountain M).Ordered) (h : Lands M u k) :
    ∃ q, (Frame.ofMountain M).Q u = some q ∧ k ≤ q.1.val := by
  obtain ⟨r, c, hf, _, _, rfl⟩ := h
  let F := Frame.ofMountain M
  have hrun := Executable.findParentAux_toOption hF (F.value u + 1) u.1.val u
  rw [hf] at hrun
  cases hq : F.Q u with
  | none => rw [hq] at hrun; simp [Except.toOption] at hrun
  | some q =>
    rw [hq] at hrun
    simp only [Except.toOption, Option.bind_some] at hrun
    cases hs : F.seek (F.value u + 1) u.1.val q with
    | none => rw [hs] at hrun; simp at hrun
    | some z =>
      rw [hs] at hrun
      simp only [Option.map_some, Option.some.injEq] at hrun
      rw [hrun]
      exact ⟨q, rfl, Frame.Hit.column_le hF (Frame.seek_sound hs)⟩

theorem parent_bound_of_candidate {F : Frame} (hF : F.Normal) {s q : F.Node}
    (hq : F.Q s = some q) (hk : k ≤ q.1.val) {a : F.Node}
    (hc : a.1.val = s.1.val) (ha : Frame.Real a) (hi : a.2.val < s.2.val) :
    ∃ par, F.P a = some par ∧ k ≤ par.1.val := by
  have hh : a.2.val + 1 < F.length a.1 :=
    Nat.lt_of_le_of_lt hi (s.2.isLt.trans_eq (congrArg F.length (Fin.ext hc.symm)))
  let w : F.Node := ⟨a.1, ⟨a.2.val + 1, hh⟩⟩
  have hw : F.upper a = some w := Frame.upper_of_refs (column := a.1.val)
    (index := a.2.val) rfl rfl
  obtain ⟨par, hp, _, _, hleft⟩ := hF.upper_step a w ha hw
  have hwq : ∃ t, F.Q w = some t ∧ k ≤ t.1.val := by
    rcases Nat.eq_or_lt_of_le (show a.2.val+1 ≤ s.2.val from hi) with he | hlt
    · have heq : w = s := Executable.ref_injective F (congrArg₂ Ref.mk hc he)
      rw [heq]
      exact ⟨q, hq, hk⟩
    · have hwreal : Frame.Real w := Nat.succ_pos _
      obtain ⟨p', hp', hk'⟩ := parent_bound_of_candidate (a := w) hF hq hk hc hwreal hlt
      obtain ⟨t, ht, hit⟩ := (Frame.P_iff hF.toOrdered).mp hp'
      exact ⟨t, ht, hk'.trans (Frame.Hit.column_le hF.toOrdered hit)⟩
  obtain ⟨t, ht, hkt⟩ := hwq
  obtain ⟨z, hz, _, _, htz, _⟩ := Frame.Q_spec hF.toOrdered ht
  have he : z = par := Executable.ref_injective F (Option.some.inj (hz.symm.trans hleft))
  exact ⟨par, hp, hkt.trans_eq (congrArg Fin.val (htz.trans (congrArg Sigma.fst he)))⟩
termination_by s.2.val - a.2.val
decreasing_by
  omega

variable {f : List Nat} {l : Nat} {p : Preparation f l} {R : Mountain}
    {v : (Frame.ofMountain R).Node} {o : CopiedNodeOrigin p R v}

theorem noeq_of_parent_ge (ex : ExecutedNodeCopy o) (hl : 1 < l) {n : Nat}
    (hRun : expandDiagram (f ++ [l]) n = .ok R)
    (hm : ¬ BucketMem p.marked ex.source.1.val (Frame.ref ex.source))
    {par : (Frame.ofMountain p.reduced).Node}
    (hp : (Frame.ofMountain p.reduced).P ex.source = some par) (hge : p.root.column ≤ par.1.val)
    (href : Frame.ref v = ex.copy.outputRef) (hn : NoEqAt p.reduced ex.source) :
    NoEqAt R v := by
  by_cases hq : (Frame.ofMountain p.reduced).Q ex.source = some par
  · exact WyPto.Tie.nonmarker_direct_noeq ex hl hRun hm hp hq href
  obtain ⟨b, _, _, _, ⟨_, hQ, path⟩, hP, _, _, hN⟩ :=
    ex.nonmarker_parent_ge hl hRun hp hq hge hm href
  exact hN fun h => ne_of_noEqAt p.reduced_valid.toOrdered hn hp hQ path hP h.symm

/-- An unmarked tie landing strictly right of the frame root is copied
with its destination shifted. Its own father may be fixed or moving. -/
theorem lands_right (ex : ExecutedNodeCopy o) (hl : 1 < l) {n : Nat}
    (hRun : expandDiagram (f ++ [l]) n = .ok R)
    (hm : ¬ BucketMem p.marked ex.source.1.val (Frame.ref ex.source))
    {par : (Frame.ofMountain p.reduced).Node}
    (hp : (Frame.ofMountain p.reduced).P ex.source = some par)
    (href : Frame.ref v = ex.copy.outputRef)
    (h : Lands p.reduced ex.source k) (hk : p.root.column < k) :
    Lands R v (k + o.block * (p.reduced.size - 1 - p.root.column)) := by
  let F := Frame.ofMountain p.reduced
  let G := Frame.ofMountain R
  have hF := p.reduced_valid.toOrdered
  obtain ⟨r, c, hf, hc, hv, rfl⟩ := h
  have hd : F.Q ex.source ≠ some par := fun hq => noEqAt_of_Q_eq_P hF hq hp r c hf hc hv
  obtain ⟨q, z, hq, path, hz, hvz, hpz⟩ :=
    eqAt_frame_path hF ex.source par hp hf hc hv
  have unique : ∀ (cand b : F.Node), F.Q ex.source = some cand →
      Frame.ParentPath F cand b → F.P b = some par → b = z := by
    intro cand b hQ hpath hP
    obtain rfl := Option.some.inj (hQ.symm.trans hq)
    exact chain_same_parent hF hpath path hP hpz
  have hcol : z.1.val = r.column := congrArg Ref.column hz
  by_cases hge : p.root.column ≤ par.1.val
  · obtain ⟨b, w, hw, hval, ⟨cand, hQ, hpath⟩, hP, _, hE, _⟩ :=
      ex.nonmarker_parent_ge hl hRun hp hd hge hm href
    have he := unique cand b hQ hpath hP
    subst b
    exact ⟨_, _, hE hvz.symm, cellAt_frame_node R w, (hval.mpr hvz.symm).symm,
      by rw [← hcol]; exact hw⟩
  have hbefore : ex.source.1.val < o.sourceColumn + 1 := by rw [ex.source_column]; omega
  rcases o.after_state.recorded_any_last_blocker o.after_history hl o.start_run
      hp ex.copy.state.next_lower hbefore with hdir | pack
  · exact (hd hdir).elim
  obtain ⟨packet⟩ := pack
  have hb := unique _ _ packet.source_candidate packet.source_path packet.source_last_parent
  have hright : p.root.column < packet.blocker.1.val := by rw [hb, hcol]; exact hk
  have heq : F.value ex.source = F.value packet.blocker := by rw [hb]; exact hvz.symm
  let final := packet.extend o.preserved
  have hcur : final.pair.u = v := Executable.ref_injective _
    (final.pair.u_ref.trans ((final.pair.uCopy.unique ex.copy).1.trans href.symm))
  obtain ⟨hE, _⟩ := WyPto.Tie.fixed_copied_eq_state o.after_state o.after_history hl
    o.start_run packet hbefore o.preserved hRun (lt_of_not_ge hge) hright
  have hLegal := build_success_legal p.initial_build
  have hRaw : ∀ a b : G.Node, Frame.Real a → G.rawParent a = some b → G.P a = some b := by
    intro a b ha hr
    rw [← expandDiagram_rawParent_eq_P hLegal hRun ha]
    exact hr
  obtain ⟨hCmp, _⟩ := o.after_state.preserved_blocker_comparison o.after_history
    hl o.start_run packet hbefore o.preserved hLegal hRun
    (fun a b _ hreal h => hRaw a b hreal h) (fun a b _ _ hreal h => hRaw a b hreal h)
  have hf' := hE heq
  have hv' := hCmp.mpr heq
  rw [hcur] at hf' hv'
  refine ⟨_, _, hf', cellAt_frame_node R final.pair.z, hv'.symm, ?_⟩
  rcases final.pair.z_origin with ⟨hfix, _⟩ | ⟨_, copy, hcopy, _⟩
  · exact (not_lt_of_ge hfix hright).elim
  · have hj : packet.blocker.1.val = r.column := by rw [hb, hcol]
    rw [hcopy, ← hj]
    exact copy.data.destination.symm

end WyPto.Chain

#print axioms WyPto.Chain.parent_bound_of_candidate
#print axioms WyPto.Chain.lands_right
