import WyPto.Total.CandLeft
import WyPto.Mountain.RowsAux
import WyPto.Mountain.RowsWindow

/-!
# `HypCandRows` from `WLink` (notes/41-lean.md §6, candidate rows)

On a common state `R`, the copy of column `Y = y + w` in the copy block `j + 1` of `W(s)` and the
copy of column `y` in the copy block `j + 2` of `s` have the same candidate rows. For a row `γ`
in the band `[C, C⁺)` of the marker `m` of `s`:

* `γ ≤ κ^s`: the windows `[η_i, κ^W(η_i)]` of the markers of `W(s)` at the rows `η_i` of column
  `x₀` in `[C, κ₁]`, and the gaps between them, cover `[C, κ^s]` (`rows_window_abstract`).
* `γ > κ^s`: on both sides the rows are the lifts of the source nodes above `m` (below the next
  marker), through the block-`1` copy `d₁` (`band_candRow_iff`, `lift_comp`).
-/

namespace WyPto.Chain

open OmegaY OmegaY.Canonical OmegaY.Expansion
open OmegaY.Expansion.Dynamics (Expr)
open WyPto.Mountain

theorem lift_le_lift_target {root t t' r : Row} (ht : t ≤ t') :
    Row.lift root t r ≤ Row.lift root t' r := by
  unfold Row.lift; exact OmegaY.Row.add_monotone _ ht

/-- **Same candidate rows.** -/
theorem candRows_core {f : List Nat} {l : Nat} (p : Preparation f l) (hl : 1 < l)
    {f' : List Nat} {l' : Nat} (p' : Preparation f' l') (hl' : 1 < l') (hWL : WLink p hl p')
    {j o : Nat} {R : Mountain} {refsS refsW : List Ref}
    (ho : o < p.reduced.size - 1 - p.root.column)
    (stS : DynamicBlockState p (j + 2) (p.physicalBlock hl (j + 1)) refsS
      (p.root.column + o + 1) R)
    (stW : DynamicBlockState p' (j + 1) (p.physicalBlock hl (j + 1)) refsW
      (p'.root.column + o + 1) R)
    (hiS : CopyRunHistory p (j + 2) (p.physicalBlock hl (j + 1)) refsS
      (p.root.column + o + 1) R)
    (hiW : CopyRunHistory p' (j + 1) (p.physicalBlock hl (j + 1)) refsW
      (p'.root.column + o + 1) R)
    (dS : ColumnCopyData R p.marked refsS (p.root.column + o + 1)
      ((j + 2) * (p.reduced.size - 1 - p.root.column)) p.root.column)
    (dW : ColumnCopyData R p'.marked refsW (p'.root.column + o + 1)
      ((j + 1) * (p'.reduced.size - 1 - p'.root.column)) p'.root.column) :
    ∀ γ, CandRow dW γ ↔ CandRow dS γ := by
  intro γ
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
  have hst := stS.start_size
  -- the two source columns
  have hsrcS : p.reduced[p.root.column + o + 1]? = some dS.sources := by
    refine sources_eq_reduced stS dS hy2 ?_
    omega
  have hYlt : p'.root.column + o + 1 < p'.reduced.size := by rw [hWL.reduced, hsz1]; omega
  have hsrcWp : p'.reduced[p'.root.column + o + 1]? = some dW.sources := by
    have hs := stW.start_size
    rw [hw'] at hs
    exact sources_eq_reduced stW dW hYlt (by omega)
  have hsrcW' : (p.physicalBlock hl 1)[p'.root.column + o + 1]? = some dW.sources := by
    have e : p'.reduced[p'.root.column + o + 1]? =
        (p.physicalBlock hl 1)[p'.root.column + o + 1]? := by rw [hWL.reduced]
    exact e.symm.trans hsrcWp
  have hsrcW : (p.physicalBlock hl 1)[p.root.column + o + 1 +
      1 * (p.reduced.size - 1 - p.root.column)]? = some dW.sources := by
    rw [hYidx]; exact hsrcW'
  have hstrictS : RowsStrict dS.sources := dS.source_valid.rows_strict
  have hstrictW : RowsStrict dW.sources := dW.source_valid.rows_strict
  -- no premature `1`
  have hNPS : NoPrematureOne dS.sources := by
    obtain ⟨d', hNP, _⟩ := stS.column_data hl hy2
    rw [Option.some.inj (d'.source_column.symm.trans dS.source_column)] at hNP
    exact hNP
  have hNPW : NoPrematureOne dW.sources := by
    obtain ⟨d', hNP, _⟩ := stW.column_data hl' hYlt
    rw [Option.some.inj (d'.source_column.symm.trans dW.source_column)] at hNP
    exact hNP
  -- the band of `γ` in `s`
  obtain ⟨m, hmS, hlo, hhi⟩ := ColumnCopyData.exists_band dS γ
  have hmcolS : m.column = p.root.column + o + 1 := dS.marker_columns m hmS
  have hm : BucketMem p.marked (p.root.column + o + 1) m := hmS
  have hm' : BucketMem p.marked m.column m := by rw [hmcolS]; exact hm
  obtain ⟨mcell, hcurS⟩ : ∃ c, (dS.marker_data m hmS).current = c := ⟨_, rfl⟩
  have hmc : dS.sources[m.index]? = some mcell := by
    rw [← hcurS]; exact (dS.marker_data m hmS).current_at
  have hmcell : CellAt p.reduced m mcell := ⟨dS.sources, by rw [hmcolS]; exact hsrcS, hmc⟩
  obtain ⟨κS, htgtS⟩ : ∃ κ, (dS.marker_data m hmS).targetCell.row = κ := ⟨_, rfl⟩
  have hκS : referenceAt R refsS mcell.row = .ok κS := by
    rw [← hcurS, ← htgtS]; exact (dS.marker_data m hmS).reference
  rw [hcurS] at hlo
  obtain ⟨g, hgen⟩ := markerGen_of_bucket p hm'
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
  obtain ⟨κ1, hκ1, hκ1b, hCκ1, hκ1x0, hκ1max⟩ := kappa1 p hl st1 hm hmcell hb hCb hgap
  have hκtop := hWL.refW_top stS stW hb hCb hgap (hWL.rowIn_boundary stW hCx0 hCτ) hκ1x0 hCκ1
    hκ1b hκ1max
  have hκtopR : referenceAt R refsW κ1 = .ok κS := by
    rw [stW.referenceAt_preserved, hκtop, ← stS.referenceAt_preserved]; exact hκS
  -- the marker of `W(s)` at `κ₁`
  obtain ⟨Ycol, a, ya, hYcol, hya, hyarow, hMt0⟩ := wmarker_at_row p hl p' hWL st1 hist1 hm'
    hmcell hκ1 hκ1x0 hCκ1 (le_refl _) (lt_of_lt_of_le hκ1b hbτ)
  rw [hmcolS, hsrcW] at hYcol
  obtain rfl := Option.some.inj hYcol
  have hMt : (⟨p'.root.column + o + 1, a⟩ : Ref) ∈ dW.bucket := by
    have h := hMt0
    rw [hmcolS, hYidx] at h
    exact h
  have hcurMt : (dW.marker_data _ hMt).current = ya :=
    Option.some.inj ((dW.marker_data _ hMt).current_at.symm.trans hya)
  have hκW : (dW.marker_data _ hMt).targetCell.row = κS := by
    have h1 := (dW.marker_data _ hMt).reference
    rw [hcurMt, hyarow, hκtopR] at h1
    exact (Except.ok.inj h1).symm
  have hκ1S : κ1 ≤ κS := by
    have := (dW.marker_data _ hMt).target_lower
    rw [hcurMt, hyarow, hκW] at this; exact this
  by_cases hγ : γ ≤ κS
  · ----------------------------------------------------------------------------------------
    -- `[C, κ^s]`
    obtain ⟨nodesX, hnX, _⟩ := id (hWL.rowIn_boundary stW hCx0 hCτ)
    have hXeq : (p.physicalBlock hl (j + 1)).size - 1 =
        p.root.column + (j + 2) * (p.reduced.size - 1 - p.root.column) := by omega
    have hXR : R[p.root.column + (j + 2) * (p.reduced.size - 1 - p.root.column)]? =
        some nodesX := by
      rw [← hXeq, stS.start_preserved _ (by omega)]; exact hnX
    have rowInR : ∀ ρ, RowIn (p.physicalBlock hl (j + 1))
        ((p.physicalBlock hl (j + 1)).size - 1) ρ →
        RowIn R (p.root.column + (j + 2) * (p.reduced.size - 1 - p.root.column)) ρ := by
      rintro ρ ⟨n, hn, k, c, hk, hc⟩
      rw [hnX] at hn
      obtain rfl := Option.some.inj hn
      exact ⟨nodesX, hXR, k, c, hk, hc⟩
    have hstrictX : RowsStrict nodesX :=
      (ColumnCopyData.column_valid_of dS.ambient_valid hXR).rows_strict
    obtain ⟨nodes0, hX0, a0, ca, hca, hcarow⟩ := id hCx0
    obtain ⟨nodes0', hX0', b0, cb, hcb, hcbrow⟩ := id hκ1x0
    rw [hX0] at hX0'
    obtain rfl := Option.some.inj hX0'
    have hstrict0 : RowsStrict nodes0 :=
      (ColumnCopyData.column_valid_of p.reduced_valid hX0).rows_strict
    have hab : a0 ≤ b0 := by
      by_contra hn
      have := hstrict0 _ _ _ _ hcb hca (by omega)
      rw [hcarow, hcbrow] at this
      exact absurd (lt_of_lt_of_le this hCκ1) (lt_irrefl _)
    have hD1x0 : (p.physicalBlock hl 1)[p.root.column +
        1 * (p.reduced.size - 1 - p.root.column)]? = some nodes0 := by
      rw [x0_of_D1 p hl st1]; exact hX0
    have hRt1 : p'.root.column = p.root.column + 1 * (p.reduced.size - 1 - p.root.column) := by
      omega
    -- rows of the run `[a0, b0]`
    have hrun : ∀ i c, a0 ≤ i → i ≤ b0 → nodes0[i]? = some c →
        mcell.row ≤ c.row ∧ c.row ≤ κ1 ∧ c.row < p.lastTop.row := by
      intro i c hai hib hc
      have h1 : mcell.row ≤ c.row := by rw [← hcarow]; exact hstrict0.le_of_le hca hc hai
      have h2 : c.row ≤ κ1 := by rw [← hcbrow]; exact hstrict0.le_of_le hc hcb hib
      exact ⟨h1, h2, lt_of_le_of_lt h2 (lt_of_lt_of_le hκ1b hbτ)⟩
    -- the marker of `W(s)` at a row of the run
    have wmk : ∀ i c, a0 ≤ i → i ≤ b0 → nodes0[i]? = some c →
        ∃ ai yai, ∃ hMi : (⟨p'.root.column + o + 1, ai⟩ : Ref) ∈ dW.bucket,
          dW.sources[ai]? = some yai ∧ yai.row = c.row ∧
          MarkerGen p' ⟨p'.root.column + o + 1, ai⟩ g := by
      intro i c hai hib hc
      obtain ⟨h1, h2, hτ⟩ := hrun i c hai hib hc
      obtain ⟨Ycol', ai, yai, hY', hyai, hyairow, hMi0⟩ := wmarker_at_row p hl p' hWL st1 hist1
        hm' hmcell hκ1 ⟨nodes0, hX0, i, c, hc, rfl⟩ h1 h2 hτ
      have hY'' := hY'
      rw [hmcolS, hsrcW] at hY''
      obtain rfl := Option.some.inj hY''
      have hgi := alpha_gen p hl p' st1 hist1 hWL.reduced hRt1 g m hgen mcell hmcell κ1 hκ1
        c.row h1 h2 nodes0 i c hD1x0 hc rfl (hWL.index_le_root hX0 hc hτ) dW.sources ai yai hY'
        hyai hyairow
      rw [hmcolS, hYidx] at hgi hMi0
      exact ⟨ai, yai, hMi0, hyai, hyairow, hgi⟩
    let kWf : Nat → Row := fun i =>
      ((nodes0[i]?).bind (fun c => (referenceAt R refsW c.row).toOption)).getD 0
    have hkWf : ∀ i c κ, nodes0[i]? = some c → referenceAt R refsW c.row = .ok κ →
        kWf i = κ := by
      intro i c κ hc h
      simp [kWf, hc, h, Except.toOption]
    have hXW : p'.root.column + (j + 1) * (p'.reduced.size - 1 - p'.root.column) =
        p.root.column + (j + 2) * (p.reduced.size - 1 - p.root.column) := by
      rw [hw', ← hsh]; omega
    have hwin : ∀ i c, a0 ≤ i → i ≤ b0 → nodes0[i]? = some c →
        CandWindow R (p.root.column + (j + 2) * (p.reduced.size - 1 - p.root.column))
          (CandRow dW) c.row (kWf i) g ∧ CandRow dW c.row ∧ c.row ≤ kWf i ∧
        RowIn R (p.root.column + (j + 2) * (p.reduced.size - 1 - p.root.column)) (kWf i) ∧
        RowIn R (p.root.column + (j + 2) * (p.reduced.size - 1 - p.root.column)) c.row ∧
        (i = b0 → kWf i = κS) ∧
        ∀ c', i < b0 → nodes0[i + 1]? = some c' → kWf i < c'.row ∧
          (∀ ρ, RowIn R (p.root.column + (j + 2) * (p.reduced.size - 1 - p.root.column)) ρ →
            ρ < c'.row → ρ ≤ kWf i) ∧
          ∀ γ, kWf i < γ → γ < c'.row →
            (CandRow dW γ ↔ ∃ r, RowIn (p.physicalBlock hl 1)
              (p.root.column + o + 1 + 1 * (p.reduced.size - 1 - p.root.column)) r ∧
              c.row < r ∧ r < c'.row ∧ γ = Row.lift c.row (kWf i) r) := by
      intro i c hai hib hc
      obtain ⟨h1, h2, hτ⟩ := hrun i c hai hib hc
      obtain ⟨ai, yai, hMi, hyai, hyairow, hgi⟩ := wmk i c hai hib hc
      have hcuri : (dW.marker_data _ hMi).current = yai :=
        Option.some.inj ((dW.marker_data _ hMi).current_at.symm.trans hyai)
      obtain ⟨κi, htgti⟩ : ∃ κ, (dW.marker_data _ hMi).targetCell.row = κ := ⟨_, rfl⟩
      have hrefi : referenceAt R refsW c.row = .ok κi := by
        have := (dW.marker_data _ hMi).reference
        rw [hcuri, hyairow, htgti] at this; exact this
      rw [hkWf i c κi hc hrefi]
      have hcellW : CellAt p'.reduced ⟨p'.root.column + o + 1, ai⟩ yai := ⟨dW.sources, hsrcWp, hyai⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hcw := cand_window p' hl' stW hiW hYlt dW hgi rfl hcellW
          (by rw [hyairow]; exact hrefi)
        rw [hXW, hyairow] at hcw
        exact hcw
      · obtain ⟨cc, hcc, hccr⟩ := List.mem_map.mp (dW.segment_bounds hMi).2.1
        exact ⟨cc, List.mem_flatMap.mpr ⟨_, hMi, hcc⟩, by rw [hccr, hcuri, hyairow]⟩
      · have := (dW.marker_data _ hMi).target_lower
        rw [hcuri, hyairow, htgti] at this; exact this
      · apply rowInR
        refine referenceAt_rowIn stW.boundary_rows stW.reference_map (row := c.row) ?_
        rw [← stW.referenceAt_preserved]; exact hrefi
      · exact rowInR _ (hWL.rowIn_boundary stW ⟨nodes0, hX0, i, c, hc, rfl⟩ hτ)
      · intro hib'
        subst hib'
        rw [hc] at hcb
        obtain rfl := Option.some.inj hcb
        rw [hcbrow] at hrefi
        exact Except.ok.inj (hrefi.symm.trans hκtopR)
      · intro c' hib' hc'
        obtain ⟨h1', h2', hτ'⟩ := hrun (i + 1) c' (by omega) hib' hc'
        have hlt : c.row < c'.row := hstrict0 _ _ _ _ hc hc' (Nat.lt_succ_self i)
        have hno : ∀ ρ, RowIn p.reduced (p.reduced.size - 1) ρ → c.row < ρ → c'.row ≤ ρ := by
          rintro ρ ⟨n, hn, k, cc, hk, hcc⟩ hρ
          rw [hX0] at hn
          obtain rfl := Option.some.inj hn
          have hik : i < k := hstrict0.index_lt hc hk (by rw [hcc]; exact hρ)
          rw [← hcc]; exact hstrict0.le_of_le hc' hk hik
        obtain ⟨n'', hn'', κ'', hκ''ref, hκ''lt, _, hκ''max⟩ := hWL.refW_next stW
          ⟨nodes0, hX0, i, c, hc, rfl⟩ ⟨nodes0, hX0, i + 1, c', hc', rfl⟩ hlt hτ' hno
        have hκe : κ'' = κi := by
          rw [← stW.referenceAt_preserved, hrefi] at hκ''ref
          exact (Except.ok.inj hκ''ref).symm
        subst hκe
        rw [hnX] at hn''
        obtain rfl := Option.some.inj hn''
        refine ⟨hκ''lt, ?_, ?_⟩
        · rintro ρ ⟨n, hn, k, cc, hk, hcc⟩ hρ
          rw [hXR] at hn
          obtain rfl := Option.some.inj hn
          rw [← hcc] at hρ ⊢
          exact hκ''max k cc hk hρ
        · obtain ⟨ai', yai', hMi', hyai', hyai'row, _⟩ := wmk (i + 1) c' (by omega) hib' hc'
          have hcuri' : (dW.marker_data _ hMi').current = yai' :=
            Option.some.inj ((dW.marker_data _ hMi').current_at.symm.trans hyai')
          have haa : ai < ai' := hstrictW.index_lt hyai hyai' (by rw [hyairow, hyai'row]; exact hlt)
          have hnextW : ∀ Z ∈ dW.bucket, Z.index ≤ ai ∨ ai' ≤ Z.index := by
            intro Z hZ
            by_contra hn
            push_neg at hn
            have hZcol : Z.column = p'.root.column + o + 1 := dW.marker_columns Z hZ
            have hZ' : BucketMem p'.marked Z.column Z := by rw [hZcol]; exact hZ
            have hzc : CellAt (p.physicalBlock hl 1) Z (dW.marker_data Z hZ).current :=
              ⟨dW.sources, by rw [hZcol]; exact hsrcW', (dW.marker_data Z hZ).current_at⟩
            obtain ⟨n, hn', k, cc, hk, hcc⟩ := wmarker_row_x0 p hl p' hWL hZ' hzc
            rw [hX0] at hn'
            obtain rfl := Option.some.inj hn'
            have hz1 : c.row < cc.row := by
              rw [hcc, ← hyairow]
              exact hstrictW _ _ _ _ hyai (dW.marker_data Z hZ).current_at hn.1
            have hz2 : cc.row < c'.row := by
              rw [hcc, ← hyai'row]
              exact hstrictW _ _ _ _ (dW.marker_data Z hZ).current_at hyai' hn.2
            have hk1 := hstrict0.index_lt hc hk hz1
            have hk2 := hstrict0.index_lt hk hc' hz2
            omega
          intro γ' g1 g2
          rw [ColumnCopyData.band_candRow_iff dW hNPW hMi hnextW (by rw [htgti]; exact g1)
            (by
              intro si u hu hsi
              have : yai'.row ≤ u.row := hstrictW.le_of_le hyai' hu hsi
              rw [hyai'row] at this
              exact lt_of_lt_of_le g2 this)]
          rw [hcuri, hyairow, htgti]
          constructor
          · rintro ⟨si, u, hu, hs1, hs2, hγu⟩
            refine ⟨u.row, ⟨dW.sources, hsrcW, si, u, hu, rfl⟩, ?_, ?_, hγu⟩
            · rw [← hyairow]; exact hstrictW _ _ _ _ hyai hu hs1
            · rw [← hyai'row]; exact hstrictW _ _ _ _ hu hyai' hs2
          · rintro ⟨r, ⟨n, hn, si, u, hu, hur⟩, hr1, hr2, hγr⟩
            rw [hsrcW] at hn
            obtain rfl := Option.some.inj hn
            refine ⟨si, u, hu, ?_, ?_, by rw [hur]; exact hγr⟩
            · exact hstrictW.index_lt hyai hu (by rw [hur, hyairow]; exact hr1)
            · exact hstrictW.index_lt hu hyai' (by rw [hur, hyai'row]; exact hr2)
    have hQ : ∀ i c c', a0 ≤ i → i < b0 → nodes0[i]? = some c → nodes0[i + 1]? = some c' →
        ∀ r, c.row ≤ r → r < c'.row →
          (RowIn (p.physicalBlock hl 1)
            (p.root.column + o + 1 + 1 * (p.reduced.size - 1 - p.root.column)) r ↔
            exc c.row r ≤ g) := by
      intro i c c' hai hib hc hc' r h1 h2
      obtain ⟨hc1, _, _⟩ := hrun i c hai (le_of_lt hib) hc
      obtain ⟨_, hc'2, _⟩ := hrun (i + 1) c' (by omega) hib hc'
      have hG := gwindow_physicalBlock p hl 0 st1.reference_map g m hgen mcell hmcell κ1 hκ1
      have hw := (hG nodes0 i c c' hD1x0 hc hc' (hstrict0 _ _ _ _ hc hc' (Nat.lt_succ_self i))
        hc1 hc'2).1 r h1 h2
      rw [hmcolS] at hw
      exact hw
    have hPlo : CandRow dS mcell.row := by
      obtain ⟨cc, hcc, hccr⟩ := List.mem_map.mp (dS.segment_bounds hmS).2.1
      exact ⟨cc, List.mem_flatMap.mpr ⟨_, hmS, hcc⟩, by rw [hccr, hcurS]⟩
    have hP := cand_window p hl stS hiS hy2 dS hgen hmcolS hmcell hκS
    exact rows_window_abstract hXR hstrictX hstrict0 hP hPlo
      (rowInR _ (hWL.rowIn_boundary stW hCx0 hCτ)) hab hca hcarow hcb kWf hwin hQ γ hlo hγ
  · ----------------------------------------------------------------------------------------
    -- above `κ^s`
    have hκγ : κS < γ := lt_of_not_ge hγ
    -- the block-`1` copy `d₁` of column `y`
    obtain ⟨before, d1, column, st, hNP1, hRead, _, hRun, hcand⟩ :=
      block_column_cand p hl hist1 hy1 hy2
    rw [hsrcW] at hRead
    obtain rfl := Option.some.inj hRead
    have hsrc1 : d1.sources = dS.sources := by
      have h := sources_eq_reduced st d1 hy2 (by rw [p.physicalBlock_zero hl]; exact hy2)
      exact Option.some.inj (h.symm.trans hsrcS)
    have hm1 : m ∈ d1.bucket := hmS
    have hcur1 : (d1.marker_data m hm1).current = mcell := by
      have e := (d1.marker_data m hm1).current_at
      have e2 : d1.sources[m.index]? = some mcell := by rw [hsrc1]; exact hmc
      exact Option.some.inj (e.symm.trans e2)
    have htgt1 : (d1.marker_data m hm1).targetCell.row = κ1 := by
      have h1 := (d1.marker_data m hm1).reference
      rw [st.referenceAt_preserved, hcur1] at h1
      have h2 := hκ1
      rw [st1.referenceAt_preserved] at h2
      exact Except.ok.inj (h1.symm.trans h2)
    -- a marker of `W(s)` above `κ₁` lies in the window of a higher marker of `s`
    have hZwin : ∀ Z (hZ : Z ∈ dW.bucket), a < Z.index → ∃ m3, ∃ hm3 : m3 ∈ dS.bucket,
        m.index < m3.index ∧ (dS.marker_data m3 hm3).current.row ≤
          (dW.marker_data Z hZ).current.row := by
      intro Z hZ haZ
      have hZcol : Z.column = p'.root.column + o + 1 := dW.marker_columns Z hZ
      have hZ' : BucketMem p'.marked Z.column Z := by rw [hZcol]; exact hZ
      have hzc : CellAt (p.physicalBlock hl 1) Z (dW.marker_data Z hZ).current :=
        ⟨dW.sources, by rw [hZcol]; exact hsrcW', (dW.marker_data Z hZ).current_at⟩
      have hzr : κ1 < (dW.marker_data Z hZ).current.row := by
        rw [← hyarow]; exact hstrictW _ _ _ _ hya (dW.marker_data Z hZ).current_at haZ
      obtain ⟨m3, cell3, κ3, hm30, hcell3, hκ3, h31, h32⟩ :=
        wmarker_window p hl p' hWL st1 hist1 hZ' (by omega) hzc
      have hm3 : BucketMem p.marked (p.root.column + o + 1) m3 := by
        have : Z.column - (p.reduced.size - 1 - p.root.column) = p.root.column + o + 1 := by
          omega
        rw [this] at hm30; exact hm30
      have hm3S : m3 ∈ dS.bucket := hm3
      have hcur3 : (dS.marker_data m3 hm3S).current = cell3 := marker_current_eq dS hsrcS hm3S hcell3
      refine ⟨m3, hm3S, ?_, by rw [hcur3]; exact h31⟩
      rcases Nat.lt_trichotomy m3.index m.index with h | h | h
      · exfalso
        have := kappa1_lt_marker p hl st1 hist1 hm3 hm h hcell3 hmcell hκ3
        exact absurd (lt_of_le_of_lt (le_trans (le_of_lt hzr) h32) (lt_of_lt_of_le this hCκ1))
          (lt_irrefl _)
      · exfalso
        have hcol3 : m3.column = m.column := by rw [dS.marker_columns m3 hm3S, hmcolS]
        have hce : cell3 = mcell := by
          obtain ⟨c1, h1c, h1i⟩ := id hcell3
          obtain ⟨c2, h2c, h2i⟩ := id hmcell
          rw [hcol3, h2c] at h1c
          obtain rfl := Option.some.inj h1c
          rw [h] at h1i
          exact Option.some.inj (h1i.symm.trans h2i)
        rw [hce, hκ1] at hκ3
        have hκe : κ1 = κ3 := Except.ok.inj hκ3
        rw [← hκe] at h32
        exact absurd (lt_of_le_of_lt h32 hzr) (lt_irrefl _)
      · exact h
    -- the common argument, for a bound `Bs` on `s` and `Bw` on `W(s)`
    have regionB : ∀ Bs Bw : Nat,
        (∀ m' ∈ dS.bucket, m'.index ≤ m.index ∨ Bs ≤ m'.index) →
        (∀ Z ∈ dW.bucket, Z.index ≤ a ∨ Bw ≤ Z.index) →
        (∀ si u, dS.sources[si]? = some u → Bs ≤ si → γ < u.row) →
        (∀ si v, dW.sources[si]? = some v → Bw ≤ si → γ < v.row) →
        (∀ si v, dW.sources[si]? = some v → a < si →
          (si < Bw ↔ ∀ si' u, dS.sources[si']? = some u → Bs ≤ si' → v.row < u.row)) →
        (CandRow dW γ ↔ CandRow dS γ) := by
      intro Bs Bw hBS hBW hγS hγW hconv
      have hBS1 : ∀ m' ∈ d1.bucket, m'.index ≤ m.index ∨ Bs ≤ m'.index := hBS
      rw [ColumnCopyData.band_candRow_iff dS hNPS hmS hBS (by rw [htgtS]; exact hκγ) hγS,
        ColumnCopyData.band_candRow_iff dW hNPW hMt hBW (by rw [hκW]; exact hκγ) hγW]
      rw [hcurS, htgtS, hcurMt, hyarow, hκW]
      constructor
      · rintro ⟨si, v, hv, h1, h2, hγv⟩
        have hκ1v : κ1 < v.row := by rw [← hyarow]; exact hstrictW _ _ _ _ hya hv h1
        have hvB := (hconv si v hv h1).mp h2
        obtain ⟨cand, hcm, hcr, _⟩ := hcand si v hv
        have hc1 : CandRow d1 v.row := ⟨cand, hcm, hcr⟩
        rw [ColumnCopyData.band_candRow_iff d1 hNP1 hm1 hBS1 (by rw [htgt1]; exact hκ1v)
          (by rw [hsrc1]; exact hvB)] at hc1
        obtain ⟨si', u, hu, h1', h2', hvu⟩ := hc1
        rw [hsrc1] at hu
        rw [hcur1, htgt1] at hvu
        have hCu : mcell.row < u.row := by rw [← (Option.some.inj (hmc.symm.trans hmc))]; exact hstrictS _ _ _ _ hmc hu h1'
        refine ⟨si', u, hu, h1', h2', ?_⟩
        rw [hγv, hvu, lift_comp (le_of_lt hCu)]
      · rintro ⟨si', u, hu, h1', h2', hγu⟩
        have hCu : mcell.row < u.row := hstrictS _ _ _ _ hmc hu h1'
        have hκ1r : κ1 < Row.lift mcell.row κ1 u.row := by
          have := Row.lift_strictMono (t := κ1) (le_refl mcell.row) hCu
          rwa [Row.lift_at_root] at this
        have hrγ : Row.lift mcell.row κ1 u.row ≤ γ := by
          rw [hγu]; exact lift_le_lift_target hκ1S
        have hrB : ∀ si u', d1.sources[si]? = some u' → Bs ≤ si →
            Row.lift mcell.row κ1 u.row < u'.row := by
          intro si u' hu' hsi
          rw [hsrc1] at hu'
          exact lt_of_le_of_lt hrγ (hγS si u' hu' hsi)
        have hc1 : CandRow d1 (Row.lift mcell.row κ1 u.row) := by
          rw [ColumnCopyData.band_candRow_iff d1 hNP1 hm1 hBS1 (by rw [htgt1]; exact hκ1r) hrB]
          refine ⟨si', u, by rw [hsrc1]; exact hu, h1', h2', ?_⟩
          rw [hcur1, htgt1]
        obtain ⟨cand, hcm, hcr⟩ := hc1
        obtain ⟨k, cell, hk, hcellr, _⟩ := ColumnCopyData.copyColumn_cell_of_candidate d1 hRun hcm
        rw [hcr] at hcellr
        have hak : a < k := hstrictW.index_lt hya hk (by rw [hyarow, hcellr]; exact hκ1r)
        have hkB : k < Bw := by
          rw [hconv k cell hk hak]
          intro si u' hu' hsi
          rw [hcellr]
          exact lt_of_le_of_lt hrγ (hγS si u' hu' hsi)
        refine ⟨k, cell, hk, hak, hkB, ?_⟩
        rw [hγu, hcellr, lift_comp (le_of_lt hCu)]
    by_cases hex : ∃ m' ∈ dS.bucket, m.index < m'.index
    · -- the next marker `m₂` of `s`
      obtain ⟨m₂, hm₂S, h12, hnext⟩ := ColumnCopyData.exists_next_marker dS hex
      have hm₂ : BucketMem p.marked (p.root.column + o + 1) m₂ := hm₂S
      have hm₂col : m₂.column = p.root.column + o + 1 := dS.marker_columns m₂ hm₂S
      have hm₂' : BucketMem p.marked m₂.column m₂ := by rw [hm₂col]; exact hm₂
      obtain ⟨c₂, hcur₂⟩ : ∃ c, (dS.marker_data m₂ hm₂S).current = c := ⟨_, rfl⟩
      have hc₂ : dS.sources[m₂.index]? = some c₂ := by
        rw [← hcur₂]; exact (dS.marker_data m₂ hm₂S).current_at
      have hcell₂ : CellAt p.reduced m₂ c₂ := ⟨dS.sources, by rw [hm₂col]; exact hsrcS, hc₂⟩
      have hγ₂ : γ < c₂.row := by rw [← hcur₂]; exact hhi m₂ hm₂S h12
      obtain ⟨κ₂, hκ₂, hc₂κ₂⟩ := kappa1_of_marker p hl st1 hist1 hm₂ hcell₂
      obtain ⟨_, _, _, _, _, _, _, hc₂τ⟩ := marker_root_row p hl hm₂ hcell₂
      obtain ⟨Ycol₂, a₂, ya₂, hY₂, hya₂, hya₂row, hM₂0⟩ := wmarker_at_row p hl p' hWL st1 hist1
        hm₂' hcell₂ hκ₂ (rowIn_of_rootRows p hl (p.reduced_root_rows hl) hm₂ hcell₂)
        (le_refl _) hc₂κ₂ hc₂τ
      rw [hm₂col, hsrcW] at hY₂
      obtain rfl := Option.some.inj hY₂
      have hrow₂ : ∀ si u, dS.sources[si]? = some u → m₂.index ≤ si → c₂.row ≤ u.row :=
        fun si u hu hsi => hstrictS.le_of_le hc₂ hu hsi
      apply regionB m₂.index a₂ hnext
      · intro Z hZ
        by_contra hn
        push_neg at hn
        obtain ⟨m3, hm3S, h3, h3r⟩ := hZwin Z hZ hn.1
        have h23 : m₂.index ≤ m3.index := by
          rcases hnext m3 hm3S with h | h
          · omega
          · exact h
        have hle : c₂.row ≤ (dW.marker_data Z hZ).current.row :=
          le_trans (hrow₂ _ _ (dS.marker_data m3 hm3S).current_at h23) h3r
        have hlt : (dW.marker_data Z hZ).current.row < c₂.row := by
          rw [← hya₂row]; exact hstrictW _ _ _ _ (dW.marker_data Z hZ).current_at hya₂ hn.2
        exact absurd (lt_of_lt_of_le hlt hle) (lt_irrefl _)
      · intro si u hu hsi
        exact lt_of_lt_of_le hγ₂ (hrow₂ si u hu hsi)
      · intro si v hv hsi
        have := hstrictW.le_of_le hya₂ hv hsi
        rw [hya₂row] at this
        exact lt_of_lt_of_le hγ₂ this
      · intro si v hv _
        constructor
        · intro hsi si' u hu hsi'
          have h1 : v.row < c₂.row := by rw [← hya₂row]; exact hstrictW _ _ _ _ hv hya₂ hsi
          exact lt_of_lt_of_le h1 (hrow₂ si' u hu hsi')
        · intro h
          have h1 := h m₂.index c₂ hc₂ (le_refl _)
          exact hstrictW.index_lt hv hya₂ (by rw [hya₂row]; exact h1)
    · -- `m` is the last marker of `s`
      push_neg at hex
      apply regionB dS.sources.size dW.sources.size
      · intro m' hm'S
        exact Or.inl (hex m' hm'S)
      · intro Z hZ
        by_contra hn
        push_neg at hn
        obtain ⟨m3, hm3S, h3, _⟩ := hZwin Z hZ hn.1
        exact absurd (hex m3 hm3S) (not_le_of_gt h3)
      · intro si u hu hsi
        exact absurd (Array.getElem?_eq_some_iff.mp hu).1 (not_lt_of_ge hsi)
      · intro si v hv hsi
        exact absurd (Array.getElem?_eq_some_iff.mp hv).1 (not_lt_of_ge hsi)
      · intro si v hv _
        constructor
        · intro _ si' u hu hsi'
          exact absurd (Array.getElem?_eq_some_iff.mp hu).1 (not_lt_of_ge hsi')
        · intro _
          exact (Array.getElem?_eq_some_iff.mp hv).1

theorem hypCandRows_of_wlink (h : HypWLink) : HypCandRows := by
  intro s f l hs hl p f' l' hW hl' p' j o R refsS refsW ho stS stW hiS hiW dS dW
  have hWL := h s f l hs hl p f' l' hW p'
  exact candRows_core p hl p' hl' hWL (by rw [p.reduced_size_eq]; omega) stS stW hiS hiW dS dW

/-- **|official ω-Y| = |weak ω-Y|** from (6.6), `WLink` and (TR⁺). -/
theorem omegaType_eq_weak_of_66pos_wlink_TR (h66 : Hyp66pos) (hWL : HypWLink) (htr : HypTRw) :
    WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_66pos_wlink_rows_TR h66 hWL (hypCandRows_of_wlink hWL) htr

end WyPto.Chain

#print axioms WyPto.Chain.candRows_core
#print axioms WyPto.Chain.hypCandRows_of_wlink
#print axioms WyPto.Chain.omegaType_eq_weak_of_66pos_wlink_TR
