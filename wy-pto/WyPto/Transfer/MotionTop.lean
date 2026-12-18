import WyPto.Transfer.ImageLabels

/-!
# A motion spanning two slots forces the ascent test to succeed
-/

namespace WyPto.Cmp
open OmegaY OmegaY.Canonical OmegaY.Official OmegaY.Official.Recon
open OmegaY.Expansion (Preparation BucketMem CellAt)

variable {f : List Nat} {l d e : Nat} {p : Preparation f l} {ctx : Context}
  {c : Column} {C K S T : Row} {it : Item} {r : Ref} {x : Cell}

theorem same_band {R : Row} (hs : inRegion (d+1) S R = true)
    (ht : inRegion (d+1) S T = true) : Row.jump R T ≤ d := by
  rw [Row.jump_le_iff]
  intro i hi
  exact (RowLaw.inRegion_iff'.mp hs i hi).trans (RowLaw.inRegion_iff'.mp ht i hi).symm

theorem band_of_jump {R : Row} (hs : inRegion (d+1) S R = true)
    (hj : Row.jump R T ≤ d) : inRegion (d+1) S T = true := by
  rw [RowLaw.inRegion_iff']
  intro i hi
  exact (Row.jump_le_iff.mp hj i hi).symm.trans (RowLaw.inRegion_iff'.mp hs i hi)

theorem Movement.no_root (a : Movement p ctx C K e) (h : MarkerContext p ctx)
    (hs : Inside C e S) {u : Ref × Cell} (hm : u ∈ realNodes ctx.source ctx.rootColumn)
    (he : official u.2.row = S) : False := by
  obtain ⟨h1,h2⟩ := Inside.iff_stored.mp hs
  have hcap : Row.bump (stored C) e ≤ p.lastTop.row :=
    by
      obtain ⟨m,x,hmark,hx,hr⟩ := a.marker
      obtain ⟨_,_,_,_,_,_,_,hlt⟩ := WyPto.Mountain.marker_root_row p h.last hmark hx
      rw [hr] at hlt
      exact a.gap _ List.mem_cons_self hlt
  have hle := realNodes_row_one_le (build_valid_of_success h.run.top.build) hm
  have hs' : stored S = u.2.row := by rw [← he,Classification.stored_official hle]
  rw [hs'] at h1 h2
  exact not_lt.mpr (a.gap _ (h.root_member hm (official_strictMono hle (h2.trans_le hcap))) h1) h2

theorem Movement.is_top (a : Movement p ctx C K e) (h : MarkerContext p ctx)
    (hin : inRegion (d+1) S C = true) (hd : d ≤ e) :
    ∃ r x, topIn ctx.source ctx.rootColumn (d+1) S = some (r,x) ∧ official x.row = C := by
  obtain ⟨u,hu,he⟩ := a.root_node h
  have hu' := hin
  rw [← he] at hu'
  obtain ⟨⟨r,x⟩,ht⟩ := filter_last_exists
    (P := fun z => inRegion (d+1) S (official z.2.row)) hu hu'
  have ht' : topIn ctx.source ctx.rootColumn (d+1) S = some (r,x) := ht
  obtain ⟨hm,hi,hmax⟩ := RowLaw.topIn_spec ht'
  have hv := build_valid_of_success h.run.top.build
  have hle := official_mono (realNodes_row_one_le hv hu) (realNodes_row_le hv hu hm (hmax _ hu hu'))
  rw [he] at hle
  refine ⟨r,x,ht',(hle.eq_of_not_lt ?_).symm⟩
  exact fun hlt => a.no_root h ⟨hlt,(same_band hin hi).trans hd⟩ hm rfl

theorem Movement.ascends (a : Movement p ctx C K e) (h : MarkerContext p ctx)
    (hit : Reach ctx (official p.lastTop.row) (d+2) it)
    (ht : topIn ctx.source ctx.rootColumn (d+2) it.source = some (r,x)) (hr : official x.row = C) :
    mkAscends ctx (some (r,x)) = .ok true := by
  obtain ⟨m,y,hm,hy,he⟩ := a.marker
  have hx := (p.marker_iff.mp hm).1
  obtain ⟨b,hb,hby⟩ := hy
  have htau : stored C < p.lastTop.row := by
    rw [← hr]
    simpa only [Classification.stored_official (p.top_row_gt_one h.last).le] using
      stored_strictMono (reach_lt hit _ (Classification.topIn_inRegion ht))
  have hrow : WyPto.Mountain.RowIn p.reduced ctx.x (stored C) :=
    ⟨b,hx ▸ hb,_,_,hby,he⟩
  obtain ⟨⟨q,z⟩,hz,he'⟩ := real_of_rowIn p.initial_valid (Total.stored_pos _)
    ((low_rows h.last h.upper htau).mp hrow)
  have hn := JumpLaw.nodeAt_eq_of_mem p.initial_build hz
  rw [← h.source,he',JumpLaw.official_stored,← hr] at hn
  have hs := (reached_stable h.last h.source h.run.rootc h.upper hit ht hn).1
  obtain ⟨b',i,hb',hi,hi'⟩ := mem_realNodes_iff.mp hz
  change q = _ at hi'
  have hq : CellAt p.initial q z := by rw [hi']; exact ⟨b',hb',hi⟩
  obtain ⟨w,⟨b'',hb'',hw⟩,hw'⟩ := hs.same_row h.last hq
  have hqc : q.column = ctx.x := (RowLaw.realNodes_column hz).1
  rw [hqc,← hx] at hb''
  cases Option.some.inj (hb''.symm.trans hb)
  have hidx := WyPto.Mountain.index_eq_of_row_eq
    (WyPto.Mountain.ColumnCopyData.column_valid_of p.reduced_valid hb'').rows_strict hw hby
    (hw'.trans (he'.trans he.symm))
  have hqm : q = m := by
    cases q; cases m; exact Ref.mk.injEq .. |>.mpr ⟨hqc.trans hx.symm,hidx⟩
  exact (reached_marker_iff h.last h.source h.run.rootc h.run.xgt h.upper hit ht hn).mpr (hqm ▸ hm)

theorem MarkerContext.asc_node (h : MarkerContext p ctx)
    (hit : Reach ctx (official p.lastTop.row) (d+2) it)
    (hr : topIn ctx.source ctx.rootColumn (d+2) it.source = some (r,x))
    (hv : mkAscends ctx (some (r,x)) = .ok true) :
    ∃ m z, nodeAt ctx.source ctx.x (official x.row) = some (m,z) ∧
      BucketMem p.marked ctx.x m := by
  have hh := h.asc hit
  dsimp only at hh
  rw [hr,hv,bucketAsc] at hh
  cases hn : nodeAt ctx.source ctx.x (official x.row) with
  | none => rw [hn] at hh; cases hh
  | some q =>
    obtain ⟨m,z⟩ := q
    rw [hn] at hh
    refine ⟨m,z,rfl,?_⟩
    unfold BucketMem
    exact of_decide_eq_true (Except.ok.inj hh).symm

theorem PhysicalSite.fresh_movement (h : PhysicalSite p ctx c)
    (hit : Reach ctx (official p.lastTop.row) (d+2) it)
    (hn : it.clean = none) (hb : it.cutBottom = false)
    (hr : topIn ctx.source ctx.rootColumn (d+2) it.source = some (r,x))
    (hv : mkAscends ctx (some (r,x)) = .ok true) :
    ∃ K, Movement p ctx (official x.row) K (d+1) ∧
      inRegion (d+2) it.target K = true ∧
      (official x.row).coeff d < K.coeff d ∧
      (K.coeff d : Int) = (official x.row).coeff d + liftBy ctx d it (official x.row) := by
  obtain ⟨b,y,ht,hk,hpos,he⟩ := h.fresh d it hit hn hb r x hr hv
  obtain ⟨m,z,hm,hmark⟩ := h.asc_node hit hr hv
  obtain ⟨hs,_⟩ := reached_stable h.last h.source h.run.rootc h.upper hit hr hm
  rw [h.source] at hm
  obtain ⟨hz,hz'⟩ := RowLaw.nodeAt_spec hm
  obtain ⟨a,i,ha,hi,hi'⟩ := mem_realNodes_iff.mp hz
  have hread : CellAt p.initial m z := by
    change m = _ at hi'
    rw [hi']; exact ⟨a,ha,hi⟩
  obtain ⟨w,hw,hw'⟩ := hs.same_row h.last hread
  have heq : w.row = stored (official x.row) := by
    rw [hw',← hz',Classification.stored_official (realNodes_row_one_le p.initial_valid hz)]
  have hy : 1 ≤ y.row := realNodes_row_one_le h.valid (RowLaw.topIn_spec ht).1
  obtain ⟨e,he'⟩ := h.movement hmark hw heq (K := official y.row)
    (by rwa [Classification.stored_official hy])
  have hx : 1 ≤ x.row := realNodes_row_one_le (build_valid_of_success h.run.top.build)
    (RowLaw.topIn_spec hr).1
  have hcap := h.fresh_cap hit hn hb hr hv
  have hg := h.no_inner_boundary hit hr
  have hdeg : e = d+1 := by
    have h1 := he'.gap
    have h2 := he'.cap
    rw [Classification.stored_official hx] at h1 h2
    exact (Row.bump_strictMono_exponent x.row).injective
      (le_antisymm (h1 _ hcap (Row.lt_bump _ _)) (hg _ h2 (Row.lt_bump _ _)))
  subst e
  exact ⟨official y.row,he',Classification.topIn_inRegion ht,by omega,he⟩

end WyPto.Cmp

#print axioms WyPto.Cmp.Movement.ascends
#print axioms WyPto.Cmp.PhysicalSite.fresh_movement
