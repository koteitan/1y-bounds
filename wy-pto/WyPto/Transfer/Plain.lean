import WyPto.Transfer.Track

/-!
# Ordinary leaves and slot coverage
-/

namespace WyPto.Cmp
open OmegaY OmegaY.Canonical OmegaY.Official OmegaY.Official.Recon
open OmegaY.Expansion (Preparation)
open WyPto.Chain

variable {f : List Nat} {l d j k : Nat} {p : Preparation f l} {ctx : Context}
  {c : Column} {it : Item} {cs : List Item} {C K S T : Row} {r : Ref} {x : Cell}

theorem PhysicalSite.plain_leaf (h : PhysicalSite p ctx c)
    (hit : Reach ctx (official p.lastTop.row) 1 it) (hn : it.clean = none)
    (hz : it.source ≠ 0) : LeafAt p ctx c it := by
  have hb : it.cutBottom = false := by
    by_contra! hh
    have := (h.info hit).cutOne rfl (by simpa using hh)
    simp [hn] at this
  have hu := reach_lt hit _ (RowLaw.self_inRegion _ _)
  have ht := h.track hit hb
  have back : ∀ k, (it.target,k) ∈ labels c → Source ctx it.source k := by
    intro k hk
    rcases ht with g | ⟨_,g⟩
    · obtain ⟨he,hf⟩ := g.one
      rw [← he] at hk
      exact origin_fixed hf (h.origin hk hu)
    · have hi := RowLaw.self_inRegion 1 it.target
      obtain ⟨S,hs,hS,_⟩ := g.back _ _ hi (h.origin hk (g.below _ hi))
      rwa [← RowLaw.inRegion_one_iff.mp hS]
  have forward : ∀ T, Image p ctx it.source T → T = it.target := by
    intro T hi
    rcases ht with g | ⟨_,g⟩
    · obtain ⟨he,hf⟩ := g.one
      cases hi with
      | fixed => exact he
      | lift a hs => exact False.elim (hf _ _ _ a hs)
    exact RowLaw.inRegion_one_iff.mp (g.forth _ _ (RowLaw.self_inRegion _ _) hi).1
  intro k
  constructor
  · intro hk
    obtain ⟨m,z,hm,hz'⟩ := back k hk
    obtain ⟨q,hq⟩ := h.left hm
    exact ⟨m,z,hm,by simpa [leafParent,hn,hz,emitCode,hq,RL,parentNumber] using hz'⟩
  · rintro ⟨m,z,hm,rfl⟩
    obtain ⟨T,k,hi,hk⟩ := h.image_exists hm hu
    rw [forward T hi] at hk
    obtain ⟨m',z',hm',he⟩ := back _ hk
    cases Option.some.inj (hm.symm.trans hm')
    obtain ⟨q,hq⟩ := h.left hm
    rwa [show emitCode ctx ⟨it.target,leafParent p ctx it z⟩ = k by
      simpa [leafParent,hn,hz,emitCode,hq,RL,parentNumber] using he]

private theorem top_ge (h : MarkerContext p ctx)
    (hm : nodeAt ctx.source ctx.x S = some (r,x)) (hi : inRegion (d+2) it.source S = true) :
    ∃ q y, topIn ctx.source ctx.x (d+2) it.source = some (q,y) ∧
      S.coeff d ≤ (official y.row).coeff d := by
  obtain ⟨hmem,hr⟩ := RowLaw.nodeAt_spec hm
  rw [← hr] at hi ⊢
  obtain ⟨⟨q,y⟩,ht⟩ := filter_last_exists
    (P := fun z => inRegion (d+2) it.source (official z.2.row)) hmem hi
  have ht' : topIn ctx.source ctx.x (d+2) it.source = some (q,y) := ht
  exact ⟨q,y,ht',RowLaw.coeff_le_of_inRegion hi (Classification.topIn_inRegion ht')
    (RowLaw.topIn_row_max h.run.top.build ht' hmem hi)⟩

theorem PhysicalSite.still_bound (h : PhysicalSite p ctx c)
    (hit : Reach ctx (official p.lastTop.row) (d+2) it)
    (hv : mkAscends ctx (topIn ctx.source ctx.rootColumn (d+2) it.source) = .ok false)
    (ht : inRegion (d+2) it.target T = true) (hz : (T,k) ∈ labels c) :
    ∃ q y, topIn ctx.source ctx.x (d+2) it.source = some (q,y) ∧
      T.coeff d ≤ (official y.row).coeff d := by
  have hb : it.cutBottom = false := by
    cases he : it.cutBottom with
    | false => rfl
    | true => rw [(h.info hit).asc (.inr (.inr he))] at hv; cases hv
  rcases h.track hit hb with g | ⟨_,g⟩
  · obtain ⟨S,m,x,hm,hi,he⟩ := g.no_ascent h.toMarkerContext hit hv ht
      (h.origin hz (reach_lt hit _ ((g.same _).mp ht)))
    rw [← he]
    exact top_ge h.toMarkerContext hm hi
  obtain ⟨S,⟨m,x,hm,_⟩,hi,he⟩ := g.back T k ht (h.origin hz (g.below _ ht))
  rw [← he d (by omega)]
  exact top_ge h.toMarkerContext hm hi

theorem PhysicalSite.rise_bound (h : PhysicalSite p ctx c)
    (hit : Reach ctx (official p.lastTop.row) (d+2) it)
    (hr : topIn ctx.source ctx.rootColumn (d+2) it.source = some (r,x))
    (hv : mkAscends ctx (some (r,x)) = .ok true)
    (g : Rise p ctx d it (official x.row) K)
    (ht : inRegion (d+2) it.target T = true) (hz : (T,k) ∈ labels c) :
    ∃ q y, topIn ctx.source ctx.x (d+2) it.source = some (q,y) ∧
      T.coeff d + (official x.row).coeff d ≤ K.coeff d + (official y.row).coeff d := by
  rcases le_or_gt T K with hle | hgt
  · obtain ⟨m,z,hm,_⟩ := h.asc_node hit hr hv
    obtain ⟨q,y,hy,hy'⟩ := top_ge h.toMarkerContext hm (Classification.topIn_inRegion hr)
    exact ⟨q,y,hy,Nat.add_le_add (RowLaw.coeff_le_of_inRegion ht g.target hle) hy'⟩
  have hlt : T < official p.lastTop.row := by
    obtain ⟨e,a,he⟩ := g.action
    apply a.below h.toMarkerContext
    refine ⟨a.le.trans_lt hgt,Row.jump_le_iff.mpr ?_⟩
    intro i hi
    rw [Row.jump_le_iff.mp a.jump i hi, Row.jump_le_iff.mp (same_band g.target ht) i (by omega)]
  obtain ⟨S,⟨m,z,hm,_⟩,hi,hcs,_,he⟩ := g.back ht hgt (h.origin hz hlt)
  obtain ⟨q,y,hy,hy'⟩ := top_ge h.toMarkerContext hm hi
  have := RowLaw.coeff_le_of_inRegion g.source hi hcs.le
  exact ⟨q,y,hy,by omega⟩

theorem PhysicalSite.plain_slots (h : PhysicalSite p ctx c)
    (hit : Reach ctx (official p.lastTop.row) (d+2) it) (hn : it.clean = none)
    (hc : childItemsO (bucketOracles p) ctx (d+2) it = .ok cs)
    (hz : (T,k) ∈ labels c) (ht : inRegion (d+2) it.target T = true) :
    T.coeff d < cs.length := by
  rw [← h.children hit] at hc
  obtain ⟨_,v,_,hv,_⟩ := mkAscends_run h.run.top.build
    (topIn ctx.source ctx.rootColumn (d+2) it.source)
  cases v with
  | false =>
    obtain ⟨q,y,hy,hge⟩ := h.still_bound hit hv ht hz
    unfold childItemsO at hc
    simp only [hy,mkOracles,hv,bind,Except.bind,Bool.false_eq_true,not_false_eq_true,
      if_true,pure,Except.pure] at hc
    split at hc
    · cases hc
    cases Except.ok.inj hc
    rw [List.length_map,List.length_range,RowLaw.height_eq]
    omega
  | true =>
    cases hr : topIn ctx.source ctx.rootColumn (d+2) it.source with
    | none => rw [hr] at hv; cases hv
    | some u =>
      obtain ⟨r,x⟩ := u
      rw [hr] at hv
      cases hu : it.cutBottom with
      | false =>
        obtain ⟨K,hg,hK,_,he⟩ := h.fresh_movement hit hn hu hr hv
        have g : Rise p ctx d it (official x.row) K :=
          ⟨⟨_,hg,le_rfl⟩,Classification.topIn_inRegion hr,hK⟩
        obtain ⟨q,y,hy,hge⟩ := h.rise_bound hit hr hv g ht hz
        unfold childItemsO at hc
        simp only [hy,mkOracles,hr,hv,bind,Except.bind,not_true_eq_false,if_false,hn,hu,
          Bool.false_eq_true,not_false_eq_true,if_true,pure,Except.pure,
          show heightOf (d+2) (some (r,x)) = (official x.row).coeff d from rfl] at hc
        cases Except.ok.inj hc
        rw [List.length_map,List.length_range,RowLaw.height_eq]
        unfold liftBy at he
        omega
      | true =>
        obtain ⟨b,z,htop,g⟩ := h.cut_rise hit hn hu hr hv
        obtain ⟨q,y,hy,hge⟩ := h.rise_bound hit hr hv g ht hz
        apply (child_slots hc _).mpr
        unfold childItemsO at hc
        simp only [hy,mkOracles,hr,hv,bind,Except.bind,not_true_eq_false,if_false,hn,hu,
          pure,Except.pure,htop,if_neg h.positive,RowLaw.height_eq,
          show heightOf (d+2) (some (r,x)) = (official x.row).coeff d from rfl,
          show heightOf (d+2) (some (b,z)) = (official z.row).coeff d from rfl] at hc
        cases Except.ok.inj hc
        refine ⟨_,List.mem_map.mpr ⟨T.coeff d + (official x.row).coeff d,?_,rfl⟩,?_⟩
        · simp only [List.mem_filter,List.mem_range,decide_eq_true_eq]; omega
        · split_ifs <;> simp

theorem PhysicalSite.plain (h : PhysicalSite p ctx c) : PlainChecks p ctx c :=
  ⟨h.start,fun _ _ hit hn _ hc _ hz ht => h.plain_slots hit hn hc hz ht,
    fun _ hit hn hz => h.plain_leaf hit hn hz⟩

theorem hypPlain_holds : HypPlain := by
  intro v hv f l he hl p m hm A X hx c hc
  exact (physicalSite_of_splice hl hm hx hc).plain

theorem hypBucketPairs_holds : HypBucketPairs :=
  hypBucketPairs_iff_lower.mpr (lower_of_local (local_of_plain hypPlain_holds))

theorem hypRmkCells_holds : HypRmkCells :=
  hypRmkCells_of_pairs (hypRmkPairs_iff_bucket.mpr hypBucketPairs_holds)

theorem hypRmk_holds : HypRmk :=
  hypRmk_of_cols (hypRmkX0_of_mkOff0 hypMkOff0_holds) (hypRmkCol_of_cells hypRmkCells_holds)

end WyPto.Cmp

namespace WyPto.Chain
open WyPto.Cmp

theorem hyp66_holds : Hyp66 := hyp66_of_cells hypRmkCells_holds

theorem official_of_weak_of_totals (ht : HypRouteTotals)
    {v : OmegaY.Expansion.Dynamics.Expr} (hv : OmegaY.Expansion.Dynamics.Generated v) :
    WyPto.Dyn.Generated v :=
  official_of_weak_of_cells_totals hypRmkCells_holds ht hv

theorem omegaType_eq_weak_of_totals (ht : HypRouteTotals) :
    WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_cells_totals hypRmkCells_holds ht

end WyPto.Chain

#print axioms WyPto.Cmp.PhysicalSite.plain_slots
#print axioms WyPto.Cmp.PhysicalSite.plain_leaf
#print axioms WyPto.Cmp.hypRmkCells_holds
#print axioms WyPto.Cmp.hypRmk_holds
#print axioms WyPto.Chain.hyp66_holds
#print axioms WyPto.Chain.omegaType_eq_weak_of_totals
