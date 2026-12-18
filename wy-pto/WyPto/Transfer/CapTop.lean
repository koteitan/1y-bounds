import WyPto.Transfer.FreshBand

/-!
# Comparing the maximum below a stored cap with the top of an item
-/

namespace WyPto.Cmp
open OmegaY OmegaY.Canonical OmegaY.Official OmegaY.Official.Recon
open OmegaY.Expansion (Preparation)
open WyPto.Mountain (RowIn rowIn_iff ref_of_ceiling boundaries_desc)

variable {f : List Nat} {l d X : Nat} {p : Preparation f l} {ctx : Context}
  {c : Column} {it : Item} {r : Ref} {x : Cell} {A : Mountain} {T C K B : Row}

structure CapTop (A : Mountain) (X : Nat) (B K : Row) : Prop where
  mem : RowIn A X K
  below : K < B
  max : ∀ z, RowIn A X z → z < B → z ≤ K

theorem CapTop.unique {U : Row} (h : CapTop A X B K) (g : CapTop A X B U) : K = U :=
  le_antisymm (g.max _ h.mem h.below) (h.max _ g.mem g.below)

theorem rowIn_of_real {u : Ref × Cell} (hu : u ∈ realNodes A X) : RowIn A X u.2.row := by
  obtain ⟨a,i,ha,hi,_⟩ := mem_realNodes_iff.mp hu
  exact ⟨a,ha,_,_,hi,rfl⟩

theorem real_of_rowIn (hV : MountainValid A) (hz : 0 < C) (hm : RowIn A X C) :
    ∃ u ∈ realNodes A X, u.2.row = C := by
  obtain ⟨a,ha,i,x,hi,rfl⟩ := hm
  cases i with
  | zero =>
    cases Option.some.inj (hi.symm.trans (WyPto.Mountain.ColumnCopyData.column_valid_of hV ha).phantom)
    exact absurd hz (lt_irrefl _)
  | succ i => exact ⟨(⟨X,i+1⟩,x),mem_realNodes_iff.mpr ⟨a,i,ha,hi,rfl⟩,rfl⟩

theorem cap_region (hi : inRegion (d+2) T (official C) = true)
    (h1 : 1 ≤ C) (hle : C ≤ K) :
    inRegion (d+2) T (official K) = true ↔ K < Row.bump C (d+1) := by
  rw [← WyPto.Mountain.band_iff_lt_bump hle]
  have he : Row.jump C K = Row.jump (official C) (official K) := by
    rw [← JumpLaw.jump_stored (official C) (official K), Classification.stored_official h1,
      Classification.stored_official (h1.trans hle)]
  rw [he,Row.jump_le_iff,RowLaw.inRegion_iff']
  constructor <;> intro h i hge <;> have hh := RowLaw.inRegion_iff'.mp hi i hge
  · exact hh.trans (h i hge).symm
  · exact (h i hge).symm.trans hh

theorem cap_top_of_topIn (hV : MountainValid A) (h1 : 1 ≤ C)
    (hi : inRegion (d+2) T (official C) = true) (hC : RowIn A X C)
    {u : Ref × Cell} (ht : topIn A X (d+2) T = some u) :
    C ≤ u.2.row ∧ CapTop A X (Row.bump C (d+1)) u.2.row := by
  obtain ⟨hm,hu,hmax⟩ := RowLaw.topIn_spec ht
  obtain ⟨z,hz,rfl⟩ := real_of_rowIn hV (Row.zero_lt_one.trans_le h1) hC
  have hle := realNodes_row_le hV hz hm (hmax _ hz hi)
  refine ⟨hle,rowIn_of_real hm,(cap_region hi h1 hle).mp hu,?_⟩
  intro K hk hlt
  rcases le_total K z.2.row with h | h
  · exact h.trans hle
  obtain ⟨b,hb,rfl⟩ := real_of_rowIn hV (Row.zero_lt_one.trans_le (h1.trans h)) hk
  exact realNodes_row_le hV hb hm (hmax _ hb ((cap_region hi h1 h).mpr hlt))

theorem MarkerContext.lift_positive (h : MarkerContext p ctx) (hp : ctx.block ≠ 0)
    (hit : Reach ctx (official p.lastTop.row) (d+2) it)
    (hr : topIn ctx.source ctx.rootColumn (d+2) it.source = some (r,x)) :
    0 < liftBy ctx d it (official x.row) := by
  obtain ⟨a,ha,ht⟩ := Option.bind_eq_some_iff.mp h.run.top.top
  rw [h.run.rootc] at hr
  have hmd := Classification.Proofs.CopyShape.md_source _ _ h.run.top.build a _ ha ht _
    h.run.top.left h.run.top.real d it.source (reach_lt hit) r x hr
  unfold liftBy
  rw [h.run.last]
  apply mul_pos
  · change (official x.row).coeff d < _ at hmd
    omega
  · omega

theorem Recorded.refs (h : Recorded p ctx c) :
    ∃ refs, p.boundaries.mapM (Expansion.below ctx.result ctx.boundary) = .ok refs := by
  obtain ⟨block,start,refs,hwid,st,_⟩ := h.history
  have he : ctx.boundary = start.size - 1 := by
    rw [Context.boundary,h.run.rootc,hwid,st.start_size]; omega
  refine ⟨refs,?_⟩
  rw [he,show Expansion.below ctx.result (start.size-1) = Expansion.below start (start.size-1)
    from funext (st.start_preserved.below (by rw [st.start_size]; omega))]
  exact st.reference_map

theorem CopySite.fresh_target (h : CopySite p ctx c)
    (hit : Reach ctx (official p.lastTop.row) (d+2) it)
    (hn : it.clean = none) (hb : it.cutBottom = false)
    (hr : topIn ctx.source ctx.rootColumn (d+2) it.source = some (r,x))
    (hv : mkAscends ctx (some (r,x)) = .ok true) :
    ∃ b y, topIn ctx.result ctx.boundary (d+2) it.target = some (b,y) ∧
      TargetRow p ctx (official x.row) y.row ∧ x.row ≤ y.row ∧
      CapTop ctx.result ctx.boundary (Row.bump x.row (d+1)) y.row := by
  obtain ⟨hm,hin,_⟩ := RowLaw.topIn_spec hr
  have h1 : 1 ≤ x.row := realNodes_row_one_le (build_valid_of_success h.run.top.build) hm
  have hi : inRegion (d+2) it.target (official x.row) = true := by
    rcases (h.info hit).gap.plain hn hb with hs | hno
    · rw [RowLaw.inRegion_iff']
      intro k hk
      exact (RowLaw.inRegion_iff'.mp hin k hk).trans (hs k hk)
    · rw [CutPredMD.NoRoot,hr] at hno; cases hno
  obtain ⟨u,hu,he⟩ := h.root_rows hm (reach_lt hit _ hin)
  have hrow : RowIn ctx.result ctx.boundary x.row := by
    rw [← Classification.stored_official h1,← he,
      Classification.stored_official (realNodes_row_one_le h.valid hu)]
    exact rowIn_of_real hu
  obtain ⟨⟨b,y⟩,ht⟩ := filter_last_exists
    (P := fun z => inRegion (d+2) it.target (official z.2.row)) hu (by rw [he]; exact hi)
  have ht' : topIn ctx.result ctx.boundary (d+2) it.target = some (b,y) := ht
  obtain ⟨hle,hmax⟩ := cap_top_of_topIn h.valid h1 hi hrow ht'
  refine ⟨b,y,ht',?_,hle,hmax⟩
  obtain ⟨refs,href⟩ := h.refs
  obtain ⟨a,ha,ha'⟩ := hrow
  obtain ⟨κ,hκ,hlt,⟨i,t,hi',ht'⟩,hupper⟩ := ref_of_ceiling ha
    (WyPto.Mountain.ColumnCopyData.column_valid_of h.valid ha) href (boundaries_desc p h.last)
    (h.fresh_cap hit hn hb hr hv) (fun z hz hlt => le_of_not_gt
      (fun hgt => not_lt.mpr (h.no_inner_boundary hit hr _ hz hgt) hlt)) ⟨a,ha,ha'⟩ (Row.lt_bump _ _)
  have htop : CapTop ctx.result ctx.boundary (Row.bump x.row (d+1)) κ := by
    refine ⟨⟨a,ha,i,t,hi',ht'⟩,hlt,?_⟩
    intro z hz hlt
    obtain ⟨k,w,hw,rfl⟩ := (rowIn_iff ha).mp hz
    exact hupper _ _ hw hlt
  exact ⟨refs,href,by rw [Classification.stored_official h1, ← htop.unique hmax]; exact hκ⟩

end WyPto.Cmp

#print axioms WyPto.Cmp.CopySite.fresh_target
