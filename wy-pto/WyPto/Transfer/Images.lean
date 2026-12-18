import WyPto.Transfer.Movement

/-!
# Images of ordinary rows and the marker that controls them
-/

namespace WyPto.Cmp
open OmegaY OmegaY.Canonical OmegaY.Official OmegaY.Official.Recon
open OmegaY.Expansion (Preparation BucketMem CellAt ColumnCopyData NoPrematureOne)
open WyPto.Chain

variable {f : List Nat} {l j e : Nat} {p : Preparation f l} {ctx : Context}
  {c : Column} {m : Ref} {C K S T : Row} {x : Cell}

def Fixed (p : Preparation f l) (ctx : Context) (S : Row) : Prop :=
  ∀ C K e, Movement p ctx C K e → ¬ Inside C e S

inductive Image (p : Preparation f l) (ctx : Context) (S : Row) : Row → Prop
  | fixed : Fixed p ctx S → Image p ctx S S
  | lift {C K : Row} {e : Nat} : Movement p ctx C K e → Inside C e S →
      Image p ctx S (Row.lift C K S)

structure Table (p : Preparation f l) (ctx : Context) (c : Column) where
  refs : List Ref
  data : ColumnCopyData ctx.result p.marked refs ctx.x (ctx.width * ctx.block) ctx.rootColumn
  source : p.reduced[ctx.x]? = some data.sources
  ready : NoPrematureOne data.sources
  query : p.boundaries.mapM (Expansion.below ctx.result ctx.boundary) = .ok refs
  run : Expansion.copyColumn ctx.result p.marked refs ctx.x
    (ctx.width * ctx.block) ctx.rootColumn = .ok c

theorem Recorded.table (h : Recorded p ctx c) : Nonempty (Table p ctx c) := by
  obtain ⟨block,start,refs,hwid,st,_,hrun⟩ := h.history
  have hu : ctx.x < p.reduced.size := by have := h.upper; rw [p.reduced_size_eq]; omega
  obtain ⟨a,hn,_⟩ := st.column_data h.last hu
  have hd : p.reduced[ctx.x]? = some a.sources :=
    (st.base_ambient _ hu).symm.trans a.source_column
  have he : ctx.boundary = start.size - 1 := by
    rw [Context.boundary,h.run.rootc,hwid,st.start_size]; omega
  have hm : p.boundaries.mapM (Expansion.below ctx.result ctx.boundary) = .ok refs := by
    rw [he,show Expansion.below ctx.result (start.size-1) = Expansion.below start (start.size-1)
      from funext (st.start_preserved.below (by rw [st.start_size]; omega))]
    exact st.reference_map
  rw [← hwid,← h.run.rootc] at hrun
  have ha : ∃ b : ColumnCopyData ctx.result p.marked refs ctx.x (ctx.width * ctx.block)
      ctx.rootColumn, p.reduced[ctx.x]? = some b.sources ∧ NoPrematureOne b.sources := by
    rw [hwid,h.run.rootc]
    exact ⟨a,hd,hn⟩
  obtain ⟨b,hb,hn'⟩ := ha
  exact ⟨refs,b,hb,hn',hm,hrun⟩

namespace Table
variable (t : Table p ctx c)

abbrev src (hm : m ∈ t.data.bucket) := (t.data.marker_data m hm).current.row
abbrev dest (hm : m ∈ t.data.bucket) := (t.data.marker_data m hm).targetCell.row

def Band (m : Ref) (z : Row) : Prop :=
  ∀ m' (hm' : m' ∈ t.data.bucket), m.index < m'.index → z < t.src hm'

theorem source_cell (hm : m ∈ t.data.bucket) :
    CellAt p.reduced m (t.data.marker_data m hm).current :=
  ⟨_,by rw [t.data.marker_columns _ hm]; exact t.source,(t.data.marker_data m hm).current_at⟩

theorem active (h : Recorded p ctx c) (hm : m ∈ t.data.bucket) (hpos : 0 < t.src hm) :
    ∃ C K e, Movement p ctx C K e ∧ t.src hm = stored C ∧ t.dest hm = stored K := by
  have hread := t.source_cell hm
  have hs : 1 ≤ t.src hm := by
    have hn : m.index ≠ 0 := by
      intro hz
      have hcur := (t.data.marker_data m hm).current_at
      have hcur := (congrArg (fun i : Nat => t.data.sources[i]?) hz.symm).trans hcur
      have he := Option.some.inj (hcur.symm.trans t.data.source_valid.phantom)
      exact not_lt.mpr (le_of_eq (congrArg Cell.row he)) hpos
    have hmem : (⟨ctx.x,m.index⟩,(t.data.marker_data m hm).current) ∈
        realNodes p.reduced ctx.x := by
      refine mem_realNodes_iff.mpr ⟨_,m.index-1,t.source,?_,?_⟩ <;>
        rw [Nat.sub_add_cancel (by omega)]
      · exact (t.data.marker_data m hm).current_at
    exact realNodes_row_one_le p.reduced_valid hmem
  have ht : 1 ≤ t.dest hm := hs.trans (t.data.marker_data m hm).target_lower
  obtain ⟨e,hg⟩ := h.movement hm hread (Classification.stored_official hs).symm
    (K := official (t.dest hm)) ⟨t.refs,t.query,by
      rw [Classification.stored_official hs,Classification.stored_official ht]
      exact (t.data.marker_data m hm).reference⟩
  exact ⟨_,_,e,hg,(Classification.stored_official hs).symm,(Classification.stored_official ht).symm⟩

theorem marker_gap (h : Recorded p ctx c) (hm : m ∈ t.data.bucket)
    (ha : Movement p ctx C K e) (hs : Inside C e S) (hb : t.Band m (stored S))
    (hle : t.src hm ≤ stored S) : t.src hm = stored C := by
  obtain ⟨m',x',hm',hx,he⟩ := ha.marker
  have he' : t.src hm' = stored C :=
    (congrArg Cell.row (WyPto.Mountain.marker_current_eq t.data t.source hm' hx)).trans he
  rcases lt_trichotomy m.index m'.index with lt | eq | gt
  · exact absurd ((hb m' hm' lt).trans_eq he') (not_lt.mpr (Inside.iff_stored.mp hs).1.le)
  · have hmeq : m = m' := by
      cases m; cases m'
      simp only [Ref.mk.injEq]
      exact ⟨(t.data.marker_columns _ hm).trans (t.data.marker_columns _ hm').symm,eq⟩
    subst m'; exact he'
  have hlt : t.src hm' < t.src hm := t.data.source_valid.rows_strict _ _ _ _
    (t.data.marker_data _ hm').current_at (t.data.marker_data _ hm).current_at gt
  rw [he'] at hlt
  have hmem := marker_boundary h.last hm (t.source_cell hm)
    ((Total.stored_pos _).trans hlt)
  exact absurd (Inside.iff_stored.mp hs).2 (not_lt.mpr ((ha.gap _ hmem hlt).trans hle))

theorem marker_fixed (h : Recorded p ctx c) (hm : m ∈ t.data.bucket)
    (he : t.src hm = stored S) : Fixed p ctx S := by
  intro C K e ha hs
  change (t.data.marker_data m hm).current.row = stored S at he
  have hmem := marker_boundary h.last hm (t.source_cell hm) (by rw [he]; exact Total.stored_pos _)
  rw [he] at hmem
  exact not_lt.mpr (ha.gap _ hmem (Inside.iff_stored.mp hs).1) (Inside.iff_stored.mp hs).2

theorem image (h : Recorded p ctx c) (hm : m ∈ t.data.bucket)
    (hb : t.Band m (stored S)) (hlo : t.src hm < stored S) :
    ∃ T, Image p ctx S T ∧ Row.lift (t.src hm) (t.dest hm) (stored S) = stored T := by
  by_cases hf : Fixed p ctx S
  · refine ⟨S,.fixed hf,?_⟩
    by_cases hz : t.src hm = 0
    · rw [show t.dest hm = 0 from t.data.target_zero hm hz,hz,Row.lift_identity (Row.zero_le _)]
    obtain ⟨C,K,e,ha,he,he'⟩ := t.active h hm (lt_of_le_of_ne (Row.zero_le _) (Ne.symm hz))
    rw [he,he']
    rw [he] at hlo
    exact WyPto.Mountain.lift_eq_self_of_above_band (Classification.stored_mono ha.le)
      (Row.lt_cap_of_jump_le (by rw [JumpLaw.jump_stored]; exact ha.jump))
      (le_of_not_gt fun hlt => hf C K e ha (Inside.iff_stored.mpr ⟨hlo,hlt⟩))
  unfold Fixed at hf
  push Not at hf
  obtain ⟨C,K,e,ha,hs⟩ := hf
  have he := t.marker_gap h hm ha hs hb hlo.le
  have ht := (t.data.marker_data _ hm).reference
  change Expansion.referenceAt _ _ (t.src hm) = .ok (t.dest hm) at ht
  rw [he] at ht
  have hk : t.dest hm = stored K := TargetRow.unique (p := p) (ctx := ctx)
    ⟨_,t.query,ht⟩ ha.target
  exact ⟨_,.lift ha hs,by rw [he,hk,lift_stored hs.1.le ha.le]⟩

end Table
end WyPto.Cmp

#print axioms WyPto.Cmp.Table.image
