import WyPto.Transfer.Offset

/-!
# No missed weak row at a clean item
-/

namespace WyPto.Cmp
open OmegaY OmegaY.Canonical OmegaY.Official OmegaY.Official.Recon
open OmegaY.Expansion (Preparation)
open WyPto.Mountain (MarkerGen markerGen_of_bucket)
open OmegaY.Expansion.Dynamics (Expr)

variable {f : List Nat} {l d g : Nat} {p : Preparation f l} {ctx : Context}
    {c : Column} {it : Item} {cs : List Item} {C : Row} {m : Ref} {x : Cell}

theorem CopySite.clean_length (h : CopySite p ctx c)
    (hit : Reach ctx (official p.lastTop.row) (d+2) it) (he : it.clean = some C)
    (hn : nodeAt ctx.source ctx.x C = some (m,x)) (hg : MarkerGen p m g)
    (hc : childItemsO (bucketOracles p) ctx (d+2) it = .ok cs) :
    cs.length = ((boundaryHeight ctx (d+2) it.target : Int) + g - it.offset + 1).toNat := by
  have hi := h.info hit
  have hm := hi.asc (.inl (by simp [he]))
  obtain ⟨r,y,ht,hy⟩ := hi.cleanTop _ he
  obtain ⟨m',x',hn',hs,_⟩ := h.clean hit he
  cases Option.some.inj (hn'.symm.trans hn)
  obtain ⟨hm',hr⟩ := RowLaw.nodeAt_spec hn
  have hx : m.column = ctx.x := (RowLaw.realNodes_column hm').1
  have hgen : mkGenerations ctx.source ctx.rootColumn (ctx.x+1) m 0 = .ok g := by
    rw [h.source,h.run.rootc]
    simpa using (markerGen_run hg h.last hs (by omega : m.column < ctx.x + 1) 0).2
  have hhas : RowLaw.Has ctx (d+2) it.source := by
    refine ⟨_,hm',?_⟩
    rw [hr,← hy]
    exact Classification.topIn_inRegion ht
  rw [← h.children hit] at hc
  obtain ⟨⟨r',y'⟩,hx'⟩ := Option.ne_none_iff_exists'.mp (RowLaw.has_iff_topIn.mp hhas)
  unfold childItemsO at hc
  simp only [hx',mkOracles,hm,bind,Except.bind,not_true_eq_false,if_false,he,hn,
    pure,Except.pure,hgen,if_neg h.positive] at hc
  split at hc
  · cases hc
  cases Except.ok.inj hc
  rw [List.length_map,List.length_range]
  rfl

theorem CopySite.clean_slots (h : CopySite p ctx c) (hstart : CleanStart p ctx)
    (hit : Reach ctx (official p.lastTop.row) (d+2) it) (he : it.clean = some C)
    (hc : childItemsO (bucketOracles p) ctx (d+2) it = .ok cs)
    {z : Label} (hz : z ∈ labels c) (hi : region (d+2) it z = true) :
    z.1.coeff d < cs.length := by
  obtain ⟨m,x,hn,_,hm⟩ := h.clean hit he
  obtain ⟨g,hg⟩ := markerGen_of_bucket p hm
  rw [h.clean_length hit he hn hg hc]
  have hinfo := h.info hit
  by_cases hlt : C < z.1
  · obtain ⟨u,hu,_,hcost⟩ := h.clean_cost_bound hstart hit he hn hg hz hi hlt
    by_cases ho : 0 < it.offset
    · have hlow := h.offset_bound hit ho _ hi u hu
      rw [show d+2-1 = d+1 from rfl,weight_succ] at hlow
      omega
    by_cases hb : boundaryHeight ctx (d+2) it.target < z.1.coeff d
    · have := h.over_boundary hi hb hu
      omega
    omega
  have hb : it.cutBottom = false := by
    by_contra! hh
    exact hlt (((h.clean_band hstart hit he hn hg).1 _ hi).1 (by simpa using hh))
  obtain ⟨r,y,ht,hy⟩ := hinfo.cleanTop _ he
  have hin := Classification.topIn_inRegion ht
  rw [hy] at hin
  have hin' : inRegion (d+2) it.target C = true := by
    rw [RowLaw.inRegion_iff']
    intro k hk
    rw [RowLaw.inRegion_iff'.mp hin k hk]
    exact hinfo.gap.clean C he hb k hk
  have hle := RowLaw.coeff_le_of_inRegion hi hin' (le_of_not_gt hlt)
  have hcl : it.clean.isSome := by simp [he]
  have ho := hinfo.inv.2.2 hcl hb
  obtain ⟨b,hb',hb''⟩ := h.boundary hit hinfo.gap hinfo.asc hcl hb
  rw [ht,← hb'] at hb''
  change (official y.row).coeff d ≤ boundaryHeight ctx (d+2) it.target at hb''
  rw [hy] at hb''
  omega

/-- The remaining comparisons are on non-clean items and on the
transition from a non-clean item to a clean child. -/
structure PlainChecks (p : Preparation f l) (ctx : Context) (c : Column) : Prop where
  start : CleanStart p ctx
  slots : ∀ d it, Reach ctx (official p.lastTop.row) (d+2) it → it.clean = none →
    ∀ cs, childItemsO (bucketOracles p) ctx (d+2) it = .ok cs →
    ∀ z ∈ labels c, region (d+2) it z = true → z.1.coeff d < cs.length
  leaf : ∀ it, Reach ctx (official p.lastTop.row) 1 it → it.clean = none →
    it.source ≠ 0 → LeafAt p ctx c it

theorem CopySite.local_labels (h : CopySite p ctx c) (hp : PlainChecks p ctx c) :
    SlotBounds p ctx (labels c) ∧ LeafLabels p ctx (labels c) := by
  constructor
  · intro d it hit cs hc z hz hi
    cases he : it.clean with
    | none => exact hp.slots _ _ hit he _ hc z hz hi
    | some C => exact h.clean_slots hp.start hit he hc hz hi
  · intro it hit
    cases he : it.clean with
    | some C => exact h.clean_leaf hp.start hit he
    | none =>
      by_cases hz : it.source = 0
      · exact h.implicit_bottom hit he hz
      exact hp.leaf _ hit he hz

def HypPlain : Prop :=
  ∀ (v : Expr), WyPto.Dyn.Generated v →
    ∀ (f : List Nat) (l : Nat), v.val = f ++ [l] → ∀ (hl : 1 < l)
      (p : Preparation f l) (m : Nat), 0 < m →
    let A := p.spliceMountain hl m
    ∀ X, f.length < X → ∀ c : Column, A[X]? = some c →
    PlainChecks p (ctxAt p.initial p.root.column f.length (A.extract 0 X) X) c

theorem local_of_plain (hp : HypPlain) : HypLocalLabels := by
  intro v hv f l he hl p m hm A X hx c hc
  exact (copySite_of_splice hl hm hx hc).local_labels (hp v hv f l he hl p m hm X hx c hc)

end WyPto.Cmp

namespace WyPto.Chain
open WyPto.Cmp

theorem official_of_weak_of_plain_totals (hp : HypPlain) (ht : HypRouteTotals)
    {v : OmegaY.Expansion.Dynamics.Expr} (hv : OmegaY.Expansion.Dynamics.Generated v) :
    WyPto.Dyn.Generated v :=
  official_of_weak_of_local_totals (local_of_plain hp) ht hv

theorem omegaType_eq_weak_of_plain_totals (hp : HypPlain) (ht : HypRouteTotals) :
    WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_local_totals (local_of_plain hp) ht

end WyPto.Chain

#print axioms WyPto.Cmp.CopySite.clean_slots
#print axioms WyPto.Chain.omegaType_eq_weak_of_plain_totals
