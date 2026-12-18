import WyPto.Transfer.SlotCost

/-!
# Propagation along the clean subtree

Only the entrance from a non-clean item needs a boundary estimate.
Thereafter the offset and generation count imply the excess bound.
-/

namespace WyPto.Cmp
open OmegaY OmegaY.Canonical OmegaY.Official OmegaY.Official.Recon
open OmegaY.Expansion (Preparation ActualRootInterval)
open WyPto.Mountain (MarkerGen markerGen_of_bucket)

variable {f : List Nat} {l d g : Nat} {p : Preparation f l} {ctx : Context}
  {c : Column} {it a : Item} {cs : List Item} {C D : Row} {m : Ref} {x : Cell}

def boundaryHeight (ctx : Context) (d : Nat) (T : Row) :=
  heightOf d (topIn ctx.result ctx.boundary d T)

def TargetRow (p : Preparation f l) (ctx : Context) (C κ : Row) : Prop :=
  ∃ refs, p.boundaries.mapM (Expansion.below ctx.result ctx.boundary) = .ok refs ∧
    Expansion.referenceAt ctx.result refs (stored C) = .ok κ

def CleanBand (p : Preparation f l) (ctx : Context) (d : Nat) (a : Item) (C : Row) : Prop :=
  ∀ r, inRegion d a.target r = true →
    (a.cutBottom = true → C < r) ∧ ∀ κ, TargetRow p ctx C κ → stored r ≤ κ

/-- At the entrance to the clean subtree, certify the top of its target
region, and a boundary node at the base of a cut region. -/
def CleanStart (p : Preparation f l) (ctx : Context) : Prop :=
  ∀ d it, Reach ctx (official p.lastTop.row) (d+2) it → it.clean = none →
    ∀ cs, childItemsO mkOracles ctx (d+2) it = .ok cs →
    ∀ a ∈ cs, ∀ C, a.clean = some C →
      (a.cutBottom = true → Cost ctx a.target 0) ∧
      CleanBand p ctx (d+1) a C

theorem CopySite.clean_next (h : CopySite p ctx c)
    (hit : Reach ctx (official p.lastTop.row) (d+2) it) (hD : it.clean = some D)
    (hc : childItemsO mkOracles ctx (d+2) it = .ok cs) (ha : a ∈ cs)
    (he : a.clean = some C) :
    C = D ∧ ∀ m x g, nodeAt ctx.source ctx.x D = some (m,x) → MarkerGen p m g →
      ∃ j, a.target = Official.slot (d+2) it.target j ∧
        a.offset = ((j : Int) - boundaryHeight ctx (d+2) it.target + it.offset).toNat ∧
        a.offset ≤ g ∧
        (a.cutBottom = true → it.cutBottom = false → D.coeff d < j) := by
  have hi := h.info hit
  have hm := hi.asc (.inl (by simp [hD]))
  obtain ⟨r,y,ht,hy⟩ := hi.cleanTop _ hD
  obtain ⟨m,x,hn,hs,hmem⟩ := h.clean hit hD
  obtain ⟨k,hk⟩ := markerGen_of_bucket p hmem
  have hx : m.column = ctx.x := (RowLaw.realNodes_column (RowLaw.nodeAt_spec hn).1).1
  have hgen : ∀ g, MarkerGen p m g →
      mkGenerations ctx.source ctx.rootColumn (ctx.x+1) m 0 = .ok g := by
    intro g hg
    rw [h.source,h.run.rootc]
    simpa using (markerGen_run hg h.last hs (by omega : m.column < ctx.x + 1) 0).2
  have heq : ∀ g, MarkerGen p m g → g = k :=
    fun g hg => Except.ok.inj ((hgen g hg).symm.trans (hgen k hk))
  unfold childItemsO at hc
  simp only [mkOracles,hm,bind,Except.bind,not_true_eq_false,if_false,hD,hn,
    pure,Except.pure,hgen k hk,if_neg h.positive] at hc
  split at hc
  · cases Except.ok.inj hc; cases ha
  · split at hc
    · cases hc
    · cases Except.ok.inj hc
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
      rw [List.mem_range] at hj
      have hle : ((j : Int) - boundaryHeight ctx (d+2) it.target + it.offset).toNat ≤ k := by
        unfold boundaryHeight; omega
      split_ifs at he ⊢ <;> cases he
      all_goals
        refine ⟨rfl,?_⟩
        intro m' x' g hn' hg
        cases Option.some.inj (hn.symm.trans hn')
        refine ⟨j,rfl,rfl,hle.trans_eq (heq g hg).symm,?_⟩
        simp_all only [heightOf, RowLaw.height_eq,decide_eq_true_eq,
          Bool.false_eq_true, not_false_eq_true, true_implies]
        simp

theorem CopySite.clean_band (h : CopySite p ctx c) (hstart : CleanStart p ctx)
    (hit : Reach ctx (official p.lastTop.row) d it) (he : it.clean = some C)
    (hn : nodeAt ctx.source ctx.x C = some (m,x)) (hg : MarkerGen p m g) :
    CleanBand p ctx d it C ∧
      (it.cutBottom = true → Cost ctx it.target it.offset ∧ Cost ctx it.target g) := by
  induction hit generalizing C with
  | base hp =>
    obtain ⟨_,_,_,_,heq⟩ := RowLaw.mem_lowerItems hp
    cases heq; cases he
  | @child d it a cs hit hc ha ih =>
    cases hD : it.clean with
    | none =>
      obtain ⟨h0,hband⟩ := hstart _ _ hit hD cs hc a ha C he
      exact ⟨hband,fun ha => ⟨(h0 ha).mono (Nat.zero_le _),(h0 ha).mono (Nat.zero_le _)⟩⟩
    | some D =>
      obtain ⟨rfl,hslot⟩ := h.clean_next hit hD hc ha he
      obtain ⟨j,hj,hoff,hg',hgt⟩ := hslot _ _ _ hn hg
      obtain ⟨hband,hcost⟩ := ih hD hn
      have hi := h.info hit
      refine ⟨?_,?_⟩
      · intro r hr
        rw [hj,RowLaw.inRegion_slot_iff] at hr
        obtain ⟨hlo,hhi⟩ := hband r hr.1
        refine ⟨fun hcut => ?_,hhi⟩
        cases hb : it.cutBottom with
        | true => exact hlo hb
        | false =>
          obtain ⟨s,y,ht,hy⟩ := hi.cleanTop _ hD
          have hin := Classification.topIn_inRegion ht
          rw [hy] at hin
          have hin' : inRegion (d+2) it.target C = true := by
            rw [RowLaw.inRegion_iff']
            intro k hk
            rw [RowLaw.inRegion_iff'.mp hin k hk]
            exact hi.gap.clean C hD hb k hk
          exact (RowLaw.lt_slot_of_inRegion hin' (hgt hcut hb)).trans_le
            (RowLaw.slot_le_of_inRegion hr.1 hr.2.ge)
      · intro _
        have hmiss : topIn ctx.result ctx.boundary (d+2) it.target = none →
            Cost ctx it.target it.offset := by
          intro ho
          cases hb : it.cutBottom with
          | true => exact (hcost hb).1
          | false =>
            obtain ⟨_,hf,_⟩ := h.boundary hit hi.gap hi.asc (by simp [hD]) hb
            rw [ho] at hf; cases hf
        have hca : Cost ctx a.target a.offset := by
          rw [hj,hoff]
          exact h.slot_offset (reach_target_zero hit) hmiss j
        exact ⟨hca,hca.mono hg'⟩

theorem CopySite.clean_leaf (h : CopySite p ctx c) (hstart : CleanStart p ctx)
    (hit : Reach ctx (official p.lastTop.row) 1 it) (he : it.clean = some C) :
    LeafAt p ctx c it := by
  cases hb : it.cutBottom with
  | false => exact h.clean_image hit he hb
  | true =>
    apply (h.clean_cut_iff hit he hb).mpr
    intro m x q hn hw
    obtain ⟨m',x',hn',hs,hm⟩ := h.clean hit he
    cases Option.some.inj (hn'.symm.trans hn)
    obtain ⟨g,hg⟩ := markerGen_of_bucket p hm
    obtain ⟨hband,hcost⟩ := h.clean_band hstart hit he hn hg
    obtain ⟨hlo,hhi⟩ := hband it.target (RowLaw.self_inRegion _ _)
    have hlt := hlo hb
    obtain ⟨_,_,_,a,ha,hmap,_,hwin⟩ := h.window hn hs hm hg hw
    have hC : ∃ u ∈ realNodes ctx.result ctx.boundary, official u.2.row = C := by
      obtain ⟨r,y,ht,hy⟩ := (h.info hit).cleanTop _ he
      obtain ⟨hu,hin,_⟩ := RowLaw.topIn_spec ht
      rw [← hy]
      exact h.root_rows hu (reach_lt hit _ hin)
    have hm' := window_of_cost h.toWeakContext a ha hwin hC hlt
      (hhi _ ⟨_,hmap,a.ambient_query⟩) (hcost hb).2
    rw [JumpLaw.official_stored] at hm'
    exact hm'.resolve_right (stored_strictMono hlt).ne'

end WyPto.Cmp
#print axioms WyPto.Cmp.CopySite.clean_leaf
