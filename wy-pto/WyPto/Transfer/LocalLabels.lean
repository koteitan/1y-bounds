import WyPto.Transfer.MarkerTotal

/-!
# From local height bounds and leaf labels to the weak lower bound
-/

namespace WyPto.Cmp
open OmegaY OmegaY.Canonical OmegaY.Official OmegaY.Official.Recon WyPto.Chain
open OmegaY.Expansion (Preparation)
open OmegaY.Expansion.Dynamics (Expr)

variable {f : List Nat} {l d : Nat} {p : Preparation f l} {ctx : Context}
  {ys : List Label} {it : Item}

/-- The bound concerns only a single coefficient of each row of the
weak column. Empty target regions impose no condition. -/
def SlotBounds (p : Preparation f l) (ctx : Context) (ys : List Label) : Prop :=
  ∀ d it, Reach ctx (official p.lastTop.row) (d+2) it →
    ∀ cs, childItemsO (bucketOracles p) ctx (d+2) it = .ok cs →
    ∀ z ∈ ys, region (d+2) it z = true → z.1.coeff d < cs.length

/-- Test one row and its parent column. No call to either recursive
program occurs in the comparison. -/
def LeafLabels (p : Preparation f l) (ctx : Context) (ys : List Label) : Prop :=
  ∀ it, Reach ctx (official p.lastTop.row) 1 it →
    ∀ k, (it.target,k) ∈ ys ↔
      ∃ m x, nodeAt ctx.source ctx.x it.source = some (m,x) ∧
        emitCode ctx ⟨it.target,leafParent p ctx it x⟩ = k

private theorem leaf_labels (hs : ys.Pairwise beforeRow) (hl : LeafLabels p ctx ys)
    (hit : Reach ctx (official p.lastTop.row) 1 it) :
    (leafOutput p ctx it).map (emitLabel ctx) = ys.filter (region 1 it) := by
  have h1 : ((leafOutput p ctx it).map (emitLabel ctx)).Pairwise beforeRow := by
    unfold leafOutput
    split <;> simp
  let _ : Std.Irrefl beforeRow := ⟨fun _ => lt_irrefl _⟩
  let _ : Std.Antisymm beforeRow := ⟨fun _ _ h h' => False.elim (lt_asymm h h')⟩
  apply h1.eq_of_mem_iff (hs.filter _)
  rintro ⟨r,k⟩
  rw [List.mem_filter,region,RowLaw.inRegion_one_iff]
  change _ ↔ (r,k) ∈ ys ∧ r = it.target
  by_cases hr : r = it.target
  · subst r
    rw [hl it hit]
    cases hn : nodeAt ctx.source ctx.x it.source with
    | none => simp [leafOutput,hn]
    | some z =>
      obtain ⟨m,x⟩ := z
      simp [leafOutput,hn,emitLabel,eq_comm]
  · unfold leafOutput
    split <;> simp [emitLabel,hr]

theorem WeakContext.item_labels (h : WeakContext p ctx) (hs : ys.Pairwise beforeRow)
    (hb : SlotBounds p ctx ys) (hl : LeafLabels p ctx ys) :
    ∀ d it, Reach ctx (official p.lastTop.row) d it →
      ∃ es, runItemO (bucketOracles p) ctx d it = .ok es ∧
        es.map (emitLabel ctx) = ys.filter (region d it)
  | 0, _, hit => by
    cases hit with
    | base hp =>
      obtain ⟨k,_,_,_,he⟩ := RowLaw.mem_lowerItems hp
      cases he
  | 1, _, hit => ⟨_,h.leaf_bucket hit,leaf_labels hs hl hit⟩
  | d+2, it, hit => by
    obtain ⟨cs,hc⟩ := h.children_run hit
    have hc' := (h.children hit).symm.trans hc
    have hr := mapM_regions (ctx := ctx) (runItemO (bucketOracles p) ctx (d+1)) cs
      (region (d+1)) (region (d+2) it) hs (child_order hc)
      (fun a ha z hz => ((child_covers_iff hc z).mp ⟨a,ha,hz⟩).1)
      (fun z hz hi => (child_covers_iff hc z).mpr ⟨hi,hb d it hit cs hc' z hz hi⟩)
      (fun a ha => h.item_labels hs hb hl _ a (.child hit hc ha))
    obtain ⟨vs,hv,he⟩ := hr
    refine ⟨vs.flatten,?_,he⟩
    rw [runItemO, hc']
    simp [bind, Except.bind, hv, pure, Except.pure]

def HypLocalLabels : Prop :=
  ∀ (v : Expr), WyPto.Dyn.Generated v →
    ∀ (f : List Nat) (l : Nat), v.val = f ++ [l] → ∀ (hl : 1 < l)
      (p : Preparation f l) (m : Nat), 0 < m →
    let A := p.spliceMountain hl m
    ∀ X, f.length < X → ∀ c : Column, A[X]? = some c →
    let ctx := ctxAt p.initial p.root.column f.length (A.extract 0 X) X
    SlotBounds p ctx (labels c) ∧ LeafLabels p ctx (labels c)

theorem lower_of_local (h : HypLocalLabels) : HypLowerPairs := by
  intro v hv f l he hl p m hm A X hx c hc ctx
  obtain ⟨hb,hf⟩ := h v hv f l he hl p m hm X hx c hc
  have hw : WeakContext p ctx := weakContext_of_splice hl hx hc
  have hV := p.spliceMountain_valid hl m
  have hs := labels_ordered hV hc
  obtain ⟨vs,hvs,heq⟩ := lower_partition (ctx := ctx) p hs fun z hz =>
    hw.item_labels hs hb hf z.1 z.2 (.base hz)
  exact ⟨vs,hvs,matches_labels hV hc (p.top_row_gt_one hl) heq⟩

end WyPto.Cmp

namespace WyPto.Chain
open WyPto.Cmp

theorem official_of_weak_of_local_totals (hp : HypLocalLabels) (ht : HypRouteTotals)
    {v : OmegaY.Expansion.Dynamics.Expr} (hv : OmegaY.Expansion.Dynamics.Generated v) :
    WyPto.Dyn.Generated v :=
  official_of_weak_of_lower_totals (lower_of_local hp) ht hv

theorem omegaType_eq_weak_of_local_totals (hp : HypLocalLabels) (ht : HypRouteTotals) :
    WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_lower_totals (lower_of_local hp) ht

end WyPto.Chain
#print axioms WyPto.Cmp.lower_of_local
#print axioms WyPto.Chain.omegaType_eq_weak_of_local_totals
