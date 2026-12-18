import WyPto.Transfer.Leaf
import WyPto.Official.Recon.JumpLawBlock0

/-!
# Assembling row and parent comparisons from disjoint item regions
-/

namespace WyPto.Cmp
open OmegaY OmegaY.Canonical OmegaY.Official OmegaY.Official.Recon WyPto.Chain
open OmegaY.Expansion (Preparation)

abbrev Label := Row × Nat

def emitLabel (ctx : Context) (e : Emit) : Label := (e.row, emitCode ctx e)
def cellLabel (x : Cell) : Label := (official x.row, parentNumber id (RL x))
def labels (c : Column) : List Label := c.toList.tail.map cellLabel
def beforeRow (u v : Label) := u.1 < v.1
def region (d : Nat) (it : Item) (z : Label) := inRegion d it.target z.1

variable {f : List Nat} {l X d : Nat} {p : Preparation f l} {ctx : Context}
    {it : Item} {A : Mountain} {c : Column} {ys : List Label}

theorem labels_ordered (hv : MountainValid A) (hc : A[X]? = some c) :
    (labels c).Pairwise beforeRow := by
  have he : (realNodes A X).map Prod.snd = c.toList.tail := by
    apply List.ext_getElem?
    intro k
    simp [realNodes_getElem?, hc, List.getElem?_tail, Function.comp_def]
  rw [labels, ← he, List.pairwise_map, List.pairwise_map]
  exact (realNodes_pairwise A X).imp_of_mem fun hp hq hlt =>
    Total.realNodes_official_lt hv hp hq hlt

theorem matches_labels (hv : MountainValid A) (hc : A[X]? = some c)
    {τ : Row} (ht : 1 < τ) {es : List Emit}
    (he : es.map (emitLabel ctx) = (labels c).filter fun z => decide (z.1 < official τ)) :
    LowerMatches τ ctx es c := by
  have cv := WyPto.Mountain.ColumnCopyData.column_valid_of hv hc
  have hp : c.toList[0]? = some phantom := by simpa using cv.phantom
  have hreal : ∀ x ∈ c.toList.tail, (1 : Row) ≤ x.row := by
    intro x hx
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
    rw [List.getElem?_tail, Array.getElem?_toList] at hk
    exact realNodes_row_one_le hv ((mem_realNodes_iff
      (p := (⟨X,k+1⟩,x))).mpr ⟨c,k,hc,hk,rfl⟩)
  have hh : ((labels c).filter fun z => decide (z.1 < official τ)) =
      (c.toList.tail.filter fun x => decide (x.row < τ)).map cellLabel := by
    rw [labels, List.filter_map]
    congr 1
    apply List.filter_congr
    intro x hx
    have hiff : official x.row < official τ ↔ x.row < τ :=
      ⟨fun h => row_lt_of_official ht.le h, official_strictMono (hreal x hx)⟩
    simp [cellLabel, hiff]
  rw [hh] at he
  have hr := congrArg (List.map (fun z : Label => stored z.1)) he
  have hk := congrArg (List.map Prod.snd) he
  simp only [List.map_map, Function.comp_def, emitLabel, cellLabel] at hr hk
  have hlow : lowPart τ c = phantom :: (c.toList.tail.filter fun x => decide (x.row < τ)) := by
    unfold lowPart
    generalize c.toList = xs at hp ⊢
    cases xs with
    | nil => cases hp
    | cons x xs =>
      cases Option.some.inj hp
      have h0 := lt_of_le_of_lt (Row.zero_le _) ht
      simp [phantom,h0]
  rw [LowerMatches, hlow]
  refine ⟨?_, ?_⟩
  · rw [hr, List.map_cons]
    congr 1
    exact List.map_congr_left (fun x hx =>
      Classification.stored_official (hreal x (List.mem_filter.mp hx).1))
  · simp only [hk, codesOf, List.map_cons, List.map_map, Function.comp_def]
    rfl


private theorem mapM_outputs {α : Type} (go : α → Result (List Emit)) (xs : List α)
    (out : α → List Label)
    (run : ∀ x ∈ xs, ∃ es, go x = .ok es ∧ es.map (emitLabel ctx) = out x) :
    ∃ vs, xs.mapM go = .ok vs ∧ vs.flatten.map (emitLabel ctx) = xs.flatMap out := by
  induction xs with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨es,he,hl⟩ := run x List.mem_cons_self
    obtain ⟨vs,hv,hm⟩ := ih (fun y hy => run y (List.mem_cons_of_mem _ hy))
    refine ⟨es :: vs, ?_, ?_⟩
    · rw [List.mapM_cons, he, hv]; rfl
    · rw [List.flatten_cons, List.map_append, hl, hm, List.flatMap_cons]

/-- Reassemble filtered sublists. Coverage is required only for labels
actually present in the output column. -/
theorem mapM_regions {α : Type} (go : α → Result (List Emit)) (xs : List α)
    (slice : α → Label → Bool) (whole : Label → Bool)
    (hs : ys.Pairwise beforeRow)
    (ho : xs.Pairwise fun a b => ∀ u v, slice a u = true → slice b v = true → beforeRow u v)
    (hsub : ∀ x ∈ xs, ∀ z, slice x z = true → whole z = true)
    (hcov : ∀ z ∈ ys, whole z = true → ∃ x ∈ xs, slice x z = true)
    (run : ∀ x ∈ xs, ∃ es, go x = .ok es ∧ es.map (emitLabel ctx) = ys.filter (slice x)) :
    ∃ vs, xs.mapM go = .ok vs ∧ vs.flatten.map (emitLabel ctx) = ys.filter whole := by
  obtain ⟨vs,hvs,he⟩ := mapM_outputs go xs _ run
  refine ⟨vs,hvs,he.trans ?_⟩
  have hall : (xs.flatMap fun x => ys.filter (slice x)).Pairwise beforeRow := by
    rw [List.pairwise_flatMap]
    refine ⟨fun _ _ => hs.filter _, ho.imp ?_⟩
    intro a b h u hu v hv
    exact h u v (List.mem_filter.mp hu).2 (List.mem_filter.mp hv).2
  let _ : Std.Irrefl beforeRow := ⟨fun _ => lt_irrefl _⟩
  let _ : Std.Antisymm beforeRow := ⟨fun _ _ h h' => False.elim (lt_asymm h h')⟩
  apply hall.eq_of_mem_iff (hs.filter _)
  intro z
  rw [List.mem_flatMap, List.mem_filter]
  constructor
  · rintro ⟨x,hx,hz⟩
    obtain ⟨hm,ht⟩ := List.mem_filter.mp hz
    exact ⟨hm, hsub x hx _ ht⟩
  · rintro ⟨hm,ht⟩
    obtain ⟨x,hx,hz⟩ := hcov z hm ht
    exact ⟨x,hx,List.mem_filter.mpr ⟨hm,hz⟩⟩

theorem child_order {O : Oracles} {cs : List Item}
    (hc : childItemsO O ctx (d+2) it = .ok cs) :
    cs.Pairwise fun a b => ∀ u v, region (d+1) a u = true → region (d+1) b v = true →
      beforeRow u v := by
  apply (childItemsO_targets hc).2.imp
  rintro a b ⟨j,k,hjk,ha,hb⟩ u v hu hv
  rw [region, ha] at hu
  rw [region, hb] at hv
  exact slot_region_lt (d := d+2) (by omega) hjk hu hv

theorem lower_partition (p : Preparation f l) (hs : ys.Pairwise beforeRow)
    (run : ∀ z ∈ lowerItems (official p.lastTop.row),
      ∃ es, runItemO (bucketOracles p) ctx z.1 z.2 = .ok es ∧
        es.map (emitLabel ctx) = ys.filter (region z.1 z.2)) :
    ∃ vs, lowerRun p ctx = .ok vs ∧
      vs.flatten.map (emitLabel ctx) = ys.filter (fun z => decide (z.1 < official p.lastTop.row)) := by
  apply mapM_regions _ _ (fun z => region z.1 z.2) _ hs _ _ _ run
  · apply (lowerItems_ordered _).imp
    intro a b h u v
    exact h u.1 v.1
  · exact fun x hx z hz => decide_eq_true (lowerItems_lt _ x hx _ hz)
  · intro z _ hz
    obtain ⟨q,hq,hqr⟩ := JumpLaw.chainTo_cover (RowLaw.lowerItems_chainTo _) z.1
      (Row.zero_le _) (of_decide_eq_true hz)
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hq
    exact ⟨x,hx,hqr⟩

end WyPto.Cmp
