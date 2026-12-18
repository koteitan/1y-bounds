import WyPto.Transfer.Slots
import WyPto.Total.Bound

/-!
# Boundary reads on an actual weak expansion
-/

namespace WyPto.Cmp
open OmegaY OmegaY.Canonical OmegaY.Official OmegaY.Official.Recon
open OmegaY.Official.Recon.CutPredMD
open OmegaY.Expansion (Preparation RootRowsInColumn)
open WyPto.Chain

structure WeakContext {f : List Nat} {l : Nat} (p : Preparation f l) (ctx : Context) : Prop
    extends MarkerContext p ctx where
  valid : MountainValid ctx.result
  rows : RootRowsInColumn p ctx.result ctx.boundary

variable {f : List Nat} {l d m X : Nat} {p : Preparation f l} {ctx : Context}
  {c : Column} {it : Item}

theorem weakContext_of_splice (hl : 1 < l) (hx : f.length < X)
    (hc : (p.spliceMountain hl m)[X]? = some c) :
    WeakContext p (ctxAt p.initial p.root.column f.length
      ((p.spliceMountain hl m).extract 0 X) X) := by
  obtain ⟨a, ⟨data⟩, _, _, hrows, _⟩ := localCopy_with_high_rows p hl hx (fun _ _ => rfl) hc
  have hX := (Array.getElem?_eq_some_iff.mp hc).1
  refine ⟨context_of_copy hl a hX, data.ambient_valid, ?_⟩
  intro nodes i source hn hi hir
  obtain ⟨r,x,hr,hrc,he⟩ := hrows hn hi hir
  have hrx : r.column < X := by have := a.dest; have := a.right; omega
  refine ⟨r,x,?_,?_,he⟩
  · obtain ⟨b,hb,hxb⟩ := cellAt_ok_iff.mp hr
    exact cellAt_ok_iff.mpr ⟨b, by simp [ctxAt, hrx, hrx.trans hX, (Array.getElem?_eq_some_iff.mp hb).2], hxb⟩
  · simp only [Context.boundary, ctxAt, Nat.mul_comm (f.length-p.root.column), local_block a, hrc]

theorem WeakContext.root_rows (h : WeakContext p ctx) {z : Ref × Cell}
    (hz : z ∈ realNodes ctx.source ctx.rootColumn)
    (hlt : official z.2.row < official p.lastTop.row) :
    ∃ q ∈ realNodes ctx.result ctx.boundary, official q.2.row = official z.2.row := by
  rw [h.source, h.run.rootc] at hz
  obtain ⟨a,i,ha,hi,_⟩ := mem_realNodes_iff.mp hz
  have hir : i+1 ≤ p.root.index := by
    by_contra! ht
    have ha' := (WyPto.Mountain.initial_eq_reduced_of_lt p h.last p.root_before_last).symm.trans ha
    have hhigh := WyPto.Mountain.root_column_high_row p h.last ht (c := z.2) ⟨a,ha',hi⟩
    exact (not_lt_of_ge hhigh) (row_lt_of_official (p.top_row_gt_one h.last).le hlt)
  obtain ⟨r,x,hr,hrc,he⟩ := h.rows ha hi hir
  obtain ⟨b,hb,hx⟩ := cellAt_ok_iff.mp hr
  have hr0 : 0 < r.index := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0] at hx
    have hv := WyPto.Mountain.ColumnCopyData.column_valid_of h.valid hb
    have hp := Option.some.inj (hx.symm.trans hv.phantom)
    have h1 := realNodes_row_one_le p.initial_valid hz
    rw [← he,hp] at h1
    exact not_le.mpr Row.zero_lt_one h1
  refine ⟨(r,x), mem_realNodes_iff.mpr ⟨b,r.index-1,?_,?_,?_⟩,congrArg official he⟩
  · rwa [← hrc]
  · rw [Nat.sub_add_cancel hr0]; exact hx
  · rw [Nat.sub_add_cancel hr0, ← hrc]

theorem WeakContext.boundary (h : WeakContext p ctx)
    (hit : Reach ctx (official p.lastTop.row) (d+2) it)
    (gap : GapInv ctx (d+2) it)
    (hm : Total.Marked it → mkAscends ctx
      (topIn ctx.source ctx.rootColumn (d+2) it.source) = .ok true) :
    Total.BoundaryOK ctx (d+2) it := by
  intro hcl hcb
  have hyes := hm (.inl hcl)
  obtain ⟨C,hC⟩ := Option.isSome_iff_exists.mp hcl
  cases ht : topIn ctx.source ctx.rootColumn (d+2) it.source with
  | none => rw [ht] at hyes; cases hyes
  | some q =>
    obtain ⟨hq,hin,_⟩ := RowLaw.topIn_spec ht
    obtain ⟨u,hu,he⟩ := h.root_rows hq (reach_lt hit _ hin)
    have hi : inRegion (d+2) it.target (official u.2.row) = true := by
      rw [he, Classification.inRegion_iff]
      intro k hk
      rw [(Classification.inRegion_iff _ _ _).mp hin k hk]
      exact gap.clean C hC hcb k hk
    obtain ⟨b,hb⟩ := filter_last_exists
      (P := fun z => inRegion (d+2) it.target (official z.2.row)) hu hi
    have hb' : topIn ctx.result ctx.boundary (d+2) it.target = some b := hb
    obtain ⟨hbmem,hbin,hmax⟩ := RowLaw.topIn_spec hb'
    have hle := official_mono (realNodes_row_one_le h.valid hu)
      (realNodes_row_le h.valid hu hbmem (hmax u hu hi))
    refine ⟨b,hb',?_⟩
    change (official q.2.row).coeff d ≤ (official b.2.row).coeff d
    rw [← he]
    exact coeff_le_of_le_agree hle (fun k hk => by
      rw [(Classification.inRegion_iff _ _ _).mp hi k (by omega),
        (Classification.inRegion_iff _ _ _).mp hbin k (by omega)])

end WyPto.Cmp
#print axioms WyPto.Cmp.weakContext_of_splice
#print axioms WyPto.Cmp.WeakContext.boundary
