import WyPto.Transfer.MarkerOracles
import WyPto.Mountain.BetaShadow

/-!
# Marker agreement for a region reached by the item program

The sole risky edge of the last column would have its old top one
successor above the tested row. Every region of level at least two
contains that successor, whereas a reached region lies below the top.
-/

namespace WyPto.Cmp

open OmegaY OmegaY.Canonical OmegaY.Expansion OmegaY.Official OmegaY.Official.Recon
open WyPto.Mountain (MarkerGen)

variable {f : List Nat} {l : Nat} {p : Preparation f l}
    {ctx : Context} {m r : Ref} {x rc : Cell} {d : Nat} {it : Item}

private theorem root_row_le (hl : 1 < l)
    (hm : (r, rc) ∈ realNodes p.initial p.root.column)
    (ht : official rc.row < official p.lastTop.row) : rc.row ≤ p.rootCell.row := by
  obtain ⟨c, k, hc, hk, _⟩ := mem_realNodes_iff.mp hm
  have hc' := (WyPto.Mountain.initial_eq_reduced_of_lt p hl p.root_before_last).symm.trans hc
  have hle : k+1 ≤ p.root.index := by
    by_contra! h
    have hh := WyPto.Mountain.root_column_high_row p hl h (c := rc) ⟨c, hc', hk⟩
    exact (not_lt_of_ge hh) (row_lt_of_official (p.top_row_gt_one hl).le ht)
  obtain ⟨c', hc'', hr⟩ := cellAt_ok_iff.mp p.restored_root
  cases Option.some.inj (hc'.symm.trans hc'')
  rcases eq_or_lt_of_le hle with h | h
  · rw [h] at hk
    rw [show rc = p.rootCell from Option.some.inj (hk.symm.trans hr)]
  · have cv := WyPto.Mountain.ColumnCopyData.column_valid_of p.reduced_valid hc'
    exact (cv.rows_strict _ _ _ _ hk hr h).le

/-- A real source at the top root row of a reached region keeps its
upper edge, also at the last source column. -/
theorem reached_stable (hl : 1 < l)
    (hM : ctx.source = p.initial) (hr : ctx.rootColumn = p.root.column)
    (hu : ctx.x ≤ f.length)
    (hreach : Reach ctx (official p.lastTop.row) (d+2) it)
    (htop : topIn ctx.source ctx.rootColumn (d+2) it.source = some (r,rc))
    (hn : nodeAt ctx.source ctx.x (official rc.row) = some (m,x)) :
    StableEdge p m ∧ x.row ≤ p.rootCell.row := by
  rw [hM, hr] at htop
  rw [hM] at hn
  obtain ⟨hm, hin, _⟩ := RowLaw.topIn_spec htop
  obtain ⟨hmx, hrow⟩ := RowLaw.nodeAt_spec hn
  have hx1 : (1 : Row) ≤ x.row := realNodes_row_one_le p.initial_valid hmx
  have hrc : (1 : Row) ≤ rc.row := realNodes_row_one_le p.initial_valid hm
  have he : official x.row = official rc.row := hrow
  have hle : x.row ≤ p.rootCell.row := by
    apply le_trans _ (root_row_le hl hm (reach_lt hreach _ hin))
    exact le_of_not_gt (fun h => (official_strictMono hrc h).ne he.symm)
  refine ⟨stableEdge_of_le_root hl ((RowLaw.realNodes_column hmx).1.trans_le hu) ?_ hle ?_, hle⟩
  · obtain ⟨v, _, _, he1, he2⟩ := frameNode_of_realNodes hmx
    rw [← show Geometry.Frame.ref v = m from he1,
      ← show (Geometry.Frame.ofMountain p.initial).cell v = x from he2]
    exact frame_ref_cellAt _ _
  · intro hbad
    have hsame : inRegion (d+2) it.source (official p.lastTop.row) = true := by
      rw [hbad, RowLaw.official_bump hx1, he]
      apply RowLaw.inRegion_iff'.mpr
      intro i hi
      rw [Row.coeff_bump_high (by omega : 0 < i)]
      exact RowLaw.inRegion_iff'.mp hin i hi
    exact lt_irrefl _ (reach_lt hreach _ hsame)

theorem reached_marker_iff (hl : 1 < l)
    (hM : ctx.source = p.initial) (hr : ctx.rootColumn = p.root.column)
    (hx : ctx.rootColumn < ctx.x) (hu : ctx.x ≤ f.length)
    (hreach : Reach ctx (official p.lastTop.row) (d+2) it)
    (htop : topIn ctx.source ctx.rootColumn (d+2) it.source = some (r,rc))
    (hn : nodeAt ctx.source ctx.x (official rc.row) = some (m,x)) :
    mkAscends ctx (some (r,rc)) = .ok true ↔ BucketMem p.marked ctx.x m := by
  obtain ⟨hs, hle⟩ := reached_stable hl hM hr hu hreach htop hn
  have he : m.column = ctx.x := (RowLaw.realNodes_column (RowLaw.nodeAt_spec hn).1).1
  rw [mkAscends_iff_marker hl hs hM hr hn (by omega) hle, he]

theorem reached_marker_oracles (hl : 1 < l)
    (hM : ctx.source = p.initial) (hr : ctx.rootColumn = p.root.column)
    (hx : ctx.rootColumn < ctx.x) (hu : ctx.x ≤ f.length)
    (hreach : Reach ctx (official p.lastTop.row) (d+2) it)
    (htop : topIn ctx.source ctx.rootColumn (d+2) it.source = some (r,rc))
    (hn : nodeAt ctx.source ctx.x (official rc.row) = some (m,x))
    (ha : mkAscends ctx (some (r,rc)) = .ok true) :
    ∃ q g, weakParent p.reduced m = .ok (some q) ∧ MarkerGen p q g ∧
      mkCleanLeft ctx m = .ok q.column ∧
      mkGenerations ctx.source ctx.rootColumn (ctx.x+1) m 0 = .ok (g+1) := by
  obtain ⟨hs, hle⟩ := reached_stable hl hM hr hu hreach htop hn
  have he : m.column = ctx.x := (RowLaw.realNodes_column (RowLaw.nodeAt_spec hn).1).1
  exact marker_oracles hl hs hM hr hn (by omega) hle ha

end WyPto.Cmp

#print axioms WyPto.Cmp.reached_marker_iff
#print axioms WyPto.Cmp.reached_marker_oracles
