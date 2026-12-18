import WyPto.Transfer.WeakPrefix
import WyPto.Mountain.GenRows

/-!
# The marker oracles and the actual weak parent chain

An in-row step reads the cell's row and the left edge of its upper
neighbour. These reads survive decrement away from the last column,
and also there if the upper neighbour lies strictly below the old top.
-/

namespace WyPto.Cmp

open OmegaY OmegaY.Canonical OmegaY.Expansion OmegaY.Official
open WyPto.Mountain (MarkerGen initial_eq_reduced_of_lt)

variable {f : List Nat} {l : Nat} {p : Preparation f l} {m q : Ref}

/-- A source where decrement cannot replace the upper edge. -/
def StableEdge (p : Preparation f l) (m : Ref) : Prop :=
  m.column < f.length ∨ (m.column = f.length ∧
    ∃ c : Column, p.initial[m.column]? = some c ∧ m.index + 2 < c.size)

theorem StableEdge.le (h : StableEdge p m) : m.column ≤ f.length :=
  h.elim Nat.le_of_lt (fun h => h.1.le)

private theorem leg_at {A : Mountain} {x y : Cell} {c : Column}
    (hc : A[m.column]? = some c) (hx : c[m.index]? = some x)
    (hy : c[m.index+1]? = some y) :
    TwoLeg A q m ↔ y.left = some q ∧ q.column < m.column ∧
      ∃ z, CellAt A q z ∧ z.row = x.row := by
  constructor
  · rintro ⟨c', x', y', z, hc', hx', hy', hl, hlt, hz⟩
    cases Option.some.inj (hc.symm.trans hc')
    cases Option.some.inj (hx.symm.trans hx')
    cases Option.some.inj (hy.symm.trans hy')
    exact ⟨hl, hlt, z, hz⟩
  · rintro ⟨hl, hlt, z, hz⟩
    exact ⟨c, x, y, z, hc, hx, hy, hl, hlt, hz⟩

theorem StableEdge.step (hs : StableEdge p m) (hl : 1 < l) (q : Ref) :
    weakParent p.initial m = .ok (some q) ↔ weakParent p.reduced m = .ok (some q) := by
  rw [weakParent_iff_twoLeg, weakParent_iff_twoLeg]
  by_cases ht : q.column < m.column
  · have he := initial_eq_reduced_of_lt p hl (ht.trans_le hs.le)
    have hq : ∀ z, CellAt p.initial q z ↔ CellAt p.reduced q z := by
      intro z; unfold CellAt; rw [he]
    rcases hs with h | ⟨h, c, hc, hi⟩
    · simp only [TwoLeg, initial_eq_reduced_of_lt p hl h, hq]
    · have hc' : p.initial[f.length]? = some c := h ▸ hc
      have hx := Array.getElem?_eq_getElem (show m.index < c.size by omega)
      have hy := Array.getElem?_eq_getElem (show m.index+1 < c.size by omega)
      have dx := build_decrement_prefix_cell p.initial_build p.reduced_build hl hc' (by omega) hx
      have dy := build_decrement_prefix_cell p.initial_build p.reduced_build hl hc' hi hy
      rw [← h] at dx dy
      obtain ⟨d, hd, hx'⟩ := cellAt_ok_iff.mp dx
      obtain ⟨d', hd', hy'⟩ := cellAt_ok_iff.mp dy
      cases Option.some.inj (hd.symm.trans hd')
      rw [leg_at hc hx hy, leg_at (m := m) hd hx' hy']
      simp only [hq, decCell]
  · exact iff_of_false (fun h => ht h.column_lt) (fun h => ht h.column_lt)

/-- Exact generation and successful root search, with the original
program's fuel, for every marker whose upper edge survives. -/
theorem markerGen_run {g : Nat} (hg : MarkerGen p m g) (hl : 1 < l)
    (hs : StableEdge p m) {fuel : Nat} (hf : m.column < fuel) (acc : Nat) :
    reachesRoot p.initial p.root.column fuel m = .ok true ∧
    mkGenerations p.initial p.root.column fuel m acc = .ok (acc + g) := by
  induction hg generalizing fuel acc with
  | root m hm =>
    cases fuel with
    | zero => omega
    | succ n => simp [reachesRoot, mkGenerations, hm, pure, Except.pure]
  | step m q g hright _ hw _ ih =>
    have hlt := (weakParent_iff_twoLeg.mp hw).column_lt
    cases fuel with
    | zero => omega
    | succ n =>
      obtain ⟨hr, hn⟩ := ih (.inl (hlt.trans_le hs.le)) (fuel := n) (by omega) (acc+1)
      simp only [reachesRoot, mkGenerations, if_neg (not_le.mpr hright), liftE,
        (hs.step hl q).mpr hw, Except.mapError, bind, Except.bind, hr, hn]
      rw [show acc+1+g = acc+(g+1) by omega]
      exact ⟨trivial, rfl⟩

theorem paths_of_reach (hl : 1 < l) {fuel : Nat} (hs : StableEdge p m)
    (hvalid : ValidRef p.reduced m)
    (h : reachesRoot p.initial p.root.column fuel m = .ok true) :
    ∃ r, r.column = p.root.column ∧ ValidRef p.reduced r ∧
      ForwardWeakPath p.reduced r m ∧ ForwardWeakPath p.initial r m := by
  induction fuel generalizing m with
  | zero => simp [reachesRoot, throw, throwThe, MonadExceptOf.throw] at h
  | succ n ih =>
    rw [reachesRoot] at h
    split at h
    · simp [pure, Except.pure] at h
      exact ⟨m, h, hvalid, .root, .root⟩
    · cases he : weakParent p.initial m with
      | error e => simp [he, liftE, Except.mapError, bind, Except.bind] at h
      | ok op =>
        cases op with
        | none => simp [he, liftE, Except.mapError, bind, Except.bind, pure, Except.pure] at h
        | some q =>
          simp only [he, liftE, Except.mapError, bind, Except.bind] at h
          have edge := weakParent_iff_twoLeg.mp ((hs.step hl q).mp he)
          obtain ⟨_, _, _, z, _, _, _, _, hlt, hz, _⟩ := id edge
          obtain ⟨r, hr, hv, path, path'⟩ := ih (.inl (hlt.trans_le hs.le)) ⟨z, hz⟩ h
          exact ⟨r, hr, hv, path.step edge, path'.step (weakParent_iff_twoLeg.mp he)⟩

theorem StableEdge.same_row (hs : StableEdge p m) (hl : 1 < l) {x : Cell}
    (hx : CellAt p.initial m x) : ∃ y, CellAt p.reduced m y ∧ y.row = x.row := by
  obtain ⟨c, hc, hi⟩ := hx
  rcases hs with h | ⟨h, d, hd, hlt⟩
  · exact ⟨x, ⟨c, (initial_eq_reduced_of_lt p hl h).symm.trans hc, hi⟩, rfl⟩
  cases Option.some.inj (hc.symm.trans hd)
  rw [h] at hc
  have he := build_decrement_prefix_cell p.initial_build p.reduced_build hl hc (by omega) hi
  rw [← h, show (⟨m.column,m.index⟩ : Ref) = m from rfl] at he
  exact ⟨_, cellAt_ok_iff.mp he, rfl⟩

theorem StableEdge.marker_iff (hs : StableEdge p m) (hl : 1 < l) {x : Cell}
    (hx : CellAt p.initial m x) (hrow : x.row ≤ p.rootCell.row)
    (hcr : p.root.column < m.column) :
    BucketMem p.marked m.column m ↔
      reachesRoot p.initial p.root.column (m.column+1) m = .ok true := by
  constructor
  · intro hm
    obtain ⟨g, hg⟩ := WyPto.Mountain.markerGen_of_bucket p hm
    exact (markerGen_run hg hl hs (Nat.lt_succ_self _) 0).1
  · intro he
    obtain ⟨y, hy, hxy⟩ := hs.same_row hl hx
    obtain ⟨r, hr, ⟨z, hz⟩, path, _⟩ := paths_of_reach hl hs ⟨y, hy⟩ he
    have hzle : z.row ≤ p.rootCell.row := (path.row_eq hz hy).symm.trans_le (hxy.trans_le hrow)
    have hidx : r.index ≤ p.root.index := by
      obtain ⟨c, hc, hi⟩ := hz
      obtain ⟨d, hd, hj⟩ := cellAt_ok_iff.mp p.restored_root
      rw [hr] at hc
      cases Option.some.inj (hc.symm.trans hd)
      have cv := p.reduced_valid _ (Array.getElem?_eq_some_iff.mp hc).1
      rw [(Array.getElem?_eq_some_iff.mp hc).2] at cv
      exact le_of_not_gt (fun hlt => (not_lt_of_ge hzle) (cv.rows_strict _ _ _ _ hj hi hlt))
    apply p.marker_iff.mpr
    refine ⟨rfl, hcr, ⟨y, hy⟩, r.index, hidx, ?_⟩
    rw [← hr]
    exact path

/-- Below the root, the upper edge survives. At equality the only
possible exception is a successor step to the last top. -/
theorem stableEdge_of_le_root (hl : 1 < l) (hx : m.column ≤ f.length)
    {x : Cell} (hc : CellAt p.initial m x) (hle : x.row ≤ p.rootCell.row)
    (hne : p.lastTop.row ≠ Row.bump x.row 0) :
    StableEdge p m := by
  rcases lt_or_eq_of_le hx with h | h
  · exact .inl h
  obtain ⟨g⟩ := p.root_geometry hl
  let F := Geometry.Frame.ofMountain p.initial
  have he : g.lower.1.val = m.column := g.lower_column.trans h.symm
  have hcol := Array.getElem?_eq_getElem g.lower.1.isLt
  have hlow : p.initial[m.column]? = some p.initial[g.lower.1.val] := by rw [← he]; exact hcol
  have hu := Geometry.Frame.upper_spec g.lower_upper
  have hlen : g.lower.2.val+1 < p.initial[g.lower.1.val].size := by
    change g.lower.2.val+1 < F.length g.lower.1
    exact hu.2.symm.trans_lt (g.topNode.2.isLt.trans_eq (congrArg F.length hu.1))
  refine .inr ⟨h, _, hlow, ?_⟩
  obtain ⟨c, hread, hi⟩ := hc
  cases Option.some.inj (hread.symm.trans hlow)
  have hlt' : m.index < g.lower.2.val := by
    by_contra hbad
    have hrow : x.row < (F.cell g.lower).row := by
      refine lt_of_le_of_ne (hle.trans g.root_le_lower) (fun heq => hne ?_)
      have heq' : x.row = F.height g.lower := heq
      have he : x.row = p.rootCell.row := le_antisymm hle (g.root_le_lower.trans_eq heq'.symm)
      rw [g.top_row, ← heq', ← he, Row.B_self]
    have hi' : p.initial[g.lower.1.val][g.lower.2.val]? = some (F.cell g.lower) :=
      Array.getElem?_eq_getElem g.lower.2.isLt
    rcases eq_or_lt_of_le (Nat.le_of_not_gt hbad) with hh | hh
    · rw [← hh] at hi
      cases Option.some.inj (hi'.symm.trans hi)
      exact lt_irrefl _ hrow
    exact (not_lt_of_ge hrow.le) ((p.initial_valid _ g.lower.1.isLt).rows_strict _ _ _ _ hi' hi hh)
  omega

end WyPto.Cmp

#print axioms WyPto.Cmp.markerGen_run
#print axioms WyPto.Cmp.StableEdge.marker_iff
