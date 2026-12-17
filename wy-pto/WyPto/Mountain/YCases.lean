import WyPto.Mountain.WFill
import WyPto.Mountain.CandBand
import WyPto.Mountain.LeftForm
import WyPto.Mountain.YNode

/-!
# The three kinds of nodes of the copy `Y = y + w` in the block `1` (notes/41-lean.md §6)

Let `m` be a marker of `s` in column `y` (row `C`, block-`1` reference row `κ₁`). A node `v` of
column `Y = y + w` of `D₁` whose row lies in the band of `m` (at least `C`, below the rows of the
higher markers) is one of

* the copy of `m` (row `C`),
* a fill cell (row in `(C, κ₁]`), whose left reference lies in column `col q + w`, where `q` is the
  left reference of the node above `m`,
* a contour cell (row above `κ₁`): the copy of a node `u` above `m`, at the row
  `lift C κ₁ (row u)`.

In the first and the last case the left reference of `v` has the shape that `copyEdge_comp`
needs (`LeftShape`).
-/

namespace WyPto.Mountain

open OmegaY OmegaY.Canonical OmegaY.Expansion

/-- The left reference of `dst` is the copy of the left reference of `src` (shifted by `w` when it
is not left of the root column `cr`). -/
def LeftShape (src dst : Cell) (w cr : Nat) : Prop :=
  src.row ≠ 0 → ∃ op, src.left = some op ∧
    ((op.column < cr ∧ dst.left = some op) ∨
      (cr ≤ op.column ∧ ∃ r, dst.left = some r ∧ r.column = op.column + w))

theorem copyEdge_left_exists {M : Mountain} {src : Ref} {shift root : Nat} {row : Row} {c : Cell}
    (h : copyEdge M src shift root row = .ok c) {sc : Cell} (hs : lookup M src = .ok sc)
    (hne : sc.row ≠ 0) : ∃ op, sc.left = some op := by
  cases hl : sc.left with
  | some op => exact ⟨op, rfl⟩
  | none =>
    simp [copyEdge, hs, hne, leftOf, hl, bind, Except.bind] at h

theorem leftShape_of_copyEdge {M : Mountain} {src : Ref} {shift root : Nat} {row : Row}
    {c : Cell} (h : copyEdge M src shift root row = .ok c) {sc : Cell}
    (hs : lookup M src = .ok sc) {dst : Cell} (hdst : dst.left = c.left) :
    LeftShape sc dst shift root := by
  intro hne
  obtain ⟨op, hop⟩ := copyEdge_left_exists h hs hne
  refine ⟨op, hop, ?_⟩
  rcases copyEdge_left_cases h hs hne hop with ⟨h1, h2⟩ | ⟨h1, r, hb, hcl⟩
  · exact Or.inl ⟨h1, by rw [hdst, h2]⟩
  · exact Or.inr ⟨h1, r, by rw [hdst, hcl], below_column hb⟩

/-- **The three kinds of nodes of the block-`1` copy of column `y`.** -/
theorem ynode_cases {f : List Nat} {l : Nat} (p : Preparation f l) (hl : 1 < l)
    {refs1 : List Ref}
    (st1 : DynamicBlockState p 1 (p.physicalBlock hl 0) refs1 p.reduced.size
      (p.physicalBlock hl 1))
    (hist1 : CopyRunHistory p 1 (p.physicalBlock hl 0) refs1 p.reduced.size
      (p.physicalBlock hl 1))
    {y : Nat} (hy1 : p.root.column < y) (hy2 : y < p.reduced.size)
    {srcs : Column} (hsrcs : p.reduced[y]? = some srcs)
    {m : Ref} (hm : BucketMem p.marked y m) {mc : Cell} (hmc : srcs[m.index]? = some mc)
    {κ : Row} (hκ : referenceAt (p.physicalBlock hl 1) refs1 mc.row = .ok κ)
    {Ycol : Column}
    (hY : (p.physicalBlock hl 1)[y + 1 * (p.reduced.size - 1 - p.root.column)]? = some Ycol)
    {k : Nat} {v : Cell} (hv : Ycol[k]? = some v) (hlo : mc.row ≤ v.row)
    (hhi : ∀ m', BucketMem p.marked y m' → m.index < m'.index →
      ∀ c', srcs[m'.index]? = some c' → v.row < c'.row) :
    (v.row = mc.row ∧ LeftShape mc v (1 * (p.reduced.size - 1 - p.root.column)) p.root.column) ∨
    (mc.row < v.row ∧ v.row ≤ κ ∧ ∀ upper sp, srcs[m.index + 1]? = some upper →
      upper.left = some sp →
      ∃ i, v.left = some ⟨sp.column + 1 * (p.reduced.size - 1 - p.root.column), i⟩) ∨
    (κ < v.row ∧ ∃ k' u, srcs[m.index + 1 + k']? = some u ∧ mc.row < u.row ∧
      v.row = Row.lift mc.row κ u.row ∧
      LeftShape u v (1 * (p.reduced.size - 1 - p.root.column)) p.root.column) := by
  obtain ⟨before, d, column, st, _, hRead, _, _, hcand⟩ := block_column_cand p hl hist1 hy1 hy2
  rw [hY] at hRead
  obtain rfl := Option.some.inj hRead
  obtain ⟨cand, hcm, hcrow, hcleft⟩ := hcand k v hv
  have hsrc := sources_eq_reduced st d hy2 (by rw [p.physicalBlock_zero hl]; exact hy2)
  rw [hsrcs] at hsrc
  obtain rfl := Option.some.inj hsrc
  have hmd : m ∈ d.bucket := hm
  have hmcol : m.column = y := d.marker_columns m hmd
  have hcur : ∀ m' (hm' : m' ∈ d.bucket) c', d.sources[m'.index]? = some c' →
      (d.marker_data m' hm').current = c' := by
    intro m' hm' c' hc'
    exact Option.some.inj ((d.marker_data m' hm').current_at.symm.trans hc')
  have hcm' := hcur m hmd mc hmc
  have htgt : (d.marker_data m hmd).targetCell.row = κ := by
    have h1 := (d.marker_data m hmd).reference
    rw [st.referenceAt_preserved, hcm'] at h1
    rw [st1.referenceAt_preserved] at hκ
    exact Except.ok.inj (h1.symm.trans hκ)
  have hlook : ∀ i c, d.sources[i]? = some c → lookup before ⟨y, i⟩ = .ok c := by
    intro i c hc
    exact lookup_ok_iff.mpr ⟨d.sources, d.source_column, hc⟩
  have hlo' : (d.marker_data m hmd).current.row ≤ cand.row := by rw [hcm', hcrow]; exact hlo
  have hhi' : ∀ m' (hm' : m' ∈ d.bucket), m.index < m'.index →
      cand.row < (d.marker_data m' hm').current.row := by
    intro m' hm' hlt
    have hc' := (d.marker_data m' hm').current_at
    rw [hcrow]
    exact hhi m' hm' hlt _ hc'
  rcases ColumnCopyData.cand_cases d hmd hcm hlo' hhi' with ⟨h1, h2⟩ | ⟨h1, h2, _⟩ | ⟨k', u, hu, hCu, hκc, hlift, hce⟩
  · left
    rw [hcm'] at h1 h2
    refine ⟨by rw [← hcrow, h1], ?_⟩
    exact leftShape_of_copyEdge h2 (hlook _ _ hmc) hcleft.symm
  · right; left
    rw [hcm'] at h1
    rw [htgt] at h2
    refine ⟨by rw [← hcrow]; exact h1, by rw [← hcrow]; exact h2, ?_⟩
    intro upper sp hup hsp
    obtain ⟨_, i, hi⟩ := cand_gap_leftBelow d hmd hcm (by rw [hcm']; exact h1)
      (by rw [htgt]; exact h2)
    have hupEq : (d.marker_data m hmd).upper = upper :=
      Option.some.inj ((d.marker_data m hmd).upper_at.symm.trans hup)
    have hspEq : (d.marker_data m hmd).sourceParent = sp := by
      have := (d.marker_data m hmd).upper_left
      rw [hupEq, hsp] at this
      exact (Option.some.inj this).symm
    rw [hspEq] at hi
    exact ⟨i, by rw [← hcleft]; exact hi⟩
  · right; right
    rw [htgt] at hκc
    rw [hcm', htgt] at hlift
    rw [hcm'] at hCu
    refine ⟨by rw [← hcrow]; exact hκc, k', u, hu, hCu, by rw [← hcrow]; exact hlift, ?_⟩
    exact leftShape_of_copyEdge hce (hlook _ _ hu) hcleft.symm

end WyPto.Mountain

#print axioms WyPto.Mountain.copyEdge_left_exists
#print axioms WyPto.Mountain.leftShape_of_copyEdge
#print axioms WyPto.Mountain.ynode_cases
