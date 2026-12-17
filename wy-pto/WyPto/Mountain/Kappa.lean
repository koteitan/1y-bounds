import WyPto.Mountain.Compose
import WyPto.Mountain.SegFill

/-!
# The reference rows of a marker in the blocks `1` and `j + 2` (notes/41-lean.md §6, `HypCand`)

For a marker `m` of `s` (row `C`) with ceiling `b` (the smallest boundary row above `C`):

* `marker_root_row`: `C` is a row of the root column at or below the root, and `C < τ`.
* `rowIn_of_rootRows`: so `C` is a row of every boundary column that holds the root rows.
* `exists_ceiling`: the ceiling exists.
* `kappa1`: the reference row `κ₁` of `C` in the block `1` is the highest row of column `x₀`
  below `b`; with `WLink.refW_top`, the `W(s)` reference row of `κ₁` is the `s` reference row of `C`
  in any block.
-/

namespace WyPto.Mountain

open OmegaY OmegaY.Canonical OmegaY.Expansion

/-- **A marker row is a root-column row at or below the root.** -/
theorem marker_root_row {f : List Nat} {l : Nat} (p : Preparation f l) (hl : 1 < l) {y : Nat}
    {m : Ref} (hm : BucketMem p.marked y m) {cell : Cell} (hcell : CellAt p.reduced m cell) :
    ∃ ri rcol xc, ri ≤ p.root.index ∧ p.reduced[p.root.column]? = some rcol ∧
      rcol[ri]? = some xc ∧ xc.row = cell.row ∧ cell.row < p.lastTop.row := by
  obtain ⟨_, _, _, ri, hri, path⟩ := p.marker_iff.mp hm
  obtain ⟨rcol, hrcol, hrcell⟩ := cellAt_ok_iff.mp p.restored_root
  have hrsize : p.root.index < rcol.size := (Array.getElem?_eq_some_iff.mp hrcell).1
  obtain ⟨xc, hxc⟩ : ∃ xc, rcol[ri]? = some xc :=
    ⟨rcol[ri]'(by omega), Array.getElem?_eq_getElem _⟩
  have hrow : cell.row = xc.row := path.row_eq ⟨rcol, hrcol, hxc⟩ hcell
  have hrV : ColumnValid p.reduced p.root.column rcol :=
    ColumnCopyData.column_valid_of p.reduced_valid hrcol
  refine ⟨ri, rcol, xc, hri, hrcol, hxc, hrow.symm, ?_⟩
  rw [hrow]
  rcases eq_or_lt_of_le hri with he | hlt
  · subst he
    rw [hrcell] at hxc
    rw [← Option.some.inj hxc]
    exact p.root_row_lt_top hl
  · exact lt_trans (hrV.rows_strict _ _ _ _ hxc hrcell hlt) (p.root_row_lt_top hl)

/-- A marker row is a row of every column holding the root rows. -/
theorem rowIn_of_rootRows {f : List Nat} {l : Nat} (p : Preparation f l) (hl : 1 < l)
    {A : Mountain} {X : Nat} (hA : RootRowsInColumn p A X) {y : Nat} {m : Ref}
    (hm : BucketMem p.marked y m) {cell : Cell} (hcell : CellAt p.reduced m cell) :
    RowIn A X cell.row := by
  obtain ⟨ri, rcol, xc, hri, hrcol, hxc, hxr, _⟩ := marker_root_row p hl hm hcell
  have hinit : p.initial[p.root.column]? = some rcol := by
    rw [initial_eq_reduced_of_lt p hl p.root_before_last]; exact hrcol
  obtain ⟨ref, c, hc, hcol, hcrow⟩ := hA hinit hxc hri
  obtain ⟨nodes, hn, hcn⟩ := cellAt_ok_iff.mp hc
  refine ⟨nodes, ?_, ref.index, c, hcn, by rw [hcrow, hxr]⟩
  rw [← hcol]; exact hn

/-- **The ceiling of a row below a boundary row exists.** -/
theorem exists_ceiling (bs : List Row) (C : Row) (h : ∃ b ∈ bs, C < b) :
    ∃ b ∈ bs, C < b ∧ ∀ b' ∈ bs, b' < b → b' ≤ C := by
  induction bs with
  | nil => obtain ⟨b, hb, _⟩ := h; simp at hb
  | cons a t ih =>
    by_cases ht : ∃ b ∈ t, C < b
    · obtain ⟨b, hb, hCb, hmin⟩ := ih ht
      by_cases ha : C < a ∧ a < b
      · refine ⟨a, List.mem_cons_self, ha.1, ?_⟩
        intro b' hb' hlt
        rcases List.mem_cons.mp hb' with rfl | hb''
        · exact absurd hlt (lt_irrefl _)
        · exact hmin b' hb'' (lt_trans hlt ha.2)
      · refine ⟨b, List.mem_cons_of_mem _ hb, hCb, ?_⟩
        intro b' hb' hlt
        rcases List.mem_cons.mp hb' with rfl | hb''
        · by_contra hn
          exact ha ⟨lt_of_not_ge hn, hlt⟩
        · exact hmin b' hb'' hlt
    · push_neg at ht
      obtain ⟨b, hb, hCb⟩ := h
      have hCa : C < a := by
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact hCb
        · exact absurd hCb (not_lt_of_ge (ht b hb'))
      refine ⟨a, List.mem_cons_self, hCa, ?_⟩
      intro b' hb' _
      rcases List.mem_cons.mp hb' with rfl | hb''
      · exact absurd ‹b' < b'› (lt_irrefl _)
      · exact ht b' hb''

/-- **(K1) The reference row of a marker row in the block `1`.** -/
theorem kappa1 {f : List Nat} {l : Nat} (p : Preparation f l) (hl : 1 < l) {refs1 : List Ref}
    (st1 : DynamicBlockState p 1 (p.physicalBlock hl 0) refs1 p.reduced.size
      (p.physicalBlock hl 1))
    {y : Nat} {m : Ref} (hm : BucketMem p.marked y m) {cell : Cell}
    (hcell : CellAt p.reduced m cell) {b : Row} (hb : b ∈ p.boundaries) (hCb : cell.row < b)
    (hgap : ∀ b' ∈ p.boundaries, b' < b → b' ≤ cell.row) :
    ∃ κ, referenceAt (p.physicalBlock hl 1) refs1 cell.row = .ok κ ∧ κ < b ∧ cell.row ≤ κ ∧
      RowIn p.reduced (p.reduced.size - 1) κ ∧
      (∀ ρ, RowIn p.reduced (p.reduced.size - 1) ρ → κ < ρ → b ≤ ρ) := by
  have hrow := rowIn_of_rootRows p hl (p.reduced_root_rows hl) hm hcell
  have hMap := st1.reference_map
  rw [p.physicalBlock_zero hl] at hMap
  obtain ⟨nodes, hX, i, c, hc, hcr⟩ := id hrow
  have hV := ColumnCopyData.column_valid_of p.reduced_valid hX
  obtain ⟨κ, href, hκb, ⟨k, top, hk, htop⟩, hmax⟩ :=
    ref_of_ceiling hX hV hMap (boundaries_desc p hl) hb hgap hrow hCb
  refine ⟨κ, ?_, hκb, ?_, ⟨nodes, hX, k, top, hk, htop⟩, ?_⟩
  · rw [st1.referenceAt_preserved, p.physicalBlock_zero hl]; exact href
  · rw [← hcr]; exact hmax i c hc (by rw [hcr]; exact hCb)
  · intro ρ hρ hκρ
    by_contra hlt
    obtain ⟨nodes', hX', i', c', hc', hcr'⟩ := hρ
    rw [hX] at hX'
    obtain rfl := Option.some.inj hX'
    have := hmax i' c' hc' (by rw [hcr']; exact lt_of_not_ge hlt)
    rw [hcr'] at this
    exact absurd hκρ (not_lt_of_ge this)

end WyPto.Mountain

#print axioms WyPto.Mountain.marker_root_row
#print axioms WyPto.Mountain.rowIn_of_rootRows
#print axioms WyPto.Mountain.exists_ceiling
#print axioms WyPto.Mountain.kappa1
