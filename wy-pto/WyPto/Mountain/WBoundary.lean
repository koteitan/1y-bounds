import WyPto.Mountain.Ceiling
import WyPto.Mountain.GenRows

/-!
# The boundary rows of `W(s)` (notes/41-lean.md §6, `HypCand` step 6)

`WLink p hl p'` collects what the strengthened `HypRt` says about the preparation `p'` of `W(s)`:
its reduced mountain is the physical block `1` of `p`, its root column is the last column
`x₀` of `p.reduced`, its old top row is `τ = p.lastTop.row`, and its root row is the highest row
of column `x₀` below `τ` (numerics: notes/41-lean.md §6, 1652 sequences).

* `initial_eq_reduced_of_lt`: `initial` and `reduced` agree left of the last column.
* `WLink.initial_x0`: column `x₀` of `p'.initial` is column `x₀` of `p.reduced`.
* `WLink.mem_boundaries`: the boundaries of `p'` are `τ` and the nonzero rows of column `x₀`
  below `τ`.
* `WLink.gap`: hence no boundary of `p'` lies strictly between `η` and `b` when no row of
  column `x₀` does.
-/

namespace WyPto.Mountain

open OmegaY OmegaY.Canonical OmegaY.Expansion

/-- The facts of the strengthened `HypRt` for one pair `s`, `W(s)`. -/
structure WLink {f : List Nat} {l : Nat} (p : Preparation f l) (hl : 1 < l)
    {f' : List Nat} {l' : Nat} (p' : Preparation f' l') : Prop where
  last' : 1 < l'
  reduced : p'.reduced = p.physicalBlock hl 1
  root_col : p'.root.column = p.reduced.size - 1
  x0_lt : p.reduced.size - 1 < f'.length
  top : p'.lastTop.row = p.lastTop.row
  root_lt : p'.rootCell.row < p.lastTop.row
  root_max : ∀ (nodes : Column) (i : Nat) (c : Cell), p.reduced[p.reduced.size - 1]? = some nodes →
    nodes[i]? = some c → c.row < p.lastTop.row → c.row ≤ p'.rootCell.row

theorem initial_eq_reduced_of_lt {front : List Nat} {last : Nat} (p : Preparation front last)
    (hLast : 1 < last) {j : Nat} (hj : j < front.length) : p.initial[j]? = p.reduced[j]? := by
  obtain ⟨left, old, new, _, _, _, _, hb, ha, hsize, _⟩ :=
    build_decrement_columns p.initial_build p.reduced_build hLast
  rw [hb, ha]
  have hj' : j < left.size := by omega
  simp only [Array.getElem?_push, show j ≠ left.size from ne_of_lt hj', if_false]

namespace WLink

variable {f : List Nat} {l : Nat} {p : Preparation f l} {hl : 1 < l}
  {f' : List Nat} {l' : Nat} {p' : Preparation f' l'}

theorem initial_x0 (h : WLink p hl p') :
    p'.initial[p.reduced.size - 1]? = p.reduced[p.reduced.size - 1]? := by
  rw [initial_eq_reduced_of_lt p' h.last' h.x0_lt, h.reduced]
  obtain ⟨_, _, _, state, _⟩ := p.physicalBlock_step_history hl 0
  exact state.base_ambient _ p.reduced_last_exists

theorem mem_boundaries (h : WLink p hl p') (b : Row) :
    b ∈ p'.boundaries ↔ b = p.lastTop.row ∨
      (b ≠ 0 ∧ b < p.lastTop.row ∧ RowIn p.reduced (p.reduced.size - 1) b) := by
  obtain ⟨nodes, hnodes, hrc⟩ := cellAt_ok_iff.mp p'.initial_root
  rw [h.root_col, h.initial_x0] at hnodes
  have hlt := (Array.getElem?_eq_some_iff.mp hnodes).1
  have hV : ColumnValid p.reduced (p.reduced.size - 1) nodes := by
    have := p.reduced_valid _ hlt
    rw [(Array.getElem?_eq_some_iff.mp hnodes).2] at this
    exact this
  have hcol : p'.initial[p'.root.column]? = some nodes := by
    rw [h.root_col, h.initial_x0]; exact hnodes
  rw [p'.boundaries_of_column hcol, List.mem_cons, h.top]
  apply or_congr Iff.rfl
  constructor
  · intro hb
    obtain ⟨cell, hmem, hmap⟩ := List.mem_filterMap.mp hb
    by_cases hz : cell.row = 0
    · simp [hz] at hmap
    have hcb : cell.row = b := by simpa [hz] using hmap
    subst hcb
    rw [List.mem_reverse] at hmem
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
    simp only [List.length_take, Array.length_toList] at hi
    rw [List.getElem_take, Array.getElem_toList] at hget
    have hci : nodes[i]? = some cell := by
      rw [← hget]; exact Array.getElem?_eq_getElem _
    have hle : cell.row ≤ p'.rootCell.row := by
      rcases Nat.lt_or_ge i p'.root.index with h' | h'
      · exact le_of_lt (hV.rows_strict _ _ _ _ hci hrc h')
      · have : i = p'.root.index := by omega
        subst this
        rw [hrc] at hci
        rw [Option.some.inj hci]
    exact ⟨hz, lt_of_le_of_lt hle h.root_lt, ⟨nodes, hnodes, i, cell, hci, rfl⟩⟩
  · rintro ⟨hz, hbτ, ⟨nodes', hnodes', i, cell, hci, hrow⟩⟩
    rw [hnodes] at hnodes'
    obtain rfl := Option.some.inj hnodes'
    have hle : cell.row ≤ p'.rootCell.row := h.root_max nodes i cell hnodes hci (by rw [hrow]; exact hbτ)
    have hi : i ≤ p'.root.index := by
      by_contra hgt
      have := hV.rows_strict _ _ _ _ hrc hci (by omega)
      exact absurd hle (not_le_of_gt this)
    apply List.mem_filterMap.mpr
    refine ⟨cell, ?_, by simp [hrow, hz]⟩
    rw [List.mem_reverse]
    apply List.mem_of_getElem? (i := i)
    rw [List.getElem?_take]
    simp only [Array.getElem?_toList, hci, show i < p'.root.index + 1 by omega, if_true]

/-- No boundary of `W(s)` lies strictly between `η` and a boundary `b` when no row of column `x₀`
does. -/
theorem gap (h : WLink p hl p') {b η : Row} (hb : b ∈ p'.boundaries)
    (hno : ∀ ρ, RowIn p.reduced (p.reduced.size - 1) ρ → η < ρ → b ≤ ρ) :
    ∀ b' ∈ p'.boundaries, b' < b → b' ≤ η := by
  intro b' hb' hlt
  rcases (h.mem_boundaries b').mp hb' with he | ⟨_, _, hrow⟩
  · exfalso
    rcases (h.mem_boundaries b).mp hb with he' | ⟨_, hbτ, _⟩
    · rw [he, he'] at hlt; exact lt_irrefl _ hlt
    · rw [he] at hlt; exact lt_asymm hlt hbτ
  · by_contra hgt
    exact absurd (hno b' hrow (lt_of_not_ge hgt)) (not_le_of_gt hlt)

end WLink

end WyPto.Mountain

#print axioms WyPto.Mountain.initial_eq_reduced_of_lt
#print axioms WyPto.Mountain.WLink.initial_x0
#print axioms WyPto.Mountain.WLink.mem_boundaries
#print axioms WyPto.Mountain.WLink.gap
