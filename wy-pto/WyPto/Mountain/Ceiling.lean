import WyPto.Mountain.Window

/-!
# Reference rows from the ceiling (notes/41-lean.md §6, `HypCand` step 6)

The boundary list of a preparation is strictly decreasing (`boundaries_desc`): the old top `τ`
first, then the nonzero rows of the root column at or below the root, from the top. So for a
row `η` the ceiling is the least boundary above `η`, and the reference row of `η` is the highest
row of the boundary column below the ceiling (`referenceAt_of_ceiling`), as soon as some row of
the boundary column lies in `[η, ceiling)`.
-/

namespace WyPto.Mountain

open OmegaY OmegaY.Canonical OmegaY.Expansion

theorem pairwise_rows_lt {A : Mountain} {X : Nat} {nodes : Column} (hV : ColumnValid A X nodes) :
    (nodes.toList.map Cell.row).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.length_map, Array.length_toList] at hi hj
  simp only [List.getElem_map, Array.getElem_toList]
  exact hV.rows_strict i j _ _ (Array.getElem?_eq_getElem hi) (Array.getElem?_eq_getElem hj) hij

/-- The boundary list is strictly decreasing. -/
theorem boundaries_desc {front : List Nat} {last : Nat} (p : Preparation front last)
    (hLast : 1 < last) : p.boundaries.Pairwise (· > ·) := by
  obtain ⟨col, hcol, hrc⟩ := cellAt_ok_iff.mp p.initial_root
  have hlt := (Array.getElem?_eq_some_iff.mp hcol).1
  have hV : ColumnValid p.initial p.root.column col := by
    have := p.initial_valid p.root.column hlt
    rw [(Array.getElem?_eq_some_iff.mp hcol).2] at this
    exact this
  rw [p.boundaries_of_column hcol]
  have hrows := pairwise_rows_lt hV
  -- the tail: rows of the prefix, from the top
  have htail : ((col.toList.take (p.root.index + 1)).reverse.filterMap
      fun cell => if cell.row = 0 then none else some cell.row).Pairwise (· > ·) := by
    apply List.Pairwise.filterMap
    · intro a b hab x hx y hy
      by_cases ha : a.row = 0
      · simp [ha] at hx
      by_cases hb : b.row = 0
      · simp [hb] at hy
      simp only [ha, hb, if_false, Option.mem_def, Option.some.injEq] at hx hy
      subst hx hy
      exact hab
    · rw [List.pairwise_reverse]
      have h1 : ((col.toList.take (p.root.index + 1)).map Cell.row).Pairwise (· < ·) := by
        rw [List.map_take]
        exact hrows.sublist (List.take_sublist _ _)
      rw [List.pairwise_map] at h1
      exact h1
  refine List.pairwise_cons.mpr ⟨?_, htail⟩
  intro b hb
  obtain ⟨cell, hmem, hmap⟩ := List.mem_filterMap.mp hb
  by_cases hz : cell.row = 0
  · simp [hz] at hmap
  have hcb : cell.row = b := by simpa [hz] using hmap
  subst hcb
  rw [List.mem_reverse] at hmem
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
  simp only [List.length_take, Array.length_toList] at hi
  rw [List.getElem_take, Array.getElem_toList] at hget
  have hci : col[i]? = some cell := by
    rw [← hget]; exact Array.getElem?_eq_getElem _
  have hle : cell.row ≤ p.rootCell.row := by
    rcases Nat.lt_or_ge i p.root.index with h | h
    · exact le_of_lt (hV.rows_strict _ _ _ _ hci hrc h)
    · have : i = p.root.index := by omega
      subst this
      rw [hrc] at hci
      rw [Option.some.inj hci]
  exact lt_of_le_of_lt hle (p.root_row_lt_top hLast)

/-- **The reference row from the ceiling.** If `b` is a boundary above `η` with no boundary in
`(η, b)`, and some row of the boundary column lies in `[η, b)`, the reference row of `η` is the
highest row of the boundary column below `b`. -/
theorem referenceAt_of_ceiling {A : Mountain} {X : Nat} {nodes : Column}
    (hX : A[X]? = some nodes) (hValid : ColumnValid A X nodes)
    {bs : List Row} {references : List Ref} (hMap : bs.mapM (below A X) = .ok references)
    (hdesc : bs.Pairwise (· > ·)) {η b : Row} (hb : b ∈ bs)
    (hgap : ∀ b' ∈ bs, b' < b → b' ≤ η)
    {i : Nat} {cell : Cell} (hcell : nodes[i]? = some cell) (hη : η ≤ cell.row)
    (hcb : cell.row < b) :
    ∃ κ, referenceAt A references η = .ok κ ∧ κ < b ∧
      (∃ (k : Nat) (top : Cell), nodes[k]? = some top ∧ top.row = κ) ∧
      ∀ (j : Nat) (other : Cell), nodes[j]? = some other → other.row < b → other.row ≤ κ := by
  obtain ⟨earlier, later, hsplit⟩ := List.append_of_mem hb
  have hLater : ∀ bound ∈ later, bound ≤ η := by
    intro bound hbound
    have hp := hdesc
    rw [hsplit, List.pairwise_append] at hp
    have hlt : b > bound := (List.pairwise_cons.mp hp.2.1).1 bound hbound
    exact hgap bound (by rw [hsplit]; simp [hbound]) hlt
  exact referenceAt_partition_top hX hValid hsplit hMap hLater hcell hη hcb

/-- Two highest rows below the same ceiling are equal. -/
theorem top_below_unique {nodes : Column} {b κ κ' : Row}
    (h1 : ∃ (k : Nat) (top : Cell), nodes[k]? = some top ∧ top.row = κ) (h1b : κ < b)
    (h1m : ∀ (j : Nat) (other : Cell), nodes[j]? = some other → other.row < b → other.row ≤ κ)
    (h2 : ∃ (k : Nat) (top : Cell), nodes[k]? = some top ∧ top.row = κ') (h2b : κ' < b)
    (h2m : ∀ (j : Nat) (other : Cell), nodes[j]? = some other → other.row < b → other.row ≤ κ') :
    κ = κ' := by
  obtain ⟨k1, t1, hk1, ht1⟩ := h1
  obtain ⟨k2, t2, hk2, ht2⟩ := h2
  apply le_antisymm
  · have := h2m k1 t1 hk1 (by rw [ht1]; exact h1b); rw [ht1] at this; exact this
  · have := h1m k2 t2 hk2 (by rw [ht2]; exact h2b); rw [ht2] at this; exact this

end WyPto.Mountain

#print axioms WyPto.Mountain.boundaries_desc
#print axioms WyPto.Mountain.referenceAt_of_ceiling
#print axioms WyPto.Mountain.top_below_unique
