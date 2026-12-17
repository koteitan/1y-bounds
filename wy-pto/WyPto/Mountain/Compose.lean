import WyPto.Mountain.WBoundary

/-!
# Window composition (notes/41-lean.md §6, `HypCand` step 6)

On the common start `S` of the copy block `j + 2` of `s` and the copy block `j + 1` of `W(s)`
(boundary column `X = S.size - 1`), the reference rows of `W(s)` are computed from those of `s`:

* `WLink.index_le_root`: a row of column `x₀` below `τ` is at or below the root of `W(s)`.
* `WLink.rowIn_boundary`: such a row is a row of `X` (the boundary rows of the `W(s)` state).
* `ref_eq_of_ceiling`: two reference rows with the same ceiling are equal.
* `WLink.refW_next`: for consecutive rows `η < η'` of column `x₀` below `τ`, the `W(s)` reference
  row of `η` is the highest row of `X` below `η'` (`κ^W(η_t)`, `t < T`).
* `WLink.refW_top`: for a root row `C` of `s` with ceiling `b`, and `η` the highest row of
  column `x₀` below `b`, the `W(s)` reference row of `η` is the `s` reference row of `C`
  (`κ^W(η_T) = κ_{j+2}(C)`).
-/

namespace WyPto.Mountain

open OmegaY OmegaY.Canonical OmegaY.Expansion

namespace WLink

variable {f : List Nat} {l : Nat} {p : Preparation f l} {hl : 1 < l}
  {f' : List Nat} {l' : Nat} {p' : Preparation f' l'}

theorem rootCell_at (h : WLink p hl p') :
    ∃ nodes, p.reduced[p.reduced.size - 1]? = some nodes ∧
      nodes[p'.root.index]? = some p'.rootCell := by
  obtain ⟨nodes, hnodes, hrc⟩ := cellAt_ok_iff.mp p'.initial_root
  rw [h.root_col, h.initial_x0] at hnodes
  exact ⟨nodes, hnodes, hrc⟩

theorem index_le_root (h : WLink p hl p') {nodes : Column}
    (hn : p.reduced[p.reduced.size - 1]? = some nodes) {i : Nat} {c : Cell}
    (hc : nodes[i]? = some c) (hτ : c.row < p.lastTop.row) : i ≤ p'.root.index := by
  obtain ⟨nodes', hn', hrc⟩ := h.rootCell_at
  rw [hn] at hn'
  obtain rfl := Option.some.inj hn'
  have hlt := (Array.getElem?_eq_some_iff.mp hn).1
  have hV : ColumnValid p.reduced (p.reduced.size - 1) nodes := by
    have := p.reduced_valid _ hlt
    rw [(Array.getElem?_eq_some_iff.mp hn).2] at this
    exact this
  have hle := h.root_max nodes i c hn hc hτ
  by_contra hgt
  exact absurd hle (not_le_of_gt (hV.rows_strict _ _ _ _ hrc hc (by omega)))

/-- A row of column `x₀` below `τ` is a row of the boundary column of any `W(s)` block state. -/
theorem rowIn_boundary (h : WLink p hl p') {block : Nat} {start : Mountain} {refs : List Ref}
    {next : Nat} {ambient : Mountain}
    (st : DynamicBlockState p' block start refs next ambient) {η : Row}
    (hη : RowIn p.reduced (p.reduced.size - 1) η) (hτ : η < p.lastTop.row) :
    RowIn start (start.size - 1) η := by
  obtain ⟨nodes, hn, i, c, hc, hrow⟩ := hη
  have hi := h.index_le_root hn hc (by rw [hrow]; exact hτ)
  have hcol : p'.initial[p'.root.column]? = some nodes := by
    rw [h.root_col, h.initial_x0]; exact hn
  obtain ⟨ref, cell, hcell, hrefcol, hrow'⟩ := st.boundary_rows hcol hc hi
  obtain ⟨col, hcol', hcell'⟩ := cellAt_ok_iff.mp hcell
  rw [hrefcol] at hcol'
  exact ⟨col, hcol', ref.index, cell, hcell', by rw [hrow', hrow]⟩

end WLink

/-- The reference row from a ceiling, in the form used below. -/
theorem ref_of_ceiling {A : Mountain} {X : Nat} {nodes : Column}
    (hX : A[X]? = some nodes) (hValid : ColumnValid A X nodes)
    {bs : List Row} {references : List Ref} (hMap : bs.mapM (below A X) = .ok references)
    (hdesc : bs.Pairwise (· > ·)) {η b : Row} (hb : b ∈ bs)
    (hgap : ∀ b' ∈ bs, b' < b → b' ≤ η) (hrow : RowIn A X η) (hηb : η < b) :
    ∃ κ, referenceAt A references η = .ok κ ∧ κ < b ∧
      (∃ (k : Nat) (top : Cell), nodes[k]? = some top ∧ top.row = κ) ∧
      ∀ (j : Nat) (other : Cell), nodes[j]? = some other → other.row < b → other.row ≤ κ := by
  obtain ⟨nodes', hn', i, cell, hcell, hcr⟩ := hrow
  rw [hX] at hn'
  obtain rfl := Option.some.inj hn'
  exact referenceAt_of_ceiling hX hValid hMap hdesc hb hgap hcell (le_of_eq hcr.symm)
    (by rw [hcr]; exact hηb)

namespace WLink

variable {f : List Nat} {l : Nat} {p : Preparation f l} {hl : 1 < l}
  {f' : List Nat} {l' : Nat} {p' : Preparation f' l'}

/-- **`κ^W(η_t)` for `t < T`.** For consecutive rows `η < η'` of column `x₀` below `τ`, the
`W(s)` reference row of `η` is the highest row of the boundary column below `η'`. -/
theorem refW_next (h : WLink p hl p') {block : Nat} {start : Mountain} {refs : List Ref}
    {next : Nat} {ambient : Mountain}
    (st : DynamicBlockState p' block start refs next ambient) {η η' : Row}
    (hη : RowIn p.reduced (p.reduced.size - 1) η) (hη' : RowIn p.reduced (p.reduced.size - 1) η')
    (hlt : η < η') (hτ : η' < p.lastTop.row)
    (hno : ∀ ρ, RowIn p.reduced (p.reduced.size - 1) ρ → η < ρ → η' ≤ ρ) :
    ∃ nodes, start[start.size - 1]? = some nodes ∧
    ∃ κ, referenceAt start refs η = .ok κ ∧ κ < η' ∧
      (∃ (k : Nat) (top : Cell), nodes[k]? = some top ∧ top.row = κ) ∧
      ∀ (j : Nat) (other : Cell), nodes[j]? = some other → other.row < η' → other.row ≤ κ := by
  have hrow := h.rowIn_boundary st hη (lt_trans hlt hτ)
  obtain ⟨nodes, hn, _⟩ := id hrow
  have hsl : start.size - 1 < start.size := by
    have := (Array.getElem?_eq_some_iff.mp hn).1; omega
  have hV : ColumnValid start (start.size - 1) nodes := by
    have := st.start_valid _ hsl
    rw [(Array.getElem?_eq_some_iff.mp hn).2] at this
    exact this
  have hb : η' ∈ p'.boundaries := by
    refine (h.mem_boundaries η').mpr (Or.inr ⟨?_, hτ, hη'⟩)
    exact ne_of_gt (lt_of_le_of_lt (Row.zero_le η) hlt)
  exact ⟨nodes, hn, ref_of_ceiling hn hV st.reference_map (boundaries_desc p' h.last') hb
    (h.gap hb hno) hrow hlt⟩

/-- **`κ^W(η_T) = κ_{j+2}(C)`.** Let `b` be the ceiling of `C` among the boundaries of `s`, and
`η ≥ C` the highest row of column `x₀` below `b`. On a common start, the `W(s)` reference row of
`η` is the `s` reference row of `C`. -/
theorem refW_top (h : WLink p hl p') {start : Mountain} {block block' next next' : Nat}
    {refsS refsW : List Ref} {ambient ambient' : Mountain}
    (stS : DynamicBlockState p block start refsS next ambient)
    (stW : DynamicBlockState p' block' start refsW next' ambient')
    {C b η : Row} (hb : b ∈ p.boundaries) (hCb : C < b)
    (hgapS : ∀ b' ∈ p.boundaries, b' < b → b' ≤ C)
    (hCX : RowIn start (start.size - 1) C)
    (hη : RowIn p.reduced (p.reduced.size - 1) η) (hCη : C ≤ η) (hηb : η < b)
    (hηmax : ∀ ρ, RowIn p.reduced (p.reduced.size - 1) ρ → η < ρ → b ≤ ρ) :
    referenceAt start refsW η = referenceAt start refsS C := by
  have hbτ : b ≤ p.lastTop.row := by
    have hd := boundaries_desc p hl
    unfold Preparation.boundaries at hd hb
    rcases List.mem_cons.mp hb with he | ht
    · rw [he]
    · exact le_of_lt ((List.pairwise_cons.mp hd).1 b ht)
  have hητ : η < p.lastTop.row := lt_of_lt_of_le hηb hbτ
  have hrowη := h.rowIn_boundary stW hη hητ
  obtain ⟨nodes, hn, _⟩ := id hrowη
  have hsl : start.size - 1 < start.size := by
    have := (Array.getElem?_eq_some_iff.mp hn).1; omega
  have hV : ColumnValid start (start.size - 1) nodes := by
    have := stS.start_valid _ hsl
    rw [(Array.getElem?_eq_some_iff.mp hn).2] at this
    exact this
  -- `b` is a boundary of `W(s)`
  have hbW : b ∈ p'.boundaries := by
    apply (h.mem_boundaries b).mpr
    rcases eq_or_lt_of_le hbτ with he | hlt
    · exact Or.inl he
    · right
      refine ⟨ne_of_gt (lt_of_le_of_lt (Row.zero_le C) hCb), hlt, ?_⟩
      -- a boundary of `s` below `τ` is a root row, hence a row of column `x₀`
      have hb' := hb
      unfold Preparation.boundaries at hb'
      rcases List.mem_cons.mp hb' with he | ht
      · exact absurd he (ne_of_lt hlt)
      obtain ⟨cell, hmem, hmap⟩ := List.mem_filterMap.mp ht
      by_cases hz : cell.row = 0
      · simp [hz] at hmap
      have hcb : cell.row = b := by simpa [hz] using hmap
      obtain ⟨col, hcol, _⟩ := cellAt_ok_iff.mp p.initial_root
      have hget : (p.initial[p.root.column]?.getD #[]) = col := by rw [hcol]; rfl
      rw [hget, List.mem_reverse] at hmem
      obtain ⟨i, hi, hgeti⟩ := List.getElem_of_mem hmem
      simp only [List.length_take, Array.length_toList] at hi
      rw [List.getElem_take, Array.getElem_toList] at hgeti
      have hci : col[i]? = some cell := by
        rw [← hgeti]; exact Array.getElem?_eq_getElem _
      obtain ⟨ref, c, hc, hrefcol, hrow⟩ :=
        p.reduced_root_rows hl hcol hci (by omega)
      obtain ⟨col', hcol', hc'⟩ := cellAt_ok_iff.mp hc
      rw [hrefcol] at hcol'
      exact ⟨col', hcol', ref.index, c, hc', by rw [hrow, hcb]⟩
  obtain ⟨κS, hκS, hκSb, hκStop, hκSmax⟩ := ref_of_ceiling hn hV stS.reference_map
    (boundaries_desc p hl) hb hgapS hCX hCb
  obtain ⟨κW, hκW, hκWb, hκWtop, hκWmax⟩ := ref_of_ceiling hn hV stW.reference_map
    (boundaries_desc p' h.last') hbW (h.gap hbW hηmax) hrowη hηb
  rw [hκS, hκW, top_below_unique hκWtop hκWb hκWmax hκStop hκSb hκSmax]

end WLink

end WyPto.Mountain

#print axioms WyPto.Mountain.WLink.index_le_root
#print axioms WyPto.Mountain.WLink.rowIn_boundary
#print axioms WyPto.Mountain.WLink.refW_next
#print axioms WyPto.Mountain.WLink.refW_top
