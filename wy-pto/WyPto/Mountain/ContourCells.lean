import OrdinalPTO

/-!
# The cells of a contour (notes/41-lean.md §6, `HypCand` step 3)

`contour` copies the source cells above a marker one by one: the `k`-th output cell is the
`copyEdge` of the source node `index + 1 + k`, placed at its own row (the `k`-th row of the bump
trace, OrdinalPTO's `contour_total`).

* `contour_cell_copyEdge`: the `k`-th cell of a successful contour is the `copyEdge` of the
  source node `index + 1 + k` at its row.
* `contourExponents_of_trace`: if the source cells above `current` sit on a bump trace with
  exponents `es` (as the cells of an earlier contour do), the contour from `current` visits
  the same exponents, up to its stopping point.
-/

namespace WyPto.Mountain

open OmegaY OmegaY.Canonical OmegaY.Expansion

/-- The `k`-th cell of a successful contour is the `copyEdge` of the source node `index + 1 + k`
placed at the row of that cell. -/
theorem contour_cell_copyEdge {mountain : Mountain} {sourceColumn : Nat}
    {markerIndices : List Nat} {shift rootColumn : Nat} :
    ∀ (rest : List Cell) (index : Nat) (target : Row) (current : Cell) (result : List Cell),
      contour mountain sourceColumn markerIndices shift rootColumn index target current rest =
        .ok result →
      ∀ (k : Nat) (c : Cell), result[k]? = some c →
        copyEdge mountain ⟨sourceColumn, index + 1 + k⟩ shift rootColumn c.row = .ok c := by
  intro rest
  induction rest with
  | nil =>
    intro index target current result h k c hk
    by_cases hone : current.value = 1
    · simp [contour, hone] at h
      subst h
      simp at hk
    · simp [contour, hone] at h
  | cons upper rest ih =>
    intro index target current result h k c hk
    by_cases hstop : current.value = 1 ∨ index + 1 ∈ markerIndices
    · simp [contour, hstop] at h
      subst h
      simp at hk
    · by_cases hrow : current.row < upper.row
      · cases hce : copyEdge mountain ⟨sourceColumn, index + 1⟩ shift rootColumn
            (Row.bump target (Row.jump current.row upper.row - 1)) with
        | error e => simp [contour, hstop, hrow, hce] at h
        | ok copied =>
          cases hrem : contour mountain sourceColumn markerIndices shift rootColumn (index + 1)
              (Row.bump target (Row.jump current.row upper.row - 1)) upper rest with
          | error e => simp [contour, hstop, hrow, hce, hrem] at h
          | ok remaining =>
            have hres : result = copied :: remaining := by
              simp [contour, hstop, hrow, hce, hrem] at h
              exact h.symm
            subst hres
            cases k with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
              subst hk
              rw [copyEdge_return_row hce]
              simpa using hce
            | succ k =>
              simp only [List.getElem?_cons_succ] at hk
              have := ih (index + 1) _ upper remaining hrem k c hk
              have he : index + 1 + 1 + k = index + 1 + (k + 1) := by omega
              rw [he] at this
              exact this
      · simp [contour, hstop, hrow] at h

/-- Exponents along a bump trace: if the cells `cells` above `current` have rows
`bumpTrace current.row es` (as the output of an earlier contour has), then every exponent the
contour from `current` visits is the corresponding exponent of `es`. -/
theorem contourExponents_of_trace (markerIndices : List Nat) :
    ∀ (es : List Nat) (index : Nat) (current : Cell) (cells : List Cell),
      cells.map Cell.row = bumpTrace current.row es →
      (contourExponents markerIndices index current cells) <+: es := by
  intro es
  induction es with
  | nil =>
    intro index current cells h
    have : cells = [] := by
      simpa [bumpTrace] using h
    subst this
    simp [contourExponents]
  | cons e es ih =>
    intro index current cells h
    cases cells with
    | nil => simp [bumpTrace] at h
    | cons upper rest =>
      simp only [List.map_cons, bumpTrace, List.cons.injEq] at h
      obtain ⟨hup, hrest⟩ := h
      by_cases hstop : current.value = 1 ∨ index + 1 ∈ markerIndices
      · simp [contourExponents, hstop]
      · simp only [contourExponents, hstop, ↓reduceIte]
        have hj : Row.jump current.row upper.row - 1 = e := by
          rw [hup, Row.jump_bump]
          omega
        rw [hj]
        have := ih (index + 1) upper rest (by rw [hrest, hup])
        exact List.cons_prefix_cons.mpr ⟨rfl, this⟩

end WyPto.Mountain

#print axioms WyPto.Mountain.contour_cell_copyEdge
#print axioms WyPto.Mountain.contourExponents_of_trace
