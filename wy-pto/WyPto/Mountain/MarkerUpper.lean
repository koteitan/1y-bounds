import OrdinalPTO

/-!
# The node above a weak-parent step (notes/41-lean.md §6, `HypCand` step 4)

In a built mountain the node above `u` sits at `B(row u, row P(u))`, and its stored left is
`P(u)` (OrdinalPTO's `MountainSteps`). When the left of the node above `u` lies in the row of
`u` (a weak-parent step, `TwoLeg`), this row is `B(C, C) = bump C 0`, the successor row of
`C = row u`. At the phantom the node above is the bottom node, at row `1 = bump 0 0`.

* `twoLeg_upper_row`: for a built mountain, the node above a `TwoLeg` child is at
  `bump (row child) 0`.
* `row_le_of_lt_bump_zero`: nothing lies strictly between `C` and `bump C 0`.
-/

namespace WyPto.Mountain

open OmegaY OmegaY.Canonical OmegaY.Expansion

/-- Below the successor row: a row strictly below `bump C 0` is at most `C`. -/
theorem row_le_of_lt_bump_zero {C x : Row} (h : x < Row.bump C 0) : x ≤ C := by
  by_contra hn
  have hCx : C ≤ x := le_of_lt (lt_of_not_ge hn)
  have hj := Row.jump_le_of_lt_bump hCx h
  have : C = x := Row.jump_eq_zero.mp (by omega)
  exact hn (le_of_eq this.symm)

/-- **The node above a weak-parent step is at the successor row.** In a valid mountain with
the executed step records of `build`, if the node above `current` has its stored left in the row
of `current`, then it lies at `bump (row current) 0`. -/
theorem twoLeg_upper_row {mountain : Mountain} (hValid : MountainValid mountain)
    (hSteps : MountainSteps mountain) {parent current : Ref} (htl : TwoLeg mountain parent current)
    {column : Column} {cell upper : Cell} (hcol : mountain[current.column]? = some column)
    (hcell : column[current.index]? = some cell) (hup : column[current.index + 1]? = some upper) :
    upper.row = Row.bump cell.row 0 := by
  obtain ⟨column', cell', upper', pc, hc', hce', hu', hl', _, hpc, hrow⟩ := htl
  rw [hcol] at hc'
  obtain rfl := Option.some.inj hc'
  rw [hcell] at hce'
  obtain rfl := Option.some.inj hce'
  rw [hup] at hu'
  obtain rfl := Option.some.inj hu'
  have hcb : current.column < mountain.size := (Array.getElem?_eq_some_iff.mp hcol).1
  have hcolEq : mountain[current.column] = column := (Array.getElem?_eq_some_iff.mp hcol).2
  have hV : ColumnValid mountain current.column column := by
    have := hValid current.column hcb
    rw [hcolEq] at this
    exact this
  by_cases hi : current.index = 0
  · rw [hi] at hcell hup
    rw [hV.phantom] at hcell
    obtain rfl := Option.some.inj hcell
    rw [hV.bottom_row upper hup]
    exact zero_bump_zero.symm
  · have hS := hSteps current.column hcb
    rw [hcolEq] at hS
    obtain ⟨_, parentRef, parentCell, _, _, hread, hB, _, hleft⟩ :=
      hS current.index cell upper hcell hup (Nat.pos_of_ne_zero hi)
    rw [hl'] at hleft
    obtain rfl := Option.some.inj hleft
    obtain ⟨pcol, hpcol, hpcell⟩ := hpc
    obtain ⟨pcol', hpcol', hpcell'⟩ := cellAt_ok_iff.mp hread
    rw [hpcol] at hpcol'
    obtain rfl := Option.some.inj hpcol'
    rw [hpcell] at hpcell'
    obtain rfl := Option.some.inj hpcell'
    rw [hB, hrow, Row.B_self]

end WyPto.Mountain

#print axioms WyPto.Mountain.row_le_of_lt_bump_zero
#print axioms WyPto.Mountain.twoLeg_upper_row
