import WyPto.Mountain.BetaStep

/-!
# Composing two edge copies (notes/41-lean.md §6, `HypCand`, left references)

A node of `D₁` in the copied column `Y = y + w` comes from a node `(y, i)` of `s`; its left
reference is the left reference `o` of `(y, i)` when `o` is left of the root column `c_r`, and
otherwise a node of column `col o + w`. Copying it again in the block `j + 1` of `W(s)` (shift
`(j+1) w`, root column `x₀ = c_r + w`) gives the same cell as copying `(y, i)` in the block `j + 2`
of `s` (shift `(j+2) w`, root column `c_r`) at the same row (`copyEdge_comp`).
-/

namespace WyPto.Mountain

open OmegaY OmegaY.Canonical OmegaY.Expansion

theorem copyEdge_comp {R : Mountain} {y si Y sj shiftW w cr : Nat} {sc dc : Cell} {γ : Row}
    (hsc : lookup R ⟨y, si⟩ = .ok sc) (hdc : lookup R ⟨Y, sj⟩ = .ok dc) (hY : Y = y + w)
    (hrow : dc.row = 0 ↔ sc.row = 0)
    (hleft : sc.row ≠ 0 → ∃ op, sc.left = some op ∧
      ((op.column < cr ∧ dc.left = some op) ∨
        (cr ≤ op.column ∧ ∃ r, dc.left = some r ∧ r.column = op.column + w))) :
    copyEdge R ⟨Y, sj⟩ shiftW (cr + w) γ = copyEdge R ⟨y, si⟩ (shiftW + w) cr γ := by
  subst hY
  by_cases h0 : sc.row = 0
  · have h0' : dc.row = 0 := hrow.mpr h0
    simp [copyEdge, hsc, hdc, h0, h0', bind, Except.bind, pure, Except.pure]
  have h0' : dc.row ≠ 0 := fun h => h0 (hrow.mp h)
  obtain ⟨op, hop, hcase⟩ := hleft h0
  have hcol : y + w + shiftW = y + (shiftW + w) := by omega
  rcases hcase with ⟨hlt, hdl⟩ | ⟨hge, r, hdl, hr⟩
  · have hlt' : op.column < cr + w := by omega
    simp only [copyEdge, hsc, hdc, h0, h0', leftOf, hop, hdl, hlt, hlt', bind, Except.bind, pure,
      Except.pure, if_true, if_false, hcol]
  · have hge' : ¬ r.column < cr + w := by omega
    have hge'' : ¬ op.column < cr := by omega
    have hpc : r.column + shiftW = op.column + (shiftW + w) := by omega
    simp only [copyEdge, hsc, hdc, h0, h0', leftOf, hop, hdl, hge', hge'', bind, Except.bind, pure,
      Except.pure, if_false, hcol, hpc]

end WyPto.Mountain

#print axioms WyPto.Mountain.copyEdge_comp
