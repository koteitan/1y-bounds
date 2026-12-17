import WyPto.Mountain.GenRows

/-!
# The window top `κ_b(C)` across blocks (notes/11-ss.md, Lemma 10.21; notes/41-lean.md §6)

For a root row `C`, Phyrion1343/WO-PTO-Lean splits the boundary list as
`earlier ++ ceiling :: later` with every row of `later` at most `C`
(`Preparation.root_boundary_partition`, independent of the mountain). In any mountain whose
column `X` is valid and whose references are the `below` nodes of the boundaries in `X`, the
reference row `κ` of `C` is the highest row of `X` below the ceiling:

* `referenceAt_partition_top`: `κ < ceiling`, `κ` is a row of `X`, and every row of `X` in
  `[C, ceiling)` is at most `κ`.
* `referenceAt_le_of_partition`: hence if the window top `κ` of one block is a row of the next
  boundary column, the next window top is at least `κ` (`κ_b(C) ≤ κ_{b+1}(C)`).
-/

namespace WyPto.Mountain

open OmegaY OmegaY.Canonical OmegaY.Expansion

/-- The reference row of `C` is the highest row of column `X` below the ceiling. -/
theorem referenceAt_partition_top {A : Mountain} {X : Nat} {nodes : Column}
    (hX : A[X]? = some nodes) (hValid : ColumnValid A X nodes)
    {boundaries earlier later : List Row} {ceiling C : Row} {references : List Ref}
    (hPartition : boundaries = earlier ++ ceiling :: later)
    (hMap : boundaries.mapM (below A X) = .ok references)
    (hLater : ∀ bound ∈ later, bound ≤ C)
    {i : Nat} {cell : Cell} (hcell : nodes[i]? = some cell) (hC : C ≤ cell.row)
    (hceil : cell.row < ceiling) :
    ∃ κ, referenceAt A references C = .ok κ ∧ κ < ceiling ∧
      (∃ (k : Nat) (top : Cell), nodes[k]? = some top ∧ top.row = κ) ∧
      ∀ (j : Nat) (other : Cell), nodes[j]? = some other → other.row < ceiling → other.row ≤ κ := by
  obtain ⟨chosen, hChosen⟩ := (below_succeeds_iff hX ceiling).mpr ⟨i, cell, hcell, hceil⟩
  obtain ⟨hcol, top, htop, htopRow⟩ := below_result hX hChosen
  have hmax : ∀ (j : Nat) (other : Cell), nodes[j]? = some other → other.row < ceiling →
      other.row ≤ top.row := by
    intro j other hj hrow
    have hle := below_max_index hX hChosen hj hrow
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq, htop] at hj
      obtain rfl := Option.some.inj hj
      exact le_rfl
    · exact le_of_lt (hValid.rows_strict j chosen.index other top hj htop hlt)
  have hread : lookup A chosen = .ok top := by
    apply lookup_ok_iff.mpr
    refine ⟨nodes, ?_, htop⟩
    rw [hcol]
    exact hX
  have hq : C ≤ top.row := le_trans hC (hmax i cell hcell hceil)
  refine ⟨top.row, referenceAt_of_boundary_partition hX hPartition hMap hChosen hread hq hLater,
    htopRow, ⟨chosen.index, top, htop, rfl⟩, hmax⟩

/-- **Window tops grow.** If `κ` is the reference row of `C` in one mountain and `κ` is a row
below the ceiling of the boundary column `X'` of another (with the same boundary partition), then
the reference row of `C` there is at least `κ`. -/
theorem referenceAt_le_of_partition {A : Mountain} {X : Nat} {nodes : Column}
    (hX : A[X]? = some nodes) (hValid : ColumnValid A X nodes)
    {boundaries earlier later : List Row} {ceiling C κ κ' : Row} {references : List Ref}
    (hPartition : boundaries = earlier ++ ceiling :: later)
    (hMap : boundaries.mapM (below A X) = .ok references)
    (hLater : ∀ bound ∈ later, bound ≤ C) (hCκ : C ≤ κ) (hκceil : κ < ceiling)
    {i : Nat} {cell : Cell} (hcell : nodes[i]? = some cell) (hrow : cell.row = κ)
    (hκ' : referenceAt A references C = .ok κ') : κ ≤ κ' := by
  obtain ⟨κ'', h'', _, _, hmax⟩ :=
    referenceAt_partition_top hX hValid hPartition hMap hLater hcell (hrow ▸ hCκ) (hrow ▸ hκceil)
  have he : κ'' = κ' := Except.ok.inj (h''.symm.trans hκ')
  subst he
  exact hrow ▸ hmax i cell hcell (hrow ▸ hκceil)

end WyPto.Mountain

#print axioms WyPto.Mountain.referenceAt_partition_top
#print axioms WyPto.Mountain.referenceAt_le_of_partition
