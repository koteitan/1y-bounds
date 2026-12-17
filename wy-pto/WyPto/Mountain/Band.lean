import OmegaY.Expansion.ExactRootCap
import WyPto.Mountain.RowGap

/-!
# The root band S_C of the notes is the Lean root interval (notes/11-ss.md, §1)

The notes write `S_C` for the largest band of level `≥ 2` below `τ` that contains the root row
`C` and in which the highest node of column `c_r` is at row `C`. A level-`(k+1)` band of `C`
consists of the rows that agree with `C` at every exponent `≥ k`; its rows `≥ C` are
`[C, bump C k)` (`band_iff_lt_bump`).

Phyrion1343/WO-PTO-Lean selects, for every root-prefix row `C`, an `ActualRootInterval`
`[C, bump C degree)` whose cap is a member of the boundary list. Here:

* `no_root_column_row_below_cap`: column `c_r` has no node strictly between `C` and the cap,
  so the level-`(degree+1)` band of `C` is admissible;
* `cap_in_larger_band`: the cap lies in every larger band of `C`, and the cap is the next node
  of column `c_r` (below the bad root) or `τ` (at the bad root), so no larger band is admissible.

Hence `S_C ∩ [C, τ) = [C, bump C degree)` and `κ^{(i)}_C` is the Lean target row.
-/

namespace WyPto.Mountain

open OmegaY OmegaY.Geometry OmegaY.Canonical OmegaY.Expansion

theorem band_iff_lt_bump {C r : Row} {k : Nat} (h : C ≤ r) :
    Row.jump C r ≤ k ↔ r < Row.bump C k :=
  ⟨Row.lt_cap_of_jump_le, Row.jump_le_of_lt_bump h⟩

theorem upper_of_index_lt {F : Frame} {u : F.Node} (h : u.2.val + 1 < F.length u.1) :
    F.upper u = some ⟨u.1, ⟨u.2.val + 1, h⟩⟩ := by
  unfold Frame.upper
  rw [dif_pos h]

/-- Column `c_r` of `M(a)` has no node strictly between the root row and the cap. -/
theorem ActualRootInterval.no_root_column_row_below_cap
    {front : List Nat} {last : Nat} {p : Preparation front last}
    {start ambient : Mountain} {references : List Ref} {rootIndex : Nat} {rootRow : Row}
    (a : ActualRootInterval p start ambient references rootIndex rootRow)
    {v : (Frame.ofMountain p.reduced).Node} (hv : v.1 = a.root.1)
    (hh : rootRow < (Frame.ofMountain p.reduced).height v) :
    Row.bump rootRow a.degree ≤ (Frame.ofMountain p.reduced).height v := by
  have hF := p.reduced_valid.toOrdered
  rw [← a.root_row] at hh
  have hidx : a.root.2.val < v.2.val := index_lt_of_height_lt hF hv.symm hh
  rcases v with ⟨vc, vi⟩
  simp only at hv
  subst hv
  have hlen : a.root.2.val + 1 < (Frame.ofMountain p.reduced).length a.root.1 := by
    have := vi.isLt
    simp only at hidx
    omega
  have hup := upper_of_index_lt hlen
  have hbar := a.root_upper_barrier _ hup
  refine hbar.trans ?_
  rcases Nat.lt_or_eq_of_le (show a.root.2.val + 1 ≤ vi.val by simp only at hidx; omega)
    with hlt | heq
  · exact le_of_lt (OmegaY.Official.Classification.ControlProof.height_lt_of_index hF rfl hlt)
  · have : (⟨a.root.1, ⟨a.root.2.val + 1, hlen⟩⟩ : (Frame.ofMountain p.reduced).Node) =
        ⟨a.root.1, vi⟩ := by
      congr 1
      exact Fin.ext heq
    rw [this]

/-- The cap lies in every larger band of the root row, and it is either the next node of
column `c_r` or the old final top `τ`. -/
theorem ActualRootInterval.cap_in_larger_band
    {front : List Nat} {last : Nat} {p : Preparation front last}
    {start ambient : Mountain} {references : List Ref} {rootIndex : Nat} {rootRow : Row}
    (a : ActualRootInterval p start ambient references rootIndex rootRow)
    (hLast : 1 < last) (hMem : Row.bump rootRow a.degree ∈ p.boundaries)
    {k : Nat} (hk : a.degree < k) :
    Row.jump rootRow (Row.bump rootRow a.degree) ≤ k ∧
      ((rootIndex < p.root.index ∧ ∃ up, (Frame.ofMountain p.reduced).upper a.root = some up ∧
          (Frame.ofMountain p.reduced).height up = Row.bump rootRow a.degree) ∨
        (rootIndex = p.root.index ∧ Row.bump rootRow a.degree = p.lastTop.row)) := by
  refine ⟨Row.jump_le_of_lt_bump (le_of_lt (Row.lt_bump _ _))
    (Row.bump_strictMono_exponent _ hk), ?_⟩
  rcases Nat.lt_or_eq_of_le a.root_prefix with hlt | heq
  · left
    refine ⟨hlt, ?_⟩
    obtain ⟨ρn, hρref, _⟩ := frame_node_of_cellAt p.restored_root
    have hcol : ρn.1 = a.root.1 := by
      have h1 := congrArg Ref.column hρref
      have h2 := congrArg Ref.column a.root_ref
      apply Fin.ext
      change ρn.1.val = p.root.column at h1
      change a.root.1.val = p.root.column at h2
      omega
    have hidx : a.root.2.val = rootIndex := congrArg Ref.index a.root_ref
    have hρidx : ρn.2.val = p.root.index := congrArg Ref.index hρref
    have hlen : a.root.2.val + 1 < (Frame.ofMountain p.reduced).length a.root.1 := by
      rcases ρn with ⟨ρc, ρi⟩
      simp only at hcol hρidx
      subst hcol
      have := ρi.isLt
      omega
    have hup := upper_of_index_lt hlen
    exact ⟨_, hup, (a.cap_eq_upper_of_boundary hLast hMem hlt hup).symm⟩
  · right
    exact ⟨heq, a.cap_eq_lastTop_of_boundary hMem heq⟩

/-- The target row is the highest row of the boundary column below the cap: it is the notes'
`κ^{(i)}_C = max (𝓑_i ∩ S_C)`. -/
theorem ActualRootInterval.target_max
    {front : List Nat} {last : Nat} {p : Preparation front last} {block : Nat}
    {start ambient : Mountain} {references : List Ref} {next : Nat}
    (s : DynamicBlockState p block start references next ambient)
    {rootIndex : Nat} {rootRow : Row}
    (a : ActualRootInterval p start ambient references rootIndex rootRow)
    {nodes : Column} (hColumn : start[start.size - 1]? = some nodes)
    {i : Nat} {cell : Cell} (hi : nodes[i]? = some cell)
    (hrow : cell.row < Row.bump rootRow a.degree) : cell.row ≤ a.target.row := by
  obtain ⟨hc, hcEq⟩ := Array.getElem?_eq_some_iff.mp hColumn
  have hColumnValid : ColumnValid start (start.size - 1) nodes := by
    rw [← hcEq]
    exact s.start_valid (start.size - 1) hc
  have hStrict : StrictMono (fun i : Fin nodes.size => nodes[i.val].row) := by
    intro i j hij
    exact hColumnValid.rows_strict i.val j.val _ _
      (Array.getElem?_eq_getElem i.isLt) (Array.getElem?_eq_getElem j.isLt) hij
  obtain ⟨nodes', hcol', hidx'⟩ := cellAt_ok_iff.mp a.target_start_read
  rw [a.reference_column, hColumn] at hcol'
  obtain rfl := Option.some.inj hcol'
  exact below_max_row hColumn hStrict a.start_below hidx' hi hrow

#print axioms ActualRootInterval.no_root_column_row_below_cap
#print axioms ActualRootInterval.cap_in_larger_band
#print axioms ActualRootInterval.target_max

end WyPto.Mountain
