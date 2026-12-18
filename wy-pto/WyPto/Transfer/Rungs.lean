import WyPto.Transfer.Vertical

/-! Reading an actual reference fill as a list of consecutive ladders. -/

namespace WyPto.Chain.Subdivision
open OmegaY OmegaY.Canonical OmegaY.Expansion OmegaY.Geometry
noncomputable section
variable {A B C D : Mountain} {p i j : Nat} {a : Column} {x y : Cell} {r s : Ref} {v : List Nat}

theorem chain_congr {α : Type} {f g : Nat → List α} {l u : Nat}
    (h : ∀ i, l ≤ i → i < u → f i = g i) : chain f l u = chain g l u := by
  by_cases he : u ≤ l
  · simp [chain,Nat.sub_eq_zero_of_le he]
  unfold chain
  apply List.flatMap_congr
  intro k hk
  simp only [List.mem_range'_1] at hk
  exact h _ hk.1 (by omega)

theorem chain_zero {α : Type} {f : Nat → List α} {l u : Nat}
    (h : ∀ i, l ≤ i → i < u → f i = []) : chain f l u = [] := by
  rw [chain_congr (g := fun _ => []) h]
  simp [chain]

theorem fill_steps (b : build v = .ok A) (hl : i ≤ j) (hj : j < (col A p).size) :
    (fillCellsAscending (col A p) p (row A p i) (row A p j)).map tag =
      chain (steps A p) i j := by
  let f (k : Nat) := (fillChunk (col A p) p (row A p i) (row A p j) k).reverse.map tag
  have hh : ∀ k, k < (col A p).size → (k < i ∨ j ≤ k) → f k = [] := by
    intro k hk h
    obtain ⟨x,hx⟩ := read_exists hk
    have hn : ¬ (row A p i ≤ x.row ∧ x.row < row A p j) := by
      rw [← row_of_read hx]
      rcases h with l | h
      · exact fun he => not_lt_of_ge he.1 (row_strict (build_valid_of_success b) l (hl.trans_lt hj))
      rcases h.eq_or_lt with rfl|gt
      · simp
      exact fun he => lt_asymm he.2 (row_strict (build_valid_of_success b) gt hk)
    simp [f,fillChunk,show (col A p)[k]? = some x from hx,hn]
  rw [fillCellsAscending,List.map_flatMap]
  change (List.range (col A p).size).flatMap f = _
  rw [show (List.range (col A p).size).flatMap f = chain f 0 (col A p).size by simp [chain,List.range'_eq_map_range],
    chain_split _ (Nat.zero_le _) (hl.trans hj.le),chain_split _ hl hj.le,
    chain_zero (f:=f) (l:=0) (u:=i) (fun k _ hk => hh _ (by omega) (.inl hk)),
    chain_zero (f:=f) (l:=j) (u:=(col A p).size) (fun k h hk => hh _ hk (.inr h)),
    List.nil_append,List.append_nil]
  apply chain_congr
  intro k hlo hhi
  obtain ⟨x,hx⟩ := read_exists (show k < (col A p).size by omega)
  obtain ⟨y,hy⟩ := read_exists (show k+1 < (col A p).size by omega)
  have hv := build_valid_of_success b
  have he : row A p i ≤ x.row ∧ x.row < row A p j := by
    rw [← row_of_read hx]
    refine ⟨?_,row_strict hv hhi hj⟩
    rcases hlo.eq_or_lt with rfl|lt
    · exact le_rfl
    exact (row_strict hv lt (by omega)).le
  have heq := congrArg (Row.jump (row A p k)) (row_step b (read_lt hy))
  rw [Row.jump_bump,row_of_read hx,row_of_read hy] at heq
  unfold f
  rw [fillChunk_reverse_cells hx hy he,heq]
  simp [steps,row_of_read hy,List.map_map,Function.comp_def,referenceRung,tag]

theorem fill_count (b : build v = .ok A) (hl : i ≤ j) (hj : j < (col A p).size) :
    (fillCells (col A p) p (row A p i) (row A p j)).length =
      (chain (steps A p) i j).length := by
  rw [← fill_steps b hl hj,List.length_map]
  exact (fillCellsAscending_perm _ _ _ _).length_eq.symm

def slice {α : Type} (xs : List α) (i j : Nat) := (xs.take j).drop i

theorem slice_mem {α : Type} {xs : List α} {z : α} :
    z ∈ slice xs i j ↔ ∃ k, i ≤ k ∧ k < j ∧ xs[k]? = some z := by
  rw [slice,List.mem_iff_getElem?]
  simp only [List.getElem?_drop, List.getElem?_take]
  constructor
  · rintro ⟨k,h⟩
    split at h
    · exact ⟨i+k,by omega,by assumption,h⟩
    · contradiction
  · rintro ⟨k,hi,hj,he⟩
    exact ⟨k-i,by rw [Nat.add_sub_of_le hi,if_pos hj,he]⟩

open WyPto.Mountain WyPto.Mountain.ColumnCopyData
variable {marked : Array (List Ref)} {refs : List Ref} {q w root : Nat}

theorem marker_slice (d : ColumnCopyData B marked refs q w root)
    (hrun : copyColumn B marked refs q w root = .ok a)
    (hv : ColumnValid A p a) {m : Ref} (hm : m ∈ d.bucket)
    (hx : a[i]? = some x) (hy : a[j]? = some y)
    (hl : x.row = (d.marker_data m hm).current.row)
    (hu : y.row = (d.marker_data m hm).targetCell.row) :
    let s := d.marker_data m hm
    slice (edges a) i j =
      (fillCellsAscending s.parentNodes (s.sourceParent.column+w) s.current.row s.targetCell.row).map tag := by
  intro s
  have hStrict := (column_valid_of d.ambient_valid s.parent_nodes).rows_strict
  let R (x y : Row × Option Ref) := x.1 < y.1
  let _ : Std.Antisymm R := ⟨fun _ _ h h' => False.elim (lt_asymm h h')⟩
  let fill := fillCellsAscending s.parentNodes (s.sourceParent.column+w) s.current.row s.targetCell.row
  have hs : (fill.map rowLeft).Pairwise R := List.pairwise_map.mpr
    (fillCellsAscending_strict hStrict s.target_at le_rfl)
  have ht : (slice a.toList.tail i j).Pairwise (fun u v => u.row < v.row) := by
    have h : a.toList.Pairwise (fun u v => u.row < v.row) := by
      rw [List.pairwise_iff_getElem]
      intro k l hk hl hkl
      simp only [Array.getElem_toList]
      exact hv.rows_strict _ _ _ _ (Array.getElem?_eq_getElem (by simpa using hk))
        (Array.getElem?_eq_getElem (by simpa using hl)) hkl
    exact (h.sublist (List.tail_sublist _)).take.drop
  suffices (slice a.toList.tail i j).map rowLeft = fill.map rowLeft by
    have eq := congrArg (List.map (fun z : Row × Option Ref => (z.2.getD ⟨0,0⟩,degree z.1))) this
    rw [edges,slice,← List.map_take,← List.map_drop]
    simp only [List.map_map] at eq
    exact eq
  have hperm := fillCellsAscending_perm s.parentNodes (s.sourceParent.column+w) s.current.row s.targetCell.row
  apply (show ((slice a.toList.tail i j).map rowLeft).Pairwise R from
    List.pairwise_map.mpr ht).eq_of_mem_iff hs
  intro z
  rw [List.mem_map,List.mem_map]
  constructor
  · rintro ⟨c,hc,rfl⟩
    obtain ⟨k,hk,hkj,hc'⟩ := slice_mem.mp hc
    rw [List.getElem?_tail,Array.getElem?_toList] at hc'
    obtain ⟨a',ha',he,hl'⟩ := candidate_of_copyColumn_cell d hrun hc'
    refine ⟨a',hperm.mem_iff.mpr (cand_gap d hm ha' ?_ ?_),Prod.ext he hl'⟩
    · rw [he,← hl]
      exact hv.rows_strict _ _ _ _ hx hc' (by omega)
    · rw [he,← hu]
      rcases (show k+1 ≤ j from hkj).eq_or_lt with rfl|lt
      · rw [Option.some.inj (hc'.symm.trans hy)]
      · exact (hv.rows_strict _ _ _ _ hc' hy lt).le
  · rintro ⟨c,hc,rfl⟩
    have hm' := hperm.mem_iff.mp hc
    have hc' : c ∈ d.candidates :=
      List.mem_flatMap.mpr ⟨m,hm,fillCells_subset_segment d hm hm'⟩
    obtain ⟨k,z,hz,he,hl'⟩ := copyColumn_cell_of_candidate d hrun hc'
    obtain ⟨lo,hi⟩ := fillCells_row_bounds hStrict s.target_at le_rfl hm'
    change (d.marker_data m hm).current.row < c.row at lo
    change c.row ≤ (d.marker_data m hm).targetCell.row at hi
    rw [← hl,← he] at lo
    rw [← hu,← he] at hi
    have hik : i < k := by
      rcases lt_trichotomy i k with lt|rfl|gt
      · exact lt
      · exact absurd lo (congrArg Cell.row (Option.some.inj (hx.symm.trans hz))).not_lt
      · exact absurd lo (hv.rows_strict _ _ _ _ hz hx gt).not_gt
    have hkj : k ≤ j := le_of_not_gt fun lt => not_lt_of_ge hi (hv.rows_strict _ _ _ _ hy hz lt)
    refine ⟨z,slice_mem.mpr ⟨k-1,by omega,by omega,?_⟩,Prod.ext he hl'⟩
    rw [List.getElem?_tail,Array.getElem?_toList,Nat.sub_add_cancel (by omega)]
    exact hz

end
end WyPto.Chain.Subdivision
