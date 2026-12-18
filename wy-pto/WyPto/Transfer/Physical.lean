import WyPto.Transfer.Anchor
import WyPto.Transfer.High
import OmegaY.Expansion.ActualAllRootParents

/-! Canonical prefixes and the suffix above the moving part of the boundary. -/
namespace WyPto.Chain.Subdivision
open OmegaY OmegaY.Canonical OmegaY.Expansion OmegaY.Geometry
noncomputable section
variable {A B C D : Mountain} {p i j : Nat} {a : Column} {x y : Cell} {r s : Ref} {v : List Nat}
open WyPto.Cmp WyPto.Mountain
variable {f : List Nat} {l n m : Nat} {t : Preparation f l} {hl : 1 < l}

theorem splice_build (t : Preparation f l) (hl : 1 < l) (hm : 0 < m) :
    ∃ v, build v = .ok (t.spliceMountain hl m) := by
  obtain ⟨v,N,h,_,_,b,_⟩ := expand_total_canonical (build_success_legal t.initial_build) m
  rw [t.expandDiagram_eq_spliceMountain hl hm] at h
  exact ⟨v,by rwa [Except.ok.inj h]⟩

theorem physical_prefix (t : Preparation f l) (hl : 1 < l) (h : n < m) :
    PreservesColumns (t.physicalBlock hl n) (t.spliceMountain hl m) := by
  intro j hj
  have lt : j < (t.spliceMountain hl m).size := by
    rw [t.physicalBlock_size,Splice.blockWidth] at hj
    rw [t.spliceMountain_size,Splice.blockWidth]
    have ht := Nat.mul_lt_mul_of_pos_right h (Nat.sub_pos_of_lt t.root_before_last)
    omega
  exact ((PreservesColumns.pop_prefix (t.physicalBlock hl m) j lt).symm.trans
    (preserved_until t hl h.le j hj))

theorem physical_build (t : Preparation f l) (hl : 1 < l) (n : Nat) :
    ∃ v, build v = .ok (t.physicalBlock hl n) := by
  obtain ⟨v,b⟩ := splice_build t hl (Nat.succ_pos n)
  let k := (t.physicalBlock hl n).size
  have hk : k ≤ v.length := by
    have : k ≤ (t.spliceMountain hl (n+1)).size := by
      rw [t.spliceMountain_size,Splice.blockWidth,Nat.succ_mul]
      unfold k
      rw [t.physicalBlock_size,Splice.blockWidth]
      have := t.root_before_last
      omega
    rwa [build_size b] at this
  obtain ⟨a,ha,_⟩ := build_total (Dynamics.legal_take (build_success_legal b) k)
  have eq : a = t.physicalBlock hl n := by
    apply Array.ext_getElem?
    intro i
    have hs : a.size = k := by rw [build_size ha,List.length_take,min_eq_left hk]
    by_cases hi : i < k
    · have hcol := build_common_prefix (front:=v.take k) (leftTail:=[]) (rightTail:=v.drop k)
        (by simpa using ha : build _ = .ok a) (by simpa using b : build _ = .ok (t.spliceMountain hl (n+1)))
        (show i < (v.take k).length by simpa [min_eq_left hk] using hi)
      exact hcol.trans (physical_prefix t hl (Nat.lt_succ_self n) i hi)
    · rw [Array.getElem?_eq_none (by omega),Array.getElem?_eq_none (not_lt.mp hi)]
  exact ⟨_,eq ▸ ha⟩

theorem root_cols (t : Preparation f l) (hl : 1 < l) :
    col t.reduced t.root.column = col t.initial t.root.column := by
  simp only [col,initial_eq_reduced_of_lt t hl t.root_before_last]

theorem root_high (hl : 1 < l) (hi : i < (col t.reduced t.root.column).size) :
    t.root.index < i ↔ t.lastTop.row ≤ row t.reduced t.root.column i := by
  constructor
  · intro h
    have hp : t.root.column < t.reduced.size := by rw [t.reduced_size_eq]; have := t.root_before_last; omega
    rw [← node_height hp hi]
    exact t.root_node_after_badRoot_is_high hl rfl h
  · intro h
    by_contra! hn
    obtain ⟨x,hx⟩ := read_exists hi
    rw [row_of_read hx] at h
    unfold read at hx
    rw [root_cols t hl] at hx
    exact not_lt_of_ge h ((t.root_prefix_row_le (col_read (by
      rw [build_size t.initial_build]; simp; have := t.root_before_last; omega)) hx hn).trans_lt
        (t.root_row_lt_top hl))

def edgeCodes (xs : List Cell) := xs.map fun x => (x.row,parentNumber id (RL x))

theorem high_boundary (t : Preparation f l) (hl : 1 < l) (n : Nat) :
    let A := t.physicalBlock hl n
    edgeCodes (highPart t.lastTop.row (col A (A.size-1))) =
      edgeCodes (highPart t.lastTop.row (col t.reduced t.root.column)) := by
  intro M
  have hr := t.root_before_last
  have hx : t.root.column < t.initial.size := by simp [build_size t.initial_build]; omega
  rw [root_cols t hl]
  cases n with
  | zero =>
    dsimp only [M]
    rw [t.physicalBlock_zero,t.reduced_size_eq,Nat.add_sub_cancel]
    obtain ⟨a,ha,hh⟩ := high_source hl (col_read (p:=f.length) (by rw [t.reduced_size_eq]; omega)) le_rfl
    rw [if_pos rfl] at ha
    rw [hh,col_eq ha]
  | succ n =>
    have he : M.size-1 = f.length + (n+1)*(f.length-t.root.column) := by
      simp [M,t.physicalBlock_size,Splice.blockWidth]
    have he' : f.length < M.size-1 := by rw [he,Nat.succ_mul]; omega
    have hs : M.size-1 < M.size := by omega
    have hc := (physical_prefix t hl (Nat.lt_succ_self (n+1)) _ hs).trans (col_read hs)
    obtain ⟨d,a,ha,er,ec⟩ := high_copy hl he' hc
    have hshift := align_shifts d.right d.upper hr le_rfl (d.dest.trans he) d.block
      ⟨n+1,Nat.succ_pos n,rfl⟩
    have hj : d.j = f.length := by have := d.dest; omega
    rw [if_pos hj] at ha
    rw [col_eq ha]
    have e : codesOf (shiftParent t.root.column d.shift) (highPart t.lastTop.row a) =
        codesOf id (highPart t.lastTop.row a) := by
      rw [codesOf,codesOf]
      apply List.map_congr_left
      intro z hz
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp (List.mem_filter.mp hx).1
      rw [Array.getElem?_toList] at hi
      unfold parentNumber RL
      cases h : x.left with
      | none => rfl
      | some r =>
        have ht := ((ColumnCopyData.column_valid_of t.initial_valid ha).stored_valid _ _ _ hi h).1
        simp [shiftParent,not_le.mpr ht]
    rw [e] at ec
    have pair (xs : List Cell) : edgeCodes xs = (xs.map Cell.row).zip (codesOf id xs) := by
      rw [codesOf,List.map_map,List.zip_map']
      rfl
    rw [pair,pair,er,ec]

end
end WyPto.Chain.Subdivision
