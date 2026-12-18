import WyPto.Transfer.Square
import OmegaY.Canonical.BottomLegs
import OmegaY.Expansion.ActualIteratedLowBoundary

/-! Stored upper rows in terms of the step exponent and the parent. -/

namespace WyPto.Chain.Subdivision
open OmegaY OmegaY.Canonical OmegaY.Expansion OmegaY.Geometry
noncomputable section
variable {A B C D : Mountain} {p i j : Nat} {a : Column} {x y : Cell} {r s : Ref} {v : List Nat}

abbrev read (A : Mountain) (p i : Nat) := (col A p)[i]?

theorem read_of_cell (h : cellAt A r = .ok x) : read A r.column r.index = some x := by
  obtain ⟨a,ha,hx⟩ := cellAt_ok_iff.mp h
  rwa [read,col_eq ha]

theorem read_lt (h : read A p i = some x) : i < (col A p).size :=
  (Array.getElem?_eq_some_iff.mp h).1

theorem read_column (h : read A p i = some x) : p < A.size := by
  by_contra! hn
  simp [read,col,Array.getElem?_eq_none hn] at h

theorem cell_of_read (h : read A p i = some x) : cellAt A ⟨p,i⟩ = .ok x :=
  cellAt_ok_iff.mpr ⟨_,col_read (read_column h),h⟩

theorem row_of_read (h : read A p i = some x) : row A p i = x.row :=
  row_read (col_read (read_column h)) h

theorem read_exists (h : i < (col A p).size) : ∃ z, read A p i = some z :=
  ⟨_,Array.getElem?_eq_getElem h⟩

theorem row_strict (h : MountainValid A) (hi : i < j) (hj : j < (col A p).size) :
    row A p i < row A p j := by
  obtain ⟨x,hx⟩ := read_exists (hi.trans hj)
  obtain ⟨y,hy⟩ := read_exists hj
  rw [row_of_read hx,row_of_read hy]
  exact (col_valid h (read_column hx)).rows_strict _ _ _ _ hx hy hi

theorem row_inj (h : MountainValid A) (hi : i < (col A p).size) (hj : j < (col A p).size)
    (he : row A p i = row A p j) : i = j := by
  rcases lt_trichotomy i j with lt | eq | gt
  · exact absurd he (row_strict h lt hj).ne
  · exact eq
  · exact absurd he (row_strict h gt hi).ne'

theorem row_step (h : build v = .ok A) (hi : i+1 < (col A p).size) :
    row A p (i+1) = Row.bump (row A p i) (degree (row A p (i+1))) := by
  obtain ⟨x,hx⟩ := read_exists (show i < _ from Nat.lt_of_succ_lt hi)
  obtain ⟨y,hy⟩ := read_exists hi
  have he := build_column_power_steps_of_read h (col_read (read_column hx)) i x y hx hy
  rw [row_of_read hx,row_of_read hy,he,degree_bump]

def node (A : Mountain) (p i : Nat) (hp : p < A.size) (hi : i < (col A p).size) :
    (Frame.ofMountain A).Node :=
  ⟨⟨p,hp⟩,⟨i,by change i < A[p].size; simpa [col,Array.getElem?_eq_getElem hp] using hi⟩⟩

theorem node_height (hp : p < A.size) (hi : i < (col A p).size) :
    (Frame.ofMountain A).height (node A p i hp hi) = row A p i := by
  obtain ⟨x,hx⟩ := read_exists hi
  rw [row_of_read hx]
  exact congrArg Cell.row (Except.ok.inj
    ((cellAt_of_frame_node A (node A p i hp hi)).symm.trans (cell_of_read hx)))

theorem node_upper (hp : p < A.size) (hi : i+1 < (col A p).size) :
    (Frame.ofMountain A).upper (node A p i hp (Nat.lt_of_succ_lt hi)) =
      some (node A p (i+1) hp hi) := by
  have h : i+1 < (Frame.ofMountain A).length ⟨p,hp⟩ := (node A p (i+1) hp hi).2.isLt
  simp [Frame.upper,node,h]

/-- The parent is the last node below the upper row. -/
theorem raw_law (b : build v = .ok A) (h : RawRefEdge A r s) :
    s.column < r.column ∧
    row A r.column (r.index+1) = Row.B (row A r.column r.index) (row A s.column s.index) ∧
    (s.index+1 < (col A s.column).size →
      row A r.column (r.index+1) ≤ row A s.column (s.index+1)) := by
  obtain ⟨x,y,z,hx,hy,he,hz⟩ := h
  have h0 := read_of_cell hx
  have h1 : read A r.column (r.index+1) = some y := read_of_cell hy
  have h2 := read_of_cell hz
  have hp := read_column h0
  have hs := read_column h2
  have hv := build_valid_of_success b
  have lt := ((col_valid hv hp).stored_valid _ _ _ h1 he).1
  refine ⟨lt,?_⟩
  by_cases hr : r.index = 0
  · obtain ⟨m,hm,hl⟩ := build_bottom_legs b _ hp
    rw [hr] at h0 h1 ⊢
    have hm' : read A r.column 1 = some m := by
      simpa [read,col,Array.getElem?_eq_getElem hp] using hm
    cases Option.some.inj (hm'.symm.trans h1)
    rw [if_neg (show r.column ≠ 0 by omega)] at hl
    cases Option.some.inj (he.symm.trans hl)
    have hbot (q : Nat) (hq : q < A.size) : row A q 0 = 0 ∧ row A q 1 = 1 := by
      have cv := col_valid hv hq
      obtain ⟨m,hm⟩ := read_exists (show 1 < (col A q).size from cv.size_ge_two)
      exact ⟨row_of_read (x:=phantom) (A:=A) (p:=q) cv.phantom,
        (row_of_read hm).trans (cv.bottom_row _ hm)⟩
    simp only [(hbot _ hp).1,(hbot _ hp).2,(hbot _ hs).1,(hbot _ hs).2,Row.B_self,zero_bump_zero,
      le_refl,implies_true,and_self]
  · have n := build_normal_of_success b
    have hU := node_upper hp (read_lt h1)
    have hP := RawRefEdge.rawParent
      (show RawRefEdge A r s from ⟨_,_,_,hx,hy,he,hz⟩)
      (u:=node A _ _ hp (read_lt h0)) (p:=node A _ _ hs (read_lt h2)) rfl rfl
    have pos : Frame.Real (node A _ _ hp (read_lt h0)) := Nat.pos_of_ne_zero hr
    have hb := (n.raw_B pos hU hP).2
    simp only [node_height] at hb
    refine ⟨hb,fun hi => ?_⟩
    have ht := Frame.father_upper_bound_nodes n ((n.rawParent_eq_P pos).symm.trans hP)
      hU (node_upper hs hi)
    simpa only [node_height] using ht

theorem raw_of_left (b : build v = .ok A) (hy : read A p (i+1) = some y)
    (he : y.left = some s) : RawRefEdge A ⟨p,i⟩ s := by
  obtain ⟨x,hx⟩ := read_exists (show i < (col A p).size from Nat.lt_of_succ_lt (read_lt hy))
  obtain ⟨_,z,hz,_⟩ := (col_valid (build_valid_of_success b) (read_column hy)).stored_valid _ _ _ hy he
  exact ⟨x,y,z,cell_of_read hx,cell_of_read hy,he,hz⟩

theorem row_parent (b : build v = .ok A) (hy : read A p (i+1) = some y)
    (he : y.left = some s) :
    row A p (i+1) = Row.bump (row A s.column s.index) (degree y.row) := by
  have hb : row A p (i+1) = Row.B (row A p i) (row A s.column s.index) :=
    (raw_law b (raw_of_left b hy he)).2.1
  rw [← row_of_read hy,hb,B_from_right,degree_bump]

theorem tag_at (hy : read A p (i+1) = some y) : (edges (col A p))[i]? = some (tag y) := by
  simp [edges,show (col A p)[i+1]? = some y from hy]

theorem tag_back (b : build v = .ok A) (hp : 0 < p) {e : Edge}
    (he : (edges (col A p))[i]? = some e) :
    row A p (i+1) = Row.bump (row A e.1.column e.1.index) e.2 := by
  have hi := (List.getElem?_eq_some_iff.mp he).1
  simp only [edges,List.length_map,List.length_tail,Array.length_toList] at hi
  obtain ⟨y,hy⟩ := read_exists (show i+1 < (col A p).size by omega)
  obtain ⟨r,hr⟩ := (col_valid (build_valid_of_success b) (read_column hy)).stored_exists _ _ hy
    (Nat.succ_pos _) hp
  rw [tag_at hy] at he
  cases he
  simpa only [tag,hr,Option.getD_some] using row_parent b hy hr

end
end WyPto.Chain.Subdivision
