import WyPto.Transfer.Retained

/-! Whether an edge receives a ladder can be read at its parent. -/
namespace WyPto.Chain.Subdivision
open OmegaY OmegaY.Canonical OmegaY.Expansion OmegaY.Geometry
noncomputable section
variable {A B C D : Mountain} {p i j : Nat} {a : Column} {x y : Cell} {r s : Ref} {v : List Nat}
open WyPto.Cmp WyPto.Mountain
variable {f : List Nat} {l n m : Nat} {t : Preparation f l} {hl : 1 < l}

def Active (A : Mountain) (r s : Ref) :=
  ∃ i, i ≤ r.index ∧ ForwardWeakPath A ⟨r.column,i⟩ s

theorem Active.le (h : Active A r s) : r.column ≤ s.column := by
  obtain ⟨_,_,hp⟩ := h
  exact hp.column_le

theorem active_root : Active A r ⟨r.column,i⟩ ↔ i ≤ r.index := by
  constructor
  · rintro ⟨j,hj,h⟩
    cases h with
    | root => exact hj
    | step hp he => exact False.elim (not_lt_of_ge hp.column_le he.column_lt)
  exact fun hi => ⟨i,hi,.root⟩

theorem active_right (h : t.root.column < p) (hi : i < (col t.reduced p).size) :
    Active t.reduced t.root ⟨p,i⟩ ↔ BucketMem t.marked p ⟨p,i⟩ := by
  obtain ⟨x,hx⟩ := read_exists hi
  rw [t.marker_iff]
  exact ⟨fun ha => ⟨rfl,h,⟨x,cellAt_ok_iff.mp (cell_of_read hx)⟩,ha⟩,fun ha => ha.2.2.2⟩

theorem via_iff (b : build v = .ok A) (hx : read A p i = some x)
    (hy : read A p (i+1) = some y) (he : y.left = some s) (r : Ref) :
    markerVia A r p x.row s = true ↔ degree y.row = 0 ∧ Active A r s := by
  have g := raw_of_left b hy he
  obtain ⟨lt,eq,_⟩ := raw_law b g
  obtain ⟨_,_,z,_,_,_,hz⟩ := g
  have hd : degree y.row = 0 ↔ z.row = x.row := by
    change row A p (i+1) = Row.B (row A p i) _ at eq
    rw [← row_of_read hy,eq,Row.B,degree_bump,Row.jump_eq_zero,
      row_of_read hx,row_of_read (read_of_cell hz),eq_comm]
  change s.column < p at lt
  simp only [markerVia,if_pos lt,lookup_ok_iff.mpr (cellAt_ok_iff.mp hz),
    Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,List.mem_range,
    weakReaches_forward_iff lt.le,hd,Active,Nat.lt_succ_iff]

namespace Stage
variable (b : Stage t hl n)
local notation "F" => Frame.ofMountain t.reduced

theorem active (hp : p < t.reduced.size) (hi : i < (col t.reduced p).size)
    (ha : Active t.reduced t.root ⟨p,i⟩) :
    b.action.image b.out p i = row t.reduced p i ∧
      referenceAt b.out b.refs (row t.reduced p i) = .ok (b.action.endpoint b.out ⟨p,i⟩) := by
  have le : t.root.column ≤ p := ha.le
  rcases le.eq_or_lt with rfl|h
  · unfold Map.image Map.endpoint
    simp only [row,b.boundary_col,b.root_pos,Map.last,b.state.referenceAt_preserved]
    exact ⟨(Border.spec hl n hi).2,Border.chosen hl n hi (active_root.mp ha) b.selected⟩
  have hm := (active_right h hi).mp ha
  refine ⟨(b.starts hp hi h).2.1 hm,?_⟩
  let o := b.occ (node _ _ _ hp hi) h
  have hg := o.read.marked_reference hm
  rw [o.state.referenceAt_preserved] at hg
  rw [b.state.referenceAt_preserved]
  unfold Map.endpoint
  rw [row_of_read (b.end_read hp hi h o),← node_height hp hi]
  exact hg

theorem inactive (hp : p < t.reduced.size) (hi : i < (col t.reduced p).size)
    (ha : ¬ Active t.reduced t.root ⟨p,i⟩) : b.action.last p i = b.action.pos p i := by
  rcases lt_trichotomy p t.root.column with lt|eq|gt
  · simp [Map.last,action,lt]
  · subst p
    rw [Map.last,b.root_pos,b.root_pos,
      Border.high_single hl n hi (lt_of_not_ge (mt active_root.mpr ha)),Nat.add_sub_cancel]
  exact (b.starts hp hi gt).2.2 (mt (active_right gt hi).mpr ha)

theorem mark_iff (h : t.root.column < p) (hx : read t.reduced p i = some x)
    (hy : read t.reduced p (i+1) = some y) (he : y.left = some s) :
    BucketMem t.marked p ⟨p,i⟩ ↔ degree y.row = 0 ∧ Active t.reduced t.root s := by
  have hv := weakLocal_of_ordered t.reduced_valid.toOrdered t.reduced_valid.left_sources
  rw [← markerVia_iff hv t.root_valid t.markers_built h (col_read (read_column hx)) hx hy he,
    via_iff t.reduced_build hx hy he]

end Stage
end
end WyPto.Chain.Subdivision
