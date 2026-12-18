import WyPto.Transfer.Subdivision

/-!
# Comparing the composite subdivisions

For a column other than a root the positions of the physical
images are the lengths of the substituted prefixes. Agreement at
the parents implies agreement at each such position.
-/

namespace WyPto.Chain.Subdivision
open OmegaY OmegaY.Canonical
noncomputable section

variable {A B C D : Mountain} {p i : Nat} {a : Column}

theorem col_eq (h : A[p]? = some a) : col A p = a := by simp [col,h]

theorem col_read (h : p < A.size) : A[p]? = some (col A p) := by
  simp [col,Array.getElem?_eq_getElem h]

theorem col_valid (hv : MountainValid A) (h : p < A.size) : ColumnValid A p (col A p) :=
  WyPto.Mountain.ColumnCopyData.column_valid_of hv (col_read h)

theorem row_read {x : Cell} (hc : A[p]? = some a) (hx : a[i]? = some x) :
    row A p i = x.row := by simp [row,col_eq hc,hx]

theorem edge_mem (hv : MountainValid A) (hp : 0 < p) (hs : p < A.size)
    {e : Edge} (he : e ∈ edges (col A p)) :
    e.1.column < p ∧ e.1.index < (col A e.1.column).size := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hx
  have hr : (col A p)[i+1]? = some x := by
    simpa using (List.getElem?_eq_some_iff.mpr ⟨hi,he⟩ :
      (col A p).toList.tail[i]? = some x)
  have v := col_valid hv hs
  obtain ⟨r,hr'⟩ := v.stored_exists _ _ hr (Nat.succ_pos _) hp
  obtain ⟨lt,y,hy,_⟩ := v.stored_valid _ _ _ hr hr'
  obtain ⟨c,hc,h⟩ := cellAt_ok_iff.mp hy
  simpa [tag,hr', col_eq hc] using And.intro lt (Array.getElem?_eq_some_iff.mp h).1

namespace Map

/-- The full edge list and the starting positions of all node images. -/
structure Copy (F : Map) (A B : Mountain) (p : Nat) : Prop where
  shape : F.Shape A B p
  output : edges (col B (F.dest p)) = (edges (col A p)).flatMap (F.send B)
  start : ∀ i, i < (col A p).size →
    F.pos p i = (((edges (col A p)).take i).flatMap (F.send B)).length

variable {F G H K : Map}

theorem Copy.take (h : F.Copy A B p) (hi : i < (col A p).size) :
    (edges (col B (F.dest p))).take (F.pos p i) =
      ((edges (col A p)).take i).flatMap (F.send B) := by
  rw [h.output,h.start _ hi]
  conv => lhs; arg 2; arg 2; rw [← List.take_append_drop i (edges (col A p))]
  rw [List.flatMap_append,List.take_left]

theorem Copy.start_comp (h : F.Copy A B p) (k : G.Copy B C (F.dest p))
    (hi : i < (col A p).size) :
    (G.comp F).pos p i =
      ((((edges (col A p)).take i).flatMap (F.send B)).flatMap (G.send C)).length := by
  simp only [comp, Function.comp_apply, k.start _ (h.shape.bound hi),h.take hi]

def Agree (F H : Map) (A : Mountain) (p : Nat) : Prop :=
  F.dest p = H.dest p ∧ ∀ i, i ≤ (col A p).size → F.pos p i = H.pos p i

theorem Agree.send_eq (h : F.Agree H A p) (hi : i < (col A p).size) (d : Nat) :
    F.send C (⟨p,i⟩,d) = H.send C (⟨p,i⟩,d) := by
  simp only [send,last,h.1,h.2 i hi.le,h.2 (i+1) hi]

structure Side (F G : Map) (A B C : Mountain) (p : Nat) : Prop where
  first : F.Shape A B p
  second : G.Shape B C (F.dest p)

theorem Side.end_eq (h : Side F G A B C p) :
    (G.comp F).pos p (col A p).size = (col C ((G.comp F).dest p)).size := by
  simpa only [comp, Function.comp_apply,h.first.end_eq] using
    (show G.pos (F.dest p) (F.pos p (col A p).size) = (col C (G.dest (F.dest p))).size
      by rw [h.first.end_eq,h.second.end_eq])

structure Square (F G H K : Map) (A B C D : Mountain) (p : Nat) : Prop where
  left : Side F G A B C p
  right : Side H K A D C p
  eq : (G.comp F).Agree (K.comp H) A p

theorem commute (hv : MountainValid A) (hp : 0 < p) (hs : p < A.size)
    (h : ∀ x, x < p → Square F G H K A B C D x)
    {xs : List Edge} (hx : ∀ e ∈ xs, e ∈ edges (col A p)) :
    (xs.flatMap (F.send B)).flatMap (G.send C) =
      (xs.flatMap (H.send D)).flatMap (K.send C) := by
  rw [List.flatMap_assoc,List.flatMap_assoc]
  apply List.flatMap_congr
  rintro ⟨⟨x,j⟩,d⟩ he
  obtain ⟨hl,hj⟩ := edge_mem hv hp hs (hx _ he)
  have t := h x hl
  exact (send_comp t.left.first t.left.second hj d).trans
    ((t.eq.send_eq hj d).trans (send_comp t.right.first t.right.second hj d).symm)

theorem square_of_copy (hv : MountainValid A) (hp : 0 < p) (hs : p < A.size)
    (h : ∀ x, x < p → Square F G H K A B C D x)
    (hf : F.Copy A B p) (hg : G.Copy B C (F.dest p))
    (hh : H.Copy A D p) (hk : K.Copy D C (H.dest p))
    (hd : (G.comp F).dest p = (K.comp H).dest p) :
    Square F G H K A B C D p := by
  have l : Side F G A B C p := ⟨hf.shape,hg.shape⟩
  have r : Side H K A D C p := ⟨hh.shape,hk.shape⟩
  refine ⟨l,r,hd,?_⟩
  intro i hi
  rcases hi.eq_or_lt with rfl | hlt
  · rw [l.end_eq,r.end_eq,hd]
  rw [hf.start_comp hg hlt,hh.start_comp hk hlt]
  exact congrArg List.length (commute hv hp hs h fun _ he => List.mem_of_mem_take he)

end Map
end
end WyPto.Chain.Subdivision

#print axioms WyPto.Chain.Subdivision.Map.square_of_copy
