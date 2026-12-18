import WyPto.Transfer.Vertical

/-!
# Transport of a common upper row

Along a parent path the upper rows can only increase. If the first
and last coincide, each step has that same upper row. At a copied
step its new row is determined by the last image of its parent.
-/
namespace WyPto.Chain.Subdivision
open OmegaY OmegaY.Canonical OmegaY.Expansion OmegaY.Geometry
noncomputable section
variable {A B C D : Mountain} {p i j : Nat} {a : Column} {x y : Cell} {r s : Ref} {v : List Nat}

namespace Map
variable {F : Map} {w : List Nat}

def image (F : Map) (B : Mountain) (p i : Nat) := row B (F.dest p) (F.pos p i)
def endpoint (F : Map) (B : Mountain) (s : Ref) :=
  row B (F.dest s.column) (F.last s.column s.index)

theorem Copy.land (h : F.Copy A B p) (hb : build w = .ok B)
    (hp : 0 < F.dest p) (hy : read A p (i+1) = some y) (he : y.left = some s) :
    F.image B p (i+1) = Row.bump (F.endpoint B s) (degree y.row) := by
  have hi := read_lt hy
  have ht := h.take hi
  have hz := tag_at hy
  obtain ⟨hi',hz'⟩ := List.getElem?_eq_some_iff.mp hz
  rw [List.take_succ_eq_append_getElem hi',hz',List.flatMap_append] at ht
  let q : Edge := (⟨F.dest s.column,F.last s.column s.index⟩,degree y.row)
  obtain ⟨ys,hys⟩ : ∃ ys, (edges (col B (F.dest p))).take (F.pos p (i+1)) = ys ++ [q] := by
    rw [ht]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,send,tag,he,Option.getD_some,← List.append_assoc]
    exact ⟨_,rfl⟩
  have len : ys.length+1 = F.pos p (i+1) := by
    have e := congrArg List.length hys
    rw [List.length_append,List.length_singleton] at e
    rw [List.length_take, min_eq_left _] at e
    · exact e.symm
    simp only [edges,List.length_map,List.length_tail,Array.length_toList]
    have := h.shape.bound hi
    omega
  have he' := congrArg (fun xs => xs[ys.length]?) hys
  change (List.take _ _)[_]? = (_ ++ _)[_]? at he'
  rw [List.getElem?_take_of_lt (by omega),List.getElem?_append_right le_rfl,
    Nat.sub_self,List.getElem?_cons_zero] at he'
  unfold image
  rw [← len]
  exact tag_back hb hp he'

theorem Shape.upper (h : F.Shape A B p) (hb : build w = .ok B)
    (hi : i+1 < (col A p).size) :
    F.image B p (i+1) = Row.bump (F.endpoint B ⟨p,i⟩) (degree (row A p (i+1))) := by
  have he := h.last_succ (Nat.lt_of_succ_lt hi)
  have eq := row_step hb (he.trans_lt (h.bound hi))
  rw [he,h.deg i hi] at eq
  exact eq

/-- Columns up to and including the root retain their literal rows.
Strictly earlier columns are fixed, including their indices. -/
structure Region (F : Map) (A B : Mountain) (root lim : Nat) : Prop where
  shape : ∀ p, p < lim → F.Shape A B p
  positive : ∀ p, root < p → p < lim → 0 < F.dest p
  literal : ∀ p, p ≤ root → p < lim → ∀ i, i < (col A p).size →
    F.image B p i = row A p i
  fixed : ∀ p, p < root → p < lim → ∀ i, i < (col A p).size →
    F.endpoint B ⟨p,i⟩ = row A p i
  copies : ∀ p, root < p → p < lim → F.Copy A B p
  bounded : ∀ p, p < lim → F.dest p < B.size

variable {root lim : Nat}

theorem Region.land (h : F.Region A B root lim) (ha : build v = .ok A) (hb : build w = .ok B)
    (hl : p < lim) (hy : read A p (i+1) = some y) (he : y.left = some s) :
    F.image B p (i+1) = Row.bump (F.endpoint B s) (degree y.row) := by
  rcases le_or_gt p root with hle | hgt
  · obtain ⟨lt,z,hz,_⟩ := (col_valid (build_valid_of_success ha)
      (read_column hy)).stored_valid _ _ _ hy he
    have hf := h.fixed _ (lt.trans_le hle) (lt.trans hl) _ (read_lt (read_of_cell hz))
    rw [h.literal _ hle hl _ (read_lt hy), row_parent ha hy he]
    exact congrArg (fun t => Row.bump t (degree y.row)) hf.symm
  exact (h.copies _ hgt hl).land hb (h.positive _ hgt hl) hy he

theorem Region.along (h : F.Region A B root lim) (ha : build v = .ok A) (hb : build w = .ok B)
    (path : RawRefPath A r s) (hl : r.column < lim) (hs : s.index+1 < (col A s.column).size) :
    r.index+1 < (col A r.column).size ∧
    row A r.column (r.index+1) ≤ row A s.column (s.index+1) ∧
    (row A r.column (r.index+1) = row A s.column (s.index+1) →
      F.image B r.column (r.index+1) = F.image B s.column (s.index+1)) := by
  induction path with
  | refl => exact ⟨hs,le_rfl,fun _ => rfl⟩
  | @cons r m s e _ ih =>
    obtain ⟨lt,_,le⟩ := raw_law ha e
    obtain ⟨hi,hle,eq⟩ := ih (lt.trans hl) hs
    obtain ⟨x,y,z,_,hy,he,_⟩ := e
    have hr : read A r.column (r.index+1) = some y := read_of_cell hy
    refine ⟨read_lt hr,(le hi).trans hle,fun heq => ?_⟩
    have hh := le_antisymm hle (heq.ge.trans (le hi))
    rw [← eq hh, h.land ha hb hl hr he, (h.shape _ (lt.trans hl)).upper hb hi,
        hh,← heq,row_of_read hr]

end Map
end
end WyPto.Chain.Subdivision
