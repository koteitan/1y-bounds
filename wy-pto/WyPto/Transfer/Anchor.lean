import WyPto.Transfer.Landing

/-!
# Matching a boundary to its root

A root row and its literal occurrence on a later boundary have a
common path below that row, or the same stored left reference.
Both descriptions are preserved by an intervening copy.
-/
namespace WyPto.Chain.Subdivision
open OmegaY OmegaY.Canonical OmegaY.Expansion OmegaY.Geometry
noncomputable section
variable {A B C D : Mountain} {p i j : Nat} {a : Column} {x y : Cell} {r s : Ref} {v : List Nat}

variable {q k lim root : Nat} {w : List Nat}

/-- Relation on the two upper nodes. -/
def Related (A : Mountain) (p i q j : Nat) : Prop :=
  i = 0 ∧ j = 0 ∨ i = 1 ∧ j = 1 ∨
    0 < i ∧ 0 < j ∧
      (RawRefPath A ⟨q,j-1⟩ ⟨p,i-1⟩ ∨
        ∃ x y s, read A p i = some x ∧ read A q j = some y ∧
          x.left = some s ∧ y.left = some s)

theorem Related.refl (A : Mountain) (p i : Nat) : Related A p i p i := by
  rcases Nat.eq_zero_or_pos i with rfl|h
  · exact .inl ⟨rfl,rfl⟩
  exact .inr (.inr ⟨h,h,.inl (.refl _)⟩)

namespace Map
variable {F G H K : Map}

theorem Shape.zero_image (h : F.Shape A B p) (hb : MountainValid B) (hp : F.dest p < B.size) :
    F.image B p 0 = 0 := by
  unfold image
  rw [h.zero]
  exact row_of_read (x:=phantom) (A:=B) (p:=F.dest p) (col_valid hb hp).phantom

theorem Region.bottom (h : F.Region A B root lim) (ha : build v = .ok A) (hb : build w = .ok B)
    (hl : p < lim) (hp : p < A.size) : F.image B p 1 = 1 := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    have cv := col_valid (build_valid_of_success ha) hp
    obtain ⟨x,hx⟩ := read_exists (show 1 < (col A p).size from cv.size_ge_two)
    have h1 : x.row = 1 := cv.bottom_row x hx
    rcases le_or_gt p root with le|gt
    · rw [h.literal p le hl 1 cv.size_ge_two,row_of_read hx,h1]
    obtain ⟨m,hm,he⟩ := build_bottom_legs ha p hp
    have hm' : read A p 1 = some m := by simpa [read,col,Array.getElem?_eq_getElem hp] using hm
    cases Option.some.inj (hm'.symm.trans hx)
    rw [if_neg (show p ≠ 0 by omega)] at he
    have lt : p-1 < p := by omega
    have cv' := col_valid (build_valid_of_success ha) (lt.trans hp)
    obtain ⟨y,hy⟩ := read_exists (show 1 < (col A (p-1)).size from cv'.size_ge_two)
    have h2 : row A (p-1) 1 = 1 := (row_of_read hy).trans (cv'.bottom_row _ hy)
    have hs := (h.shape _ (lt.trans hl)).upper hb (i:=0) cv'.size_ge_two
    rw [h.land ha hb hl (i:=0) hx he,h1,← h2,← hs,h2]
    exact ih _ lt (lt.trans hl) (lt.trans hp)

theorem Region.related (h : F.Region A B root lim) (ha : build v = .ok A) (hb : build w = .ok B)
    (hp : p < lim) (hq : q < lim) (hi : i < (col A p).size) (hj : j < (col A q).size)
    (he : row A p i = row A q j) (hr : Related A p i q j) :
    F.image B p i = F.image B q j := by
  have bv := build_valid_of_success hb
  rcases hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨li,lj,ht⟩
  · rw [(h.shape p hp).zero_image bv (h.bounded _ hp),
      (h.shape q hq).zero_image bv (h.bounded _ hq)]
  · rw [h.bottom ha hb hp (read_column (read_exists hi).choose_spec),
      h.bottom ha hb hq (read_column (read_exists hj).choose_spec)]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero li.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero lj.ne'
  rcases ht with path|⟨x,y,s,hx,hy,l,r⟩
  · exact ((h.along ha hb path hq hi).2.2 he.symm).symm
  · rw [h.land ha hb hp hx l,h.land ha hb hq hy r,← row_of_read hx,← row_of_read hy,he]

/-- A subdivision of the root into the boundary column. -/
structure Anchor (F : Map) (A B : Mountain) (p : Nat) : Prop where
  shape : F.Shape A B p
  same : ∀ i, i < (col A p).size → F.image B p i = row A p i
  ties : ∀ i, i < (col A p).size → Related B p i (F.dest p) (F.pos p i)
  base : col A p = col B p

theorem Anchor.transfer (t : F.Anchor A B p) (g : G.Region B C root lim)
    (hb : build v = .ok B) (hc : build w = .ok C) (hp : p < lim) (hq : F.dest p < lim)
    (hi : i < (col A p).size) :
    (G.comp F).image C p i = G.image C p i := by
  apply Eq.symm
  apply g.related hb hc hp hq (t.base ▸ hi) (t.shape.bound hi) _ (t.ties _ hi)
  change row B p i = F.image B p i
  rw [t.same _ hi]
  simp [row,t.base]

end Map
end
end WyPto.Chain.Subdivision
