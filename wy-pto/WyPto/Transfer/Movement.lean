import WyPto.Transfer.FreshHeight
import WyPto.Mountain.Lift

/-!
# The disjoint intervals on which an image may change

All rows in the statements of this file are official rows.
-/

namespace WyPto.Cmp
open OmegaY OmegaY.Canonical OmegaY.Official OmegaY.Official.Recon
open OmegaY.Expansion (Preparation BucketMem CellAt)

variable {f : List Nat} {l d e i : Nat} {p : Preparation f l} {ctx : Context}
  {c : Column} {C K S T R : Row}

theorem lift_stored (h : C ≤ S) (hK : C ≤ K) :
    Row.lift (stored C) (stored K) (stored S) = stored (Row.lift C K S) := by
  have hs := Classification.stored_mono h
  apply Row.ext
  intro i
  cases i with
  | succ n =>
    rw [coeff_stored_pos _ (by omega),Row.coeff_lift hs,Row.coeff_lift h,
      JumpLaw.jump_stored,coeff_stored_pos _ (by omega),coeff_stored_pos _ (by omega),
      coeff_stored_pos _ (by omega)]
  | zero =>
    by_cases hj : Row.jump C S ≤ 1
    · have hf : isFinite (Row.lift C K S) = true ↔ isFinite K = true := by
        rw [isFinite_iff'',isFinite_iff'']
        exact forall_congr' fun j => forall_congr' fun hge => by
          rw [Row.coeff_lift_high h (hj.trans hge)]
      rw [Row.coeff_lift_at_or_above hs (by rwa [JumpLaw.jump_stored]),
        stored_diff hj,RowLaw.coeff_stored,RowLaw.coeff_stored,Row.coeff_lift_at_or_above h hj]
      simp only [hf]; split <;> omega
    · have nf (a : Row) (ha : S ≤ a) : isFinite a ≠ true := by
        intro hf
        have ha' := (isFinite_iff'' _).mp hf
        exact hj (Row.jump_le_iff.mpr (fun j hge => by
          rw [coeff_zero_of_le ha' (h.trans ha) _ hge,coeff_zero_of_le ha' ha _ hge]))
      rw [Row.coeff_lift_low hs (by rw [JumpLaw.jump_stored]; omega),RowLaw.coeff_stored,
        RowLaw.coeff_stored,if_neg (fun q => nf _ le_rfl q.2),
        if_neg (fun q => nf _ (Row.lift_ge_source hK h) q.2),Row.coeff_lift_low h (by omega)]

def Inside (C : Row) (e : Nat) (S : Row) : Prop := C < S ∧ Row.jump C S ≤ e

theorem Inside.iff_stored : Inside C e S ↔ stored C < stored S ∧ stored S < Row.bump (stored C) e := by
  rw [Inside]
  have hlt : stored C < stored S ↔ C < S :=
    ⟨fun h => lt_of_not_ge (fun hge => not_lt.mpr (Classification.stored_mono hge) h),
      stored_strictMono⟩
  rw [hlt]
  exact and_congr_right fun h => by
    rw [← WyPto.Mountain.band_iff_lt_bump (Classification.stored_mono h.le),JumpLaw.jump_stored]

structure Movement (p : Preparation f l) (ctx : Context) (C K : Row) (e : Nat) : Prop where
  marker : ∃ m x, BucketMem p.marked ctx.x m ∧ CellAt p.reduced m x ∧ x.row = stored C
  target : TargetRow p ctx C (stored K)
  root : stored C ∈ p.boundaries
  gap : NoBoundary p (stored C) (Row.bump (stored C) e)
  cap : Row.bump (stored C) e ∈ p.boundaries
  le : C ≤ K
  jump : Row.jump C K ≤ e

theorem Movement.unique {C' K' : Row} {e' : Nat}
    (h : Movement p ctx C K e) (g : Movement p ctx C' K' e')
    (hs : Inside C e S) (ht : Inside C' e' S) : C = C' ∧ K = K' ∧ e = e' := by
  have he : C = C' := by
    rcases lt_trichotomy C C' with lt | eq | lt
    · exact absurd (Inside.iff_stored.mp hs).2 (not_lt.mpr
        ((h.gap _ g.root (stored_strictMono lt)).trans (Inside.iff_stored.mp ht).1.le))
    · exact eq
    · exact absurd (Inside.iff_stored.mp ht).2 (not_lt.mpr
        ((g.gap _ h.root (stored_strictMono lt)).trans (Inside.iff_stored.mp hs).1.le))
  subst C'
  exact ⟨rfl,JumpLaw.stored_inj (h.target.unique g.target),
    (Row.bump_strictMono_exponent _).injective (le_antisymm
      (h.gap _ g.cap (Row.lt_bump _ _)) (g.gap _ h.cap (Row.lt_bump _ _)))⟩

theorem Movement.image (h : Movement p ctx C K e) (hs : Inside C e S) :
    Inside C e (Row.lift C K S) ∧ K < Row.lift C K S := by
  have hlt : K < Row.lift C K S := by
    simpa using Row.lift_strictMono (t := K) (le_refl C) hs.1
  exact ⟨⟨h.le.trans_lt hlt,Row.jump_le_of_lt_bump (h.le.trans hlt.le)
    (Row.lift_mem_interval h.le (Row.lt_cap_of_jump_le h.jump)
      hs.1.le (Row.lt_cap_of_jump_le hs.2)).2⟩,hlt⟩

theorem Recorded.movement (h : Recorded p ctx c) {m : Ref} {x : Cell}
    (hm : BucketMem p.marked ctx.x m) (hx : CellAt p.reduced m x)
    (he : x.row = stored C) (hk : TargetRow p ctx C (stored K)) :
    ∃ e, Movement p ctx C K e := by
  have hr := marker_boundary h.last hm hx (by rw [he]; exact Total.stored_pos C)
  have ht := (WyPto.Mountain.marker_root_row p h.last hm hx).choose_spec
  obtain ⟨_,_,_,_,_,_,hlt⟩ := ht
  obtain ⟨e,hb,hgap⟩ := root_min_power p h.last hr hlt
  have hrow := WyPto.Mountain.rowIn_of_rootRows p h.last h.rows hm hx
  obtain ⟨refs,href,hquery⟩ := hk
  obtain ⟨a,ha,hh⟩ := hrow
  obtain ⟨κ,hκ,hl,_,hmax⟩ := WyPto.Mountain.ref_of_ceiling ha
    (WyPto.Mountain.ColumnCopyData.column_valid_of h.valid ha) href
    (WyPto.Mountain.boundaries_desc p h.last) hb
    (fun b hbm hbl => le_of_not_gt (fun hlt => not_lt.mpr (hgap _ hbm hlt) hbl))
    ⟨a,ha,hh⟩ (Row.lt_bump _ _)
  obtain ⟨j,y,hy,hy'⟩ := hh
  have hle := hmax j y hy (by rw [hy']; exact Row.lt_bump _ e)
  rw [hy',he] at hle
  rw [he] at hκ hr hgap hb hl
  cases Except.ok.inj (hquery.symm.trans hκ)
  exact ⟨e,⟨m,x,hm,hx,he⟩,⟨refs,href,hquery⟩,hr,hgap,hb,
    le_of_not_gt (fun hgt => not_lt.mpr hle (stored_strictMono hgt)),
    by rw [← JumpLaw.jump_stored]; exact Row.jump_le_of_lt_bump hle hl⟩

theorem Movement.root_node (a : Movement p ctx C K e) (h : MarkerContext p ctx) :
    ∃ u ∈ realNodes ctx.source ctx.rootColumn, official u.2.row = C := by
  obtain ⟨m,x,hm,hx,he⟩ := a.marker
  obtain ⟨i,b,y,_,hb,hy,hr,_⟩ := WyPto.Mountain.marker_root_row p h.last hm hx
  rw [h.source,h.run.rootc]
  rw [← WyPto.Mountain.initial_eq_reduced_of_lt p h.last p.root_before_last] at hb
  cases i with
  | zero =>
    cases Option.some.inj (hy.symm.trans
      (WyPto.Mountain.ColumnCopyData.column_valid_of p.initial_valid hb).phantom)
    exact absurd (hr.trans he).symm (Total.stored_pos C).ne'
  | succ i =>
    refine ⟨(⟨p.root.column,i+1⟩,y),mem_realNodes_iff.mpr ⟨b,i,hb,hy,rfl⟩,?_⟩
    change official y.row = C
    rw [hr,he,JumpLaw.official_stored]

end WyPto.Cmp

#print axioms WyPto.Cmp.Recorded.movement
