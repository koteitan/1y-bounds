import WyPto.Transfer.CostBound

/-!
# The offset is also a lower bound on excess

If the current slot lies above the highest boundary slot, the difference
of their indices has to be paid before using any lower coefficients.
-/

namespace WyPto.Cmp
open OmegaY OmegaY.Canonical OmegaY.Official OmegaY.Official.Recon
open OmegaY.Expansion (Preparation)
open WyPto.Mountain (exc)

variable {f : List Nat} {l d : Nat} {p : Preparation f l} {ctx : Context}
    {c : Column} {a it : Item} {cs : List Item} {T r : Row}

def weight (d : Nat) (r : Row) := ∑ k ∈ Finset.range d, r.coeff k

private theorem stored_weight (d : Nat) (r : Row) :
    weight d r ≤ weight d (stored r) := by
  apply Finset.sum_le_sum
  intro i _
  rw [RowLaw.coeff_stored]
  split
  · rename_i h; rw [h.1]; omega
  · exact le_rfl

private theorem weight_mono {i j : Nat} (h : i ≤ j) (r : Row) :
    weight i r ≤ weight j r :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem weight_succ (d : Nat) (r : Row) : weight (d+1) r = weight d r + r.coeff d := by
  rw [weight,Finset.sum_range_succ]; rfl

theorem stored_diff {s : Row} (he : Row.jump s r ≤ d+1) :
    (stored r).coeff d - (stored s).coeff d = r.coeff d - s.coeff d := by
  cases d with
  | zero =>
    have hf : isFinite r = true ↔ isFinite s = true := by
      rw [isFinite_iff'', isFinite_iff'']
      exact forall_congr' fun i => forall_congr' fun hi => by
        rw [Row.jump_le_iff.mp he i hi]
    simp only [RowLaw.coeff_stored, hf]
    split <;> omega
  | succ d => rw [coeff_stored_pos _ (by omega),coeff_stored_pos _ (by omega)]

private theorem WeakContext.boundary_height (h : WeakContext p ctx)
    {u : Ref × Cell} (hu : u ∈ realNodes ctx.result ctx.boundary)
    (hi : inRegion (d+2) T (official u.2.row) = true) :
    (official u.2.row).coeff d ≤ boundaryHeight ctx (d+2) T := by
  obtain ⟨b,hb⟩ := filter_last_exists (P := fun z => inRegion (d+2) T (official z.2.row)) hu hi
  have ht : topIn ctx.result ctx.boundary (d+2) T = some b := hb
  obtain ⟨hm,hr,hmax⟩ := RowLaw.topIn_spec ht
  have hle := official_mono (realNodes_row_one_le h.valid hu)
    (realNodes_row_le h.valid hu hm (hmax u hu hi))
  rw [boundaryHeight,ht]
  exact CutPredMD.coeff_le_of_le_agree (D := d) hle fun k hk => by
    rw [RowLaw.inRegion_iff'.mp hi k (by omega),RowLaw.inRegion_iff'.mp hr k (by omega)]

theorem WeakContext.over_boundary (h : WeakContext p ctx)
    (hr : inRegion (d+2) T r = true) (hgt : boundaryHeight ctx (d+2) T < r.coeff d)
    {u : Ref × Cell} (hu : u ∈ realNodes ctx.result ctx.boundary) :
    r.coeff d - boundaryHeight ctx (d+2) T + weight d r ≤ exc u.2.row (stored r) := by
  let b := official u.2.row
  have he : stored b = u.2.row := Classification.stored_official (realNodes_row_one_le h.valid hu)
  conv => rhs; rw [← he]
  rw [exc,JumpLaw.jump_stored]
  change _ ≤ _ + weight _ _
  rcases le_or_gt (Row.jump b r) (d+1) with hl | hl
  · have hi : inRegion (d+2) T b = true := by
      apply RowLaw.inRegion_iff'.mpr
      intro i hi
      rw [Row.jump_le_iff.mp hl i hi, RowLaw.inRegion_iff'.mp hr i hi]
    have hle : b.coeff d ≤ boundaryHeight ctx (d+2) T := h.boundary_height hu hi
    have hj : Row.jump b r = d+1 := by
      by_contra hn
      have he := Row.jump_le_iff.mp (show Row.jump b r ≤ d by omega) d le_rfl
      omega
    rw [hj, Nat.add_sub_cancel,stored_diff hl]
    exact Nat.add_le_add (Nat.sub_le_sub_left hle _) (stored_weight _ _)
  · have hle := (weight_mono (show d+1 ≤ Row.jump b r-1 by omega) r).trans
      (stored_weight _ _)
    rw [weight_succ] at hle
    omega

def OffsetBound (ctx : Context) (d : Nat) (it : Item) : Prop :=
  0 < it.offset → ∀ r, inRegion d it.target r = true →
    ∀ u ∈ realNodes ctx.result ctx.boundary,
      it.offset + weight (d-1) r ≤ exc u.2.row (stored r)

private theorem offset_clean (hc : childItemsO mkOracles ctx (d+2) it = .ok cs)
    (ha : a ∈ cs) (ho : 0 < a.offset) : ∃ C, it.clean = some C ∧ a.clean = some C := by
  unfold childItemsO at hc
  simp only [bind,Except.bind,pure,Except.pure] at hc
  split at hc
  · cases Except.ok.inj hc; cases ha
  split at hc
  · cases hc
  split at hc
  · split at hc
    · cases hc
    · cases Except.ok.inj hc
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      cases ho
  split at hc
  · split at hc <;> cases Except.ok.inj hc <;>
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha <;> split_ifs at ho <;> cases ho
  · rename_i C he
    split at hc
    · cases hc
    split at hc
    · cases hc
    split at hc
    · cases hc
    cases Except.ok.inj hc
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    split_ifs at ho ⊢ <;> first | cases ho | exact ⟨C,he,rfl⟩

theorem CopySite.offset_bound (h : CopySite p ctx c)
    (hit : Reach ctx (official p.lastTop.row) d it) : OffsetBound ctx d it := by
  induction hit with
  | base hp =>
    obtain ⟨_,_,_,_,he⟩ := RowLaw.mem_lowerItems hp
    cases he
    intro ho; cases ho
  | @child d it a cs hit hc ha ih =>
    intro ho r hr u hu
    obtain ⟨C,hC,he⟩ := offset_clean hc ha ho
    obtain ⟨m,x,hn,_,hm⟩ := h.clean hit hC
    obtain ⟨g,hg⟩ := WyPto.Mountain.markerGen_of_bucket p hm
    obtain ⟨j,hj,hof,_⟩ := (h.clean_next hit hC hc ha he).2 _ _ _ hn hg
    rw [hj, RowLaw.inRegion_slot_iff] at hr
    rw [← hr.2] at hof
    rw [Nat.add_sub_cancel]
    by_cases hp : 0 < it.offset
    · have hv := ih hp r hr.1 u hu
      rw [show d+2-1 = d+1 from rfl,weight_succ] at hv
      omega
    · have hgt : boundaryHeight ctx (d+2) it.target < r.coeff d := by omega
      have := h.over_boundary hr.1 hgt hu
      omega

end WyPto.Cmp
#print axioms WyPto.Cmp.CopySite.offset_bound
