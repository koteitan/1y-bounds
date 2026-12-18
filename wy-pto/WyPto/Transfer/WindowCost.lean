import WyPto.Transfer.Recorded

/-!
# A boundary witness for the excess in a weak fill window

Any boundary row below the target gives an upper bound on its excess
over the actual floor. This lets the item induction use the base of a
slot without carrying the floor along the path.
-/

namespace WyPto.Mountain
open OmegaY OmegaY.Row

theorem exc_antitone_left {a b y : Row} (ha : a ≤ b) (hb : b ≤ y) :
    exc b y ≤ exc a y := by
  rcases hb.eq_or_lt with rfl | hb
  · simp
  have hp := jump_pos_of_lt hb
  have hq := jump_pos_of_lt (ha.trans_lt hb)
  obtain ⟨h₁,h₂⟩ := jump_le_between ha hb.le (le_refl _)
  let i := jump a y - 1
  let j := jump b y - 1
  have hi : jump a y = i+1 := by unfold i; omega
  have hj : jump b y = j+1 := by unfold j; omega
  rw [exc_eq_of_jump hi, exc_eq_of_jump hj]
  rcases Nat.eq_or_lt_of_le (show j ≤ i by omega) with he | he
  · rw [he]
    have := coeff_le_of_le_of_jump_le (i := i) ha (by omega)
    omega
  · have hs : ∑ k ∈ Finset.range (j+1), y.coeff k ≤ ∑ k ∈ Finset.range i, y.coeff k :=
      Finset.sum_le_sum_of_subset (Finset.range_mono he)
    rw [Finset.sum_range_succ] at hs
    omega

end WyPto.Mountain

namespace WyPto.Cmp
open OmegaY OmegaY.Canonical OmegaY.Official OmegaY.Official.Recon
open WyPto.Mountain (exc exc_antitone_left CandWindow col_bracket)
open OmegaY.Expansion (Preparation ActualRootInterval)

/-- A row of the boundary from which the target costs at most g steps. -/
def Cost (ctx : Context) (T : Row) (g : Nat) : Prop :=
  ∃ u ∈ realNodes ctx.result ctx.boundary, u.2.row ≤ stored T ∧ exc u.2.row (stored T) ≤ g

variable {f : List Nat} {l d i g : Nat} {p : Preparation f l} {ctx : Context}
  {C T : Row} {start : Mountain} {refs : List Ref} {P : Row → Prop}

theorem window_of_cost (h : WeakContext p ctx)
    (a : ActualRootInterval p start ctx.result refs i (stored C))
    (ha : a.reference.column = ctx.boundary)
    (hw : CandWindow ctx.result ctx.boundary P (stored C) a.target.row g)
    (hC : ∃ q ∈ realNodes ctx.result ctx.boundary, official q.2.row = C)
    (hlo : C < T) (hhi : stored T ≤ a.target.row) (he : Cost ctx T g) :
    P (stored T) := by
  obtain ⟨q,hq,hqC⟩ := hC
  have heq : q.2.row = stored C := by
    rw [← hqC, Classification.stored_official (realNodes_row_one_le h.valid hq)]
  obtain ⟨b,k,hb,hk,_⟩ := mem_realNodes_iff.mp hq
  obtain ⟨b',hb',hi⟩ := cellAt_ok_iff.mp a.target_ambient_read
  rw [ha] at hb'
  cases Option.some.inj (hb'.symm.trans hb)
  have cv := WyPto.Mountain.ColumnCopyData.column_valid_of h.valid hb
  have hlt := stored_strictMono hlo
  have hklt : k+1 < a.reference.index := by
    by_contra! hle
    rcases hle.eq_or_lt with h' | h'
    · rw [h'] at hi
      rw [Option.some.inj (hi.symm.trans hk),heq] at hhi
      exact (not_le.mpr hlt) hhi
    · have := cv.rows_strict _ _ _ _ hi hk h'
      rw [heq] at this
      exact (not_le.mpr hlt) (hhi.trans this.le)
  have hread : b[k+1+(a.reference.index-(k+1))]? = some a.target := by
    rw [Nat.add_sub_of_le hklt.le]; exact hi
  rcases hhi.eq_or_lt with ht | ht
  · obtain ⟨r,hr,hr',hrc,hrt⟩ := WyPto.Mountain.exists_bracket
      (fun n => (b[n]?.getD phantom).row) (k+1) a.reference.index hklt.le
      (γ := stored T) (by simpa [hk,heq] using hlt) (by simp [hi,ht])
    have hs := (Array.getElem?_eq_some_iff.mp hi).1
    have h1 := Array.getElem?_eq_getElem (show r < b.size by omega)
    have h2 := Array.getElem?_eq_getElem (show r+1 < b.size by omega)
    simp only [h1,h2,Option.getD_some] at hrc hrt
    have hri : r+1 = a.reference.index := by
      by_contra hh
      have := cv.rows_strict _ _ _ _ h2 hi (by omega)
      exact (not_lt.mpr (ht ▸ hrt)) this
    have hmin : stored C ≤ b[r].row := by
      rw [← heq]
      rcases hr.eq_or_lt with hr | hr
      · subst r; rw [(Array.getElem?_eq_some_iff.mp hk).2]
      · exact (cv.rows_strict _ _ _ _ hk h1 hr).le
    rw [ht]
    exact (hw b r _ _ hb h1 (hri.symm ▸ hi) (hrc.trans_eq ht) hmin le_rfl).2
  obtain ⟨r,u,v,hu,hv,huT,hTv,hqu,hva⟩ := col_bracket cv.rows_strict hk
    (heq.trans_lt hlt).le _ _ hread ht
  refine ((hw b r u v hb hu hv (huT.trans_lt hTv) (heq.symm.trans_le hqu) hva).1
    _ huT hTv).mpr ?_
  obtain ⟨z,hz,hzT,hcost⟩ := he
  obtain ⟨b',j,hb',hj,_⟩ := mem_realNodes_iff.mp hz
  cases Option.some.inj (hb'.symm.trans hb)
  have hzu : z.2.row ≤ u.row := by
    rcases lt_trichotomy (j+1) r with hlt | h' | hgt
    · exact (cv.rows_strict _ _ _ _ hj hu hlt).le
    · rw [h'] at hj; rw [Option.some.inj (hj.symm.trans hu)]
    · have hle : v.row ≤ z.2.row := by
        rcases Nat.eq_or_lt_of_le hgt with h' | h'
        · rw [show r+1 = j+1 from h'] at hv; rw [Option.some.inj (hv.symm.trans hj)]
        · exact (cv.rows_strict _ _ _ _ hv hj h').le
      exact False.elim (not_le.mpr hTv (hle.trans hzT))
  exact (exc_antitone_left hzu huT).trans hcost
end WyPto.Cmp
