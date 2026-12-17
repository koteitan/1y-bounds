import WyPto.Mountain.GapRows

/-!
# Matching the rows between two windows (notes/41-lean.md §6, `HypCand` step 7, (R6))

Between the window `[η, κ]` of a marker of `W(s)` (`κ = κ^W(η)`) and the next marker `η'`,
the rows of `s` are `{γ : exc κ γ ≤ g}` ((G) for `s`), and the rows of `W(s)` are the lifts
`lift η κ r` of the source rows `r ∈ (η, η')` ((R6)), which are `{r : exc η r ≤ g}` ((G) for the
first block). The lift preserves the excess (`exc_lift`) and is inverted by lifting back
(`lift_lift`), so the two sets agree (`gap_match`).
-/

namespace WyPto.Mountain

open OmegaY OmegaY.Row

/-- Lifting back from `η` to `κ` inverts lifting from `κ` to `η`. -/
theorem lift_lift {κ η γ : Row} (hr : κ ≤ γ) : lift η κ (lift κ η γ) = γ := by
  rcases eq_or_lt_of_le hr with rfl | hlt
  · simp
  have hJ : jump η (lift κ η γ) = jump κ γ := by
    have := jump_lift (t := η) (le_refl κ) hr
    rwa [lift_at_root] at this
  have hlast : coeff κ (jump κ γ - 1) < coeff γ (jump κ γ - 1) := lexLt_iff_last.mp hlt
  have hr' : η ≤ lift κ η γ := lift_ge_target _ _ _
  ext i
  rw [coeff_lift hr', hJ, coeff_lift hr]
  by_cases h1 : jump κ γ ≤ i
  · simp only [h1, if_true]
    exact jump_le_iff.mp (le_refl _) i h1
  · by_cases h2 : jump κ γ = i + 1
    · simp only [h2, show ¬ (i + 1 ≤ i) from by omega, if_false, if_true]
      have hl : coeff κ i < coeff γ i := by
        have := hlast
        rwa [show jump κ γ - 1 = i by omega] at this
      omega
    · simp only [h1, h2, if_false]

/-- **The rows between two windows agree.** -/
theorem gap_match {η κ η' : Row} {g : Nat} (hηκ : η ≤ κ) (PS PW Q : Row → Prop)
    (hS : ∀ γ, κ ≤ γ → γ < η' → (PS γ ↔ exc κ γ ≤ g))
    (hW : ∀ γ, κ < γ → γ < η' → (PW γ ↔ ∃ r, Q r ∧ η < r ∧ r < η' ∧ γ = lift η κ r))
    (hQ : ∀ r, η ≤ r → r < η' → (Q r ↔ exc η r ≤ g)) :
    ∀ γ, κ < γ → γ < η' → (PS γ ↔ PW γ) := by
  intro γ h1 h2
  rw [hS γ (le_of_lt h1) h2, hW γ h1 h2]
  constructor
  · intro hexc
    have hrη : η < lift κ η γ := by
      have := lift_strictMono (t := η) (le_refl κ) h1
      rwa [lift_at_root] at this
    have hrle : lift κ η γ ≤ γ := by
      have := add_monotone (gap κ γ) hηκ
      simp only at this
      rw [add_gap (le_of_lt h1)] at this
      exact this
    refine ⟨lift κ η γ, ?_, hrη, lt_of_le_of_lt hrle h2, (lift_lift (le_of_lt h1)).symm⟩
    exact (hQ _ (le_of_lt hrη) (lt_of_le_of_lt hrle h2)).mpr
      (by rw [exc_lift (le_of_lt h1)]; exact hexc)
  · rintro ⟨r, hQr, hr1, hr2, hγ⟩
    rw [hγ, exc_lift (le_of_lt hr1)]
    exact (hQ r (le_of_lt hr1) hr2).mp hQr

/-- Lifting twice is lifting once: `lift κ₁ κ (lift C κ₁ r) = lift C κ r`. -/
theorem lift_comp {C κ₁ κ r : Row} (hr : C ≤ r) : lift κ₁ κ (lift C κ₁ r) = lift C κ r := by
  rcases eq_or_lt_of_le hr with rfl | hlt
  · simp
  have hJ : jump κ₁ (lift C κ₁ r) = jump C r := by
    have := jump_lift (t := κ₁) (le_refl C) hr
    rwa [lift_at_root] at this
  have hr' : κ₁ ≤ lift C κ₁ r := lift_ge_target _ _ _
  ext i
  rw [coeff_lift hr', hJ, coeff_lift hr, coeff_lift hr]
  by_cases h1 : jump C r ≤ i
  · simp only [h1, if_true]
  · by_cases h2 : jump C r = i + 1
    · simp only [h2, show ¬ (i + 1 ≤ i) from by omega, if_false, if_true]
      omega
    · simp only [h1, h2, if_false]

end WyPto.Mountain

#print axioms WyPto.Mountain.lift_lift
#print axioms WyPto.Mountain.gap_match
#print axioms WyPto.Mountain.lift_comp
