import OmegaY.Rows
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The excess of a row over a lower row (11-ss §6.1)

For rows `a ≤ b`, write `b = a + δ` (ordinal sum) and let `‖δ‖` be the sum of the Cantor normal
form coefficients of `δ`. In coefficients: with `e = jump a b - 1` the highest differing
exponent, `δ = (b_e - a_e) ω^e + Σ_{i<e} b_i ω^i`. This is `exc a b` (11-ss: `ex`).

The fill ladder of OrdinalPTO between consecutive parent rows `β < β'` consists of the rows
`bump β d`, `d < jump β β'`. These are exactly the rows `γ ∈ (β, β']` of the form `β + ω^d`,
i.e. with `exc β γ = 1` (`bump_le_iff_lt_jump`, `exc_bump`, `eq_bump_of_exc_le_one`).
-/

namespace WyPto.Mountain

open OmegaY OmegaY.Row

/-- `‖-a + b‖`, the coefficient sum of the difference of `b` over `a`. -/
def exc (a b : Row) : Nat :=
  (coeff b (jump a b - 1) - coeff a (jump a b - 1)) +
    ∑ i ∈ Finset.range (jump a b - 1), coeff b i

@[simp] theorem exc_self (a : Row) : exc a a = 0 := by
  simp [exc]

/-- Below `b`, the bumps of `a` reach `b` exactly up to the leading differing exponent. -/
theorem bump_le_iff_lt_jump {a b : Row} (hab : a < b) {d : Nat} :
    bump a d ≤ b ↔ d < jump a b := by
  constructor
  · intro h
    by_contra hn
    have heq := bump_eq_of_jump_le (a := a) (b := b) (by omega : jump a b ≤ d)
    rw [heq] at h
    exact (not_le_of_gt (lt_bump b d)) h
  · intro hd
    exact (bump_mono_exponent a (by omega : d ≤ jump a b - 1)).trans (bump_last_le hab)

theorem jump_bump (a : Row) (d : Nat) : jump a (bump a d) = d + 1 := by
  apply jump_eq_succ_of_last
  · rw [coeff_bump_at]; omega
  · intro j hj
    rw [coeff_bump_high hj]

theorem exc_bump (a : Row) (d : Nat) : exc a (bump a d) = 1 := by
  rw [exc, jump_bump, Nat.add_sub_cancel, coeff_bump_at]
  have hsum : ∑ i ∈ Finset.range d, coeff (bump a d) i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact coeff_bump_low (Finset.mem_range.mp hi)
  rw [hsum]
  omega

/-- A row above `a` with excess at most `1` over `a` is a bump of `a`. -/
theorem eq_bump_of_exc_le_one {a b : Row} (hab : a < b) (h : exc a b ≤ 1) :
    b = bump a (jump a b - 1) := by
  have hlt : coeff a (jump a b - 1) < coeff b (jump a b - 1) := lexLt_iff_last.mp hab
  have hdiff : coeff b (jump a b - 1) - coeff a (jump a b - 1) = 1 := by
    unfold exc at h
    omega
  have hsum : ∑ i ∈ Finset.range (jump a b - 1), coeff b i = 0 := by
    unfold exc at h
    omega
  have hzero : ∀ i, i < jump a b - 1 → coeff b i = 0 := by
    intro i hi
    exact (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_range.mpr hi)
  have hpos : 0 < jump a b := by
    by_contra h0
    have h0' : jump a b ≤ 0 := by omega
    have hab' : a = b := Row.ext (fun i => jump_le_iff.mp h0' i (Nat.zero_le i))
    subst hab'
    exact lt_irrefl _ hab
  apply Row.ext
  intro i
  rcases Nat.lt_trichotomy i (jump a b - 1) with hi | hi | hi
  · rw [coeff_bump_low hi, hzero i hi]
  · subst hi
    rw [coeff_bump_at]
    omega
  · rw [coeff_bump_high hi]
    exact (jump_le_iff.mp (le_refl (jump a b)) i (by omega)).symm

/-- The rows strictly between `a` and `b` with excess at most `1` over `a` are the bumps
`bump a d` with `bump a d < b`. -/
theorem exc_le_one_iff {a γ : Row} (hγ : a < γ) :
    exc a γ ≤ 1 ↔ ∃ d, γ = bump a d := by
  constructor
  · intro h
    exact ⟨_, eq_bump_of_exc_le_one hγ h⟩
  · rintro ⟨d, rfl⟩
    rw [exc_bump]

theorem exc_eq_of_jump {a b : Row} {e : Nat} (he : jump a b = e + 1) :
    exc a b = (coeff b e - coeff a e) + ∑ i ∈ Finset.range e, coeff b i := by
  rw [exc, he, Nat.add_sub_cancel]

/-- A bump raises the excess by at most one. -/
theorem exc_bump_le {c β : Row} (hcβ : c ≤ β) (d : Nat) :
    exc c (bump β d) ≤ exc c β + 1 := by
  rcases eq_or_lt_of_le hcβ with h | h
  · subst h
    rw [exc_bump]
    omega
  · have hpos : 0 < jump c β := by
      by_contra h0
      have h0' : jump c β ≤ 0 := by omega
      have : c = β := Row.ext (fun i => jump_le_iff.mp h0' i (Nat.zero_le i))
      subst this
      exact lt_irrefl _ h
    set e := jump c β - 1 with he
    have hje : jump c β = e + 1 := by omega
    have hlt : coeff c e < coeff β e := by
      have := lexLt_iff_last.mp h
      rwa [← he] at this
    have habove : ∀ i, e < i → coeff c i = coeff β i :=
      fun i hi => jump_le_iff.mp (le_refl _) i (by omega)
    rcases Nat.lt_trichotomy d e with hd | hd | hd
    · -- the leading difference stays at `e`
      have hj : jump c (bump β d) = e + 1 := by
        apply jump_eq_succ_of_last
        · rw [coeff_bump_high hd]; omega
        · intro j hj
          rw [coeff_bump_high (by omega : d < j)]
          exact habove j hj
      rw [exc_eq_of_jump hj, exc_eq_of_jump hje, coeff_bump_high hd]
      have hsum : ∑ i ∈ Finset.range e, coeff (bump β d) i ≤
          ∑ i ∈ Finset.range e, coeff β i + 1 := by
        have hpt : ∀ i ∈ Finset.range e, coeff (bump β d) i ≤
            coeff β i + (if i = d then 1 else 0) := by
          intro i _
          rw [coeff_bump]
          split_ifs <;> omega
        calc ∑ i ∈ Finset.range e, coeff (bump β d) i
            ≤ ∑ i ∈ Finset.range e, (coeff β i + (if i = d then 1 else 0)) :=
              Finset.sum_le_sum hpt
          _ = ∑ i ∈ Finset.range e, coeff β i +
                ∑ i ∈ Finset.range e, (if i = d then 1 else 0) := Finset.sum_add_distrib
          _ ≤ ∑ i ∈ Finset.range e, coeff β i + 1 := by
              rw [Finset.sum_ite_eq']
              split_ifs <;> omega
      omega
    · -- the bump is at the leading difference
      subst hd
      have hj : jump c (bump β e) = e + 1 := by
        apply jump_eq_succ_of_last
        · rw [coeff_bump_at]; omega
        · intro j hj
          rw [coeff_bump_high hj]
          exact habove j hj
      rw [exc_eq_of_jump hj, exc_eq_of_jump hje, coeff_bump_at]
      have hsum : ∑ i ∈ Finset.range e, coeff (bump β e) i = 0 :=
        Finset.sum_eq_zero (fun i hi => coeff_bump_low (Finset.mem_range.mp hi))
      rw [hsum]
      omega
    · -- the bump is above the leading difference
      have hj : jump c (bump β d) = d + 1 := by
        apply jump_eq_succ_of_last
        · rw [coeff_bump_at, habove d hd]; omega
        · intro j hj
          rw [coeff_bump_high hj]
          exact habove j (by omega)
      rw [exc_eq_of_jump hj, coeff_bump_at, habove d hd]
      have hsum : ∑ i ∈ Finset.range d, coeff (bump β d) i = 0 :=
        Finset.sum_eq_zero (fun i hi => coeff_bump_low (Finset.mem_range.mp hi))
      rw [hsum]
      omega

theorem jump_pos_of_lt {a b : Row} (h : a < b) : 0 < jump a b := by
  by_contra h0
  have h0' : jump a b ≤ 0 := by omega
  have : a = b := Row.ext (fun i => jump_le_iff.mp h0' i (Nat.zero_le i))
  subst this
  exact lt_irrefl _ h

theorem sum_range_split (f : Nat → Nat) {m E : Nat} (h : m < E) :
    ∑ i ∈ Finset.range E, f i =
      ∑ i ∈ Finset.range m, f i + f m + ∑ i ∈ Finset.Ico (m + 1) E, f i := by
  rw [← Finset.sum_range_add_sum_Ico f (by omega : m + 1 ≤ E), Finset.sum_range_succ]

/-- If the least bump `η` of `β` below `γ` is still below `γ`, it has smaller excess over any
`c ≤ β` than `γ`. -/
theorem exc_lt_of_bump_lt {c β γ : Row} (hcβ : c ≤ β) (hβγ : β < γ)
    (hη : bump β (jump β γ - 1) < γ) :
    exc c (bump β (jump β γ - 1)) < exc c γ := by
  have hpos := jump_pos_of_lt hβγ
  set m := jump β γ - 1 with hm
  have hjm : jump β γ = m + 1 := by omega
  have hβm : coeff β m < coeff γ m := by
    have := lexLt_iff_last.mp hβγ
    rwa [← hm] at this
  have hβabove : ∀ i, m < i → coeff β i = coeff γ i :=
    fun i hi => jump_le_iff.mp (le_refl _) i (by omega)
  -- the gain of `γ` over `η` at and below `m`
  have hgain : 1 ≤ (coeff γ m - (coeff β m + 1)) + ∑ i ∈ Finset.range m, coeff γ i := by
    obtain ⟨i, hi, hlt⟩ := lt_iff.mp hη
    rcases Nat.lt_trichotomy i m with him | him | him
    · have hm' := hi m him
      rw [coeff_bump_at] at hm'
      rw [coeff_bump_low him] at hlt
      have : 1 ≤ ∑ j ∈ Finset.range m, coeff γ j :=
        le_trans (by omega) (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr him))
      omega
    · subst him
      rw [coeff_bump_at] at hlt
      omega
    · rw [coeff_bump_high him, hβabove i him] at hlt
      omega
  -- the leading difference of `c` and `γ` is at or above `m`
  have hcγ : c < γ := lt_of_le_of_lt hcβ hβγ
  have hEpos := jump_pos_of_lt hcγ
  set E := jump c γ - 1 with hE
  have hjE : jump c γ = E + 1 := by omega
  have hcabove : ∀ i, E < i → coeff c i = coeff γ i :=
    fun i hi => jump_le_iff.mp (le_refl _) i (by omega)
  have hcE : coeff c E < coeff γ E := by
    have := lexLt_iff_last.mp hcγ
    rwa [← hE] at this
  have hmE : m ≤ E := by
    by_contra hn
    have hlt : β < c := by
      apply lt_iff.mpr
      refine ⟨m, fun j hj => ?_, ?_⟩
      · rw [hβabove j hj, hcabove j (by omega)]
      · rw [hcabove m (by omega)]; exact hβm
    exact not_le_of_gt hlt hcβ
  have hηabove : ∀ i, m < i → coeff (bump β m) i = coeff γ i := by
    intro i hi
    rw [coeff_bump_high hi, hβabove i hi]
  have hηlow : ∑ i ∈ Finset.range m, coeff (bump β m) i = 0 :=
    Finset.sum_eq_zero (fun i hi => coeff_bump_low (Finset.mem_range.mp hi))
  rcases eq_or_lt_of_le hmE with hEq | hlt
  · -- `E = m`
    rw [← hEq] at hcabove hcE
    have hcm : coeff c m ≤ coeff β m := by
      by_contra hn
      have hlt : β < c := by
        apply lt_iff.mpr
        refine ⟨m, fun j hj => ?_, by omega⟩
        rw [hβabove j hj, hcabove j hj]
      exact not_le_of_gt hlt hcβ
    have hj : jump c (bump β m) = m + 1 := by
      apply jump_eq_succ_of_last
      · rw [coeff_bump_at]; omega
      · intro j hj
        rw [hηabove j hj, hcabove j hj]
    rw [exc_eq_of_jump hj, hηlow, coeff_bump_at, exc_eq_of_jump (by omega : jump c γ = m + 1)]
    omega
  · -- `E > m`
    have hj : jump c (bump β m) = E + 1 := by
      apply jump_eq_succ_of_last
      · rw [hηabove E hlt]; omega
      · intro j hj
        rw [hηabove j (by omega), hcabove j hj]
    rw [exc_eq_of_jump hj, exc_eq_of_jump hjE, hηabove E hlt,
      sum_range_split _ hlt, sum_range_split _ hlt, hηlow, coeff_bump_at]
    have hIco : ∑ i ∈ Finset.Ico (m + 1) E, coeff (bump β m) i =
        ∑ i ∈ Finset.Ico (m + 1) E, coeff γ i := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hηabove i (by have := (Finset.mem_Ico.mp hi).1; omega)
    rw [hIco]
    omega

/-- **One generation of the copy rows** (11-ss Lemma 10.20 (b), the step `g - 1 → g`). Let
`β < β'` be consecutive rows of excess `≤ g - 1` over the base `c ≤ β`. Between them, the rows of
excess `≤ g` are exactly the bumps of `β`, i.e. the rows of OrdinalPTO's fill ladder from `β`. -/
theorem exc_le_succ_iff_bump {c β β' γ : Row} {g : Nat} (hcβ : c ≤ β) (hβ : exc c β ≤ g)
    (hgap : ∀ η, β < η → η < β' → g < exc c η) (hβγ : β < γ) (hγβ' : γ < β') :
    exc c γ ≤ g + 1 ↔ ∃ d, γ = bump β d := by
  constructor
  · intro h
    have hle := bump_last_le hβγ
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact ⟨_, heq.symm⟩
    · have hsmall := exc_lt_of_bump_lt hcβ hβγ hlt
      have hbig := hgap _ (lt_bump β _) (lt_trans hlt hγβ')
      omega
  · rintro ⟨d, rfl⟩
    have := exc_bump_le hcβ d
    omega

/-- The fill ladder from `β` to `β'` as rows: the bumps of `β` up to `β'`. -/
theorem mem_ladder_iff {β β' γ : Row} (hββ' : β < β') :
    (∃ d, d < jump β β' ∧ γ = bump β d) ↔ (β < γ ∧ γ ≤ β' ∧ ∃ d, γ = bump β d) := by
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨lt_bump β d, (bump_le_iff_lt_jump hββ').mpr hd, d, rfl⟩
  · rintro ⟨_, hle, d, rfl⟩
    exact ⟨d, (bump_le_iff_lt_jump hββ').mp hle, rfl⟩

theorem exc_pos_of_lt {a b : Row} (h : a < b) : 0 < exc a b := by
  have hlast := lexLt_iff_last.mp h
  unfold exc
  omega

theorem eq_of_exc_eq_zero {a b : Row} (hab : a ≤ b) (h : exc a b = 0) : a = b := by
  rcases eq_or_lt_of_le hab with he | hlt
  · exact he
  · have := exc_pos_of_lt hlt
    omega

/-- The excess of `γ` over a row `b` that agrees with `γ` from `e` up and is zero below `e`. -/
theorem exc_of_agree_above {b γ : Row} {e : Nat} (hagree : ∀ i, e ≤ i → coeff b i = coeff γ i)
    (hzero : ∀ i, i < e → coeff b i = 0) :
    exc b γ = ∑ i ∈ Finset.range e, coeff γ i := by
  by_cases hbγ : b = γ
  · subst hbγ
    rw [exc_self]
    exact (Finset.sum_eq_zero (fun i hi => hzero i (Finset.mem_range.mp hi))).symm
  · have hpos : 0 < jump b γ := by
      by_contra h0
      have h0' : jump b γ ≤ 0 := by omega
      exact hbγ (Row.ext (fun i => jump_le_iff.mp h0' i (Nat.zero_le i)))
    set e' := jump b γ - 1 with he'
    have hj : jump b γ = e' + 1 := by omega
    have he'e : e' < e := by
      by_contra hn
      have hle : jump b γ ≤ e := by
        apply jump_le_iff.mpr
        intro i hi
        exact hagree i hi
      omega
    have habove : ∀ i, e' < i → coeff b i = coeff γ i :=
      fun i hi => jump_le_iff.mp (le_refl _) i (by omega)
    rw [exc_eq_of_jump hj, hzero e' he'e, Nat.sub_zero, sum_range_split _ he'e]
    have hIco : ∑ i ∈ Finset.Ico (e' + 1) e, coeff γ i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hi' := Finset.mem_Ico.mp hi
      rw [← habove i (by omega)]
      exact hzero i hi'.2
    rw [hIco]
    omega

/-- Moving to the least bump below `γ` lowers the excess over `γ` by one. -/
theorem exc_bump_jump {η γ : Row} (h : η < γ) :
    exc (bump η (jump η γ - 1)) γ = exc η γ - 1 := by
  have hpos := jump_pos_of_lt h
  set e := jump η γ - 1 with he
  have hj : jump η γ = e + 1 := by omega
  have hlt : coeff η e < coeff γ e := by
    have := lexLt_iff_last.mp h
    rwa [← he] at this
  have habove : ∀ i, e < i → coeff η i = coeff γ i :=
    fun i hi => jump_le_iff.mp (le_refl _) i (by omega)
  rw [exc_eq_of_jump hj]
  rcases Nat.lt_or_ge (coeff η e + 1) (coeff γ e) with hgt | hge
  · have hj' : jump (bump η e) γ = e + 1 := by
      apply jump_eq_succ_of_last
      · rw [coeff_bump_at]; omega
      · intro i hi
        rw [coeff_bump_high hi, habove i hi]
    rw [exc_eq_of_jump hj', coeff_bump_at]
    omega
  · have hγe : coeff γ e = coeff η e + 1 := by omega
    rw [exc_of_agree_above (e := e)]
    · rw [hγe]; omega
    · intro i hi
      rcases eq_or_lt_of_le hi with rfl | hlt'
      · rw [coeff_bump_at, hγe]
      · rw [coeff_bump_high hlt', habove i hlt']
    · intro i hi
      exact coeff_bump_low hi

/-- **Head truncation** (the core of 11-ss Lemma 10.21). For `β ≤ γ` and `h`, the largest
`η ∈ [β, γ]` with `exc β η ≤ h` exists, and `exc η γ = exc β γ - h`. -/
theorem exc_head {β γ : Row} (hβγ : β ≤ γ) (h : Nat) :
    ∃ η, β ≤ η ∧ η ≤ γ ∧ exc β η ≤ h ∧ (∀ δ, η < δ → δ ≤ γ → h < exc β δ) ∧
      exc η γ = exc β γ - h := by
  induction h with
  | zero =>
    refine ⟨β, le_refl _, hβγ, by simp, fun δ hδ _ => exc_pos_of_lt hδ, by simp⟩
  | succ h ih =>
    obtain ⟨η, hβη, hηγ, hexc, hmax, hrest⟩ := ih
    rcases eq_or_lt_of_le hηγ with heq | hlt
    · subst heq
      refine ⟨η, hβη, le_refl _, by omega, fun δ h1 h2 => absurd (lt_of_lt_of_le h1 h2)
        (lt_irrefl _), ?_⟩
      rw [exc_self]
      omega
    · set η' := bump η (jump η γ - 1) with hη'
      have hη'γ : η' ≤ γ := bump_last_le hlt
      have hηη' : η < η' := lt_bump η _
      have hrest' : exc η' γ = exc η γ - 1 := exc_bump_jump hlt
      refine ⟨η', le_trans hβη (le_of_lt hηη'), hη'γ,
        by have h2 : exc β η' ≤ exc β η + 1 := exc_bump_le hβη (jump η γ - 1); omega, ?_, by omega⟩
      intro δ hδ hδγ
      by_contra hn
      have hle : exc β δ ≤ h + 1 := by omega
      rcases eq_or_lt_of_le hδγ with rfl | hδlt
      · have h1 := exc_pos_of_lt hlt
        have h0 : exc η' δ = 0 := by omega
        have := eq_of_exc_eq_zero hη'γ h0
        exact absurd (this ▸ hδ) (lt_irrefl _)
      · have hgap : ∀ x, η < x → x < γ → h < exc β x :=
          fun x h1 h2 => hmax x h1 (le_of_lt h2)
        obtain ⟨d, rfl⟩ := (exc_le_succ_iff_bump hβη hexc hgap (lt_trans hηη' hδ) hδlt).mp hle
        have hd : d < jump η γ := (bump_le_iff_lt_jump hlt).mp (le_of_lt hδlt)
        have hd' : d ≤ jump η γ - 1 := by omega
        have := bump_mono_exponent η hd'
        exact absurd (lt_of_lt_of_le hδ this) (lt_irrefl _)

/-- If `η < η'` both have excess at most `g` over `c` and every row strictly between has
excess above `g`, then `η'` is the last bump of `η` below it. -/
theorem bump_jump_eq_of_gap {c η η' : Row} {g : Nat} (hcη : c ≤ η) (hη' : exc c η' ≤ g)
    (hηη' : η < η') (hgap : ∀ δ, η < δ → δ < η' → g < exc c δ) :
    η' = bump η (jump η η' - 1) := by
  by_contra hne
  have hle : bump η (jump η η' - 1) ≤ η' := bump_last_le hηη'
  have hlt : bump η (jump η η' - 1) < η' := lt_of_le_of_ne hle (fun h => hne h.symm)
  have h1 := exc_lt_of_bump_lt hcη hηη' hlt
  have h2 := hgap _ (lt_bump η _) hlt
  omega

/-- **One ladder step as a level set** (the step of 11-ss Lemma 10.20 (b)). Let `η < η'` be
consecutive rows of excess at most `g` over `c`. Then the ladder from `η` to `η'` is exactly the
set of rows in `(η, η']` of excess at most `g + 1`. -/
theorem ladder_iff_exc_le_succ {c η η' γ : Row} {g : Nat} (hcη : c ≤ η) (hη : exc c η ≤ g)
    (hη' : exc c η' ≤ g) (hηη' : η < η') (hgap : ∀ δ, η < δ → δ < η' → g < exc c δ) :
    (∃ d, d < jump η η' ∧ γ = bump η d) ↔ (η < γ ∧ γ ≤ η' ∧ exc c γ ≤ g + 1) := by
  constructor
  · rintro ⟨d, hd, rfl⟩
    refine ⟨lt_bump η d, (bump_le_iff_lt_jump hηη').mpr hd, ?_⟩
    have := exc_bump_le hcη d
    omega
  · rintro ⟨h1, h2, h3⟩
    rcases eq_or_lt_of_le h2 with heq | hlt
    · refine ⟨jump η η' - 1, ?_, ?_⟩
      · have := jump_pos_of_lt hηη'
        omega
      · rw [heq]
        exact bump_jump_eq_of_gap hcη hη' hηη' hgap
    · obtain ⟨d, rfl⟩ := (exc_le_succ_iff_bump hcη hη hgap h1 hlt).mp h3
      exact ⟨d, (bump_le_iff_lt_jump hηη').mp (le_of_lt hlt), rfl⟩

/-- `ladder_iff_exc_le_succ` with `η'` given as a bump of `η` (consecutive column rows). -/
theorem ladder_iff_exc_le_succ' {c η η' γ : Row} {g : Nat} (hcη : c ≤ η) (hη : exc c η ≤ g)
    (hηη' : η < η') (hbump : ∃ d, η' = bump η d)
    (hgap : ∀ δ, η < δ → δ < η' → g < exc c δ) :
    (∃ d, d < jump η η' ∧ γ = bump η d) ↔ (η < γ ∧ γ ≤ η' ∧ exc c γ ≤ g + 1) := by
  have hlast : η' = bump η (jump η η' - 1) := by
    obtain ⟨d, hd⟩ := hbump
    rw [hd, jump_bump, Nat.add_sub_cancel]
  constructor
  · rintro ⟨d, hd, rfl⟩
    refine ⟨lt_bump η d, (bump_le_iff_lt_jump hηη').mpr hd, ?_⟩
    have := exc_bump_le hcη d
    omega
  · rintro ⟨h1, h2, h3⟩
    rcases eq_or_lt_of_le h2 with heq | hlt
    · refine ⟨jump η η' - 1, ?_, ?_⟩
      · have := jump_pos_of_lt hηη'
        omega
      · rw [heq]
        exact hlast
    · obtain ⟨d, rfl⟩ := (exc_le_succ_iff_bump hcη hη hgap h1 hlt).mp h3
      exact ⟨d, (bump_le_iff_lt_jump hηη').mp (le_of_lt hlt), rfl⟩

/-- A row strictly above `r a` and at most `r b` lies in some `(r i, r (i + 1)]`, `a ≤ i < b`. -/
theorem exists_bracket (r : Nat → Row) (a : Nat) {γ : Row} :
    ∀ b, a ≤ b → r a < γ → γ ≤ r b → ∃ i, a ≤ i ∧ i < b ∧ r i < γ ∧ γ ≤ r (i + 1) := by
  intro b
  induction b with
  | zero =>
    intro hab h1 h2
    have ha : a = 0 := by omega
    subst ha
    exact absurd (lt_of_lt_of_le h1 h2) (lt_irrefl _)
  | succ b ih =>
    intro hab h1 h2
    have hab' : a ≤ b := by
      rcases Nat.lt_or_ge b a with hlt | hge
      · have ha : a = b + 1 := by omega
        subst ha
        exact absurd (lt_of_lt_of_le h1 h2) (lt_irrefl _)
      · exact hge
    by_cases hb : r b < γ
    · exact ⟨b, hab', Nat.lt_succ_self b, hb, h2⟩
    · obtain ⟨i, hai, hib, hlo, hhi⟩ := ih hab' h1 (not_lt.mp hb)
      exact ⟨i, hai, by omega, hlo, hhi⟩

/-- **(G), one generation, on one base interval** (11-ss Lemma 10.20 (b)). Let
`r a < r (a + 1) < ⋯ < r b` be consecutive column rows (each a bump of the one below) and suppose
that inside `[r a, r b)` they are exactly the rows of excess at most `g` over `r a`. Then the union
of the ladders `r i → r (i + 1)`, `a ≤ i < b`, is exactly the set of rows of `(r a, r b]` of
excess at most `g + 1` over `r a`. -/
theorem ladders_iff_exc_le_succ (r : Nat → Row) {a b g : Nat} (hab : a < b)
    (hmono : ∀ i j, a ≤ i → i < j → j ≤ b → r i < r j)
    (hstep : ∀ i, a ≤ i → i < b → ∃ d, r (i + 1) = bump (r i) d)
    (hlev : ∀ i, a ≤ i → i < b → exc (r a) (r i) ≤ g)
    (hfull : ∀ γ, r a ≤ γ → γ < r b → exc (r a) γ ≤ g → ∃ i, a ≤ i ∧ i < b ∧ r i = γ)
    (γ : Row) :
    (∃ i, a ≤ i ∧ i < b ∧ ∃ d, d < jump (r i) (r (i + 1)) ∧ γ = bump (r i) d) ↔
      (r a < γ ∧ γ ≤ r b ∧ exc (r a) γ ≤ g + 1) := by
  have hle : ∀ i j, a ≤ i → i ≤ j → j ≤ b → r i ≤ r j := by
    intro i j h1 h2 h3
    rcases eq_or_lt_of_le h2 with heq | h
    · rw [heq]
    · exact le_of_lt (hmono i j h1 h h3)
  constructor
  · rintro ⟨i, hai, hib, d, hd, rfl⟩
    have hi1 : r i < r (i + 1) := hmono i (i + 1) hai (Nat.lt_succ_self i) hib
    have hai' : r a ≤ r i := hle a i le_rfl hai (le_of_lt hib)
    refine ⟨lt_of_le_of_lt hai' (lt_bump _ _),
      le_trans ((bump_le_iff_lt_jump hi1).mpr hd) (hle (i + 1) b (by omega) hib le_rfl), ?_⟩
    have h1 := exc_bump_le hai' d
    have h2 := hlev i hai hib
    omega
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨i, hai, hib, hlo, hhi⟩ := exists_bracket r a b (le_of_lt hab) h1 h2
    have hi1 : r i < r (i + 1) := hmono i (i + 1) hai (Nat.lt_succ_self i) hib
    have hcη : r a ≤ r i := hle a i le_rfl hai (le_of_lt hib)
    have hgap : ∀ δ, r i < δ → δ < r (i + 1) → g < exc (r a) δ := by
      intro δ hδ1 hδ2
      by_contra hn
      have hδb : δ < r b := lt_of_lt_of_le hδ2 (hle (i + 1) b (by omega) hib le_rfl)
      obtain ⟨j, haj, hjb, hj⟩ :=
        hfull δ (le_of_lt (lt_of_le_of_lt hcη hδ1)) hδb (not_lt.mp hn)
      subst hj
      rcases Nat.lt_or_ge i j with hij | hij
      · have := hle (i + 1) j (by omega) (by omega) (le_of_lt hjb)
        exact absurd (lt_of_lt_of_le hδ2 this) (lt_irrefl _)
      · have := hle j i haj hij (le_of_lt hib)
        exact absurd (lt_of_le_of_lt this hδ1) (lt_irrefl _)
    exact ⟨i, hai, hib,
      (ladder_iff_exc_le_succ' hcη (hlev i hai hib) hi1 (hstep i hai hib) hgap).mpr ⟨hlo, hhi, h3⟩⟩

end WyPto.Mountain

#print axioms WyPto.Mountain.bump_le_iff_lt_jump
#print axioms WyPto.Mountain.exc_le_one_iff
#print axioms WyPto.Mountain.exc_bump_le
#print axioms WyPto.Mountain.exc_lt_of_bump_lt
#print axioms WyPto.Mountain.exc_le_succ_iff_bump
#print axioms WyPto.Mountain.mem_ladder_iff
#print axioms WyPto.Mountain.exc_bump_jump
#print axioms WyPto.Mountain.exc_head
#print axioms WyPto.Mountain.ladder_iff_exc_le_succ
#print axioms WyPto.Mountain.ladders_iff_exc_le_succ
