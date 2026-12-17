import WyPto.Official.Descent
import OneYTruth.OmegaPTO.Bands

/-!
# Sorted leg keys

A leg key lists, from scale `D` down to scale `0`, the column of the scale root of the
parent, and `none` (the top) at the scales below the jump. A higher scale follows more raw
parents, so its root is further left. Hence the key is monotone along its index, and each
finite entry is at most the parent column.

Under strictly increasing labels such a key fits the parent label (`OmegaY.PTO.Fits`). A
finite-band model of WO-PTO-Lean can weaken a relation only to a fitting key, so this is
what the band version of the descent needs besides the classification.
-/

namespace WyPto.Band

open OmegaY OmegaY.Canonical OmegaY.Official OmegaY.Official.Reserve OmegaY.Official.Descent

/-- A raw key is sorted: a finite entry has only finite entries before it, each at most it. -/
def Sorted (K : RawKey) : Prop :=
  ∀ i j, i ≤ j → ∀ v, ent K j = some v → ∃ u, ent K i = some u ∧ u ≤ v

/-! ## Scale roots -/

/-- A scale root lies at or left of the starting node. -/
theorem scaleRoot_column_le (M : Mountain) (k : Nat) :
    ∀ (fuel : Nat) (r : Ref), (Reserve.scaleRoot M k fuel r).column ≤ r.column := by
  intro fuel
  induction fuel with
  | zero => intro r; simp [Reserve.scaleRoot]
  | succ fuel ih =>
    intro r
    simp only [Reserve.scaleRoot]
    split
    · rename_i p c _ _
      split
      · split
        · rename_i h
          exact le_trans (ih p) (le_of_lt h.2)
        · exact le_rfl
      · exact le_rfl
    · exact le_rfl

/-- A higher scale reaches a root at or left of the root of a lower scale. -/
theorem scaleRoot_antitone (M : Mountain) {k k' : Nat} (hk : k ≤ k') :
    ∀ (fuel : Nat) (r : Ref),
      (Reserve.scaleRoot M k' fuel r).column ≤ (Reserve.scaleRoot M k fuel r).column := by
  intro fuel
  induction fuel with
  | zero => intro r; simp [Reserve.scaleRoot]
  | succ fuel ih =>
    intro r
    simp only [Reserve.scaleRoot]
    split
    · rename_i p c _ _
      split
      · rename_i cp _
        by_cases h : Row.jump c.row cp.row ≤ k ∧ p.column < r.column
        · rw [if_pos h, if_pos ⟨le_trans h.1 hk, h.2⟩]
          exact ih p
        · rw [if_neg h]
          split
          · rename_i h'
            exact le_trans (scaleRoot_column_le M k' fuel p) (le_of_lt h'.2)
          · exact le_rfl
      · exact le_rfl
    · exact le_rfl

/-! ## Leg keys are sorted -/

theorem ent_keyAt_some {M : Mountain} {D : Nat} {row : Row} {p : Ref} {cp : Cell}
    (hc : cell? M p = some cp) (j : Nat) :
    ent (keyAt M D row p) j =
      if j ≤ D then
        (if Row.jump row cp.row ≤ D - j then
          some (Reserve.scaleRoot M (D - j) (p.column + 1) p).column else none)
      else none := by
  unfold keyAt
  rw [hc]
  simp only [ent]
  by_cases hj : j ≤ D
  · rw [if_pos hj]
    have hlen : j < ((List.range (D + 1)).reverse).length := by simp; omega
    rw [List.getElem?_map, List.getElem?_reverse (by simpa using hlen)]
    simp only [List.length_range, List.getElem?_range (show D + 1 - 1 - j < D + 1 by omega)]
    simp only [Option.map_some, Option.getD_some]
    have : D + 1 - 1 - j = D - j := by omega
    rw [this]
  · rw [if_neg hj]
    rw [List.getElem?_eq_none (by simp; omega)]
    rfl

theorem keyAt_sorted (M : Mountain) (D : Nat) (row : Row) (p : Ref) :
    Sorted (keyAt M D row p) := by
  intro i j hij v hv
  cases hc : cell? M p with
  | none =>
    simp [keyAt, hc, ent] at hv
  | some cp =>
    rw [ent_keyAt_some hc] at hv ⊢
    by_cases hj : j ≤ D
    · rw [if_pos hj] at hv
      by_cases hd : Row.jump row cp.row ≤ D - j
      · rw [if_pos hd] at hv
        simp only [Option.some.injEq] at hv
        subst hv
        refine ⟨_, ?_, scaleRoot_antitone M (show D - j ≤ D - i by omega) _ p⟩
        rw [if_pos (show i ≤ D by omega), if_pos (show Row.jump row cp.row ≤ D - i by omega)]
      · rw [if_neg hd] at hv; cases hv
    · rw [if_neg hj] at hv; cases hv

theorem legAtom?_key {M : Mountain} {D : Nat} {u : Ref} {a : RawAtom}
    (h : legAtom? M D u = some a) : ∃ row p, a.key = keyAt M D row p := by
  simp only [legAtom?, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨cu, _, l, _, p, _, h⟩ := h
  cases h
  exact ⟨_, _, rfl⟩

/-- Every leg atom of a mountain has a sorted key. -/
theorem atoms_sorted (M : Mountain) (D : Nat) : ∀ a ∈ atoms M D, Sorted a.key := by
  intro a ha
  simp only [atoms, List.mem_flatMap, List.mem_range] at ha
  obtain ⟨c, _, hc⟩ := ha
  split at hc
  · simp at hc
  · split at hc
    · simp at hc
    · simp only [List.mem_filterMap] at hc
      obtain ⟨i, _, hi⟩ := hc
      split at hi
      · simp at hi
      · obtain ⟨row, p, hk⟩ := legAtom?_key hi
        rw [hk]
        exact keyAt_sorted M D row p

theorem atomsOf_sorted (s : List Nat) (D : Nat) : ∀ a ∈ atomsOf s D, Sorted a.key := by
  intro a ha
  unfold atomsOf at ha
  split at ha
  · exact atoms_sorted _ D a ha
  · simp at ha

/-! ## Templates that fit their parent -/

/-- A template fits its parent column: monotone along the index (with `none` on top), and
every named column is at most the parent. -/
def TFit {m n : Nat} (t : Keys.Template m n) (p : Fin n) : Prop :=
  (∀ i j : Fin m, i ≤ j → ∀ c, t j = some c → ∃ c', t i = some c' ∧ c' ≤ c) ∧
    ∀ i c, t i = some c → c ≤ p

section Fits

variable {X : Type} [LinearOrder X]

theorem fits_of_tfit {m n : Nat} {t : Keys.Template m n} {p : Fin n} (h : TFit t p)
    {f : Fin n → X} (hf : StrictMono f) : OmegaY.PTO.Fits (Keys.eval t f) (f p) := by
  constructor
  · intro i j hij
    simp only [Keys.eval, Pi.toLex_apply]
    cases hj : t j with
    | none => exact le_top
    | some c =>
      obtain ⟨c', hc', hle⟩ := h.1 i j hij c hj
      rw [hc']
      exact WithTop.coe_le_coe.mpr (hf.monotone hle)
  · intro i y hy
    simp only [Keys.eval, Pi.toLex_apply] at hy
    cases hi : t i with
    | none => rw [hi] at hy; exact absurd hy (by simp)
    | some c =>
      rw [hi] at hy
      have hy' : f c = y := WithTop.coe_injective hy
      rw [← hy']
      exact hf.monotone (h.2 i c hi)

theorem tfit_relabel {m n k : Nat} {t : Keys.Template m n} {p : Fin n} (h : TFit t p)
    {mu : Fin n → Fin k} (hmu : StrictMono mu) : TFit (Keys.relabel t mu) (mu p) := by
  constructor
  · intro i j hij c hc
    simp only [Keys.relabel] at hc ⊢
    cases hj : t j with
    | none => rw [hj] at hc; cases hc
    | some d =>
      rw [hj] at hc
      simp only [Option.map_some, Option.some.injEq] at hc
      subst hc
      obtain ⟨d', hd', hle⟩ := h.1 i j hij d hj
      exact ⟨mu d', by rw [hd']; rfl, hmu.monotone hle⟩
  · intro i c hc
    simp only [Keys.relabel] at hc
    cases hi : t i with
    | none => rw [hi] at hc; cases hc
    | some d =>
      rw [hi] at hc
      simp only [Option.map_some, Option.some.injEq] at hc
      subst hc
      exact hmu.monotone (h.2 i d hi)

/-- The typed template of a sorted raw key whose entries are at most `p` fits `p`. -/
theorem tfit_tmpl {m n p : Nat} {K : RawKey} (hS : Sorted K) (hB : Below (p + 1) K)
    (hp : p < n) : TFit (tmpl m n K) ⟨p, hp⟩ := by
  constructor
  · intro i j hij c hc
    cases hj : ent K j.val with
    | none => rw [tmpl_apply_none hj] at hc; cases hc
    | some v =>
      have hv : v < n := lt_of_lt_of_le (hB j.val v hj) (by omega)
      rw [tmpl_apply_some hj hv] at hc
      simp only [Option.some.injEq] at hc
      subst hc
      obtain ⟨u, hu, huv⟩ := hS i.val j.val hij v hj
      have hun : u < n := lt_of_le_of_lt huv hv
      exact ⟨⟨u, hun⟩, tmpl_apply_some hu hun, huv⟩
  · intro i c hc
    cases hi : ent K i.val with
    | none => rw [tmpl_apply_none hi] at hc; cases hc
    | some v =>
      have hvp : v < p + 1 := hB i.val v hi
      have hv : v < n := lt_of_lt_of_le hvp (by omega)
      rw [tmpl_apply_some hi hv] at hc
      simp only [Option.some.injEq] at hc
      subst hc
      exact Nat.lt_succ_iff.mp hvp

end Fits

end WyPto.Band

#print axioms WyPto.Band.atoms_sorted
#print axioms WyPto.Band.fits_of_tfit
#print axioms WyPto.Band.tfit_tmpl
