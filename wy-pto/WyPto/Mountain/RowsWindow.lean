import WyPto.Mountain.Tiling
import WyPto.Mountain.GapMatch

/-!
# Candidate rows in `[C, κ^s]`, abstract form (notes/41-lean.md §6, `HypCandRows`)

Let `PS` hold on the (G) window `[C, κ^s]` of the boundary column `X`, and let the rows
`η_a = C < … < η_b` (a run of a strictly increasing column) carry (G) windows
`[η_i, κ_i]` of `PW` on the same column with the same generation, with `κ_b = κ^s`, `κ_i` the
highest row of `X` below `η_{i+1}`, and between `κ_i` and `η_{i+1}` the rows of `PW` the lifts
`lift η_i κ_i r` of the rows `r ∈ (η_i, η_{i+1})` of a column `Y` whose rows in `[η_i, η_{i+1})`
are those of excess at most `g`. Then `PW` and `PS` agree on `[C, κ^s]`.
-/

namespace WyPto.Mountain

open OmegaY OmegaY.Canonical OmegaY.Expansion

theorem rows_window_abstract {R D : Mountain} {X Y : Nat} {nodes nodesX : Column}
    (hX : R[X]? = some nodesX) (hstrictX : RowsStrict nodesX) (hstrict0 : RowsStrict nodes)
    {PS PW : Row → Prop} {C κS : Row} {g : Nat}
    (hP : CandWindow R X PS C κS g) (hPlo : PS C) (hCX : RowIn R X C)
    {a b : Nat} (hab : a ≤ b) {ca cb : Cell} (hca : nodes[a]? = some ca) (hcarow : ca.row = C)
    (hcb : nodes[b]? = some cb) (kW : Nat → Row)
    (hwin : ∀ i c, a ≤ i → i ≤ b → nodes[i]? = some c →
      CandWindow R X PW c.row (kW i) g ∧ PW c.row ∧ c.row ≤ kW i ∧ RowIn R X (kW i) ∧
        RowIn R X c.row ∧ (i = b → kW i = κS) ∧
        ∀ c', i < b → nodes[i + 1]? = some c' → kW i < c'.row ∧
          (∀ ρ, RowIn R X ρ → ρ < c'.row → ρ ≤ kW i) ∧
          ∀ γ, kW i < γ → γ < c'.row →
            (PW γ ↔ ∃ r, RowIn D Y r ∧ c.row < r ∧ r < c'.row ∧ γ = Row.lift c.row (kW i) r))
    (hQ : ∀ i c c', a ≤ i → i < b → nodes[i]? = some c → nodes[i + 1]? = some c' →
      ∀ r, c.row ≤ r → r < c'.row → (RowIn D Y r ↔ exc c.row r ≤ g)) :
    ∀ γ, C ≤ γ → γ ≤ κS → (PW γ ↔ PS γ) := by
  have hsize : ∀ i, i ≤ b → ∃ c, nodes[i]? = some c := by
    intro i hi
    have := (Array.getElem?_eq_some_iff.mp hcb).1
    exact ⟨nodes[i]'(by omega), Array.getElem?_eq_getElem _⟩
  let e : Nat → Row := fun i => (nodes[i]?.map Cell.row).getD 0
  have he : ∀ i c, nodes[i]? = some c → e i = c.row := by
    intro i c hc; simp only [e, hc, Option.map_some, Option.getD_some]
  -- `κ_b = κ^s` and `η_b ≤ κ^s`
  obtain ⟨_, _, hcbκ, _, _, hlastb, _⟩ := hwin b cb hab (le_refl _) hcb
  have hκb : kW b = κS := hlastb rfl
  have hcbS : cb.row ≤ κS := by rw [← hκb]; exact hcbκ
  -- every `κ_i` is at most `κ^s`
  have hκle : ∀ i c, a ≤ i → i ≤ b → nodes[i]? = some c → kW i ≤ κS := by
    intro i c hai hib hc
    rcases eq_or_lt_of_le hib with rfl | hlt
    · rw [hκb]
    · obtain ⟨c', hc'⟩ := hsize (i + 1) hlt
      obtain ⟨_, _, _, _, _, _, hnext⟩ := hwin i c hai hib hc
      obtain ⟨h1, _, _⟩ := hnext c' hlt hc'
      exact le_of_lt (lt_of_lt_of_le h1 (le_trans (hstrict0.le_of_le hc' hcb hlt) hcbS))
  have hCle : ∀ i c, a ≤ i → nodes[i]? = some c → C ≤ c.row := by
    intro i c hai hc; rw [← hcarow]; exact hstrict0.le_of_le hca hc hai
  have hrowX : ∀ ρ, RowIn R X ρ → ∃ (k : Nat) (c : Cell), nodesX[k]? = some c ∧ c.row = ρ := by
    rintro ρ ⟨n, hn, k, c, hk, hc⟩
    rw [hX] at hn
    obtain rfl := Option.some.inj hn
    exact ⟨k, c, hk, hc⟩
  obtain ⟨ilo, clo, hilo, hclo⟩ := hrowX C hCX
  have key := tiling (P := PW) (Q := PS) e kW hab ?hWin ?hGap hκb
  · intro γ h1 h2
    exact key γ (by rw [he a ca hca, hcarow]; exact h1) h2
  case hWin =>
    intro i hai hib γ h1 h2
    obtain ⟨c, hc⟩ := hsize i hib
    rw [he i c hc] at h1
    obtain ⟨hWi, hPWlo, _, hκX, hcX, _, _⟩ := hwin i c hai hib hc
    obtain ⟨ilo', clo', hilo', hclo'⟩ := hrowX _ hcX
    obtain ⟨ihi', chi', hihi', hchi'⟩ := hrowX _ hκX
    exact (window_eq hX hstrictX hP hWi hPlo hPWlo hilo hclo hilo' hclo' hihi' hchi'
      (hCle i c hai hc) (hκle i c hai hib hc) γ h1 h2).symm
  case hGap =>
    intro i hai hib γ h1 h2
    obtain ⟨c, hc⟩ := hsize i (le_of_lt hib)
    obtain ⟨c', hc'⟩ := hsize (i + 1) hib
    rw [he (i + 1) c' hc'] at h2
    obtain ⟨_, _, hcκ, hκX, _, _, hnext⟩ := hwin i c hai (le_of_lt hib) hc
    obtain ⟨hκc', hmax, hWgap⟩ := hnext c' hib hc'
    obtain ⟨_, _, _, _, hc'X, _, _⟩ := hwin (i + 1) c' (by omega) hib hc'
    -- the base interval `[κ_i, η_{i+1})` of `X`
    obtain ⟨kk, lower, hkk, hlower⟩ := hrowX _ hκX
    obtain ⟨k', up', hk', hup'⟩ := hrowX _ hc'X
    have hkk' : kk < k' := hstrictX.index_lt hkk hk' (by rw [hlower, hup']; exact hκc')
    obtain ⟨upper, hupper⟩ : ∃ u, nodesX[kk + 1]? = some u := by
      have := (Array.getElem?_eq_some_iff.mp hk').1
      exact ⟨nodesX[kk + 1]'(by omega), Array.getElem?_eq_getElem _⟩
    have hup1 : upper.row ≤ c'.row := by rw [← hup']; exact hstrictX.le_of_le hupper hk' (by omega)
    have hup2 : c'.row ≤ upper.row := by
      by_contra hn
      have hlt := lt_of_not_ge hn
      have := hmax upper.row ⟨nodesX, hX, kk + 1, upper, hupper, rfl⟩ hlt
      have hgt := hstrictX _ _ _ _ hkk hupper (Nat.lt_succ_self kk)
      rw [hlower] at hgt
      exact absurd (lt_of_lt_of_le hgt this) (lt_irrefl _)
    have hupEq : upper.row = c'.row := le_antisymm hup1 hup2
    have hS : ∀ γ, kW i ≤ γ → γ < c'.row → (PS γ ↔ exc (kW i) γ ≤ g) := by
      intro γ g1 g2
      have hwinS := (hP nodesX kk lower upper hX hkk hupper
        (by rw [hlower, hupEq]; exact hκc')
        (by rw [hlower]; exact le_trans (hCle i c hai hc) hcκ)
        (by rw [hupEq]; exact le_trans (hstrict0.le_of_le hc' hcb hib) hcbS)).1
      rw [← hlower]
      exact hwinS γ (by rw [hlower]; exact g1) (by rw [hupEq]; exact g2)
    exact (gap_match hcκ PS PW (RowIn D Y) hS hWgap (hQ i c c' hai hib hc hc') γ h1 h2).symm

end WyPto.Mountain

#print axioms WyPto.Mountain.rows_window_abstract
