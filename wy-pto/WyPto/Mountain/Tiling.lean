import WyPto.Mountain.CandWindow

/-!
# Tiling the window `[C, κ^s]` (notes/41-lean.md §6, `HypCand` step 7)

The window `[C, κ_{j+2}(C)]` of a marker `m` of `s` is cut by the markers
`η_a = C < ⋯ < η_b = κ₁(C)` of `W(s)` into their windows `[η_i, κ^W(η_i)]` and the gaps
`(κ^W(η_i), η_{i+1})`, with `κ^W(η_b) = κ_{j+2}(C)`. The candidate rows of the two runs agree in
each window ((G) on both sides, `window_eq`) and in each gap (`gap_match`), hence on the whole
window (`tiling`).

* `col_bracket`: a row between two rows of a strictly increasing column lies in a base interval.
* `xrow_cand`: (G) puts every boundary row of a window among the candidate rows.
* `window_eq`: two (G) windows with the same boundary column and generation agree on the inner one.
* `bracket_fun`: a row in `[r a, r b)` lies in some `[r i, r (i+1))`.
* `tiling`: windows and gaps cover `[η_a, κ^W(η_b)]`.
-/

namespace WyPto.Mountain

open OmegaY OmegaY.Canonical OmegaY.Expansion

/-- Strictly increasing rows of a column. -/
def RowsStrict (nodes : Column) : Prop :=
  ∀ (i j : Nat) (a b : Cell), nodes[i]? = some a → nodes[j]? = some b → i < j → a.row < b.row

theorem RowsStrict.le_of_le {nodes : Column} (h : RowsStrict nodes) {i j : Nat} {a b : Cell}
    (ha : nodes[i]? = some a) (hb : nodes[j]? = some b) (hij : i ≤ j) : a.row ≤ b.row := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · rw [ha] at hb; rw [Option.some.inj hb]
  · exact le_of_lt (h _ _ _ _ ha hb hlt)

theorem RowsStrict.index_lt {nodes : Column} (h : RowsStrict nodes) {i j : Nat} {a b : Cell}
    (ha : nodes[i]? = some a) (hb : nodes[j]? = some b) (hab : a.row < b.row) : i < j := by
  by_contra hge
  exact absurd (h.le_of_le hb ha (Nat.le_of_not_lt hge)) (not_le_of_gt hab)

/-- A row in `[row a, row b)` of a strictly increasing column lies in a base interval
`[row k, row (k+1))` inside `[row a, row b]`. -/
theorem col_bracket {nodes : Column} (h : RowsStrict nodes) {ia : Nat} {ca : Cell}
    (ha : nodes[ia]? = some ca) {γ : Row} (hγ : ca.row ≤ γ) :
    ∀ (n : Nat) (cb : Cell), nodes[ia + n]? = some cb → γ < cb.row →
      ∃ k lower upper, nodes[k]? = some lower ∧ nodes[k + 1]? = some upper ∧
        lower.row ≤ γ ∧ γ < upper.row ∧ ca.row ≤ lower.row ∧ upper.row ≤ cb.row := by
  intro n
  induction n with
  | zero =>
    intro cb hb hlt
    rw [Nat.add_zero, ha] at hb
    rw [← Option.some.inj hb] at hlt
    exact absurd (lt_of_le_of_lt hγ hlt) (lt_irrefl _)
  | succ n ih =>
    intro cb hb hlt
    have hlen := (Array.getElem?_eq_some_iff.mp hb).1
    obtain ⟨c', hc'⟩ : ∃ c', nodes[ia + n]? = some c' :=
      ⟨nodes[ia + n]'(by omega), Array.getElem?_eq_getElem _⟩
    by_cases hc'γ : c'.row ≤ γ
    · refine ⟨ia + n, c', cb, hc', by rw [← Nat.add_assoc] at hb; exact hb, hc'γ, hlt,
        h.le_of_le ha hc' (by omega), le_refl _⟩
    · obtain ⟨k, lower, upper, hk, hk1, h1, h2, h3, h4⟩ := ih c' hc' (lt_of_not_ge hc'γ)
      exact ⟨k, lower, upper, hk, hk1, h1, h2, h3,
        le_trans h4 (h.le_of_le hc' hb (by omega))⟩

/-- (G) puts every boundary row of a window among the rows of the predicate. -/
theorem xrow_cand {A : Mountain} {X : Nat} {nodes : Column} (hX : A[X]? = some nodes)
    (hstrict : RowsStrict nodes) {P : Row → Prop} {lo hi : Row} {g : Nat}
    (hW : CandWindow A X P lo hi g) (hPlo : P lo) {ilo : Nat} {clo : Cell}
    (hilo : nodes[ilo]? = some clo) (hclo : clo.row = lo) :
    ∀ (k : Nat) (c : Cell), nodes[k]? = some c → lo ≤ c.row → c.row ≤ hi → P c.row := by
  intro k c hc h1 h2
  rcases eq_or_lt_of_le h1 with he | hlt
  · rw [← he]; exact hPlo
  have hk : ilo < k := hstrict.index_lt hilo hc (by rw [hclo]; exact hlt)
  obtain ⟨c', hc'⟩ : ∃ c', nodes[k - 1]? = some c' :=
    ⟨nodes[k - 1]'(by have := (Array.getElem?_eq_some_iff.mp hc).1; omega),
      Array.getElem?_eq_getElem _⟩
  have hk1 : nodes[k - 1 + 1]? = some c := by rw [show k - 1 + 1 = k by omega]; exact hc
  have hlow : lo ≤ c'.row := by rw [← hclo]; exact hstrict.le_of_le hilo hc' (by omega)
  exact (hW nodes (k - 1) c' c hX hc' hk1 (hstrict _ _ _ _ hc' hk1 (by omega)) hlow h2).2

/-- Two (G) windows on the same boundary column with the same generation agree on the inner
window. -/
theorem window_eq {A : Mountain} {X : Nat} {nodes : Column} (hX : A[X]? = some nodes)
    (hstrict : RowsStrict nodes) {P Q : Row → Prop} {lo hi lo' hi' : Row} {g : Nat}
    (hP : CandWindow A X P lo hi g) (hQ : CandWindow A X Q lo' hi' g) (hPlo : P lo)
    (hQlo : Q lo') {ilo ilo' ihi' : Nat} {clo clo' chi' : Cell}
    (hilo : nodes[ilo]? = some clo) (hclo : clo.row = lo)
    (hilo' : nodes[ilo']? = some clo') (hclo' : clo'.row = lo')
    (hihi' : nodes[ihi']? = some chi') (hchi' : chi'.row = hi')
    (hlo : lo ≤ lo') (hhi : hi' ≤ hi) :
    ∀ γ, lo' ≤ γ → γ ≤ hi' → (P γ ↔ Q γ) := by
  intro γ h1 h2
  rcases eq_or_lt_of_le h2 with he | hlt
  · -- `γ = hi'` is a boundary row of both windows
    subst he
    rw [← hchi']
    have hPhi : P chi'.row := xrow_cand hX hstrict hP hPlo hilo hclo ihi' chi' hihi'
      (by rw [hchi']; exact le_trans hlo h1) (by rw [hchi']; exact hhi)
    have hQhi : Q chi'.row := xrow_cand hX hstrict hQ hQlo hilo' hclo' ihi' chi' hihi'
      (by rw [hchi']; exact h1) (by rw [hchi'])
    exact ⟨fun _ => hQhi, fun _ => hPhi⟩
  · have hi : ilo' ≤ ihi' := by
      by_contra hgt
      have := hstrict.le_of_le hihi' hilo' (by omega)
      rw [hclo', hchi'] at this
      exact absurd (lt_of_le_of_lt (le_trans this h1) hlt) (lt_irrefl _)
    obtain ⟨k, lower, upper, hk, hk1, hl1, hl2, hl3, hl4⟩ :=
      col_bracket (γ := γ) hstrict hilo' (by rw [hclo']; exact h1) (ihi' - ilo') chi'
        (by rw [show ilo' + (ihi' - ilo') = ihi' by omega]; exact hihi') (by rw [hchi']; exact hlt)
    rw [hclo'] at hl3
    rw [hchi'] at hl4
    have hlu := lt_of_le_of_lt hl1 hl2
    rw [(hP nodes k lower upper hX hk hk1 hlu (le_trans hlo hl3) (le_trans hl4 hhi)).1 γ hl1 hl2,
      (hQ nodes k lower upper hX hk hk1 hlu hl3 hl4).1 γ hl1 hl2]

/-- A row in `[r a, r b)` lies in some `[r i, r (i+1))` with `a ≤ i < b`. -/
theorem bracket_fun (r : Nat → Row) (a : Nat) {γ : Row} :
    ∀ b, a ≤ b → r a ≤ γ → γ < r b → ∃ i, a ≤ i ∧ i < b ∧ r i ≤ γ ∧ γ < r (i + 1) := by
  intro b
  induction b with
  | zero =>
    intro hab h1 h2
    have ha : a = 0 := by omega
    subst ha
    exact absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)
  | succ b ih =>
    intro hab h1 h2
    by_cases hb : r b ≤ γ
    · have hab' : a ≤ b := by
        rcases Nat.lt_or_ge b a with hlt | hge
        · have ha : a = b + 1 := by omega
          subst ha
          exact absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)
        · exact hge
      exact ⟨b, hab', Nat.lt_succ_self b, hb, h2⟩
    · have hab' : a ≤ b := by
        rcases Nat.lt_or_ge b a with hlt | hge
        · have ha : a = b + 1 := by omega
          subst ha
          exact absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)
        · exact hge
      obtain ⟨i, hai, hib, hlo, hhi⟩ := ih hab' h1 (lt_of_not_ge hb)
      exact ⟨i, hai, by omega, hlo, hhi⟩

/-- **Windows and gaps cover the whole window.** -/
theorem tiling {P Q : Row → Prop} (e kW : Nat → Row) {a b : Nat} (hab : a ≤ b) {κs : Row}
    (hWin : ∀ i, a ≤ i → i ≤ b → ∀ γ, e i ≤ γ → γ ≤ kW i → (P γ ↔ Q γ))
    (hGap : ∀ i, a ≤ i → i < b → ∀ γ, kW i < γ → γ < e (i + 1) → (P γ ↔ Q γ))
    (hlast : kW b = κs) :
    ∀ γ, e a ≤ γ → γ ≤ κs → (P γ ↔ Q γ) := by
  intro γ h1 h2
  by_cases hb : e b ≤ γ
  · exact hWin b hab (le_refl b) γ hb (by rw [hlast]; exact h2)
  obtain ⟨i, hai, hib, hlo, hhi⟩ := bracket_fun e a b hab h1 (lt_of_not_ge hb)
  by_cases hk : γ ≤ kW i
  · exact hWin i hai (by omega) γ hlo hk
  · exact hGap i hai hib γ (lt_of_not_ge hk) hhi

end WyPto.Mountain

#print axioms WyPto.Mountain.col_bracket
#print axioms WyPto.Mountain.xrow_cand
#print axioms WyPto.Mountain.window_eq
#print axioms WyPto.Mountain.tiling
