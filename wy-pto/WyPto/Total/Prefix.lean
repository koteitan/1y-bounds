import WyPto.Total.Decrement

/-!
# Nested branches of the official expansion

`expand_prefix`: for `i ≤ j`, `s[i]` is a prefix of `s[j]`.

* When `s[i]` does not copy (no column past `x₀`), it is `s` without its last term, and `s[j]`
  begins with it (`expand_decrement`).
* When both copy, every new column `X` is `copyColumn` of the context made of the columns left of
  `X` and of the block decomposition `X = x + w·i` (wy-wo-por's `ColumnsInv`). The decomposition
  of `X` is unique, so the two outputs agree column by column, and the run with fewer copies is
  shorter.
-/

namespace WyPto.Total

open OmegaY OmegaY.Canonical OmegaY.Official OmegaY.Expansion
open OmegaY.Official.Recon OmegaY.Official.Reserve

/-- The block decomposition of a new column is unique. -/
theorem block_unique {cr x0 n m i i' x x' : Nat} (hcr : cr < x0)
    (hx : x ∈ blockColumns cr x0 n i) (hx' : x' ∈ blockColumns cr x0 m i')
    (he : x + (x0 - cr) * i = x' + (x0 - cr) * i') : i = i' ∧ x = x' := by
  obtain ⟨h1, h2⟩ := mem_blockColumns hcr hx
  obtain ⟨h1', h2'⟩ := mem_blockColumns hcr hx'
  rcases Nat.lt_trichotomy i i' with h | h | h
  · exfalso
    have := Nat.mul_le_mul_left (x0 - cr) (show i + 1 ≤ i' by omega)
    rw [Nat.mul_succ] at this
    omega
  · subst h
    exact ⟨rfl, by omega⟩
  · exfalso
    have := Nat.mul_le_mul_left (x0 - cr) (show i' + 1 ≤ i by omega)
    rw [Nat.mul_succ] at this
    omega

/-- The data of a copying run. -/
theorem splice_data {s : List Nat} {n : Nat} {R : Mountain}
    (hrun : Official.expandDiagram s n = .ok R) (hx0 : s.length - 1 < R.size) :
    ∃ M col t root, Canonical.build s = .ok M ∧ M[M.size - 1]? = some col ∧
      col.back? = some t ∧ Top s M t root ∧
      Classification.ColumnsInv M n root.column (M.size - 1 - root.column) (M.size - 1)
        (official t.row) R ∧ Inv M (M.size - 1) R ∧ n ≠ 0 ∧
      R.size = (M.size - 1) + n * (M.size - 1 - root.column) := by
  obtain ⟨M, col, t, root, hM, hcol, ht, hTop, hCI, hI⟩ := run_new_column hrun hx0 le_rfl
  have hMs := Canonical.build_size hM
  obtain ⟨M', hM', hcases⟩ := Reconstruction.expandDiagram_cases hrun
  obtain rfl : M = M' := (Except.ok.inj (hM'.symm.trans hM)).symm
  refine ⟨M, col, t, root, hM, hcol, ht, hTop, hCI, hI, ?_⟩
  rcases hcases with ⟨hs, rfl⟩ | ⟨_, col', t', hcol', ht', ⟨_, rfl⟩ | ⟨_, hn, root', hroot', hcr', hsz, _⟩⟩
  · subst hs
    rw [List.length_nil] at hMs
    simp only [List.length_nil] at hx0
    omega
  · simp only [Array.size_pop] at hx0
    omega
  · rw [hcol] at hcol'
    cases hcol'
    rw [ht] at ht'
    cases ht'
    rw [hTop.left] at hroot'
    cases hroot'
    refine ⟨hn, ?_⟩
    rw [hsz, Reconstruction.sum_blocks hcr' hn]

/-- A run that does not copy returns `s` without its last term. -/
theorem values_of_short {s : List Nat} {n : Nat} {R : Mountain} {out : List Nat}
    (hrun : Official.expandDiagram s n = .ok R) (hv : Expansion.valuesOf R = .ok out)
    (hx0 : ¬ s.length - 1 < R.size) : out = s.dropLast := by
  obtain ⟨M, hM, _⟩ := Reconstruction.expandDiagram_cases hrun
  have hMs := Canonical.build_size hM
  have hI := expandDiagram_inv hM n R hrun
  have hlen := Reconstruction.valuesOf_length hv
  have hRs : R.size = s.length - 1 := by have := hI.1; omega
  have hA : Classification.AgreeBelow M R (s.length - 1) := by
    intro c hc
    exact (hI.2.1 c (by omega)).symm
  have hpre := Classification.values_prefix hM hA (by omega) hv
  rw [List.take_of_length_le (by omega)] at hpre
  rw [hpre, List.dropLast_eq_take]

/-- **The columns of two copying runs agree** on the shorter one. -/
theorem diagram_prefix {s : List Nat} {i j : Nat} (hij : i ≤ j) {Ra Rb : Mountain}
    (ha : Official.expandDiagram s i = .ok Ra) (hb : Official.expandDiagram s j = .ok Rb)
    (hx0 : s.length - 1 < Ra.size) :
    Ra.size ≤ Rb.size ∧ ∀ X, X < Ra.size → Ra[X]? = Rb[X]? := by
  obtain ⟨M, col, t, root, hM, hcol, ht, hTop, hCIa, hIa, hi, hsza⟩ := splice_data ha hx0
  have hMs := Canonical.build_size hM
  have hcr : root.column < M.size - 1 := hTop.lt
  -- the run with `j` copies also copies
  have hx0b : s.length - 1 < Rb.size := by
    obtain ⟨M', hM', hcases⟩ := Reconstruction.expandDiagram_cases hb
    obtain rfl : M = M' := (Except.ok.inj (hM'.symm.trans hM)).symm
    rcases hcases with ⟨hs, _⟩ | ⟨_, col', t', hcol', ht', ⟨hdel, _⟩ | ⟨_, hn, root', _, hcr', hsz, _⟩⟩
    · subst hs
      rw [List.length_nil] at hMs
      omega
    · exfalso
      rw [hcol] at hcol'
      cases hcol'
      rw [ht] at ht'
      cases ht'
      rcases hdel with h | h
      · exact hTop.real h
      · omega
    · rw [hsz, Reconstruction.sum_blocks hcr' hn]
      have : 1 ≤ j * (M.size - 1 - root'.column) := Nat.one_le_iff_ne_zero.mpr
        (Nat.mul_ne_zero hn (by omega))
      omega
  obtain ⟨M', col', t', root', hM', hcol', ht', hTop', hCIb, hIb, _, hszb⟩ := splice_data hb hx0b
  obtain rfl : M = M' := (Except.ok.inj (hM'.symm.trans hM)).symm
  rw [hcol] at hcol'
  cases hcol'
  rw [ht] at ht'
  cases ht'
  have hrr : root = root' := by
    have h1 := hTop.left
    rw [hTop'.left] at h1
    exact (Option.some.inj h1).symm
  subst hrr
  refine ⟨by rw [hsza, hszb]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hij) _, ?_⟩
  have hszle : Ra.size ≤ Rb.size := by
    rw [hsza, hszb]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hij) _
  intro X
  induction X using Nat.strong_induction_on with
  | _ X ih =>
    intro hX
    by_cases hXx : X < M.size - 1
    · rw [hIa.2.1 X hXx, hIb.2.1 X hXx]
    · have hXb : X < Rb.size := by omega
      obtain ⟨ia, xa, _, hxa, hXa, hca⟩ := hCIa.2.2 X hX (by omega)
      obtain ⟨ib, xb, _, hxb, hXb', hcb⟩ := hCIb.2.2 X hXb (by omega)
      obtain ⟨rfl, rfl⟩ := block_unique hcr hxa hxb (hXa.symm.trans hXb')
      have hext : Ra.extract 0 X = Rb.extract 0 X := by
        apply Array.ext_getElem?
        intro k
        simp only [Array.getElem?_extract, Nat.zero_add, Nat.sub_zero]
        by_cases hk : k < X
        · rw [if_pos (by omega), if_pos (by omega)]
          exact ih k hk (by omega)
        · rw [if_neg (by omega), if_neg (by omega)]
      have hctx : Classification.ctxAt M Ra xa ia root.column (M.size - 1 - root.column)
          (M.size - 1) X = Classification.ctxAt M Rb xa ia root.column
          (M.size - 1 - root.column) (M.size - 1) X := by
        simp only [Classification.ctxAt, hext]
      rw [hctx, hcb] at hca
      rw [Array.getElem?_eq_getElem hX, Array.getElem?_eq_getElem hXb, Except.ok.inj hca]

/-- **Nested branches.** For `i ≤ j`, `s[i]` is a prefix of `s[j]`. -/
theorem expand_prefix {s : List Nat} {i j : Nat} (hij : i ≤ j) {a b : List Nat}
    (ha : Official.expand s i = .ok a) (hb : Official.expand s j = .ok b) : a <+: b := by
  obtain ⟨Ra, hRa, hva⟩ := Reconstruction.expand_ok ha
  obtain ⟨Rb, hRb, hvb⟩ := Reconstruction.expand_ok hb
  by_cases hx0 : s.length - 1 < Ra.size
  · obtain ⟨hsz, hcols⟩ := diagram_prefix hij hRa hRb hx0
    have hla := Reconstruction.valuesOf_length hva
    have hlb := Reconstruction.valuesOf_length hvb
    rw [List.prefix_iff_eq_take]
    apply List.ext_getElem?
    intro c
    rw [List.getElem?_take]
    split
    · rename_i hc
      have hca : c < Ra.size := by omega
      obtain ⟨va, hoa, hba⟩ := Reconstruction.bottomValue_at hva
        (Array.getElem?_eq_getElem hca : Ra[c]? = some Ra[c])
      have hcb : Rb[c]? = some Ra[c] := by rw [← hcols c hca]; exact Array.getElem?_eq_getElem hca
      obtain ⟨vb, hob, hbb⟩ := Reconstruction.bottomValue_at hvb hcb
      rw [hoa, hob, ← Option.some.inj (hba.symm.trans hbb)]
    · rename_i hc
      exact List.getElem?_eq_none (by omega)
  · have hae := values_of_short hRa hva hx0
    subst hae
    by_cases hx0b : s.length - 1 < Rb.size
    · by_cases hs : s = []
      · subst hs
        exact List.nil_prefix
      · exact (List.prefix_append _ _).trans (expand_decrement hRb hvb hx0b hs)
    · rw [values_of_short hRb hvb hx0b]

/-! ## Zero copies, the empty input, lexicographic descent, the seed step -/

theorem expand_zero {s : List Nat} (hs : Legal s) : Official.expand s 0 = .ok s.dropLast := by
  obtain ⟨out, hout⟩ := expand_total_legal hs 0
  obtain ⟨R, hR, hv⟩ := Reconstruction.expand_ok hout
  have hx0 : ¬ s.length - 1 < R.size := by
    intro h
    obtain ⟨_, _, _, _, _, _, _, _, _, _, h0, _⟩ := splice_data hR h
    exact h0 rfl
  rw [hout, values_of_short hR hv hx0]

theorem expand_nil (n : Nat) : Official.expand [] n = .ok [] := by
  obtain ⟨out, hout⟩ := expand_total_legal (Or.inl rfl : Legal []) n
  obtain ⟨R, hR, hv⟩ := Reconstruction.expand_ok hout
  have hx0 : ¬ ([] : List Nat).length - 1 < R.size := by
    intro h
    obtain ⟨M, _, _, _, hM, _, _, hTop, _, _, _, _⟩ := splice_data hR h
    have hMs := Canonical.build_size hM
    have := hTop.lt
    simp only [List.length_nil] at hMs
    omega
  rw [hout, values_of_short hR hv hx0]
  rfl

/-- **Lexicographic descent.** -/
theorem expand_lex_lt {s : List Nat} (hs : Legal s) (hne : s ≠ []) {n : Nat} {out : List Nat}
    (h : Official.expand s n = .ok out) : List.Lex (· < ·) out s := by
  obtain ⟨R, hR, hv⟩ := Reconstruction.expand_ok h
  have hs' : s = s.dropLast ++ [s.getLast hne] := (List.dropLast_append_getLast hne).symm
  by_cases hx0 : s.length - 1 < R.size
  · obtain ⟨tail, htail⟩ := expand_decrement hR hv hx0 hne
    have hpos : 0 < s.getLast hne := Reconstruction.legal_pos hs _ (List.getLast_mem hne)
    rw [← htail]
    conv_rhs => rw [hs']
    rw [List.append_assoc]
    exact List.Lex.append_left (· < ·) (List.Lex.rel (show s.getLast hne - 1 < s.getLast hne by
      omega)) s.dropLast
  · rw [values_of_short hR hv hx0]
    conv_rhs => rw [hs']
    simpa using List.Lex.append_left (· < ·) (List.Lex.nil (a := s.getLast hne) (l := []))
      s.dropLast

/-- A last column whose top is on the bottom row has the value `1`. -/
theorem last_one_of_tau_zero {s : List Nat} {M : Mountain} (hM : Canonical.build s = .ok M)
    {col : Column} {t : Cell} (hcol : M[M.size - 1]? = some col) (ht : col.back? = some t)
    (hτ : official t.row = 0) : s[M.size - 1]? = some 1 := by
  have hV := Canonical.build_valid_of_success hM
  obtain ⟨M', hM', _, hTM⟩ := build_total (build_success_legal hM)
  obtain rfl : M = M' := (Except.ok.inj (hM'.symm.trans hM)).symm
  obtain ⟨hx0, hcole⟩ := Classification.column_of_getElem? hcol
  have hCV : ColumnValid M (M.size - 1) col := by rw [← hcole]; exact hV _ hx0
  have hcs := hCV.size_ge_two
  have htT : col[col.size - 1]? = some t := by rw [Array.back?_eq_getElem?] at ht; exact ht
  have hsz : col.size = 2 := by
    by_contra hne
    obtain ⟨b, hb⟩ : ∃ b, col[1]? = some b :=
      ⟨col[1]'(by omega), Array.getElem?_eq_getElem (by omega)⟩
    have hlt := hCV.rows_strict 1 (col.size - 1) b t hb htT (by omega)
    rw [hCV.bottom_row b hb] at hlt
    exact Reconstruction.official_ne_zero hlt hτ
  obtain ⟨c, hcb, hc1⟩ := hTM _ hx0
  rw [hcole, ht] at hcb
  cases hcb
  have hsl : s.length = M.size := (Canonical.build_size hM).symm
  have hlt : M.size - 1 < s.length := by omega
  obtain ⟨col', hcol', hbv⟩ := build_bottom_at hM (List.getElem?_eq_getElem hlt)
  rw [hcol] at hcol'
  cases hcol'
  rw [hsz] at htT
  unfold bottomValue at hbv
  rw [htT] at hbv
  rw [List.getElem?_eq_getElem hlt, ← Option.some.inj hbv, hc1]

/-- **The seed step.** `[1, m + 1][1] = [1, m]`. -/
theorem expand_seed_one (m : Nat) (hm : 0 < m) :
    Official.expand [1, m + 1] 1 = .ok [1, m] := by
  have hL : Legal [1, m + 1] := Or.inr ⟨[m + 1], rfl, by simp⟩
  obtain ⟨out, hout⟩ := expand_total_legal hL 1
  obtain ⟨R, hR, hv⟩ := Reconstruction.expand_ok hout
  have hx0 : [1, m + 1].length - 1 < R.size := by
    by_contra hx0
    obtain ⟨M, hM, hcases⟩ := Reconstruction.expandDiagram_cases hR
    have hMs := Canonical.build_size hM
    rcases hcases with ⟨hs, _⟩ | ⟨_, col, t, hcol, ht, ⟨hdel, _⟩ | ⟨hτ, hn, root, _, hcr, hsz, _⟩⟩
    · cases hs
    · rcases hdel with h | h
      · have := last_one_of_tau_zero hM hcol ht h
        rw [hMs] at this
        simp at this
        omega
      · cases h
    · rw [hsz, Reconstruction.sum_blocks hcr hn] at hx0
      simp only [List.length_cons, List.length_nil] at hx0 hMs
      omega
  obtain ⟨M, _, _, root, hM, _, _, hTop, _, _, _, hsz⟩ := splice_data hR hx0
  have hMs := Canonical.build_size hM
  have hcr := hTop.lt
  simp only [List.length_cons, List.length_nil] at hMs
  have hlen := Reconstruction.valuesOf_length hv
  rw [hsz, hMs] at hlen
  have hroot : root.column = 0 := by omega
  rw [hroot] at hlen
  have hpre := expand_decrement hR hv hx0 (by simp)
  have e : ([1, m + 1].dropLast ++ [[1, m + 1].getLast (by simp) - 1]) = [1, m] := by simp
  rw [e] at hpre
  have heq := hpre.eq_of_length (by simp only [List.length_cons, List.length_nil]; omega)
  rw [hout, ← heq]

end WyPto.Total

#print axioms WyPto.Total.diagram_prefix
#print axioms WyPto.Total.expand_prefix
#print axioms WyPto.Total.expand_lex_lt
#print axioms WyPto.Total.expand_seed_one
