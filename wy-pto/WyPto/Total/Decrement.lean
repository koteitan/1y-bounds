import WyPto.Total.Main
import WyPto.Official.Recon.CrossPlainBlock0
import WyPto.Official.Recon.ParentBelowUpper
import WyPto.Official.Classification.Proofs.ChainsCanonParent
import WyPto.Official.Recon.ChainSplit
import WyPto.Official.Recon.JumpLawBase

/-!
# The first new value of the official expansion

`expand_decrement`: when `s[n]` copies (`n ≥ 1` and the top of the last column is not on the
bottom row), `s[n]` begins with `s` without its last term, followed by the last term minus one.

The new column `x₀` (block `0`) has the cells of `M(s)[x₀]` below the top `t`
(`block0_cells`, wy-wo-por), and above them the nodes of the root column `c_r` above the root
`ρ = t.left`, with the same left ends. Reading values downward (top value `1`, each value is the
value above plus the value of the stored parent of the node above):

* the copy of the part of `c_r` above `ρ` gives the value `v(ρ)` just below it, while in
  `M(s)[x₀]` the node below `t` has the value `1 + v(ρ)`;
* below that, the two columns have the same left ends, so the difference `1` stays down to the
  bottom.
-/

namespace WyPto.Total

open OmegaY OmegaY.Canonical OmegaY.Official OmegaY.Expansion
open OmegaY.Official.Recon OmegaY.Official.Reserve

/-! ## Values read downward -/

theorem chain_at {m : Mountain} {c : Column} (h : c.toList.IsChain (AdjacentSum m)) {k : Nat}
    {x y : Cell} (hx : c[k]? = some x) (hy : c[k + 1]? = some y) : AdjacentSum m x y := by
  obtain ⟨hk1, rfl⟩ := Array.getElem?_eq_some_iff.mp hy
  obtain ⟨hk, rfl⟩ := Array.getElem?_eq_some_iff.mp hx
  have := List.isChain_iff_getElem.mp h k (by simpa using hk1)
  simpa using this

/-- **Transport of values.** Two columns whose nodes above `a` and above `b` have the same
stored parents, with the same values, keep a difference `d` from their tops down to `a` and
`b`. -/
theorem value_transport {m1 m2 : Mountain} {c1 c2 : Column}
    (h1 : c1.toList.IsChain (AdjacentSum m1)) (h2 : c2.toList.IsChain (AdjacentSum m2))
    (hr1 : ∀ k x, 1 ≤ k → c1[k]? = some x → x.row ≠ 0)
    (hr2 : ∀ k x, 1 ≤ k → c2[k]? = some x → x.row ≠ 0) (d : Nat) :
    ∀ L a b, 1 ≤ a → 1 ≤ b → a + L < c1.size → b + L < c2.size →
      (∀ i, 1 ≤ i → i ≤ L → ∀ x y, c1[a + i]? = some x → c2[b + i]? = some y →
          ∃ r, x.left = some r ∧ y.left = some r ∧ lookup m1 r = lookup m2 r) →
      (∀ x y, c1[a + L]? = some x → c2[b + L]? = some y → x.value + d = y.value) →
      ∀ x y, c1[a]? = some x → c2[b]? = some y → x.value + d = y.value := by
  intro L
  induction L with
  | zero =>
    intro a b _ _ _ _ _ htop x y hx hy
    exact htop x y (by simpa using hx) (by simpa using hy)
  | succ L ih =>
    intro a b ha hb hs1 hs2 hl htop x y hx hy
    obtain ⟨x', hx'⟩ : ∃ x', c1[a + 1]? = some x' :=
      ⟨c1[a + 1]'(by omega), Array.getElem?_eq_getElem (by omega)⟩
    obtain ⟨y', hy'⟩ : ∃ y', c2[b + 1]? = some y' :=
      ⟨c2[b + 1]'(by omega), Array.getElem?_eq_getElem (by omega)⟩
    have hih := ih (a + 1) (b + 1) (by omega) (by omega) (by omega) (by omega)
      (fun i hi1 hiL x y hx hy => by
        have := hl (i + 1) (by omega) (by omega) x y
          (by rw [show a + (i + 1) = a + 1 + i by omega]; exact hx)
          (by rw [show b + (i + 1) = b + 1 + i by omega]; exact hy)
        exact this)
      (fun x y hx hy => htop x y
        (by rw [show a + (L + 1) = a + 1 + L by omega]; exact hx)
        (by rw [show b + (L + 1) = b + 1 + L by omega]; exact hy))
      x' y' hx' hy'
    obtain ⟨r, hr, hr', hlk⟩ := hl 1 le_rfl (by omega) x' y' hx' hy'
    obtain ⟨r1, p1, hl1, hp1, _, hv1⟩ := chain_at h1 hx hx' (hr1 a x ha hx)
    obtain ⟨r2, p2, hl2, hp2, _, hv2⟩ := chain_at h2 hy hy' (hr2 b y hb hy)
    rw [hr] at hl1
    rw [hr'] at hl2
    cases hl1
    cases hl2
    rw [hlk, hp2] at hp1
    cases hp1
    omega

/-- A node of a valid column above the phantom is not on row `0`. -/
theorem row_ne_zero_of_valid {m : Mountain} {c : Nat} {col : Column} (hV : ColumnValid m c col)
    {k : Nat} {x : Cell} (hk : 1 ≤ k) (hx : col[k]? = some x) : x.row ≠ 0 := by
  have hb : ∀ cell, col[1]? = some cell → cell.row = 1 := hV.bottom_row
  obtain ⟨b, hb1⟩ : ∃ b, col[1]? = some b := by
    obtain ⟨hk', _⟩ := Array.getElem?_eq_some_iff.mp hx
    exact ⟨col[1]'(by omega), Array.getElem?_eq_getElem (by omega)⟩
  rcases Nat.lt_or_ge 1 k with h | h
  · have := hV.rows_strict 1 k b x hb1 hx h
    rw [hb b hb1] at this
    intro h0
    rw [h0] at this
    exact absurd this (not_lt.mpr (Row.zero_le _))
  · have hk1 : k = 1 := by omega
    subst hk1
    rw [hb x hx]
    exact ne_of_gt Row.zero_lt_one

/-- Columns that agree read the same parents. -/
theorem lookup_congr {m1 m2 : Mountain} {r : Ref} (h : m1[r.column]? = m2[r.column]?) :
    lookup m1 r = lookup m2 r := by
  unfold lookup cellAt
  rw [h]

/-! ## Stored parents are the highest nodes below -/

theorem le_of_getLast? {l : List Ref} (hp : l.Pairwise (fun r r' => r.index < r'.index))
    {y x : Ref} (hy : l.getLast? = some y) (hx : x ∈ l) : x.index ≤ y.index := by
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hy
  rcases List.mem_append.mp hx with h | h
  · exact le_of_lt ((List.pairwise_append.mp hp).2.2 x h y List.mem_cons_self)
  · simp only [List.mem_singleton] at h
    rw [h]

theorem belowCandidates_pairwise (nodes : Column) (column : Nat) (ceiling : Row) :
    (belowCandidates nodes column ceiling).Pairwise (fun r r' => r.index < r'.index) := by
  unfold belowCandidates
  rw [List.pairwise_filterMap]
  refine List.Pairwise.imp (fun {a a'} h => ?_) (List.pairwise_lt_range (n := nodes.size))
  intro b hb b' hb'
  split at hb <;> split at hb' <;> simp only [Option.some.injEq, reduceCtorEq] at hb hb'
  subst hb
  subst hb'
  exact h

/-- **The left end of a canonical node is what `below` finds**, in any mountain with the same
column. -/
theorem below_eq_left {s : List Nat} {M : Mountain} (hb : Canonical.build s = .ok M)
    {c k : Nat} {cv : Cell} (hk : 1 ≤ k) (hcv : cell? M ⟨c, k⟩ = some cv)
    {a : Ref} (ha : cv.left = some a) {m : Mountain} (hm : m[a.column]? = M[a.column]?)
    {ref : Ref} (h : below m a.column cv.row = .ok ref) : ref = a := by
  have hraw : rawParent M ⟨c, k - 1⟩ = some a := by
    unfold rawParent
    unfold cell? at hcv
    cases hc : M[c]? with
    | none => rw [hc] at hcv; cases hcv
    | some col =>
      rw [hc] at hcv
      simp only [Option.bind_eq_bind, Option.bind_some] at hcv ⊢
      rw [show k - 1 + 1 = k by omega, hcv]
      exact ha
  have hv : cell? M ⟨(⟨c, k - 1⟩ : Ref).column, (⟨c, k - 1⟩ : Ref).index + 1⟩ = some cv := by
    simp only
    rw [show k - 1 + 1 = k by omega]
    exact hcv
  obtain ⟨cp, hcp, hlt, hmax⟩ := Classification.Proofs.canonical_rawParent_highest_below
    (build_success_legal hb) hb hv hraw
  obtain ⟨nodes, hnodes⟩ : ∃ nodes, M[a.column]? = some nodes := by
    unfold cell? at hcp
    cases hc : M[a.column]? with
    | none => rw [hc] at hcp; cases hcp
    | some col => exact ⟨col, rfl⟩
  have hcpn : nodes[a.index]? = some cp := by
    unfold cell? at hcp
    rw [hnodes] at hcp
    simpa using hcp
  rw [← hm] at hnodes
  have hlast := (below_iff_getLast hnodes).mp h
  have hmem : ref ∈ belowCandidates nodes a.column cv.row := List.mem_of_getLast? hlast
  obtain ⟨hrc, cell, hcell, hrow⟩ := mem_belowCandidates.mp hmem
  have hamem : a ∈ belowCandidates nodes a.column cv.row :=
    mem_belowCandidates.mpr ⟨rfl, cp, hcpn, hlt⟩
  have h1 := le_of_getLast? (belowCandidates_pairwise nodes a.column cv.row) hlast hamem
  have hcell' : cell? M ⟨a.column, ref.index⟩ = some cell := by
    unfold cell?
    rw [← hm, hnodes]
    simpa using hcell
  have h2 := hmax ref.index cell hcell' hrow
  obtain ⟨rc, ri⟩ := ref
  obtain ⟨ac, ai⟩ := a
  simp only at hrc h1 h2 ⊢
  subst hrc
  have : ri = ai := by omega
  subst this
  rfl

/-! ## The upper part reads the nodes above the root -/

theorem filter_eq_drop {α : Type} (p : α → Bool) (l : List α) (j : Nat)
    (h : ∀ i (hi : i < l.length), p l[i] = true ↔ j ≤ i) : l.filter p = l.drop j := by
  conv_lhs => rw [← List.take_append_drop j l]
  rw [List.filter_append]
  have h1 : (l.take j).filter p = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    simp only [List.length_take] at hi
    rw [List.getElem_take, h i (by omega)]
    omega
  have h2 : (l.drop j).filter p = l.drop j := by
    rw [List.filter_eq_self]
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    simp only [List.length_drop] at hi
    rw [List.getElem_drop, h (j + i) (by omega)]
    omega
  rw [h1, h2, List.nil_append]

/-! ## The bottom value of the column `x₀` -/

theorem lookup_of_cell? {M : Mountain} {r : Ref} {c : Cell} (h : cell? M r = some c) :
    lookup M r = .ok c := by
  unfold lookup
  have : cellAt M r = .ok c := by
    rw [cellAt_ok_iff]
    unfold cell? at h
    cases hc : M[r.column]? with
    | none => rw [hc] at h; cases h
    | some col => rw [hc] at h; exact ⟨col, rfl, by simpa using h⟩
  rw [this]
  rfl

theorem cell?_of_lookup {M : Mountain} {r : Ref} {c : Cell} (h : lookup M r = .ok c) :
    cell? M r = some c := by
  unfold lookup at h
  have h' : cellAt M r = .ok c := by
    cases hc : cellAt M r with
    | error e => rw [hc] at h; cases h
    | ok v => rw [hc] at h; cases h; rfl
  obtain ⟨col, hcol, hcell⟩ := cellAt_ok_iff.mp h'
  unfold cell?
  rw [hcol]
  simpa using hcell

theorem realNodes_length (M : Mountain) {c : Nat} {col : Column} (h : M[c]? = some col) :
    (realNodes M c).length = col.size - 1 := by
  unfold realNodes
  rw [h]
  simp

theorem realNodes_getElem {M : Mountain} {c : Nat} {col : Column} (h : M[c]? = some col) {i : Nat}
    (hi : i < (realNodes M c).length) :
    ∃ (hk : i + 1 < col.size), (realNodes M c)[i] = (⟨c, i + 1⟩, col[i + 1]) := by
  have e := realNodes_getElem? M c i
  rw [h, List.getElem?_eq_getElem hi] at e
  simp only [Option.bind_some] at e
  have hk : i + 1 < col.size := by rw [realNodes_length M h] at hi; omega
  rw [Array.getElem?_eq_getElem hk] at e
  exact ⟨hk, by simpa using e⟩

theorem upper_emit_ok {p : Ref × Cell} {e : Emit × Classification.Origin}
    (h : (do
      return ((⟨official p.2.row, some (← leftColumn p.2)⟩ : Emit), Classification.Origin.upper p.1) :
        Official.Result (Emit × Classification.Origin)) = Except.ok e) :
    ∃ a, p.2.left = some a ∧ e.1.row = official p.2.row ∧ e.1.leftColumn = some a.column := by
  unfold leftColumn at h
  cases hl : p.2.left with
  | none =>
    simp [Expansion.leftOf, hl, liftE, bind, Except.bind, Except.mapError, pure,
      Except.pure] at h
  | some a =>
    simp only [Expansion.leftOf, hl, liftE, bind, Except.bind, Except.mapError, pure,
      Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨a, rfl, rfl, rfl⟩

/-- **The bottom value of block `0`** is the bottom value of `M(s)[x₀]` minus one. -/
theorem block0_value {s : List Nat} {n : Nat} {R : Mountain}
    (hrun : Official.expandDiagram s n = .ok R) (hx0 : s.length - 1 < R.size) :
    ∃ M colM, Canonical.build s = .ok M ∧ M[s.length - 1]? = some colM ∧
      Inv M (M.size - 1) R ∧ ∃ x y, (R[s.length - 1]'hx0)[1]? = some x ∧ colM[1]? = some y ∧
        x.value + 1 = y.value := by
  obtain ⟨M, colM, t, root, hM, hcolM, ht, hTop, hCI, hI⟩ := run_new_column hrun hx0 le_rfl
  have hMs := Canonical.build_size hM
  have hV := Canonical.build_valid_of_success hM
  obtain ⟨M', hM', _, _, hB⟩ := run_basic hrun
  obtain rfl : M = M' := (Except.ok.inj (hM'.symm.trans hM)).symm
  have hSM := build_mountain_sums hM
  obtain ⟨M'', hM'', _, hTM⟩ := build_total (build_success_legal hM)
  obtain rfl : M = M'' := (Except.ok.inj (hM''.symm.trans hM)).symm
  have hcr : root.column < M.size - 1 := hTop.lt
  have hX : M.size - 1 < R.size := by omega
  refine ⟨M, colM, hM, by rw [← hMs]; exact hcolM, hI, ?_⟩
  have hRX' : R[s.length - 1]'hx0 = R[M.size - 1]'hX := by simp only [hMs]
  rw [hRX']
  -- the block-0 copy
  obtain ⟨i, x, _, hxb, hXe, hcopy⟩ := hCI.2.2 (M.size - 1) hX le_rfl
  obtain ⟨rfl, rfl⟩ := CrossPlain.block_zero_of_le hcr hxb hXe le_rfl
  obtain ⟨es, hes, hasm⟩ := Classification.copyColumn_emitsT hcopy
  have hRX : R[M.size - 1]? = some (R[M.size - 1]'hX) := Array.getElem?_eq_getElem hX
  obtain ⟨hiff, hsize, hcells, _⟩ :=
    CrossPlain.block0_cells hrun hTop hcolM hI hX hes hRX hasm
  set colX := R[M.size - 1]'hX with hcolX
  set ctx := Classification.ctxAt M R (M.size - 1) 0 root.column (M.size - 1 - root.column)
    (M.size - 1) (M.size - 1) with hctx
  obtain ⟨hszX, hcellX⟩ := JumpLaw.assemble_below hasm
  simp only [List.length_map] at hszX
  obtain ⟨lo, us, hlo, hus, rfl⟩ := CrossPlain.emitsT_parts hes
  have hloU := CrossPlain.lowerT_notUpper hlo
  have husU := CrossPlain.upperT_isUpper hus
  -- the column `x₀` of `M(s)` and its top
  obtain ⟨hx0M, hcolMe⟩ := Classification.column_of_getElem? hcolM
  have hCV : ColumnValid M (M.size - 1) colM := by rw [← hcolMe]; exact hV _ hx0M
  have hcsz := hCV.size_ge_two
  have htT : colM[colM.size - 1]? = some t := by
    rw [Array.back?_eq_getElem?] at ht
    exact ht
  have ht1 : (1 : Row) ≤ t.row := hTop.row_one_le
  have hT2 : 3 ≤ colM.size := by
    by_contra hlt
    have he : colM.size - 1 = 1 := by omega
    rw [he] at htT
    have := hCV.bottom_row t htT
    have hτ := hTop.real
    rw [this, Classification.official_one] at hτ
    exact hτ rfl
  -- the lower part has `|M(s)[x₀]| - 2` emits
  have hlolen : lo.length = colM.size - 2 := by
    have hes_len : colM.size - 2 ≤ (lo ++ us).length := by omega
    rcases lt_trichotomy lo.length (colM.size - 2) with h | h | h
    · exfalso
      have hk : lo.length < (lo ++ us).length := by omega
      have hu : (lo ++ us)[lo.length].2.isUpper = true := by
        rw [List.getElem_append_right (by omega)]
        exact husU _ (List.getElem_mem _)
      have := (hiff lo.length hk).mpr h
      rw [hu] at this
      exact absurd this (by decide)
    · exact h
    · exfalso
      have hk : colM.size - 2 < (lo ++ us).length := by simp; omega
      have hl : (lo ++ us)[colM.size - 2].2.isUpper = false := by
        rw [List.getElem_append_left (by omega)]
        exact hloU _ (List.getElem_mem _)
      have := (hiff (colM.size - 2) hk).mp hl
      omega
  -- the root and the nodes of the root column above it
  have hleft := hTop.left
  obtain ⟨colC, hcolC⟩ : ∃ colC, M[root.column]? = some colC :=
    ⟨M[root.column]'(by omega), Array.getElem?_eq_getElem (by omega)⟩
  have hraw : rawParent M ⟨M.size - 1, colM.size - 2⟩ = some root := by
    unfold rawParent
    simp only [hcolM, Option.bind_eq_bind, Option.bind_some]
    rw [show colM.size - 2 + 1 = colM.size - 1 by omega, htT]
    exact hleft
  have hvt : cell? M ⟨(⟨M.size - 1, colM.size - 2⟩ : Ref).column,
      (⟨M.size - 1, colM.size - 2⟩ : Ref).index + 1⟩ = some t := by
    unfold cell?
    simp only [hcolM, Option.bind_eq_bind, Option.bind_some]
    rw [show colM.size - 2 + 1 = colM.size - 1 by omega, htT]
  obtain ⟨cp, hcp, hcplt, hmax⟩ := Classification.Proofs.canonical_rawParent_highest_below
    (build_success_legal hM) hM hvt hraw
  have hcpC : colC[root.index]? = some cp := by
    unfold cell? at hcp
    rw [hcolC] at hcp
    simpa using hcp
  obtain ⟨hcrM, hcolCe⟩ := Classification.column_of_getElem? hcolC
  have hCC : ColumnValid M root.column colC := by rw [← hcolCe]; exact hV _ hcrM
  have hjC : root.index < colC.size := (Array.getElem?_eq_some_iff.mp hcpC).1
  have hj1 : 1 ≤ root.index := by
    obtain ⟨b, hb⟩ : ∃ b, colC[1]? = some b :=
      ⟨colC[1]'(by have := hCC.size_ge_two; omega), Array.getElem?_eq_getElem _⟩
    have hb1 := hCC.bottom_row b hb
    refine hmax 1 b (by unfold cell?; rw [hcolC]; simpa using hb) ?_
    rw [hb1]
    rcases lt_or_eq_of_le ht1 with h | h
    · exact h
    · exfalso
      have hτ := hTop.real
      rw [← h, Classification.official_one] at hτ
      exact hτ rfl
  -- the filter of the upper part is a drop
  have hfilter : (realNodes M root.column).filter
      (fun p => decide (official t.row ≤ official p.2.row)) =
      (realNodes M root.column).drop root.index := by
    apply filter_eq_drop
    intro q hq
    obtain ⟨hk, he⟩ := realNodes_getElem hcolC hq
    rw [he]
    simp only [decide_eq_true_eq]
    have hq1 : (1 : Row) ≤ colC[q + 1].row := by
      have := row_ne_zero_of_valid hCC (k := q + 1) (by omega) (Array.getElem?_eq_getElem hk)
      exact row_one_le_of_ne_zero this
    constructor
    · intro hge
      by_contra hlt
      have hle : q + 1 ≤ root.index := by omega
      have hrow : colC[q + 1].row ≤ cp.row := by
        rcases lt_or_eq_of_le hle with h | h
        · exact le_of_lt (hCC.rows_strict _ _ _ _ (Array.getElem?_eq_getElem hk) hcpC h)
        · have : colC[q + 1]? = some cp := by rw [h]; exact hcpC
          rw [Array.getElem?_eq_getElem hk] at this
          rw [Option.some.inj this]
      have := official_strictMono hq1 (lt_of_le_of_lt hrow hcplt)
      exact absurd hge (not_le.mpr this)
    · intro hjq
      apply official_mono ht1
      by_contra hlt
      have := hmax (q + 1) colC[q + 1] (by unfold cell?; rw [hcolC]; simp [hk])
        (lt_of_not_ge hlt)
      omega
  have hus' : ((realNodes M root.column).drop root.index).mapM (fun p : Ref × Cell => (do
      return ((⟨official p.2.row, some (← leftColumn p.2)⟩ : Emit), Classification.Origin.upper p.1) :
        Official.Result (Emit × Classification.Origin))) = Except.ok us := by
    have := hus
    unfold Classification.upperT at this
    rw [upperColumn_ctxAt, if_pos rfl] at this
    simp only [hctx, Classification.ctxAt] at this
    rw [hfilter] at this
    exact this
  obtain ⟨huslen, husel⟩ := Classification.mapM_except_spec _ _ _ hus'
  rw [List.length_drop, realNodes_length M hcolC] at huslen
  -- facts on the columns
  have hVX : ColumnValid R (M.size - 1) colX := hB.valid _ hX
  have hSX : colX.toList.IsChain (AdjacentSum R) := hB.sums _ hX
  have hSC : colC.toList.IsChain (AdjacentSum M) := by rw [← hcolCe]; exact hSM _ hcrM
  have hSMx : colM.toList.IsChain (AdjacentSum M) := by rw [← hcolMe]; exact hSM _ hx0M
  have hagree : ∀ c, c < M.size - 1 → R[c]? = M[c]? := hI.2.1
  have hXsize : colX.size = colM.size - 1 + (colC.size - 1 - root.index) := by
    rw [hszX, List.length_append, hlolen, huslen]
    omega
  obtain ⟨cx, hcxb, hcx1⟩ := hB.tops _ hX
  obtain ⟨cc, hccb, hcc1⟩ := hTM _ hcrM
  rw [hcolCe] at hccb
  obtain ⟨ct, hctb, hct1⟩ := hTM _ hx0M
  rw [hcolMe, ht] at hctb
  cases hctb
  rw [Array.back?_eq_getElem?] at hcxb hccb
  -- the upper part: from the node below the top copy up, `R[x₀]` reads `c_r` above the root
  have hU := value_transport hSX hSC (fun k x hk hx => row_ne_zero_of_valid hVX hk hx)
    (fun k x hk hx => row_ne_zero_of_valid hCC hk hx) 0 (colC.size - 1 - root.index)
    (colM.size - 2) root.index (by omega) hj1 (by omega) (by omega)
    (by
      intro i hi1 hiL x y hx hy
      have hk : colM.size - 3 + i < (lo ++ us).length := by
        rw [List.length_append, hlolen, huslen]; omega
      obtain ⟨cell, hcell, _, _, hcl⟩ := hcellX (colM.size - 3 + i) (by simpa using hk)
      rw [show colM.size - 3 + i + 1 = colM.size - 2 + i by omega, hx] at hcell
      cases hcell
      have hemit : ((lo ++ us).map Prod.fst)[colM.size - 3 + i]'(by simpa using hk) =
          (us[i - 1]'(by omega)).1 := by
        simp only [List.getElem_map]
        rw [List.getElem_append_right (by omega)]
        congr 2
        omega
      have hdrop : i - 1 < ((realNodes M root.column).drop root.index).length := by
        rw [List.length_drop, realNodes_length M hcolC]; omega
      have hg := husel (i - 1) hdrop (by omega)
      have hq : ((realNodes M root.column).drop root.index)[i - 1] =
          (realNodes M root.column)[root.index + (i - 1)]'(by
            rw [realNodes_length M hcolC]; omega) := by
        rw [List.getElem_drop]
      obtain ⟨hk', hqe⟩ := realNodes_getElem hcolC
        (i := root.index + (i - 1)) (by rw [realNodes_length M hcolC]; omega)
      rw [hq, hqe] at hg
      have hyi : colC[root.index + (i - 1) + 1] = y := by
        have := hy
        rw [show root.index + i = root.index + (i - 1) + 1 by omega,
          Array.getElem?_eq_getElem hk'] at this
        exact Option.some.inj this
      obtain ⟨a, ha, hrow, hlc⟩ := upper_emit_ok hg
      simp only [hyi] at ha hrow
      rw [hemit] at hcl
      obtain ⟨ref, href, hbelow⟩ := hcl a.column hlc
      have hy1 : (1 : Row) ≤ y.row := row_one_le_of_ne_zero
        (row_ne_zero_of_valid hCC (k := root.index + i) (by omega) hy)
      rw [hrow, Classification.stored_official hy1] at hbelow
      have hac : a.column < root.column :=
        (hCC.stored_valid (root.index + i) y a hy ha).1
      have hleg : JumpLaw.legCol ctx a.column = a.column := by
        simp only [JumpLaw.legCol, hctx, Classification.ctxAt, Nat.mul_zero, Nat.add_zero]
        split <;> rfl
      rw [hleg] at hbelow
      have hm : (ctx.result)[a.column]? = M[a.column]? := by
        simp only [hctx, Classification.ctxAt]
        rw [Array.getElem?_extract]
        simp only [Nat.zero_add]
        rw [if_pos (by omega)]
        exact hagree _ (by omega)
      have hcv : cell? M ⟨root.column, root.index + i⟩ = some y := by
        unfold cell?
        rw [hcolC]
        simpa using hy
      have hra := below_eq_left hM (by omega) hcv ha hm hbelow
      subst hra
      exact ⟨ref, href, ha, lookup_congr (hagree _ (by omega))⟩)
    (by
      intro x y hx hy
      rw [show colM.size - 2 + (colC.size - 1 - root.index) = colX.size - 1 by omega,
        hcxb] at hx
      rw [show root.index + (colC.size - 1 - root.index) = colC.size - 1 by omega,
        hccb] at hy
      cases hx
      cases hy
      rw [hcx1, hcc1])
  -- the node below the top in both columns
  obtain ⟨m1, hm1⟩ : ∃ m1, colM[colM.size - 2]? = some m1 :=
    ⟨colM[colM.size - 2]'(by omega), Array.getElem?_eq_getElem (by omega)⟩
  obtain ⟨x1, hx1⟩ : ∃ x1, colX[colM.size - 2]? = some x1 :=
    ⟨colX[colM.size - 2]'(by omega), Array.getElem?_eq_getElem (by omega)⟩
  have hx1v := hU x1 cp hx1 hcpC
  have hadj := chain_at hSMx hm1 (by rw [show colM.size - 2 + 1 = colM.size - 1 by omega]; exact htT)
    (row_ne_zero_of_valid hCV (by omega) hm1)
  obtain ⟨ref, parent, href, hpar, _, hval⟩ := hadj
  rw [hleft] at href
  cases href
  have hpc := cell?_of_lookup hpar
  rw [hcp] at hpc
  cases hpc
  -- the lower part
  have hL := value_transport hSX hSMx (fun k x hk hx => row_ne_zero_of_valid hVX hk hx)
    (fun k x hk hx => row_ne_zero_of_valid hCV hk hx) 1 (colM.size - 3) 1 1 le_rfl le_rfl
    (by omega) (by omega)
    (by
      intro i hi1 hiL x y hx hy
      obtain ⟨h1, h2, _, hle⟩ := hcells (1 + i) (by omega) (by omega)
      rw [Array.getElem?_eq_getElem h1] at hx
      rw [Array.getElem?_eq_getElem h2] at hy
      cases hx
      cases hy
      obtain ⟨r, hr⟩ := hCV.stored_exists (1 + i) colM[1 + i] (Array.getElem?_eq_getElem h2)
        (by omega) (by omega)
      have hrc := (hCV.stored_valid (1 + i) colM[1 + i] r (Array.getElem?_eq_getElem h2) hr).1
      exact ⟨r, by rw [hle]; exact hr, hr, lookup_congr (hagree _ hrc)⟩)
    (by
      intro x y hx hy
      rw [show 1 + (colM.size - 3) = colM.size - 2 by omega] at hx hy
      rw [hx1] at hx
      rw [hm1] at hy
      cases hx
      cases hy
      rw [hval, hct1]
      omega)
  obtain ⟨xb, hxb⟩ : ∃ xb, colX[1]? = some xb :=
    ⟨colX[1]'(by omega), Array.getElem?_eq_getElem (by omega)⟩
  obtain ⟨yb, hyb⟩ : ∃ yb, colM[1]? = some yb :=
    ⟨colM[1]'(by omega), Array.getElem?_eq_getElem (by omega)⟩
  exact ⟨xb, yb, hxb, hyb, hL xb yb hxb hyb⟩

/-- **The first change of the values.** When `s[n]` copies (its diagram is longer than
`|s| - 1`), `s[n]` begins with `s` without its last term, then the last term minus one. -/
theorem expand_decrement {s : List Nat} {n : Nat} {R : Mountain} {out : List Nat}
    (hrun : Official.expandDiagram s n = .ok R) (hv : Expansion.valuesOf R = .ok out)
    (hx0 : s.length - 1 < R.size) (hs : s ≠ []) :
    List.IsPrefix (s.dropLast ++ [s.getLast hs - 1]) out := by
  obtain ⟨M, colM, hM, hcolM, hI, x, y, hx, hy, hxy⟩ := block0_value hrun hx0
  have hMs := Canonical.build_size hM
  have hlen := Reconstruction.valuesOf_length hv
  -- the new value
  obtain ⟨v, hov, hbv⟩ := Reconstruction.bottomValue_at hv
    (Array.getElem?_eq_getElem hx0 : R[s.length - 1]? = some (R[s.length - 1]'hx0))
  have hvx : v = x.value := by
    unfold bottomValue at hbv
    rw [hx] at hbv
    exact (Option.some.inj hbv).symm
  -- the old value
  have hsl : s[s.length - 1]? = some (s.getLast hs) := by
    rw [List.getLast_eq_getElem]
    exact List.getElem?_eq_getElem _
  obtain ⟨col', hcol', hbv'⟩ := build_bottom_at hM hsl
  rw [hcolM] at hcol'
  cases hcol'
  have hyv : y.value = s.getLast hs := by
    unfold bottomValue at hbv'
    rw [hy] at hbv'
    exact Option.some.inj hbv'
  -- the prefix
  have hA : Classification.AgreeBelow M R (s.length - 1) := by
    intro c hc
    exact (hI.2.1 c (by omega)).symm
  have hpre := Classification.values_prefix hM hA (by omega) hv
  rw [List.prefix_iff_eq_take]
  simp only [List.length_append, List.length_dropLast, List.length_singleton]
  rw [show s.length - 1 + 1 = (s.length - 1) + 1 from rfl, List.take_add_one, hpre,
    List.dropLast_eq_take, hov]
  simp only [Option.toList_some]
  rw [hvx]
  congr 2
  omega

end WyPto.Total

#print axioms WyPto.Total.block0_value
#print axioms WyPto.Total.expand_decrement
