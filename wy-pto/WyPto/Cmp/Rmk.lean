import WyPto.Cmp.S2
import WyPto.Total.Decrement
import WyPto.Official.Classification.Proofs.NonTopRecon

/-!
# (R_mk) column by column (notes/12-leaves.md, Proposition 10.27)

`HypRmk` says that on official-generated inputs the marker rule (`mkDiagram`) builds the weak output
mountain (Phyrion's `Expansion.expandDiagram`). The proof of Proposition 10.27 compares the two
programs column by column from the left. This file does the bookkeeping of the two loops:

* `forIn_extract_ok`: a `for` loop that pushes the columns of a fixed mountain `T` one after the
  other returns a prefix of `T`;
* `mkRun_ok`: if every column `X` of `T` from `x₀` on is the marker column made from the prefix of
  `T` left of `X`, the marker run returns the prefix of `T` of the output length.
-/

namespace WyPto.Cmp

open OmegaY OmegaY.Canonical OmegaY.Official
open OmegaY.Official.Reconstruction (bind_ok liftE_ok mapError_ok)
open OmegaY.Expansion.Dynamics (Expr)

/-! ## Loops that push the columns of a fixed mountain -/

theorem extract_push_get {β : Type} (T : Array β) {n : Nat} (hn : n < T.size) :
    (T.extract 0 n).push T[n] = T.extract 0 (n + 1) := by
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [Array.size_push, Array.size_extract] at h1 h2
    rw [Array.getElem_push]
    split
    · simp only [Array.getElem_extract]
    · rename_i h
      simp only [Array.size_extract] at h
      simp only [Array.getElem_extract]
      congr 1
      omega

/-- A `for` loop whose step at `a` pushes the columns `Pos a, …, Pos a + L a - 1` of `T`. -/
theorem forIn_extract_ok {α β ε : Type} (T : Array β) (Pos L : α → Nat) :
    ∀ (l : List α) (f : α → Array β → Except ε (ForInStep (Array β))) (n : Nat),
      (∀ (h : 0 < l.length), Pos l[0] = n) →
      (∀ k (hk : k + 1 < l.length), Pos l[k + 1] = Pos l[k] + L l[k]) →
      n + (l.map L).sum ≤ T.size →
      (∀ a ∈ l, Pos a + L a ≤ T.size →
        f a (T.extract 0 (Pos a)) = .ok (.yield (T.extract 0 (Pos a + L a)))) →
      forIn l (T.extract 0 n) f = .ok (T.extract 0 (n + (l.map L).sum))
  | [], f, n, _, _, _, _ => by simp; rfl
  | a :: l, f, n, h0, hch, hsz, hf => by
    rw [List.forIn_cons]
    have ha : Pos a = n := h0 (by simp)
    simp only [List.map_cons, List.sum_cons] at hsz
    have hfa := hf a List.mem_cons_self (by omega)
    rw [ha] at hfa
    rw [hfa]
    have ih := forIn_extract_ok T Pos L l f (n + L a)
      (fun h => by
        have := hch 0 (by simp; omega)
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at this
        rw [this, ha])
      (fun k hk => by
        have := hch (k + 1) (by simp; omega)
        simpa using this)
      (by omega) (fun b hb => hf b (List.mem_cons_of_mem _ hb))
    simp only [bind, Except.bind]
    rw [ih]
    simp only [List.map_cons, List.sum_cons, Nat.add_assoc]

/-! ## The marker run from a target mountain -/

/-- The first output column of block `i`. -/
def blockStart (cr x0 i : Nat) : Nat := if i = 0 then x0 else cr + 1 + (x0 - cr) * i

theorem blockColumns_length {cr x0 copies i : Nat} :
    (blockColumns cr x0 copies i).length =
      if i = 0 then 1 else if i < copies then x0 - cr else x0 - cr - 1 := by
  unfold blockColumns
  split
  · simp
  · simp

theorem blockColumns_sum {cr x0 m : Nat} (hcr : cr < x0) (hm : m ≠ 0) :
    ∀ k, k ≤ m → ((List.range (k + 1)).map (fun i => (blockColumns cr x0 m i).length)).sum =
      if k < m then 1 + (x0 - cr) * k else (x0 - cr) * m := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [List.sum_cons, List.sum_nil, blockColumns_length, if_pos rfl]
    rw [if_pos (by omega)]
    simp
  | succ k ih =>
    intro hk
    rw [List.range_succ, List.map_append, List.sum_append, ih (by omega), if_pos (by omega)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, blockColumns_length,
      if_neg (show k + 1 ≠ 0 by omega)]
    have h1 : (x0 - cr) * (k + 1) = (x0 - cr) * k + (x0 - cr) := Nat.mul_succ _ _
    by_cases hlt : k + 1 < m
    · rw [if_pos hlt, if_pos hlt]; omega
    · rw [if_neg hlt, if_neg hlt]
      obtain rfl : m = k + 1 := by omega
      omega

theorem mem_blockColumns {cr x0 copies i x : Nat} (h : x ∈ blockColumns cr x0 copies i) :
    (i = 0 ∧ x = x0) ∨ (i ≠ 0 ∧ cr + 1 ≤ x ∧
      x < cr + 1 + (if i < copies then x0 - cr else x0 - cr - 1)) := by
  unfold blockColumns at h
  split at h
  · left; simp at h; exact ⟨by assumption, h⟩
  · right
    rw [List.mem_range'_1] at h
    exact ⟨by assumption, h.1, h.2⟩

set_option maxHeartbeats 1000000 in
/-- **The marker run from a target mountain**: if each column `X ≥ x₀` of `T` below the output
length is the column made by the oracles from the prefix of `T` left of `X`, the run returns that
prefix of `T`. -/
theorem runO_ok {O : Oracles} {s : List Nat} {m : Nat} {M : Mountain} {col : Column} {t : Cell}
    {root : Ref} (hM : Canonical.build s = .ok M) (hs : s ≠ []) (hcol : M[M.size - 1]? = some col)
    (ht : col.back? = some t) (hτ : official t.row ≠ 0) (hm : m ≠ 0) (hroot : t.left = some root)
    (hcr : root.column < M.size - 1) {T : Mountain}
    (hT : M.size - 1 + (M.size - 1 - root.column) * m ≤ T.size)
    (hpre : T.extract 0 (M.size - 1) = M.extract 0 (M.size - 1))
    (hcols : ∀ X (hX : X < T.size), M.size - 1 ≤ X →
      X < M.size - 1 + (M.size - 1 - root.column) * m →
      copyColumnO O (ctxAt M root.column (M.size - 1) (T.extract 0 X) X) (official t.row) =
        .ok T[X]) :
    expandDiagramO O s m = .ok (T.extract 0 (M.size - 1 + (M.size - 1 - root.column) * m)) := by
  have hcolAt : Expansion.columnAt M (M.size - 1) = .ok col := by
    unfold Expansion.columnAt; rw [hcol]
  have htop : Expansion.top col = .ok t := by
    unfold Expansion.top; rw [ht]
  have hleft : Expansion.leftOf t = .ok root := by
    unfold Expansion.leftOf; rw [hroot]
  have hsE : s.isEmpty = false := by
    cases s with
    | nil => exact absurd rfl hs
    | cons _ _ => rfl
  unfold expandDiagramO
  simp only [hM, Except.mapError, liftE, hsE, hcolAt, htop, hleft, hτ, hm, or_self,
    bind, Except.bind, pure, Except.pure, Bool.false_eq_true, if_false, hcr, not_true_eq_false]
  rw [← hpre]
  have hw : 0 < M.size - 1 - root.column := by omega
  have hwm : M.size - 1 - root.column ≤ (M.size - 1 - root.column) * m :=
    Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hm)
  rw [forIn_extract_ok T (blockStart root.column (M.size - 1))
    (fun i => (blockColumns root.column (M.size - 1) m i).length)]
  · rw [blockColumns_sum hcr hm m le_rfl, if_neg (lt_irrefl _)]
  · intro _; simp [blockStart]
  · intro k hk
    simp only [List.length_range] at hk
    simp only [List.getElem_range, blockStart, blockColumns_length, if_neg (show k + 1 ≠ 0 by omega)]
    have h1 : (M.size - 1 - root.column) * (k + 1) =
        (M.size - 1 - root.column) * k + (M.size - 1 - root.column) := Nat.mul_succ _ _
    by_cases hk0 : k = 0
    · subst hk0; simp; omega
    · rw [if_neg hk0, if_neg hk0, if_pos (by omega)]; omega
  · rw [blockColumns_sum hcr hm m le_rfl, if_neg (lt_irrefl _)]; exact hT
  · intro i hi hsz
    have him : i < m + 1 := List.mem_range.mp hi
    rw [forIn_extract_ok T (fun x => x + (M.size - 1 - root.column) * i) (fun _ => 1)]
    · simp only [List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_one]
    · intro h
      unfold blockColumns blockStart
      split
      · simp; omega
      · simp
    · intro k hk
      unfold blockColumns at hk ⊢
      split
      · rename_i h0; simp [h0] at hk
      · simp only [List.getElem_range']; omega
    · simp only [List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_one]; exact hsz
    · intro x hx hszx
      have hmem := mem_blockColumns hx
      have hX : x + (M.size - 1 - root.column) * i < T.size := by omega
      have hsize : (T.extract 0 (x + (M.size - 1 - root.column) * i)).size =
          x + (M.size - 1 - root.column) * i := by simp; omega
      have hctx : ctxAt M root.column (M.size - 1) (T.extract 0 (x + (M.size - 1 - root.column) * i))
          (x + (M.size - 1 - root.column) * i) =
          ⟨M, T.extract 0 (x + (M.size - 1 - root.column) * i), x, i, root.column,
            M.size - 1 - root.column, M.size - 1⟩ := by
        simp only [ctxAt, blockOf_spec hcr hx]
        congr 1
        omega
      have hlo : M.size - 1 ≤ x + (M.size - 1 - root.column) * i := by
        rcases hmem with ⟨rfl, rfl⟩ | ⟨hi0, hx1, _⟩
        · omega
        · have : M.size - 1 - root.column ≤ (M.size - 1 - root.column) * i :=
            Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hi0)
          omega
      have hhi : x + (M.size - 1 - root.column) * i <
          M.size - 1 + (M.size - 1 - root.column) * m := by
        rcases hmem with ⟨rfl, rfl⟩ | ⟨hi0, hx1, hx2⟩
        · simp; omega
        · by_cases hlt : i < m
          · rw [if_pos hlt] at hx2
            have : (M.size - 1 - root.column) * i + (M.size - 1 - root.column) ≤
                (M.size - 1 - root.column) * m := by
              rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hlt
            omega
          · rw [if_neg hlt] at hx2
            obtain rfl : i = m := by omega
            omega
      have hc := hcols _ hX hlo hhi
      rw [hctx] at hc
      simp only [hsize, ne_eq, not_true_eq_false, if_false, hc]
      rw [extract_push_get T hX]


/-! ## The weak run -/

/-- An invariant of a successful `for` loop that knows the position of the step. -/
theorem forIn_invariant_idx {α γ ε : Type} (P : Nat → γ → Prop) :
    ∀ (l : List α) (f : α → γ → Except ε (ForInStep γ)) (n : Nat),
      (∀ k (hk : k < l.length) b y, P (n + k) b → f l[k] b = .ok y →
        ∃ b', y = .yield b' ∧ P (n + k + 1) b') →
      ∀ {init r : γ}, P n init → forIn l init f = .ok r → P (n + l.length) r
  | [], f, n, _, init, r, hi, h => by
      have h' : (Except.ok init : Except ε γ) = .ok r := h
      cases h'
      simpa using hi
  | a :: l, f, n, hf, init, r, hi, h => by
      rw [List.forIn_cons] at h
      obtain ⟨y, hy, h⟩ := bind_ok h
      obtain ⟨b', rfl, hb'⟩ := hf 0 (by simp) init y (by simpa using hi) (by simpa using hy)
      have hf' : ∀ k (hk : k < l.length) b y, P (n + 1 + k) b → f l[k] b = .ok y →
          ∃ b', y = .yield b' ∧ P (n + 1 + k + 1) b' := by
        intro k hk b y hb hy
        have e1 : n + 1 + k = n + (k + 1) := by omega
        rw [e1] at hb ⊢
        exact hf (k + 1) (by simp; omega) b y hb (by simpa using hy)
      have := forIn_invariant_idx P l f (n + 1) hf' (by simpa using hb') h
      have e : n + 1 + l.length = n + (a :: l).length := by simp; omega
      rw [← e]; exact this

theorem extract_push_self {β : Type} (S : Array β) (c : β) : (S.push c).extract 0 S.size = S := by
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [Array.size_extract, Array.size_push] at h1 h2
    simp only [Array.getElem_extract]
    rw [Array.getElem_push_lt (by omega)]
    simp

theorem extract_push_le {β : Type} (S : Array β) (c : β) {n : Nat} (hn : n ≤ S.size) :
    (S.push c).extract 0 n = S.extract 0 n := by
  apply Array.ext
  · simp; omega
  · intro i h1 h2
    simp only [Array.size_extract, Array.size_push] at h1 h2
    simp only [Array.getElem_extract]
    rw [Array.getElem_push_lt (by omega)]

/-- `below` reads one column only. -/
theorem below_congr {M M' : Mountain} {c : Nat} (h : M[c]? = M'[c]?) (ceil : Row) :
    Expansion.below M c ceil = Expansion.below M' c ceil := by
  have hcol : Expansion.columnAt M c = Expansion.columnAt M' c := by
    unfold Expansion.columnAt; rw [h]
  have hl : ∀ i, Expansion.lookup M ⟨c, i⟩ = Expansion.lookup M' ⟨c, i⟩ := by
    intro i
    unfold Expansion.lookup Canonical.cellAt
    simp only [h]
  unfold Expansion.below
  simp only [hcol, hl]

/-- **The columns of the weak run**: the first `x₀ + 1` columns are those of `M(s⁻)`, and each
later column `X` is `copyColumn` from the prefix left of `X`, with the references read from the
boundary column `c_r + i·w` of its block `i`. -/
def WCols (Mr : Mountain) (marked : Array (List Ref)) (boundaries : List Row) (cr x0 : Nat)
    (R : Mountain) : Prop :=
  x0 + 1 ≤ R.size ∧ R.extract 0 (x0 + 1) = Mr.extract 0 (x0 + 1) ∧
    ∀ X (hX : X < R.size), x0 < X → ∃ refs,
      boundaries.mapM (Expansion.below (R.extract 0 X) (cr + (x0 - cr) * blockOf cr x0 X)) =
        .ok refs ∧
      Expansion.copyColumn (R.extract 0 X) marked refs (X - (x0 - cr) * blockOf cr x0 X)
        (blockOf cr x0 X * (x0 - cr)) cr = .ok R[X]

theorem wcols_push {Mr : Mountain} {marked : Array (List Ref)} {boundaries : List Row}
    {cr x0 : Nat} {S : Mountain} {col : Column} (hS : WCols Mr marked boundaries cr x0 S)
    (hX : x0 < S.size) {refs : List Ref}
    (hrefs : boundaries.mapM (Expansion.below S (cr + (x0 - cr) * blockOf cr x0 S.size)) =
      .ok refs)
    (hcol : Expansion.copyColumn S marked refs (S.size - (x0 - cr) * blockOf cr x0 S.size)
      (blockOf cr x0 S.size * (x0 - cr)) cr = .ok col) :
    WCols Mr marked boundaries cr x0 (S.push col) := by
  obtain ⟨h1, h2, h3⟩ := hS
  refine ⟨by simp; omega, by rw [extract_push_le S col (by omega)]; exact h2, ?_⟩
  intro X hXs hX0
  simp only [Array.size_push] at hXs
  rcases Nat.lt_or_ge X S.size with hlt | hge
  · obtain ⟨r, hr1, hr2⟩ := h3 X hlt hX0
    refine ⟨r, ?_, ?_⟩
    · rw [extract_push_le S col (by omega)]; exact hr1
    · rw [extract_push_le S col (by omega), Array.getElem_push_lt hlt]; exact hr2
  · obtain rfl : X = S.size := by omega
    refine ⟨refs, ?_, ?_⟩
    · rw [extract_push_self]; exact hrefs
    · rw [extract_push_self, Array.getElem_push_eq]; exact hcol


set_option maxHeartbeats 1000000 in
/-- One block of the weak run. -/
theorem wcols_copyBlock {Mr : Mountain} {marked : Array (List Ref)} {boundaries : List Row}
    {cr x0 b : Nat} {S S' : Mountain} (hcr : cr < x0) (hb : b ≠ 0)
    (hS : WCols Mr marked boundaries cr x0 S) (hsize : S.size = cr + (x0 - cr) * b + 1)
    (h : Expansion.copyBlock S marked boundaries cr (x0 - cr) b = .ok S') :
    WCols Mr marked boundaries cr x0 S' ∧ S'.size = S.size + (x0 - cr) := by
  unfold Expansion.copyBlock at h
  obtain ⟨refs, hrefs, h⟩ := bind_ok h
  obtain ⟨S'', hloop, h⟩ := bind_ok h
  cases h
  have := forIn_invariant_idx
    (fun k S0 => WCols Mr marked boundaries cr x0 S0 ∧ S0.extract 0 S.size = S ∧
      S0.size = S.size + k) (List.range (x0 - cr)) _ 0 ?_ ⟨hS, by simp, rfl⟩ hloop
  · simp only [Nat.zero_add, List.length_range] at this
    exact ⟨this.1, this.2.2⟩
  intro k hk S0 y hP hy
  simp only [List.length_range] at hk
  simp only [Nat.zero_add] at hP
  obtain ⟨hW, hpre, hsz⟩ := hP
  simp only [List.getElem_range] at hy
  split at hy
  · obtain ⟨_, h1, _⟩ := bind_ok hy
    cases h1
  · rename_i hchk
    obtain ⟨c, hc, hy⟩ := bind_ok hy
    cases hy
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · have hX : S0.size = (cr + k + 1) + (x0 - cr) * b := by omega
      have hbo : blockOf cr x0 S0.size = b := by
        rw [hX]; exact blockOf_at (by omega) (by omega) hb
      have hwb : (x0 - cr) ≤ (x0 - cr) * b := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hb)
      apply wcols_push hW (by omega) (refs := refs)
      · rw [hbo]
        have hfun : Expansion.below S0 (cr + (x0 - cr) * b) = Expansion.below S (S.size - 1) := by
          funext ceil
          rw [show S.size - 1 = cr + (x0 - cr) * b by omega]
          apply below_congr
          rw [← hpre]
          simp only [Array.getElem?_extract]
          split
          · simp
          · rename_i hn; simp at hn; omega
        rw [hfun]; exact hrefs
      · rw [hbo, show S0.size - (x0 - cr) * b = cr + k + 1 by omega]
        exact hc
    · rw [extract_push_le S0 c (by omega)]; exact hpre
    · simp; omega


/-- The boundary rows of the weak run. -/
def weakBoundaries (t : Cell) (root : Ref) (rc : Column) : List Row :=
  t.row :: ((rc.toList.take (root.index + 1)).reverse.filterMap fun cell =>
    if cell.row = 0 then none else some cell.row)

/-- The decremented sequence `s⁻` of the weak run. -/
def reducedOf (values : List Nat) : List Nat :=
  values.take (values.length - 1) ++ [values.getLast?.getD 1 - 1]

set_option maxHeartbeats 1000000 in
/-- **The weak run** on a sequence whose last entry is not `1`. -/
theorem weak_run {values : List Nat} {copies : Nat} {Rw : Mountain}
    (h : Expansion.expandDiagram values copies = .ok Rw) (hne : values ≠ [])
    (hlast : values.getLast? ≠ some 1) (hc : copies ≠ 0) :
    ∃ M col t root rc Mr marked R, Canonical.build values = .ok M ∧
      M[M.size - 1]? = some col ∧ col.back? = some t ∧ t.left = some root ∧
      root.column < M.size - 1 ∧ M[root.column]? = some rc ∧
      Canonical.build (reducedOf values) = .ok Mr ∧ Expansion.markers Mr root = .ok marked ∧
      WCols Mr marked (weakBoundaries t root rc) root.column (M.size - 1) R ∧
      R.size = M.size + (M.size - 1 - root.column) * copies ∧ Rw = R.pop := by
  unfold Expansion.expandDiagram at h
  obtain ⟨M, hM, h⟩ := bind_ok h
  have hM' := mapError_ok hM
  have hdeg : ¬ (values.isEmpty = true ∨ values.getLast? = some 1 ∨ copies = 0) := by
    rintro (h1 | h1 | h1)
    · exact hne (List.isEmpty_iff.mp h1)
    · exact hlast h1
    · exact hc h1
  rw [if_neg hdeg] at h
  obtain ⟨col, hcol, h⟩ := bind_ok h
  obtain ⟨t, ht, h⟩ := bind_ok h
  obtain ⟨root, hroot, h⟩ := bind_ok h
  have hcol' : M[M.size - 1]? = some col := by
    unfold Expansion.columnAt at hcol
    split at hcol
    · cases hcol; assumption
    · cases hcol
  have ht' : col.back? = some t := by
    unfold Expansion.top at ht
    split at ht
    · cases ht; assumption
    · cases ht
  have hroot' : t.left = some root := by
    unfold Expansion.leftOf at hroot
    split at hroot
    · cases hroot; assumption
    · cases hroot
  split at h
  · obtain ⟨_, h1, _⟩ := bind_ok h
    cases h1
  rename_i hcr
  have hcr' : root.column < M.size - 1 := not_not.mp hcr
  obtain ⟨rc, hrc, h⟩ := bind_ok h
  have hrc' : M[root.column]? = some rc := by
    unfold Expansion.columnAt at hrc
    split at hrc
    · cases hrc; assumption
    · cases hrc
  obtain ⟨rootCell, _, h⟩ := bind_ok h
  obtain ⟨Mr, hMr, h⟩ := bind_ok h
  have hMr' := mapError_ok hMr
  obtain ⟨_, _, h⟩ := bind_ok h
  split at h
  · obtain ⟨_, h1, _⟩ := bind_ok h
    cases h1
  obtain ⟨marked, hmarked, h⟩ := bind_ok h
  obtain ⟨R, hloop, h⟩ := bind_ok h
  cases h
  have hsM := Canonical.build_size hM'
  have hsMr := Canonical.build_size hMr'
  have hlen : (reducedOf values).length = values.length := by
    unfold reducedOf
    simp only [List.length_append, List.length_take, List.length_singleton]
    have : values.length ≠ 0 := by simpa using hne
    omega
  have hsz : Mr.size = M.size := by
    rw [hsMr, hsM]
    exact hlen
  have hinv := forIn_invariant_idx
    (fun k R => WCols Mr marked (weakBoundaries t root rc) root.column (M.size - 1) R ∧
      R.size = M.size + (M.size - 1 - root.column) * k) (List.range copies) _ 0 ?_
    ⟨⟨by omega, rfl, fun X hX hX0 => by omega⟩, by simp [hsz]⟩ hloop
  · simp only [Nat.zero_add, List.length_range] at hinv
    exact ⟨M, col, t, root, rc, Mr, marked, R, hM', hcol', ht', hroot', hcr', hrc', hMr', hmarked,
      hinv.1, hinv.2, rfl⟩
  intro k hk S y hP hy
  simp only [List.length_range] at hk
  simp only [Nat.zero_add] at hP
  simp only [List.getElem_range] at hy
  obtain ⟨S', hS', hy⟩ := bind_ok hy
  cases hy
  have hb := wcols_copyBlock (b := k + 1) hcr' (by omega) hP.1 (by
    rw [hP.2, Nat.mul_succ]; omega) hS'
  refine ⟨_, rfl, hb.1, ?_⟩
  simp only [Nat.zero_add]
  rw [hb.2, hP.2, Nat.mul_succ]
  omega


/-! ## The last entry and `τ` -/

theorem tau_zero_of_last_one {front : List Nat} {M : Mountain} {col : Column} {t : Cell}
    (hM : Canonical.build (front ++ [1]) = .ok M) (hcol : M[M.size - 1]? = some col)
    (ht : col.back? = some t) : official t.row = 0 := by
  obtain ⟨col', hcol', hrow⟩ := Dimension.last_column_one hM
  rw [hcol] at hcol'
  cases hcol'
  rw [hrow t ht]
  exact Dimension.official_one

theorem tau_ne_zero_of_last {values : List Nat} {M : Mountain} {col : Column} {t : Cell}
    (hL : Canonical.Legal values) (hM : Canonical.build values = .ok M)
    (hcol : M[M.size - 1]? = some col) (ht : col.back? = some t) {last : Nat}
    (hlast : values.getLast? = some last) (h1 : last ≠ 1) : official t.row ≠ 0 := by
  have hV := build_valid_of_success hM
  obtain ⟨M', hM', _, hTops⟩ := Canonical.build_total hL
  rw [hM] at hM'
  cases hM'
  have hsz := Canonical.build_size hM
  have hne : values ≠ [] := by rintro rfl; simp at hlast
  have hlen : 0 < values.length := List.length_pos_of_ne_nil hne
  have hx : M.size - 1 < M.size := by omega
  have hcolM : M[M.size - 1] = col := by
    rw [Array.getElem?_eq_getElem hx] at hcol; exact Option.some.inj hcol
  -- the top has value `1`
  obtain ⟨top, htop, htop1⟩ := hTops (M.size - 1) hx
  rw [hcolM, ht] at htop
  cases htop
  -- the bottom has value `last`
  have hv : values[M.size - 1]? = some last := by
    rw [hsz, ← List.getLast?_eq_getElem?]; exact hlast
  obtain ⟨column, hcolumn, hbot⟩ := Canonical.build_bottom_at hM hv
  rw [hcol] at hcolumn
  cases hcolumn
  unfold Canonical.bottomValue at hbot
  cases hc1 : col[1]? with
  | none => rw [hc1] at hbot; cases hbot
  | some c1 =>
  rw [hc1] at hbot
  have hc1v : c1.value = last := Option.some.inj hbot
  have hVc := hV (M.size - 1) hx
  rw [hcolM] at hVc
  have hsize1 : 1 < col.size := (Array.getElem?_eq_some_iff.mp hc1).1
  have hback : col[col.size - 1]? = some t := by
    rw [← ht, Array.back?_eq_getElem?]
  have hsize : 2 < col.size := by
    by_contra hle
    have : col.size = 2 := by omega
    rw [this] at hback
    simp only [show 2 - 1 = 1 from rfl] at hback
    rw [hc1, Option.some.injEq] at hback
    subst hback
    exact h1 (hc1v.symm.trans htop1)
  have hrow := hVc.rows_strict 1 (col.size - 1) c1 t hc1 hback (by omega)
  rw [hVc.bottom_row c1 hc1] at hrow
  have := Recon.official_strictMono (le_refl (1 : Row)) hrow
  rw [Dimension.official_one] at this
  exact ne_of_gt this


/-! ## The degenerate cases -/

theorem weak_degenerate {values : List Nat} {copies : Nat} {Rw : Mountain}
    (h : Expansion.expandDiagram values copies = .ok Rw)
    (hd : values.isEmpty = true ∨ values.getLast? = some 1 ∨ copies = 0) :
    ∃ M, Canonical.build values = .ok M ∧ Rw = M.pop := by
  unfold Expansion.expandDiagram at h
  obtain ⟨M, hM, h⟩ := bind_ok h
  rw [if_pos hd] at h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  exact ⟨M, mapError_ok hM, h.symm⟩

theorem mk_tau_zero {s : List Nat} {m : Nat} {M : Mountain} {col : Column} {t : Cell}
    (hM : Canonical.build s = .ok M) (hs : s ≠ []) (hcol : M[M.size - 1]? = some col)
    (ht : col.back? = some t) (hτ : official t.row = 0) : mkDiagram s m = .ok M.pop := by
  have hcolAt : Expansion.columnAt M (M.size - 1) = .ok col := by
    unfold Expansion.columnAt; rw [hcol]
  have htop : Expansion.top col = .ok t := by
    unfold Expansion.top; rw [ht]
  have hsE : s.isEmpty = false := by
    cases s with
    | nil => exact absurd rfl hs
    | cons _ _ => rfl
  unfold mkDiagram expandDiagramO
  simp only [hM, Except.mapError, liftE, hsE, hcolAt, htop, hτ, true_or, bind, Except.bind,
    pure, Except.pure, Bool.false_eq_true, if_false, if_true]

theorem last_top {values : List Nat} {M : Mountain} (hM : Canonical.build values = .ok M)
    (hne : values ≠ []) : ∃ col t, M[M.size - 1]? = some col ∧ col.back? = some t := by
  have hV := build_valid_of_success hM
  have hsz := Canonical.build_size hM
  have hlen : 0 < values.length := List.length_pos_of_ne_nil hne
  have hx : M.size - 1 < M.size := by omega
  have hVc := hV (M.size - 1) hx
  have h2 := hVc.size_ge_two
  refine ⟨M[M.size - 1], M[M.size - 1][M[M.size - 1].size - 1]'(by omega),
    Array.getElem?_eq_getElem hx, ?_⟩
  rw [Array.back?_eq_getElem?]
  exact Array.getElem?_eq_getElem _

theorem getElem?_of_extract_eq {β : Type} {A B : Array β} {n i : Nat}
    (h : A.extract 0 n = B.extract 0 n) (hi : i < n) (hA : n ≤ A.size) (hB : n ≤ B.size) :
    A[i]? = B[i]? := by
  have := congrArg (fun C : Array β => C[i]?) h
  simp only [Array.getElem?_extract] at this
  rw [if_pos (by omega), if_pos (by omega)] at this
  simpa using this

theorem pop_eq_extract {β : Type} (R : Array β) : R.pop = R.extract 0 (R.size - 1) := by
  apply Array.ext
  · simp
  · intro i h1 h2
    simp [Array.getElem_pop, Array.getElem_extract]

/-! ## (R_mk) from two column statements -/

/-- **(R_mk) at the column `x₀`**: the block-`0` column of the marker rule is the column `x₀` of
`M(s⁻)`. -/
def HypRmkX0 : Prop :=
  ∀ (v : Expr), WyPto.Dyn.Generated v → ∀ (M Mr : Mountain) (col : Column) (t : Cell)
    (root : Ref) (c : Column),
    Canonical.build v.val = .ok M → M[M.size - 1]? = some col → col.back? = some t →
    t.left = some root → official t.row ≠ 0 → root.column < M.size - 1 →
    Canonical.build (reducedOf v.val) = .ok Mr → Mr[M.size - 1]? = some c →
    copyColumnO mkOracles (ctxAt M root.column (M.size - 1) (Mr.extract 0 (M.size - 1))
      (M.size - 1)) (official t.row) = .ok c

/-- **(R_mk) at a column `X > x₀`** (the step of Proposition 10.27): from the prefix of the weak run
left of `X`, the marker rule makes the column `X` of the weak run. -/
def HypRmkCol : Prop :=
  ∀ (v : Expr), WyPto.Dyn.Generated v → ∀ (M Mr R : Mountain) (col rc : Column) (t : Cell)
    (root : Ref) (marked : Array (List Ref)),
    Canonical.build v.val = .ok M → M[M.size - 1]? = some col → col.back? = some t →
    t.left = some root → official t.row ≠ 0 → root.column < M.size - 1 →
    M[root.column]? = some rc → Canonical.build (reducedOf v.val) = .ok Mr →
    Expansion.markers Mr root = .ok marked →
    WCols Mr marked (weakBoundaries t root rc) root.column (M.size - 1) R →
    ∀ X (hX : X < R.size), M.size - 1 < X →
      copyColumnO mkOracles (ctxAt M root.column (M.size - 1) (R.extract 0 X) X)
        (official t.row) = .ok R[X]

set_option maxHeartbeats 1000000 in
/-- **(R_mk) column by column.** -/
theorem hypRmk_of_cols (h0 : HypRmkX0) (h1 : HypRmkCol) : HypRmk := by
  intro v hv m hm Rw hRw
  have hL := v.property
  by_cases hne : v.val = []
  · obtain ⟨M, hM, rfl⟩ := weak_degenerate hRw (Or.inl (by rw [hne]; rfl))
    rw [hne] at hM ⊢
    have hM0 : M = #[] := by
      have : Canonical.build ([] : List Nat) = .ok #[] := rfl
      rw [this] at hM; exact (Except.ok.inj hM).symm
    subst hM0
    rfl
  obtain ⟨last, hlast⟩ : ∃ last, v.val.getLast? = some last := by
    cases h : v.val.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp h) hne
    | some a => exact ⟨a, rfl⟩
  have hdecomp : v.val = v.val.dropLast ++ [last] := by
    rw [List.getLast?_eq_some_iff] at hlast
    obtain ⟨ys, hys⟩ := hlast
    conv_lhs => rw [hys]
    rw [hys, List.dropLast_concat]
  by_cases h1l : last = 1
  · subst h1l
    obtain ⟨M, hM, rfl⟩ := weak_degenerate hRw (Or.inr (Or.inl hlast))
    obtain ⟨col, t, hcol, ht⟩ := last_top hM hne
    have hM1 : Canonical.build (v.val.dropLast ++ [1]) = .ok M := by rw [← hdecomp]; exact hM
    exact mk_tau_zero hM hne hcol ht (tau_zero_of_last_one hM1 hcol ht)
  -- the main case
  obtain ⟨M, col, t, root, rc, Mr, marked, R, hM, hcol, ht, hroot, hcr, hrc, hMr, hmarked, hW,
    hRs, rfl⟩ := weak_run hRw hne (by rw [hlast]; simpa using h1l) (by omega)
  have hτ := tau_ne_zero_of_last hL hM hcol ht hlast h1l
  have hsz := Canonical.build_size hM
  have hszr := Canonical.build_size hMr
  have hlen : 0 < v.val.length := List.length_pos_of_ne_nil hne
  have hrlen : (reducedOf v.val).length = v.val.length := by
    unfold reducedOf
    simp only [List.length_append, List.length_take, List.length_singleton]
    omega
  obtain ⟨hW1, hW2, _⟩ := hW
  -- the columns left of `x₀` agree with `M`
  have hMr' : Canonical.build (v.val.dropLast ++ [v.val.getLast?.getD 1 - 1]) = .ok Mr := by
    unfold reducedOf at hMr; rw [← List.dropLast_eq_take] at hMr; exact hMr
  have hM' : Canonical.build (v.val.dropLast ++ [last]) = .ok M := by rw [← hdecomp]; exact hM
  have hRMr : ∀ i, i < M.size → R[i]? = Mr[i]? := fun i hi =>
    getElem?_of_extract_eq hW2 (by omega) hW1 (by omega)
  have hpre : R.extract 0 (M.size - 1) = M.extract 0 (M.size - 1) := by
    apply Array.ext
    · simp; omega
    · intro i h1 h2
      simp only [Array.size_extract] at h1 h2
      simp only [Array.getElem_extract, Nat.zero_add]
      have e2 := Canonical.build_changed_last_preserves_prefix hMr' hM'
        (column := i) (by simp only [List.length_dropLast]; omega)
      have e : R[i]? = M[i]? := (hRMr i (by omega)).trans e2
      rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem (by omega)] at e
      exact Option.some.inj e
  have hrun := runO_ok (O := mkOracles) (m := m) hM hne hcol ht hτ (by omega) hroot hcr
    (T := R) (by omega) hpre (by
      intro X hX hX0 _
      rcases Nat.lt_or_ge (M.size - 1) X with hlt | hge
      · exact h1 v hv M Mr R col rc t root marked hM hcol ht hroot hτ hcr hrc hMr hmarked
          ⟨hW1, hW2, by assumption⟩ X hX hlt
      · obtain rfl : X = M.size - 1 := by omega
        have hext : R.extract 0 (M.size - 1) = Mr.extract 0 (M.size - 1) := by
          apply Array.ext
          · simp; omega
          · intro i h1 h2
            simp only [Array.size_extract] at h1 h2
            simp only [Array.getElem_extract, Nat.zero_add]
            have e := hRMr i (by omega)
            rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem (by omega)] at e
            exact Option.some.inj e
        rw [hext]
        exact h0 v hv M Mr col t root R[M.size - 1] hM hcol ht hroot hτ hcr hMr
          (by rw [← hRMr _ (by omega)]; exact Array.getElem?_eq_getElem hX))
  show expandDiagramO mkOracles v.val m = .ok R.pop
  rw [hrun, pop_eq_extract]
  congr 2
  omega


/-- **Top theorem**: `|official| = |weak|` from (R_mk) at `x₀`, (R_mk) at the later columns, and
`HypTRw`. -/
theorem omegaType_eq_weak_of_RmkCols_TR (h0 : HypRmkX0) (h1 : HypRmkCol)
    (htr : WyPto.Chain.HypTRw) : WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_Rmk_TR (hypRmk_of_cols h0 h1) htr


/-! ## The column `x₀` -/

theorem reducedOf_eq {s : List Nat} (hne : s ≠ []) :
    reducedOf s = s.dropLast ++ [s.getLast hne - 1] := by
  unfold reducedOf
  rw [← List.dropLast_eq_take, List.getLast?_eq_getLast hne]
  rfl

theorem extract_eq_of_getElem? {β : Type} {A B : Array β} {n : Nat} (hA : n ≤ A.size)
    (hB : n ≤ B.size) (h : ∀ i, i < n → A[i]? = B[i]?) : A.extract 0 n = B.extract 0 n := by
  apply Array.ext
  · simp; omega
  · intro i h1 h2
    simp only [Array.size_extract] at h1 h2
    simp only [Array.getElem_extract, Nat.zero_add]
    have e := h i (by omega)
    rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem (by omega)] at e
    exact Option.some.inj e

set_option maxHeartbeats 1000000 in
/-- **The official block-`0` column is the column `x₀` of `M(s⁻)`** (the official reconstruction
`reconstructionHolds` and the first change of the values `expand_decrement`). -/
theorem off_block0 {s : List Nat} {M Mr : Mountain} {col : Column} {t : Cell} {root : Ref}
    {c : Column} (hM : Canonical.build s = .ok M) (hne : s ≠ [])
    (hcol : M[M.size - 1]? = some col) (ht : col.back? = some t) (hroot : t.left = some root)
    (hτ : official t.row ≠ 0) (hcr : root.column < M.size - 1)
    (hMr : Canonical.build (reducedOf s) = .ok Mr) (hc : Mr[M.size - 1]? = some c) :
    copyColumnO offOracles (ctxAt M root.column (M.size - 1) (Mr.extract 0 (M.size - 1))
      (M.size - 1)) (official t.row) = .ok c := by
  obtain ⟨Ro, hRo, _⟩ := Total.expandDiagram_total hM hne 1
  have hRo' : expandDiagramO offOracles s 1 = .ok Ro := by rw [expandDiagramO_off]; exact hRo
  obtain ⟨M', hM', hcases⟩ := expandDiagramO_cases hRo'
  rw [hM] at hM'
  cases hM'
  rcases hcases with ⟨hs, _⟩ | ⟨_, col', t', hcol', ht', hcases⟩
  · exact absurd hs hne
  rw [hcol] at hcol'
  cases hcol'
  rw [ht] at ht'
  cases ht'
  rcases hcases with ⟨h0, _⟩ | ⟨_, _, root', hroot', _, hsize, hCF⟩
  · rcases h0 with h0 | h0
    · exact absurd h0 hτ
    · cases h0
  rw [hroot] at hroot'
  cases hroot'
  have hsM := Canonical.build_size hM
  have hlen : 0 < s.length := List.length_pos_of_ne_nil hne
  have hx0 : M.size - 1 < Ro.size := by
    rw [hsize, show List.range (1 + 1) = [0, 1] from rfl]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, blockColumns_length]
    simp
  obtain ⟨hCF1, hCF2, hCF3⟩ := hCF
  have hcolX := hCF3 (M.size - 1) hx0 le_rfl
  beta_reduce at hcolX
  -- the prefix left of `x₀`
  have hMr' : Canonical.build (s.dropLast ++ [s.getLast hne - 1]) = .ok Mr := by
    rw [← reducedOf_eq hne]; exact hMr
  have hM'' : Canonical.build (s.dropLast ++ [s.getLast hne]) = .ok M := by
    rw [List.dropLast_append_getLast]; exact hM
  have hsMr := Canonical.build_size hMr'
  simp only [List.length_append, List.length_dropLast, List.length_singleton] at hsMr
  have hpre : Ro.extract 0 (M.size - 1) = Mr.extract 0 (M.size - 1) := by
    apply extract_eq_of_getElem? (by omega) (by omega)
    intro i hi
    rw [hCF2 i hi]
    exact Canonical.build_changed_last_preserves_prefix hM'' hMr'
      (by simp only [List.length_dropLast]; omega)
  rw [hpre] at hcolX
  rw [hcolX]
  -- the column `x₀` of the output
  obtain ⟨out, hv⟩ := Classification.Proofs.ChainCorr.NonTop.valuesOf_of_run hM hRo
  have hbo := Recon.FinalStageF.reconstructionHolds s 1 Ro out hRo hv
  have hpfx := Total.expand_decrement hRo hv (by omega) hne
  obtain ⟨rest, hrest⟩ := hpfx
  rw [← hrest] at hbo
  have hMr0 : Canonical.build (s.dropLast ++ [s.getLast hne - 1] ++ []) = .ok Mr := by
    rw [List.append_nil]; exact hMr'
  have e := Canonical.build_common_prefix hbo hMr0 (column := M.size - 1)
    (by simp only [List.length_append, List.length_dropLast, List.length_singleton]; omega)
  rw [hc, Array.getElem?_eq_getElem hx0] at e
  rw [Option.some.inj e]

/-- **Block `0` of the marker rule**: at the column `x₀` (block `0`), the marker rule makes the same
column as the official rule. -/
def HypMkOff0 : Prop :=
  ∀ (v : Expr), WyPto.Dyn.Generated v → ∀ (M : Mountain) (col : Column) (t : Cell) (root : Ref),
    Canonical.build v.val = .ok M → M[M.size - 1]? = some col → col.back? = some t →
    t.left = some root → official t.row ≠ 0 → root.column < M.size - 1 →
    copyColumnO mkOracles (ctxAt M root.column (M.size - 1) (M.extract 0 (M.size - 1))
      (M.size - 1)) (official t.row) =
    copyColumnO offOracles (ctxAt M root.column (M.size - 1) (M.extract 0 (M.size - 1))
      (M.size - 1)) (official t.row)

theorem hypRmkX0_of_mkOff0 (h : HypMkOff0) : HypRmkX0 := by
  intro v hv M Mr col t root c hM hcol ht hroot hτ hcr hMr hc
  have hne : v.val ≠ [] := by
    rintro he
    rw [he] at hM
    have : Canonical.build ([] : List Nat) = .ok #[] := rfl
    rw [this] at hM
    cases hM
    simp at hcol
  have hsM := Canonical.build_size hM
  have hlen : 0 < v.val.length := List.length_pos_of_ne_nil hne
  have hMr' : Canonical.build (v.val.dropLast ++ [v.val.getLast hne - 1]) = .ok Mr := by
    rw [← reducedOf_eq hne]; exact hMr
  have hM'' : Canonical.build (v.val.dropLast ++ [v.val.getLast hne]) = .ok M := by
    rw [List.dropLast_append_getLast]; exact hM
  have hsMr := Canonical.build_size hMr'
  simp only [List.length_append, List.length_dropLast, List.length_singleton] at hsMr
  have hpre : Mr.extract 0 (M.size - 1) = M.extract 0 (M.size - 1) := by
    apply extract_eq_of_getElem? (by omega) (by omega)
    intro i hi
    exact Canonical.build_changed_last_preserves_prefix hMr' hM''
      (by simp only [List.length_dropLast]; omega)
  have hoff := off_block0 hM hne hcol ht hroot hτ hcr hMr hc
  rw [hpre] at hoff ⊢
  rw [h v hv M col t root hM hcol ht hroot hτ hcr]
  exact hoff

/-- **Top theorem**: `|official| = |weak|` from block `0` of the marker rule, (R_mk) at the later
columns, and `HypTRw`. -/
theorem omegaType_eq_weak_of_Off0_Col_TR (h0 : HypMkOff0) (h1 : HypRmkCol)
    (htr : WyPto.Chain.HypTRw) : WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_RmkCols_TR (hypRmkX0_of_mkOff0 h0) h1 htr

end WyPto.Cmp

#print axioms WyPto.Cmp.runO_ok
#print axioms WyPto.Cmp.weak_run
#print axioms WyPto.Cmp.hypRmk_of_cols
#print axioms WyPto.Cmp.omegaType_eq_weak_of_RmkCols_TR
#print axioms WyPto.Cmp.off_block0
#print axioms WyPto.Cmp.omegaType_eq_weak_of_Off0_Col_TR
