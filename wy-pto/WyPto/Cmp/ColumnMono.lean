import OmegaY.Canonical.Prefix
import OmegaY.Canonical.Locality
import OmegaY.Canonical.Fuel
import OmegaY.Canonical.Invariant
import OmegaY.Canonical.Normal

/-!
# Canonical columns are monotone in their value (07-psi Lemma 5.6, one direction)

On a fixed left mountain `L`, the canonical column of value `v` is grown from the bottom: the
parent of the next cell is the first cell with a positive value below the current value on the
chain of `Q` steps (`nextCandidate`) from the current cell, and the next row is
`Row.B child.row parent.row`.

`ColLt a b` is the column order `◁` of 10-kk Proposition 10.8: at the first index where the
(row, stored left endpoint) pairs differ, `a` has no cell, or `a` has the higher row, or the rows
are equal and the left endpoint of `a` is in a smaller column.

`buildColumn_colLt`: for values `v < v'`, the canonical columns satisfy `ColLt`. The proof
compares the two searches step by step:

* the two searches walk the same `Q` chain, since they start from cells with the same row and left
  endpoint and then stay in `L`;
* the search with the larger threshold stops at or before the other one (`firstSmaller_cmp`);
* along the `Q` chain the columns strictly decrease and the rows do not increase
  (`step_spec`, `path_spec`), so a later parent has a smaller column and a lower row, and by
  `Row.B_max` the next row is at least as high.
-/

namespace WyPto.Cmp

open OmegaY OmegaY.Canonical

/-- The part of a cell that the canonical search reads: the row and the stored left endpoint. -/
def RL (c : Cell) : Row × Option Ref := (c.row, c.left)

/-- **The column order `◁`** (10-kk Proposition 10.8). -/
def ColLt (a b : Column) : Prop :=
  ∃ k : Nat, (∀ j : Nat, j < k → (a[j]?).map RL = (b[j]?).map RL) ∧
    ((a[k]? = none ∧ ∃ y, b[k]? = some y) ∨
     ∃ (x y : Cell), a[k]? = some x ∧ b[k]? = some y ∧
       (y.row < x.row ∨
        (x.row = y.row ∧ ∃ (p q : Ref), x.left = some p ∧ y.left = some q ∧ p.column < q.column)))

private theorem colLt_at_ne {a b : Column} {k : Nat}
    (h : (a[k]? = none ∧ ∃ y, b[k]? = some y) ∨
     ∃ (x y : Cell), a[k]? = some x ∧ b[k]? = some y ∧
       (y.row < x.row ∨
        (x.row = y.row ∧ ∃ (p q : Ref), x.left = some p ∧ y.left = some q ∧ p.column < q.column))) :
    (a[k]?).map RL ≠ (b[k]?).map RL := by
  rcases h with ⟨ha, y, hb⟩ | ⟨x, y, ha, hb, hr | ⟨_, p, q, hp, hq, hpq⟩⟩
  · rw [ha, hb]; simp
  · rw [ha, hb]
    intro he
    simp only [Option.map_some, Option.some.injEq, RL, Prod.mk.injEq] at he
    rw [he.1] at hr
    exact lt_irrefl _ hr
  · rw [ha, hb]
    intro he
    simp only [Option.map_some, Option.some.injEq, RL, Prod.mk.injEq] at he
    rw [hp, hq, Option.some.injEq] at he
    rw [he.2] at hpq
    exact lt_irrefl _ hpq

/-- `◁` is asymmetric. -/
theorem ColLt.asymm {a b : Column} (h : ColLt a b) (h' : ColLt b a) : False := by
  obtain ⟨k, hpre, hk⟩ := h
  obtain ⟨k', hpre', hk'⟩ := h'
  rcases lt_trichotomy k k' with hlt | heq | hgt
  · exact colLt_at_ne hk (hpre' k hlt).symm
  · subst heq
    rcases hk with ⟨ha, y, hb⟩ | ⟨x, y, ha, hb, hr⟩
    · rcases hk' with ⟨hb', _⟩ | ⟨x', y', hb', ha', _⟩
      · rw [hb] at hb'; cases hb'
      · rw [ha] at ha'; cases ha'
    · rcases hk' with ⟨hb', _⟩ | ⟨x', y', hb', ha', hr'⟩
      · rw [hb] at hb'; cases hb'
      · rw [hb, Option.some.injEq] at hb'
        rw [ha, Option.some.injEq] at ha'
        subst hb'
        subst ha'
        rcases hr with hr | ⟨hxy, p, q, hp, hq, hpq⟩
        · rcases hr' with hr' | ⟨hxy', _⟩
          · exact lt_asymm hr hr'
          · rw [hxy'] at hr; exact lt_irrefl _ hr
        · rcases hr' with hr' | ⟨_, p', q', hp', hq', hpq'⟩
          · rw [hxy] at hr'; exact lt_irrefl _ hr'
          · rw [hp, Option.some.injEq] at hq'
            rw [hq, Option.some.injEq] at hp'
            subst hq'
            subst hp'
            omega
  · exact colLt_at_ne hk' (hpre k' hgt).symm

theorem ColLt.ne {a b : Column} (h : ColLt a b) : a ≠ b := by
  rintro rfl
  exact h.asymm h

/-! ## One `Q` step -/

/-- One step of the canonical search. -/
def Step (M : Mountain) (a b : Ref) : Prop := nextCandidate M a = .ok b

/-- The climb stops at its start, or at a cell of the list whose row is at most the ceiling. -/
theorem climb_spec (ceiling : Row) : ∀ (l : List Cell) (idx : Nat),
    idx ≤ climb ceiling idx l ∧ climb ceiling idx l ≤ idx + l.length ∧
      (climb ceiling idx l = idx ∨
        ∃ h : climb ceiling idx l - idx - 1 < l.length,
          (l[climb ceiling idx l - idx - 1]'h).row ≤ ceiling)
  | [], idx => by simp [climb]
  | next :: rest, idx => by
      by_cases hn : next.row ≤ ceiling
      · have ih := climb_spec ceiling rest (idx + 1)
        have he : climb ceiling idx (next :: rest) = climb ceiling (idx + 1) rest := by
          simp [climb, hn]
        rw [he]
        obtain ⟨h1, h2, h3⟩ := ih
        refine ⟨by omega, by simp only [List.length_cons]; omega, Or.inr ?_⟩
        by_cases hc : climb ceiling (idx + 1) rest = idx + 1
        · refine ⟨by simp only [List.length_cons]; omega, ?_⟩
          have hz : climb ceiling (idx + 1) rest - idx - 1 = 0 := by omega
          simp only [hz, List.getElem_cons_zero]
          exact hn
        · obtain ⟨hl, hrow⟩ := h3.resolve_left hc
          have hz : climb ceiling (idx + 1) rest - idx - 1 =
              (climb ceiling (idx + 1) rest - (idx + 1) - 1) + 1 := by omega
          refine ⟨by simp only [List.length_cons]; omega, ?_⟩
          simp only [hz, List.getElem_cons_succ]
          exact hrow
      · have he : climb ceiling idx (next :: rest) = idx := by simp [climb, hn]
        rw [he]
        simp

/-- The stored left endpoint of the cell at `r` is a cell whose row is at most the cell's row. -/
def LeftLeAt (M : Mountain) (r : Ref) : Prop :=
  ∀ c, cellAt M r = .ok c → ∀ l, c.left = some l → ∀ lc, cellAt M l = .ok lc → lc.row ≤ c.row

/-- **One `Q` step.** It moves to a smaller column, to a cell, and (when the left endpoint of the
current cell is not higher than it) to a row at most the current row. -/
theorem step_spec {M : Mountain} {a b : Ref} {ca : Cell} (ha : cellAt M a = .ok ca)
    (h : Step M a b) :
    b.column < a.column ∧ ∃ cb, cellAt M b = .ok cb ∧ (LeftLeAt M a → cb.row ≤ ca.row) := by
  refine ⟨nextCandidate_column_lt h, ?_⟩
  unfold Step nextCandidate at h
  rw [ha] at h
  cases hl : ca.left with
  | none => simp [hl] at h
  | some left =>
    by_cases hlt : left.column < a.column
    · have hNot : ¬ a.column ≤ left.column := by omega
      cases hp : cellAt M left with
      | error e => simp [hl, hNot, hp] at h
      | ok lc =>
        cases hcol : M[left.column]? with
        | none => simp [hl, hNot, hp, hcol] at h
        | some column =>
          have hb : (⟨left.column, climb ca.row left.index
              (column.toList.drop (left.index + 1))⟩ : Ref) = b := by
            simpa [hl, hNot, hp, hcol] using h
          subst hb
          have hli : left.index < column.size := by
            unfold cellAt at hp
            rw [hcol] at hp
            cases hci : column[left.index]? with
            | none => simp [hci] at hp
            | some _ => exact (Array.getElem?_eq_some_iff.mp hci).1
          obtain ⟨hge, hle, hcase⟩ := climb_spec ca.row (column.toList.drop (left.index + 1))
            left.index
          have hlen : (column.toList.drop (left.index + 1)).length = column.size - (left.index + 1) := by
            simp
          have hks : climb ca.row left.index (column.toList.drop (left.index + 1)) < column.size := by
            rw [hlen] at hle
            omega
          set k := climb ca.row left.index (column.toList.drop (left.index + 1)) with hk
          refine ⟨column[k], ?_, ?_⟩
          · simp [cellAt, hcol, hks]
          · intro hLe
            by_cases hk0 : k = left.index
            · have hlk : column[k] = lc := by
                unfold cellAt at hp
                rw [hcol] at hp
                have : column[left.index]? = some lc := by
                  cases hci : column[left.index]? with
                  | none => simp [hci] at hp
                  | some c' => simp [hci] at hp; rw [hp]
                have hk' : k = left.index := hk0
                simp only [hk'] at *
                exact Option.some.inj ((Array.getElem?_eq_getElem hli).symm.trans this)
              rw [hlk]
              exact hLe ca ha left hl lc hp
            · obtain ⟨hl', hrow⟩ := hcase.resolve_left hk0
              have hgt : left.index < k := by omega
              have he : (column.toList.drop (left.index + 1))[k - left.index - 1]'hl' = column[k] := by
                simp only [List.getElem_drop, Array.getElem_toList]
                congr 1
                omega
              rw [he] at hrow
              exact hrow
    · have hle : a.column ≤ left.column := by omega
      simp [hl, hle] at h

/-- Along a chain of `Q` steps the columns strictly decrease and, when every cell met has its left
endpoint not higher than itself, the rows do not increase. -/
theorem path_spec {M : Mountain} {a b : Ref} (h : Relation.TransGen (Step M) a b) :
    ∀ {ca : Cell}, cellAt M a = .ok ca →
      b.column < a.column ∧ ∃ cb, cellAt M b = .ok cb ∧
        (LeftLeAt M a → (∀ r : Ref, r.column < a.column → LeftLeAt M r) → cb.row ≤ ca.row) := by
  induction h with
  | single hs =>
    intro ca ha
    obtain ⟨hc, cb, hb, hr⟩ := step_spec ha hs
    exact ⟨hc, cb, hb, fun h0 _ => hr h0⟩
  | tail _ hs ih =>
    intro ca ha
    obtain ⟨hc1, cm, hm, hr1⟩ := ih ha
    obtain ⟨hc2, cb, hb, hr2⟩ := step_spec hm hs
    refine ⟨by omega, cb, hb, fun h0 hL => ?_⟩
    exact (hr2 (hL _ hc1)).trans (hr1 h0 hL)

/-! ## Two thresholds -/

theorem firstSmaller_transGen {M : Mountain} {th : Nat} {a p : Ref}
    (h : FirstSmaller M th a p) : Relation.TransGen (Step M) a p := by
  induction h with
  | hit hNext _ _ _ => exact .single hNext
  | skip hNext _ _ _ ih => exact .head hNext ih

/-- **The search with the larger threshold stops at or before the other one.** -/
theorem firstSmaller_cmp {M : Mountain} {th th' : Nat} {a p p' : Ref}
    (h : FirstSmaller M th a p) (h' : FirstSmaller M th' a p') (hle : th ≤ th') :
    p' = p ∨ Relation.TransGen (Step M) p' p := by
  induction h generalizing p' with
  | @hit cur found cell hNext hCell hPos hSmall =>
    cases h' with
    | hit hNext' _ _ _ =>
      left
      rw [hNext] at hNext'
      exact (Except.ok.inj hNext').symm
    | skip hNext' hCell' hReject' _ =>
      rw [hNext] at hNext'
      cases (Except.ok.inj hNext')
      rw [hCell] at hCell'
      cases (Except.ok.inj hCell')
      exact absurd ⟨hPos, by omega⟩ hReject'
  | @skip cur next found cell hNext hCell hReject hRest ih =>
    cases h' with
    | hit hNext' _ _ _ =>
      right
      rw [hNext] at hNext'
      cases (Except.ok.inj hNext')
      exact firstSmaller_transGen hRest
    | skip hNext' _ _ hRest' =>
      rw [hNext] at hNext'
      cases (Except.ok.inj hNext')
      exact ih hRest'

theorem firstSmaller_value {M : Mountain} {th : Nat} {a p : Ref} {c : Cell}
    (h : FirstSmaller M th a p) (hc : cellAt M p = .ok c) : 0 < c.value ∧ c.value < th := by
  obtain ⟨c', hc', h1, h2⟩ := h.result
  rw [hc] at hc'
  cases hc'
  exact ⟨h1, h2⟩

/-! ## Searches on two mountains with the same left part -/

/-- `nextCandidate` reads only the row and the left endpoint of the current cell and the columns
left of it. -/
theorem nextCandidate_congr {M M' : Mountain} {a : Ref} {c1 c2 : Cell}
    (h1 : cellAt M a = .ok c1) (h2 : cellAt M' a = .ok c2) (hrl : RL c1 = RL c2)
    (hcols : ∀ col, col < a.column → M[col]? = M'[col]?) :
    nextCandidate M a = nextCandidate M' a := by
  simp only [RL, Prod.mk.injEq] at hrl
  obtain ⟨hrow, hleft⟩ := hrl
  unfold nextCandidate
  rw [h1, h2]
  simp only [except_bind_ok]
  rw [hleft, hrow]
  cases hl : c2.left with
  | none => simp
  | some left =>
    by_cases hlt : left.column < a.column
    · have hNot : ¬ a.column ≤ left.column := by omega
      simp only [hlt, not_true_eq_false, if_false]
      rw [cellAt_eq_of_column_eq (ref := left) (hcols left.column hlt), hcols left.column hlt]
    · simp [hlt]

/-- A search that stays left of the current column moves to a mountain with the same left part. -/
theorem firstSmaller_congr {M M' : Mountain} {th : Nat} {a p : Ref}
    (h : FirstSmaller M' th a p) :
    nextCandidate M a = nextCandidate M' a →
    (∀ col, col < a.column → M[col]? = M'[col]?) → FirstSmaller M th a p := by
  induction h with
  | @hit cur found cell hNext hCell hPos hSmall =>
    intro hcur hcols
    have hlt := nextCandidate_column_lt hNext
    refine .hit (hcur.trans hNext) ?_ hPos hSmall
    rw [cellAt_eq_of_column_eq (ref := found) (hcols found.column hlt)]
    exact hCell
  | @skip cur next found cell hNext hCell hReject hRest ih =>
    intro hcur hcols
    have hlt := nextCandidate_column_lt hNext
    have hc : cellAt M next = cellAt M' next :=
      cellAt_eq_of_column_eq (ref := next) (hcols next.column hlt)
    refine .skip (hcur.trans hNext) (hc.trans hCell) hReject ?_
    apply ih
    · exact nextCandidate_eq_of_left_columns hc (fun c hc' => hcols c (Nat.lt_trans hc' hlt))
    · exact fun c hc' => hcols c (Nat.lt_trans hc' hlt)

/-! ## Growing a column -/

/-- A successful growth keeps the cells it started with. -/
theorem growColumn_prefix {L : Mountain} : ∀ {fuel : Nat} {col c : Column},
    growColumn L fuel col = .ok c → col.size ≤ c.size ∧ ∀ j, j < col.size → c[j]? = col[j]? := by
  intro fuel
  induction fuel with
  | zero =>
    intro col c h
    rw [growColumn] at h
    cases ht : col.back? with
    | none => simp [ht] at h
    | some child =>
      by_cases ho : child.value = 1
      · have he : col = c := by simpa [ht, ho] using h
        subst he
        exact ⟨le_rfl, fun _ _ => rfl⟩
      · by_cases hz : child.value = 0 <;> simp [ht, ho, hz] at h
  | succ f ih =>
    intro col c h
    cases ht : col.back? with
    | none => rw [growColumn] at h; simp [ht] at h
    | some child =>
      by_cases ho : child.value = 1
      · rw [growColumn_top _ ht ho, Except.ok.injEq] at h
        subst h
        exact ⟨le_rfl, fun _ _ => rfl⟩
      · by_cases hz : child.value = 0
        · rw [growColumn] at h; simp [ht, hz] at h
        · rw [growColumn_step f ht ho hz] at h
          cases hp : findParent (L.push col) ⟨L.size, col.size - 1⟩ with
          | error e => simp [hp] at h
          | ok p =>
            cases hr : cellAt (L.push col) p with
            | error e => simp [hp, hr] at h
            | ok parent =>
              simp only [hp, hr, except_bind_ok] at h
              obtain ⟨hs, hj⟩ := ih h
              simp only [Array.size_push] at hs
              refine ⟨by omega, fun j hj' => ?_⟩
              rw [hj j (by simp; omega), Array.getElem?_push, if_neg (by omega)]

/-- A growth that does not stop at once adds a cell. -/
theorem growColumn_grows {L : Mountain} {fuel : Nat} {col c : Column} {child : Cell}
    (h : growColumn L fuel col = .ok c) (ht : col.back? = some child) (ho : child.value ≠ 1) :
    col.size < c.size := by
  cases fuel with
  | zero =>
    rw [growColumn] at h
    by_cases hz : child.value = 0 <;> simp [ht, ho, hz] at h
  | succ f =>
    by_cases hz : child.value = 0
    · rw [growColumn] at h; simp [ht, hz] at h
    · rw [growColumn_step f ht ho hz] at h
      cases hp : findParent (L.push col) ⟨L.size, col.size - 1⟩ with
      | error e => simp [hp] at h
      | ok p =>
        cases hr : cellAt (L.push col) p with
        | error e => simp [hp, hr] at h
        | ok parent =>
          simp only [hp, hr, except_bind_ok] at h
          have := (growColumn_prefix h).1
          simp only [Array.size_push] at this
          omega

/-- A cell of the left mountain has its left endpoint in a smaller column, at a row not above it. -/
def LeftOK (L : Mountain) (r : Ref) : Prop :=
  ∀ c, cellAt L r = .ok c → ∀ l, c.left = some l →
    l.column < r.column ∧ ∀ lc, cellAt L l = .ok lc → lc.row ≤ c.row

private theorem leftLeAt_push {L : Mountain} {col : Column} {r : Ref} (hr : r.column < L.size)
    (h : LeftOK L r) : LeftLeAt (L.push col) r := by
  intro c hc l hl lc hlc
  rw [cellAt_push_left hr] at hc
  obtain ⟨hlt, hrow⟩ := h c hc l hl
  rw [cellAt_push_left (Nat.lt_trans hlt hr)] at hlc
  exact hrow lc hlc

/-- On canonical columns, even a strict difference in rows at the first
disagreement comes with a strict difference in parent columns. -/
def ParentLt (a b : Column) : Prop :=
  ∃ k : Nat, (∀ j : Nat, j < k → (a[j]?).map RL = (b[j]?).map RL) ∧
    ((a[k]? = none ∧ ∃ y, b[k]? = some y) ∨
     ∃ (x y : Cell) (p q : Ref), a[k]? = some x ∧ b[k]? = some y ∧
       x.left = some p ∧ y.left = some q ∧ p.column < q.column ∧ y.row ≤ x.row)

theorem ParentLt.colLt {a b : Column} (h : ParentLt a b) : ColLt a b := by
  obtain ⟨k, heq, hd⟩ := h
  refine ⟨k, heq, ?_⟩
  rcases hd with h | ⟨x, y, p, q, hx, hy, hp, hq, hlt, hr⟩
  · exact Or.inl h
  refine Or.inr ⟨x, y, hx, hy, ?_⟩
  rcases lt_or_eq_of_le hr with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h.symm, p, q, hp, hq, hlt⟩

private theorem parentLt_of_top {L : Mountain} {fuel' : Nat} {col col' c' : Column} {child' : Cell}
    (hc' : growColumn L fuel' col' = .ok c') (hsz : col.size = col'.size)
    (hRL : ∀ j : Nat, (col[j]?).map RL = (col'[j]?).map RL)
    (ht' : col'.back? = some child') (h1 : child'.value ≠ 1) : ParentLt col c' := by
  have hgrow := growColumn_grows hc' ht' h1
  obtain ⟨_, hpre⟩ := growColumn_prefix hc'
  refine ⟨col.size, fun j hj => ?_, Or.inl ⟨by simp, ?_⟩⟩
  · rw [hRL j, hpre j (by omega)]
  · have hlt : col.size < c'.size := by omega
    exact ⟨c'[col.size], Array.getElem?_eq_getElem hlt⟩

/-- **Canonical growth is monotone in the value.** Two growths on the same left mountain from
columns with the same rows and left endpoints, whose top values are `v < v'`, end in columns
`c ◁ c'`. -/
theorem growColumn_parentLt {L : Mountain} (hL : ∀ r : Ref, r.column < L.size → LeftOK L r) :
    ∀ (fuel : Nat) {fuel' : Nat} {col col' c c' : Column} {child child' : Cell},
    growColumn L fuel col = .ok c → growColumn L fuel' col' = .ok c' →
    col.size = col'.size → (∀ j : Nat, (col[j]?).map RL = (col'[j]?).map RL) →
    col.back? = some child → col'.back? = some child' →
    0 < child.value → child.value < child'.value →
    (∀ l, child.left = some l → l.column < L.size ∧
      ∀ lc, cellAt L l = .ok lc → lc.row ≤ child.row) →
    ParentLt c c' := by
  intro fuel
  induction fuel with
  | zero =>
    intro fuel' col col' c c' child child' hc hc' hsz hRL ht ht' hpos hlt _
    by_cases ho : child.value = 1
    · rw [growColumn_top _ ht ho, Except.ok.injEq] at hc
      subst hc
      exact parentLt_of_top hc' hsz hRL ht' (by omega)
    · rw [growColumn] at hc
      simp [ht, ho, show child.value ≠ 0 by omega] at hc
  | succ f ih =>
    intro fuel' col col' c c' child child' hc hc' hsz hRL ht ht' hpos hlt hleft
    by_cases ho : child.value = 1
    · rw [growColumn_top _ ht ho, Except.ok.injEq] at hc
      subst hc
      exact parentLt_of_top hc' hsz hRL ht' (by omega)
    have hz : child.value ≠ 0 := by omega
    have ho' : child'.value ≠ 1 := by omega
    have hz' : child'.value ≠ 0 := by omega
    rw [growColumn_step f ht ho hz] at hc
    cases hp : findParent (L.push col) ⟨L.size, col.size - 1⟩ with
    | error e => simp [hp] at hc
    | ok p =>
    cases hr : cellAt (L.push col) p with
    | error e => simp [hp, hr] at hc
    | ok parent =>
    simp only [hp, hr, except_bind_ok] at hc
    cases fuel' with
    | zero =>
      rw [growColumn] at hc'
      simp [ht', ho', hz'] at hc'
    | succ f' =>
    rw [growColumn_step f' ht' ho' hz'] at hc'
    cases hp' : findParent (L.push col') ⟨L.size, col'.size - 1⟩ with
    | error e => simp [hp'] at hc'
    | ok p' =>
    cases hr' : cellAt (L.push col') p' with
    | error e => simp [hp', hr'] at hc'
    | ok parent' =>
    simp only [hp', hr', except_bind_ok] at hc'
    -- the two current cells
    set M := L.push col with hM
    have hcur : cellAt M ⟨L.size, col.size - 1⟩ = .ok child := cellAt_current_top ht
    have hcur' : cellAt (L.push col') ⟨L.size, col.size - 1⟩ = .ok child' := by
      rw [hsz]; exact cellAt_current_top ht'
    have hRLtop : RL child = RL child' := by
      have h1 := hRL (col.size - 1)
      have e1 : col[col.size - 1]? = some child := by
        simpa only [Array.back?_eq_getElem?] using ht
      have e2 : col'[col.size - 1]? = some child' := by
        rw [hsz]; simpa only [Array.back?_eq_getElem?] using ht'
      rw [e1, e2] at h1
      simpa using h1
    have hrowEq : child.row = child'.row := congrArg Prod.fst hRLtop
    have hleftEq : child.left = child'.left := congrArg Prod.snd hRLtop
    have hcols : ∀ k, k < L.size → M[k]? = (L.push col')[k]? := by
      intro k hk
      simp [hM, Array.getElem?_push, Nat.ne_of_lt hk]
    have hcols' : ∀ k, k < (⟨L.size, col.size - 1⟩ : Ref).column →
        M[k]? = (L.push col')[k]? := hcols
    have hfs : FirstSmaller M child.value ⟨L.size, col.size - 1⟩ p :=
      (findParent_iff hcur).mp hp
    have hfs'0 : FirstSmaller (L.push col') child'.value ⟨L.size, col.size - 1⟩ p' := by
      rw [← hsz] at hp'
      exact (findParent_iff hcur').mp hp'
    have hfs' : FirstSmaller M child'.value ⟨L.size, col.size - 1⟩ p' :=
      firstSmaller_congr hfs'0 (nextCandidate_congr hcur hcur' hRLtop hcols') hcols'
    -- the rows along the search
    have hLcur : LeftLeAt M ⟨L.size, col.size - 1⟩ := by
      intro c0 hc0 l hl lc hlc
      rw [hcur, Except.ok.injEq] at hc0
      subst hc0
      obtain ⟨hlc', hrow⟩ := hleft l hl
      rw [cellAt_push_left hlc'] at hlc
      exact hrow lc hlc
    have hLlow : ∀ r : Ref, r.column < L.size → LeftLeAt M r :=
      fun r hr => leftLeAt_push hr (hL r hr)
    have hpath := path_spec (firstSmaller_transGen hfs) hcur
    obtain ⟨hpcol, cb, hcb, hprow⟩ := hpath
    have hpcol' : p.column < L.size := hpcol
    rw [hr, Except.ok.injEq] at hcb
    subst hcb
    have hparRow : parent.row ≤ child.row := hprow hLcur hLlow
    have hpar' : cellAt M p' = .ok parent' := by
      have hpc' := (path_spec (firstSmaller_transGen hfs') hcur).1
      rw [hM, cellAt_push_left hpc', ← cellAt_push_left (column := col') hpc']
      exact hr'
    obtain ⟨hpcol'', cb', hcb', hprow'⟩ := path_spec (firstSmaller_transGen hfs') hcur
    rw [hpar', Except.ok.injEq] at hcb'
    subst hcb'
    have hparRow' : parent'.row ≤ child.row := hprow' hLcur hLlow
    have hcell : cellAt M p = .ok parent := hr
    obtain ⟨_, hvp⟩ := firstSmaller_value hfs hcell
    have hpref := (growColumn_prefix hc).2
    have hpref' := (growColumn_prefix hc').2
    rcases firstSmaller_cmp hfs hfs' (Nat.le_of_lt hlt) with heq | hreach
    · -- the same parent: compare one cell higher
      subst heq
      rw [hpar', Except.ok.injEq] at hcell
      subst hcell
      refine ih hc hc' (by simp [hsz]) ?_ (Array.back?_push ..) (Array.back?_push ..) ?_ ?_ ?_
      · intro j
        by_cases hj : j < col.size
        · rw [Array.getElem?_push, Array.getElem?_push, if_neg (by omega), if_neg (by omega)]
          exact hRL j
        · by_cases hj' : j = col.size
          · subst hj'
            rw [Array.getElem?_push, Array.getElem?_push, if_pos rfl, if_pos hsz]
            simp [RL, hrowEq]
          · rw [Array.getElem?_push, Array.getElem?_push, if_neg hj', if_neg (by omega)]
            rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]
      · show 0 < child.value - parent'.value
        omega
      · show child.value - parent'.value < child'.value - parent'.value
        omega
      · intro l hl
        simp only [Option.some.injEq] at hl
        subst hl
        refine ⟨hpcol'', fun lc hlc => ?_⟩
        rw [← cellAt_push_left (column := col) hpcol'', ← hM, hpar', Except.ok.injEq] at hlc
        subst hlc
        exact le_of_lt (lt_of_le_of_lt hparRow' (Row.lt_B _ _))
    · -- the larger value stops earlier: compare the next cells
      obtain ⟨hcolLt, cb, hcb, hrowLe⟩ := path_spec hreach hpar'
      rw [hcell, Except.ok.injEq] at hcb
      subst hcb
      have hrowPP : parent.row ≤ parent'.row :=
        hrowLe (hLlow _ hpcol'') (fun r hr0 => hLlow r (Nat.lt_trans hr0 hpcol''))
      have hB : Row.B child.row parent'.row ≤ Row.B child.row parent.row := by
        rw [Row.B_max hparRow' hrowPP]
        exact le_max_left _ _
      refine ⟨col.size, fun j hj => ?_, Or.inr ?_⟩
      · rw [hpref j (by simp; omega), hpref' j (by simp; omega), Array.getElem?_push,
          Array.getElem?_push, if_neg (by omega), if_neg (by omega)]
        exact hRL j
      · refine ⟨⟨Row.B child.row parent.row, child.value - parent.value, some p⟩,
          ⟨Row.B child'.row parent'.row, child'.value - parent'.value, some p'⟩, p, p', ?_, ?_, rfl, rfl, hcolLt, ?_⟩
        · rw [hpref col.size (by simp)]
          simp
        · rw [hpref' col.size (by simp; omega), hsz]
          simp
        · show Row.B child'.row parent'.row ≤ Row.B child.row parent.row
          rwa [← hrowEq]

theorem growColumn_colLt {L : Mountain} (hL : ∀ r : Ref, r.column < L.size → LeftOK L r) :
    ∀ (fuel : Nat) {fuel' : Nat} {col col' c c' : Column} {child child' : Cell},
    growColumn L fuel col = .ok c → growColumn L fuel' col' = .ok c' →
    col.size = col'.size → (∀ j : Nat, (col[j]?).map RL = (col'[j]?).map RL) →
    col.back? = some child → col'.back? = some child' →
    0 < child.value → child.value < child'.value →
    (∀ l, child.left = some l → l.column < L.size ∧
      ∀ lc, cellAt L l = .ok lc → lc.row ≤ child.row) →
    ColLt c c' := by
  intro fuel fuel' col col' c c' child child' hc hc' hsz hr ht ht' hp hlt hl
  exact (growColumn_parentLt hL fuel hc hc' hsz hr ht ht' hp hlt hl).colLt

/-! ## Built mountains -/

theorem le_B (a b : Row) : b ≤ Row.B a b := by
  rcases le_or_gt b a with h | h
  · exact h.trans (le_of_lt (Row.lt_B a b))
  · obtain ⟨i, hh, hi⟩ := Row.lt_iff.mp h
    have hj : Row.jump a b = i + 1 := Row.jump_eq_succ_of_last (Nat.ne_of_lt hi) hh
    apply le_of_lt
    apply Row.lt_iff.mpr
    refine ⟨i + 1, fun j hj' => ?_, ?_⟩
    · simp only [Row.B, hj]
      rw [Row.coeff_bump_high hj']
      exact (hh j (by omega)).symm
    · simp only [Row.B, hj, Row.coeff_bump_at]
      rw [hh (i + 1) (by omega)]
      omega

/-- What every built mountain satisfies: stored left endpoints lie in smaller columns at rows not
above the cell, and every column begins with the phantom. -/
def BuiltInv (M : Mountain) : Prop :=
  (∀ r : Ref, r.column < M.size → LeftOK M r) ∧
  (∀ c, c < M.size → cellAt M ⟨c, 0⟩ = .ok phantom)

theorem buildColumn_cells {L : Mountain} {v : Nat} {col : Column}
    (h : buildColumn L v = .ok col) :
    col[0]? = some phantom ∧
      col[1]? = some ⟨1, v, if L.size = 0 then none else some ⟨L.size - 1, 0⟩⟩ := by
  unfold buildColumn at h
  split at h
  · cases h
  · have hp := (growColumn_prefix h).2
    refine ⟨?_, ?_⟩
    · rw [hp 0 (by simp [initialColumn])]
      simp [initialColumn]
    · rw [hp 1 (by simp [initialColumn])]
      simp [initialColumn]

theorem BuiltInv.push {L : Mountain} {v : Nat} {col : Column} (hI : BuiltInv L)
    (h : buildColumn L v = .ok col) : BuiltInv (L.push col) := by
  obtain ⟨hL, hph⟩ := hI
  have hSteps := buildColumn_steps h
  obtain ⟨h0, h1⟩ := buildColumn_cells h
  refine ⟨fun r hr => ?_, fun c hc => ?_⟩
  · simp only [Array.size_push] at hr
    rcases Nat.lt_or_ge r.column L.size with hrl | hrl
    · intro cell hcell l hl
      rw [cellAt_push_left hrl] at hcell
      obtain ⟨hlt, hrow⟩ := hL r hrl cell hcell l hl
      refine ⟨hlt, fun lc hlc => ?_⟩
      rw [cellAt_push_left (Nat.lt_trans hlt hrl)] at hlc
      exact hrow lc hlc
    · have hre : r.column = L.size := by omega
      intro cell hcell l hl
      have hci : col[r.index]? = some cell := by
        obtain ⟨column, hcol, hcell'⟩ := cellAt_ok_iff.mp hcell
        rw [hre] at hcol
        simp only [Array.getElem?_push, if_true, Option.some.injEq] at hcol
        subst hcol
        exact hcell'
      rcases hidx : r.index with _ | _ | i
      · rw [hidx, h0, Option.some.injEq] at hci
        subst hci
        simp [phantom] at hl
      · rw [hidx, h1, Option.some.injEq] at hci
        subst hci
        by_cases hz : L.size = 0
        · simp [hz] at hl
        · simp only [hz, if_false, Option.some.injEq] at hl
          subst hl
          refine ⟨by rw [hre]; simp only; omega, fun lc hlc => ?_⟩
          rw [cellAt_push_left (by simp only; omega), hph _ (by omega), Except.ok.injEq] at hlc
          subst hlc
          exact Row.zero_le _
      · rw [hidx] at hci
        have hsz : i + 2 < col.size := by
          by_contra hn
          rw [Array.getElem?_eq_none (by omega)] at hci
          cases hci
        have hchild : col[i + 1]? = some col[i + 1] := Array.getElem?_eq_getElem (by omega)
        obtain ⟨_, pr, parent, hpc, _, hpar, hrow, _, hleft⟩ :=
          hSteps (i + 1) col[i + 1] cell hchild hci (by omega)
        rw [hleft, Option.some.injEq] at hl
        subst hl
        refine ⟨by rw [hre]; exact hpc, fun lc hlc => ?_⟩
        rw [hpar, Except.ok.injEq] at hlc
        subst hlc
        rw [hrow]
        exact le_B _ _
  · simp only [Array.size_push] at hc
    rcases Nat.lt_or_ge c L.size with hcl | hcl
    · rw [cellAt_push_left hcl]
      exact hph c hcl
    · have hce : c = L.size := by omega
      subst hce
      exact cellAt_ok_iff.mpr ⟨col, by simp, h0⟩

theorem buildFrom_inv {M R : Mountain} {vs : List Nat} (hI : BuiltInv M)
    (h : buildFrom M vs = .ok R) : BuiltInv R := by
  induction vs generalizing M with
  | nil =>
    have he : M = R := by simpa only [buildFrom, Except.ok.injEq] using h
    exact he ▸ hI
  | cons v rest ih =>
    cases hb : buildColumn M v with
    | error e => simp [buildFrom, hb] at h
    | ok col =>
      exact ih (hI.push hb) (by simpa only [buildFrom, hb, except_bind_ok] using h)

theorem BuiltInv.empty : BuiltInv #[] :=
  ⟨fun r hr => by simp at hr, fun c hc => by simp at hc⟩

/-- **(H1), one column.** On a built left mountain, a smaller value gives a `◁`-smaller column. -/
theorem buildColumn_parentLt {L : Mountain} (hI : BuiltInv L) {v v' : Nat} {c c' : Column}
    (h : buildColumn L v = .ok c) (h' : buildColumn L v' = .ok c') (hlt : v < v') :
    ParentLt c c' := by
  have hv : v ≠ 0 := by
    intro hv; unfold buildColumn at h; simp [hv] at h
  have hv' : v' ≠ 0 := by omega
  have hvpos : 0 < v := Nat.pos_of_ne_zero hv
  unfold buildColumn at h h'
  simp only [hv, hv', if_false] at h h'
  have hback : ∀ w : Nat, (initialColumn L.size w).back? =
      some ⟨1, w, if L.size = 0 then none else some ⟨L.size - 1, 0⟩⟩ := fun w => rfl
  refine growColumn_parentLt hI.1 (v - 1) h h' rfl ?_ (hback v) (hback v') hvpos hlt ?_
  · intro j
    rcases j with _ | _ | j <;> simp [initialColumn, RL]
  · intro l hl
    dsimp only at hl
    by_cases hz : L.size = 0
    · simp [hz] at hl
    · simp only [hz, if_false, Option.some.injEq] at hl
      subst hl
      refine ⟨by simp only; omega, fun lc hlc => ?_⟩
      rw [hI.2 _ (by omega), Except.ok.injEq] at hlc
      subst hlc
      exact Row.zero_le _

theorem buildColumn_colLt {L : Mountain} (hI : BuiltInv L) {v v' : Nat} {c c' : Column}
    (h : buildColumn L v = .ok c) (h' : buildColumn L v' = .ok c') (hlt : v < v') :
    ColLt c c' := by
  exact (buildColumn_parentLt hI h h' hlt).colLt

/-- **(H1).** Two built mountains with the same values left of column `n` and values `v < v'` at
column `n` have columns `c ◁ c'` there. -/
theorem build_parentLt {front tl tl' : List Nat} {v v' : Nat} {R R' : Mountain}
    (h : build (front ++ v :: tl) = .ok R) (h' : build (front ++ v' :: tl') = .ok R')
    (hlt : v < v') :
    ∃ c c', R[front.length]? = some c ∧ R'[front.length]? = some c' ∧ ParentLt c c' := by
  obtain ⟨M, hM, hR⟩ := buildFrom_append_success_iff.mp (buildFrom_of_build h)
  obtain ⟨M', hM', hR'⟩ := buildFrom_append_success_iff.mp (buildFrom_of_build h')
  rw [hM, Except.ok.injEq] at hM'
  subst hM'
  have hI := buildFrom_inv BuiltInv.empty hM
  have hsz : M.size = front.length := by simpa using buildFrom_size hM
  cases hb : buildColumn M v with
  | error e => simp [buildFrom, hb] at hR
  | ok col =>
  cases hb' : buildColumn M v' with
  | error e => simp [buildFrom, hb'] at hR'
  | ok col' =>
  simp only [buildFrom, hb, hb', except_bind_ok] at hR hR'
  refine ⟨col, col', ?_, ?_, buildColumn_parentLt hI hb hb' hlt⟩
  · rw [← hsz, buildFrom_preserves_columns hR (by simp)]
    simp
  · rw [← hsz, buildFrom_preserves_columns hR' (by simp)]
    simp

theorem build_colLt {front tl tl' : List Nat} {v v' : Nat} {R R' : Mountain}
    (h : build (front ++ v :: tl) = .ok R) (h' : build (front ++ v' :: tl') = .ok R')
    (hlt : v < v') :
    ∃ c c', R[front.length]? = some c ∧ R'[front.length]? = some c' ∧ ColLt c c' := by
  obtain ⟨c, c', hc, hc', hlt'⟩ := build_parentLt h h' hlt
  exact ⟨c, c', hc, hc', hlt'.colLt⟩

end WyPto.Cmp
