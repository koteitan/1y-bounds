import WyPto.Mountain.FillRows

/-!
# (G): the rows of a copied column inside a marker window, by generation
(notes/11-ss.md, Lemma 10.20 (b); notes/41-lean.md §6)

`GWindow A X Y C κ g`: on every base interval `[β, β')` of consecutive rows of the boundary
column `X` inside `[C, κ]`, the rows of column `Y` are exactly the rows of excess at most `g`
over `β`, and `β'` is a row of `Y`.

* `gwindow_base`: the boundary column itself, generation `0`.
* `gwindow_step`: one column copy raises the generation by one: if the parent column of the fill
  of a marker `m` (row `C`, target `κ`) has `GWindow … g`, the copied column has `GWindow … (g+1)`.
-/

namespace WyPto.Mountain

open OmegaY OmegaY.Canonical OmegaY.Expansion

/-- `ρ` is the row of a node of column `j` of `A`. -/
def RowIn (A : Mountain) (j : Nat) (ρ : Row) : Prop :=
  ∃ nodes, A[j]? = some nodes ∧ ∃ (i : Nat) (cell : Cell), nodes[i]? = some cell ∧ cell.row = ρ

theorem mem_rows_iff {nodes : Column} {ρ : Row} :
    ρ ∈ nodes.toList.map Cell.row ↔ ∃ (i : Nat) (cell : Cell), nodes[i]? = some cell ∧ cell.row = ρ := by
  simp only [List.mem_map, Array.mem_toList_iff, Array.mem_iff_getElem?]
  constructor
  · rintro ⟨cell, ⟨i, hi⟩, hrow⟩
    exact ⟨i, cell, hi, hrow⟩
  · rintro ⟨i, cell, hi, hrow⟩
    exact ⟨cell, ⟨i, hi⟩, hrow⟩

theorem rowIn_iff {A : Mountain} {j : Nat} {nodes : Column} (h : A[j]? = some nodes) {ρ : Row} :
    RowIn A j ρ ↔ ∃ (i : Nat) (cell : Cell), nodes[i]? = some cell ∧ cell.row = ρ := by
  constructor
  · rintro ⟨nodes', h', hrest⟩
    rw [h] at h'
    obtain rfl := Option.some.inj h'
    exact hrest
  · intro hr
    exact ⟨nodes, h, hr⟩

/-- (G) for column `Y` of `A`, generation `g`, in the window `[C, κ]`, measured on the base
intervals of the boundary column `X`. -/
def GWindow (A : Mountain) (X Y : Nat) (C κ : Row) (g : Nat) : Prop :=
  ∀ boundary k lower upper, A[X]? = some boundary → boundary[k]? = some lower →
    boundary[k + 1]? = some upper → lower.row < upper.row → C ≤ lower.row → upper.row ≤ κ →
    (∀ γ, lower.row ≤ γ → γ < upper.row → (RowIn A Y γ ↔ exc lower.row γ ≤ g)) ∧
      RowIn A Y upper.row

/-- Generation `0`: the boundary column itself. -/
theorem gwindow_base {A : Mountain} {X : Nat}
    (hA : ∀ nodes, A[X]? = some nodes → FillRowsStrict nodes) (C κ : Row) :
    GWindow A X X C κ 0 := by
  intro boundary k lower upper hX hk hk1 _ _ _
  have hs := hA boundary hX
  refine ⟨?_, ⟨boundary, hX, k + 1, upper, hk1, rfl⟩⟩
  intro γ h1 h2
  rw [rowIn_iff hX]
  constructor
  · rintro ⟨i, cell, hi, rfl⟩
    rcases Nat.lt_trichotomy i k with hik | rfl | hik
    · exact absurd (lt_of_lt_of_le (hs i k cell lower hi hk hik) h1) (lt_irrefl _)
    · rw [hk] at hi
      obtain rfl := Option.some.inj hi
      simp
    · rcases Nat.lt_or_ge (k + 1) i with h | h
      · exact absurd (lt_trans h2 (hs _ _ _ _ hk1 hi h)) (lt_irrefl _)
      · have hi' : i = k + 1 := by omega
        subst hi'
        rw [hk1] at hi
        obtain rfl := Option.some.inj hi
        exact absurd h2 (lt_irrefl _)
  · intro hexc
    have : lower.row = γ := eq_of_exc_eq_zero h1 (by omega)
    exact ⟨k, lower, hk, this⟩

/-- **(G), one generation, on the mountain.** A column copy of the marker `m` (row `C`, target
`κ`) whose fill parent column has `GWindow … g` produces a column with `GWindow … (g + 1)`. -/
theorem gwindow_step {A before : Mountain} {marked : Array (List Ref)} {references : List Ref}
    {sourceColumn shift rootColumn : Nat}
    (d : ColumnCopyData before marked references sourceColumn shift rootColumn)
    {m : Ref} (hm : m ∈ d.bucket) {column : Column}
    (hrun : copyColumn before marked references sourceColumn shift rootColumn = .ok column)
    (hcol : A[sourceColumn + shift]? = some column)
    (hpar : A[(d.marker_data m hm).sourceParent.column + shift]? =
      some (d.marker_data m hm).parentNodes)
    (hpow : ColumnPowerSteps (d.marker_data m hm).parentNodes)
    (hlow : ∃ (index : Nat) (cell : Cell), (d.marker_data m hm).parentNodes[index]? = some cell ∧
      cell.row = (d.marker_data m hm).current.row)
    {X g : Nat}
    (hIH : GWindow A X ((d.marker_data m hm).sourceParent.column + shift)
      (d.marker_data m hm).current.row (d.marker_data m hm).targetCell.row g) :
    GWindow A X (sourceColumn + shift) (d.marker_data m hm).current.row
      (d.marker_data m hm).targetCell.row (g + 1) := by
  intro boundary k lower upper hX hk hk1 hβlt hCl huκ
  let s := d.marker_data m hm
  obtain ⟨IH1, IH2⟩ := hIH boundary k lower upper hX hk hk1 hβlt hCl huκ
  obtain ⟨hp, hParentEq⟩ := Array.getElem?_eq_some_iff.mp s.parent_nodes
  have hV : ColumnValid before (s.sourceParent.column + shift) s.parentNodes := by
    rw [← hParentEq]
    exact d.ambient_valid _ hp
  let r : Nat → Row := fun i => (s.parentNodes[i]?.getD phantom).row
  let n := s.parentNodes.size
  have hget : ∀ i, (hi : i < n) → r i = (s.parentNodes[i]'hi).row := by
    intro i hi
    simp only [r, Array.getElem?_eq_getElem hi, Option.getD_some]
  have hmono : ∀ i j, i < j → j < n → r i < r j := by
    intro i j hij hjn
    have hin : i < n := lt_trans hij hjn
    rw [hget i hin, hget j hjn]
    exact hV.rows_strict i j _ _ (Array.getElem?_eq_getElem hin) (Array.getElem?_eq_getElem hjn) hij
  have hle_r : ∀ i j, i ≤ j → j < n → r i ≤ r j := by
    intro i j h1 h2
    rcases eq_or_lt_of_le h1 with heq | h
    · rw [heq]
    · exact le_of_lt (hmono i j h h2)
  have hstep : ∀ i, i + 1 < n → ∃ dd, r (i + 1) = Row.bump (r i) dd := by
    intro i hi
    have hin : i < n := by omega
    refine ⟨Row.jump (r i) (r (i + 1)) - 1, ?_⟩
    rw [hget i hin, hget (i + 1) hi]
    exact hpow i _ _ (Array.getElem?_eq_getElem hin) (Array.getElem?_eq_getElem hi)
  have hidx : ∀ ρ, RowIn A (s.sourceParent.column + shift) ρ → ∃ i, i < n ∧ r i = ρ := by
    intro ρ hρ
    obtain ⟨i, cell, hi, hrow⟩ := (rowIn_iff hpar).mp hρ
    obtain ⟨hin, hcell⟩ := Array.getElem?_eq_some_iff.mp hi
    exact ⟨i, hin, by rw [hget i hin, hcell]; exact hrow⟩
  have hrowIn : ∀ i, i < n → RowIn A (s.sourceParent.column + shift) (r i) := by
    intro i hin
    exact (rowIn_iff hpar).mpr ⟨i, s.parentNodes[i], Array.getElem?_eq_getElem hin,
      (hget i hin).symm⟩
  obtain ⟨a, ha, hra⟩ := hidx lower.row ((IH1 lower.row le_rfl hβlt).mpr (by simp))
  obtain ⟨b, hb, hrb⟩ := hidx upper.row IH2
  obtain ⟨lo, cellC, hlo, hCrow⟩ := hlow
  obtain ⟨hlon, hcellC⟩ := Array.getElem?_eq_some_iff.mp hlo
  have hrlo : r lo = s.current.row := by rw [hget lo hlon, hcellC]; exact hCrow
  have hab : a < b := by
    by_contra h
    rcases eq_or_lt_of_le (not_lt.mp h) with heq | hlt
    · subst heq
      rw [hra] at hrb
      exact absurd hrb (ne_of_lt hβlt)
    · have := hmono b a hlt ha
      rw [hra, hrb] at this
      exact absurd (lt_trans this hβlt) (lt_irrefl _)
  have hloa : lo ≤ a := by
    by_contra h
    have := hmono a lo (not_le.mp h) hlon
    rw [hra, hrlo] at this
    exact absurd (lt_of_lt_of_le this hCl) (lt_irrefl _)
  have hlev : ∀ i, a ≤ i → i < b → exc (r a) (r i) ≤ g := by
    intro i hai hib
    have hin : i < n := lt_trans hib hb
    have h1 : lower.row ≤ r i := hra ▸ hle_r a i hai hin
    have h2 : r i < upper.row := hrb ▸ hmono i b hib hb
    rw [hra]
    exact (IH1 (r i) h1 h2).mp (hrowIn i hin)
  have hfull : ∀ γ, r a ≤ γ → γ < r b → exc (r a) γ ≤ g → ∃ i, a ≤ i ∧ i < b ∧ r i = γ := by
    intro γ h1 h2 h3
    rw [hra] at h1 h3
    rw [hrb] at h2
    obtain ⟨i, hin, hri⟩ := hidx γ ((IH1 γ h1 h2).mpr h3)
    refine ⟨i, ?_, ?_, hri⟩
    · by_contra h
      have := hmono i a (not_le.mp h) ha
      rw [hri, hra] at this
      exact absurd (lt_of_lt_of_le this h1) (lt_irrefl _)
    · by_contra h
      have := hle_r b i (not_lt.mp h) hin
      rw [hrb, hri] at this
      exact absurd (lt_of_lt_of_le h2 this) (lt_irrefl _)
  have hnew : ∀ ρ, s.current.row ≤ ρ → ρ ≤ s.targetCell.row →
      (RowIn A (sourceColumn + shift) ρ ↔ (ρ = s.current.row ∨ ∃ i, i < n ∧
        s.current.row ≤ r i ∧ r i < s.targetCell.row ∧
        ∃ e, e < Row.jump (r i) (r (i + 1)) ∧ ρ = Row.bump (r i) e)) := by
    intro ρ h1 h2
    rw [rowIn_iff hcol, ← mem_rows_iff]
    exact ColumnCopyData.copyColumn_row_window_ladders d hm hrun h1 h2
  have hbκ : r b ≤ s.targetCell.row := hrb ▸ huκ
  have key : ∀ γ, r a ≤ γ → γ ≤ r b →
      (RowIn A (sourceColumn + shift) γ ↔ exc (r a) γ ≤ g + 1) :=
    fun γ h1 h2 => window_level_step r (RowIn A (sourceColumn + shift)) hmono hstep hnew hrlo
      hloa hab hb hbκ hlev hfull γ h1 h2
  refine ⟨?_, ?_⟩
  · intro γ h1 h2
    rw [← hra] at h1 ⊢
    exact key γ h1 (le_of_lt (hrb ▸ h2))
  · rw [← hrb]
    apply (key (r b) (le_of_lt (hmono a b hab hb)) le_rfl).mpr
    obtain ⟨dd, hdd⟩ := hstep (b - 1) (by omega)
    have hb1 : b - 1 + 1 = b := by omega
    rw [hb1] at hdd
    rw [hdd]
    have h1 := exc_bump_le (hle_r a (b - 1) (by omega) (by omega)) dd
    have h2 := hlev (b - 1) (by omega) (by omega)
    omega

/-- **Floor form of 11-ss Lemma 10.21.** Inside a base interval `[β, β')` of a window with
`GWindow … g`, the highest row `η ≤ γ` of the new column `Y` satisfies
`exc η γ = exc β γ - g`: one copy lowers the excess over the floor by `g` (truncated). -/
theorem gwindow_floor {A : Mountain} {X Y : Nat} {C κ : Row} {g : Nat}
    (hG : GWindow A X Y C κ g) {boundary : Column} {k : Nat} {lower upper : Cell}
    (hX : A[X]? = some boundary) (hk : boundary[k]? = some lower)
    (hk1 : boundary[k + 1]? = some upper) (hlu : lower.row < upper.row)
    (hCl : C ≤ lower.row) (huκ : upper.row ≤ κ) {γ : Row}
    (h1 : lower.row ≤ γ) (h2 : γ < upper.row) :
    ∃ η, RowIn A Y η ∧ lower.row ≤ η ∧ η ≤ γ ∧ (∀ δ, η < δ → δ ≤ γ → ¬ RowIn A Y δ) ∧
      exc η γ = exc lower.row γ - g := by
  obtain ⟨hwin, _⟩ := hG boundary k lower upper hX hk hk1 hlu hCl huκ
  obtain ⟨η, hβη, hηγ, hexc, hmax, hrest⟩ := exc_head h1 g
  refine ⟨η, (hwin η hβη (lt_of_le_of_lt hηγ h2)).mpr hexc, hβη, hηγ, ?_, hrest⟩
  intro δ hδ1 hδ2 hδ
  have hδβ : lower.row ≤ δ := le_trans hβη (le_of_lt hδ1)
  have := (hwin δ hδβ (lt_of_le_of_lt hδ2 h2)).mp hδ
  have := hmax δ hδ1 hδ2
  omega

/-- `m` reaches the root column of `p` in `g` weak steps through markers (its generation). -/
inductive MarkerGen {front : List Nat} {last : Nat} (p : Preparation front last) :
    Ref → Nat → Prop
  | root (m : Ref) : m.column = p.root.column → MarkerGen p m 0
  | step (m q : Ref) (g : Nat) : p.root.column < m.column → BucketMem p.marked m.column m →
      weakParent p.reduced m = .ok (some q) → MarkerGen p q g → MarkerGen p m (g + 1)

/-- Every node reached by a forward weak path from a root-column node has a generation. -/
theorem markerGen_of_forwardWeakPath {front : List Nat} {last : Nat} (p : Preparation front last)
    {ri : Nat} (hri : ri ≤ p.root.index) {current : Ref}
    (path : ForwardWeakPath p.reduced ⟨p.root.column, ri⟩ current) :
    ∃ g, MarkerGen p current g := by
  induction path with
  | root => exact ⟨0, MarkerGen.root _ rfl⟩
  | @step parent current previous edge ih =>
    obtain ⟨g, hg⟩ := ih
    have hle : p.root.column ≤ parent.column :=
      (forwardWeakPath_iff.mp previous).column_le
    obtain ⟨column, cell, upper, parentCell, hcol, hcell, _, _, hlt, _, _⟩ := id edge
    have hlt' : p.root.column < current.column := lt_of_le_of_lt hle hlt
    have hbucket : BucketMem p.marked current.column current :=
      p.marker_iff.mpr ⟨rfl, hlt', ⟨cell, column, hcol, hcell⟩, ri, hri, previous.step edge⟩
    exact ⟨g + 1, MarkerGen.step current parent g hlt' hbucket
      (weakParent_iff_twoLeg.mpr edge) hg⟩

/-- Every marker has a generation. -/
theorem markerGen_of_bucket {front : List Nat} {last : Nat} (p : Preparation front last)
    {y : Nat} {m : Ref} (hm : BucketMem p.marked y m) : ∃ g, MarkerGen p m g := by
  obtain ⟨_, _, _, ri, hri, path⟩ := p.marker_iff.mp hm
  exact markerGen_of_forwardWeakPath p hri path

/-- **(G) during a copy block** (11-ss Lemma 10.20 (b), generation form). In any state of the
copy block `block` that has copied the source columns below `next`, the copy of a marker `m` of
generation `g` (with `m.column < next`) has, in every base interval `[β, β')` of the boundary
column inside its window `[C, κ]`, exactly the rows `γ` with `exc β γ ≤ g`, and the top `β'`. -/
theorem gwindow_dynamic {front : List Nat} {last : Nat} (p : Preparation front last)
    (hLast : 1 < last) {block : Nat} {start : Mountain} {references : List Ref} {next : Nat}
    {ambient : Mountain} (state : DynamicBlockState p block start references next ambient)
    (history : CopyRunHistory p block start references next ambient) :
    ∀ g m, MarkerGen p m g → m.column < next → ∀ cell, CellAt p.reduced m cell → ∀ κ,
      referenceAt ambient references cell.row = .ok κ →
      GWindow ambient (p.root.column + block * (p.reduced.size - 1 - p.root.column))
        (m.column + block * (p.reduced.size - 1 - p.root.column)) cell.row κ g := by
  intro g m hgen
  induction hgen with
  | root m hm =>
    intro _ cell _ κ _
    rw [hm]
    apply gwindow_base
    intro nodes hnodes
    obtain ⟨hc, hEq⟩ := Array.getElem?_eq_some_iff.mp hnodes
    have hV := state.ambient_valid _ hc
    rw [hEq] at hV
    exact hV.rows_strict
  | step m q g hlt hbucket hweak _ ih =>
    intro hmn cell hcell κ hκ
    obtain ⟨column0, cell0, upper0, qcell, hcol0, hcell0, hupper0, hleft0, _, hqcell, hqrow⟩ :=
      weakParent_iff_twoLeg.mp hweak
    obtain ⟨column1, hcol1, hcell1⟩ := hcell
    rw [hcol0] at hcol1
    obtain rfl := Option.some.inj hcol1
    rw [hcell0] at hcell1
    obtain rfl := Option.some.inj hcell1
    obtain ⟨before, column, d, hrun, hpres, hsrc, _, hpow, hlow, hrefEq, hcolA⟩ :=
      state.prior_column_data history hLast hlt hmn
    rw [hcol0] at hsrc
    have hsrcEq : column0 = d.sources := Option.some.inj hsrc
    subst hsrcEq
    have hm : m ∈ d.bucket := hbucket
    have hcur : (d.marker_data m hm).current = cell0 := by
      have := (d.marker_data m hm).current_at
      rw [hcell0] at this
      exact (Option.some.inj this).symm
    have hup : (d.marker_data m hm).upper = upper0 := by
      have := (d.marker_data m hm).upper_at
      rw [hupper0] at this
      exact (Option.some.inj this).symm
    have hsp : (d.marker_data m hm).sourceParent = q := by
      have := (d.marker_data m hm).upper_left
      rw [hup, hleft0] at this
      exact (Option.some.inj this).symm
    have hqm : q.column < m.column := by
      have hVsrc : ColumnValid before m.column d.sources := by
        obtain ⟨hc, hEq⟩ := Array.getElem?_eq_some_iff.mp d.source_column
        have := d.ambient_valid _ hc
        rw [hEq] at this
        exact this
      have := (hVsrc.stored_valid _ _ _ (d.marker_data m hm).upper_at
        (d.marker_data m hm).upper_left).1
      rw [hsp] at this
      exact this
    have hκ' : (d.marker_data m hm).targetCell.row = κ := by
      have := (d.marker_data m hm).reference
      rw [hrefEq, hcur, hκ] at this
      exact (Except.ok.inj this).symm
    have hpar : ambient[(d.marker_data m hm).sourceParent.column +
        block * (p.reduced.size - 1 - p.root.column)]? = some (d.marker_data m hm).parentNodes := by
      have hpn := (d.marker_data m hm).parent_nodes
      have hlt' : (d.marker_data m hm).sourceParent.column +
          block * (p.reduced.size - 1 - p.root.column) < before.size :=
        (Array.getElem?_eq_some_iff.mp hpn).1
      rw [hpres _ (by simp only [Array.size_push]; omega)]
      simp [Array.getElem?_push, Nat.ne_of_lt hlt', hpn]
    have hIH : GWindow ambient
        (p.root.column + block * (p.reduced.size - 1 - p.root.column))
        ((d.marker_data m hm).sourceParent.column + block * (p.reduced.size - 1 - p.root.column))
        (d.marker_data m hm).current.row (d.marker_data m hm).targetCell.row g := by
      rw [hsp, hcur, hκ']
      rw [← hqrow]
      apply ih (by omega) qcell hqcell κ
      rw [hqrow]
      exact hκ
    have := gwindow_step d hm hrun hcolA hpar (hpow m hm) (hlow m hm) hIH
    rw [hcur, hκ'] at this
    exact this

/-- (G) on a finished copy block: the case `next = |reduced|` of `gwindow_dynamic`. -/
theorem gwindow_physicalBlock {front : List Nat} {last : Nat} (p : Preparation front last)
    (hLast : 1 < last) (b : Nat) {references : List Ref}
    (hMap : p.boundaries.mapM (below (p.physicalBlock hLast b)
      ((p.physicalBlock hLast b).size - 1)) = .ok references) :
    ∀ g m, MarkerGen p m g → ∀ cell, CellAt p.reduced m cell → ∀ κ,
      referenceAt (p.physicalBlock hLast (b + 1)) references cell.row = .ok κ →
      GWindow (p.physicalBlock hLast (b + 1))
        (p.root.column + (b + 1) * (p.reduced.size - 1 - p.root.column))
        (m.column + (b + 1) * (p.reduced.size - 1 - p.root.column)) cell.row κ g := by
  obtain ⟨refs, _, hMap', state, history⟩ := p.physicalBlock_step_history hLast b
  have hrefs : refs = references := Except.ok.inj (hMap'.symm.trans hMap)
  subst hrefs
  intro g m hgen cell hcell κ hκ
  have hmn : m.column < p.reduced.size := by
    obtain ⟨column1, hcol1, _⟩ := hcell
    exact (Array.getElem?_eq_some_iff.mp hcol1).1
  exact gwindow_dynamic p hLast state history g m hgen hmn cell hcell κ hκ

end WyPto.Mountain

#print axioms WyPto.Mountain.gwindow_base
#print axioms WyPto.Mountain.gwindow_step
#print axioms WyPto.Mountain.gwindow_physicalBlock
#print axioms WyPto.Mountain.markerGen_of_bucket
#print axioms WyPto.Mountain.gwindow_floor
