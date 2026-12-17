import WyPto.Cmp.Loop
import WyPto.Cmp.Reduce66

/-!
# (PROG) from (R_mk) and (E) (notes/10-kk.md §4)

`HypPROG` (the official output mountain is never `◁`-before the weak one) follows from

* `HypRmk`: on official-generated inputs the marker rule builds the weak output mountain;
* `HypE`: at the first column where the marker rule and the official rule differ, their lists of
  emitted pairs satisfy (E) (Propositions 10.9 and 10.14 of notes/10-kk.md).

The two runs agree up to their first differing column and make it from the same context
(`expandDiagramO_cases`); there (E) gives `◁` (`assemble_colLt`, Proposition 10.8).
-/

namespace WyPto.Cmp

open OmegaY OmegaY.Canonical OmegaY.Official
open OmegaY.Expansion.Dynamics (Expr)

/-! ## Emitted pairs -/

/-- The emitted pairs of a column (the part of `copyColumnO` before `assemble`). -/
def emitsO (O : Oracles) (ctx : Context) (τ : Row) : Result (List Emit) := do
  let mut emits : List Emit := []
  for (d, it) in lowerItems τ do
    emits := emits ++ (← runItemO O ctx d it)
  let xa := if ctx.x = ctx.lastColumn then ctx.rootColumn else ctx.x
  for (_, cell) in realNodes ctx.source xa do
    if τ ≤ official cell.row then
      emits := emits ++ [⟨official cell.row, some (← leftColumn cell)⟩]
  return emits

theorem copyColumnO_eq (O : Oracles) (ctx : Context) (τ : Row) :
    copyColumnO O ctx τ = emitsO O ctx τ >>= assemble ctx := by
  simp only [copyColumnO, emitsO, bind_assoc, pure_bind]

/-! ## Comparing mountains -/

theorem MtLt.asymm {A B : Mountain} (h : MtLt A B) (h' : MtLt B A) : False := by
  obtain ⟨X, hpre, hX⟩ := h
  obtain ⟨X', hpre', hX'⟩ := h'
  have key : ∀ {A B : Mountain} {X : Nat},
      ((A[X]? = none ∧ ∃ b, B[X]? = some b) ∨
        ∃ a b, A[X]? = some a ∧ B[X]? = some b ∧ ColLt a b) → A[X]? ≠ B[X]? := by
    intro A B X hX he
    rcases hX with ⟨ha, b, hb⟩ | ⟨a, b, ha, hb, hab⟩
    · rw [ha, hb] at he; cases he
    · rw [ha, hb, Option.some.injEq] at he
      subst he
      exact ColLt.asymm hab hab
  rcases lt_trichotomy X X' with hlt | heq | hgt
  · exact key hX (hpre' X hlt).symm
  · subst heq
    rcases hX with ⟨ha, b, hb⟩ | ⟨a, b, ha, hb, hab⟩ <;>
      rcases hX' with ⟨hb', a', ha'⟩ | ⟨b', a', hb', ha', hba⟩
    · rw [hb] at hb'; cases hb'
    · rw [ha] at ha'; cases ha'
    · rw [hb] at hb'; cases hb'
    · rw [ha, Option.some.injEq] at ha'
      rw [hb, Option.some.injEq] at hb'
      subst ha'
      subst hb'
      exact ColLt.asymm hab hba
  · exact key hX' (hpre X' hgt).symm

theorem MtLt.irrefl (A : Mountain) : ¬ MtLt A A := fun h => MtLt.asymm h h

/-- **Two runs.** If at every common context where the two oracles make different columns the
first column is `◁`-smaller, then the first run is equal to the second or `MtLt`-before it. -/
theorem diagramO_mtLt {O1 O2 : Oracles} {s : List Nat} {n : Nat} {R1 R2 : Mountain}
    (h1 : expandDiagramO O1 s n = .ok R1) (h2 : expandDiagramO O2 s n = .ok R2)
    (hstep : ∀ (M : Mountain) (col : Column) (t : Cell) (root : Ref) (X : Nat) (c1 c2 : Column),
      Canonical.build s = .ok M → M[M.size - 1]? = some col → col.back? = some t →
      t.left = some root → official t.row ≠ 0 → n ≠ 0 → root.column < M.size - 1 →
      M.size - 1 ≤ X → X < R2.size →
      (∀ Y, M.size - 1 ≤ Y → Y < X → ∃ c,
        copyColumnO O1 (ctxAt M root.column (M.size - 1) (R2.extract 0 Y) Y) (official t.row) =
          .ok c ∧
        copyColumnO O2 (ctxAt M root.column (M.size - 1) (R2.extract 0 Y) Y) (official t.row) =
          .ok c) →
      copyColumnO O1 (ctxAt M root.column (M.size - 1) (R2.extract 0 X) X) (official t.row) =
        .ok c1 →
      copyColumnO O2 (ctxAt M root.column (M.size - 1) (R2.extract 0 X) X) (official t.row) =
        .ok c2 →
      c1 ≠ c2 → ColLt c1 c2) :
    R1 = R2 ∨ MtLt R1 R2 := by
  obtain ⟨M, hM, hc1⟩ := expandDiagramO_cases h1
  obtain ⟨M', hM', hc2⟩ := expandDiagramO_cases h2
  rw [hM, Except.ok.injEq] at hM'
  subst hM'
  rcases hc1 with ⟨hs, rfl⟩ | ⟨hs, col, t, hcol, ht, hb1⟩
  · rcases hc2 with ⟨_, rfl⟩ | ⟨hs', _⟩
    · exact Or.inl rfl
    · exact absurd hs hs'
  rcases hc2 with ⟨hs', _⟩ | ⟨_, col', t', hcol', ht', hb2⟩
  · exact absurd hs' hs
  rw [hcol, Option.some.injEq] at hcol'
  subst hcol'
  rw [ht, Option.some.injEq] at ht'
  subst ht'
  rcases hb1 with ⟨hτ, rfl⟩ | ⟨hτ, hn, root, hroot, hcr, hsz1, hcols1⟩
  · rcases hb2 with ⟨_, rfl⟩ | ⟨hτ', hn', _⟩
    · exact Or.inl rfl
    · rcases hτ with h | h
      · exact absurd h hτ'
      · exact absurd h hn'
  rcases hb2 with ⟨hτ', _⟩ | ⟨_, _, root', hroot', _, hsz2, hcols2⟩
  · rcases hτ' with h | h
    · exact absurd h hτ
    · exact absurd h hn
  rw [hroot, Option.some.injEq] at hroot'
  subst hroot'
  have hsz : R1.size = R2.size := by rw [hsz1, hsz2]
  by_cases he : R1 = R2
  · exact Or.inl he
  right
  have hex : ∃ X : Nat, R1[X]? ≠ R2[X]? := by
    by_contra hn'
    push_neg at hn'
    exact he (Array.ext_getElem? hn')
  classical
  let X := Nat.find hex
  have hX : R1[X]? ≠ R2[X]? := Nat.find_spec hex
  have hpre : ∀ Y, Y < X → R1[Y]? = R2[Y]? := fun Y hY => by
    have := Nat.find_min hex hY
    push_neg at this
    exact this
  obtain ⟨hx01, hleft1, hcolsR1⟩ := hcols1
  obtain ⟨hx02, hleft2, hcolsR2⟩ := hcols2
  have hXx0 : M.size - 1 ≤ X := by
    by_contra hlt
    push_neg at hlt
    exact hX (by rw [hleft1 X hlt, hleft2 X hlt])
  have hXs : X < R1.size := by
    by_contra hge
    push_neg at hge
    exact hX (by rw [Array.getElem?_eq_none hge, Array.getElem?_eq_none (by omega)])
  have hXs2 : X < R2.size := by omega
  have hextY : ∀ Y, Y ≤ X → R1.extract 0 Y = R2.extract 0 Y := by
    intro Y hYX
    apply Array.ext
    · simp; omega
    · intro i hi1 hi2
      simp only [Array.size_extract] at hi1 hi2
      simp only [Array.getElem_extract]
      have := hpre i (by omega)
      rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem (by omega),
        Option.some.injEq] at this
      simpa using this
  have hext : R1.extract 0 X = R2.extract 0 X := hextY X le_rfl
  have hagree : ∀ Y, M.size - 1 ≤ Y → Y < X → ∃ c,
      copyColumnO O1 (ctxAt M root.column (M.size - 1) (R2.extract 0 Y) Y) (official t.row) =
        .ok c ∧
      copyColumnO O2 (ctxAt M root.column (M.size - 1) (R2.extract 0 Y) Y) (official t.row) =
        .ok c := by
    intro Y hY0 hYX
    have e1 := hcolsR1 Y (by omega) hY0
    have e2 := hcolsR2 Y (by omega) hY0
    rw [hextY Y (le_of_lt hYX)] at e1
    simp only at e1 e2
    have := hpre Y hYX
    rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem (by omega),
      Option.some.injEq] at this
    rw [this] at e1
    exact ⟨_, e1, e2⟩
  have hc1 := hcolsR1 X hXs hXx0
  have hc2 := hcolsR2 X hXs2 hXx0
  rw [hext] at hc1
  refine ⟨X, hpre, Or.inr ⟨R1[X], R2[X], Array.getElem?_eq_getElem hXs,
    Array.getElem?_eq_getElem hXs2, ?_⟩⟩
  refine hstep M col t root X _ _ hM hcol ht hroot hτ hn hcr hXx0 hXs2 hagree hc1 hc2 ?_
  intro hce
  exact hX (by rw [Array.getElem?_eq_getElem hXs, Array.getElem?_eq_getElem hXs2, hce])

/-! ## The two leaves -/

/-- The marker rule and the official rule make the same columns `Y < X` of the official run
(the first difference is at `X` or later). -/
def AgreeBefore (M Ro : Mountain) (root : Ref) (τ : Row) (X : Nat) : Prop :=
  ∀ Y, M.size - 1 ≤ Y → Y < X → ∃ c,
    copyColumnO mkOracles (ctxAt M root.column (M.size - 1) (Ro.extract 0 Y) Y) τ = .ok c ∧
      copyColumnO offOracles (ctxAt M root.column (M.size - 1) (Ro.extract 0 Y) Y) τ = .ok c

/-- **(R_mk)**: on official-generated inputs, the marker rule builds the weak output mountain. -/
def HypRmk : Prop :=
  ∀ (v : Expr), WyPto.Dyn.Generated v → ∀ m, 0 < m → ∀ Rw : Mountain,
    OmegaY.Expansion.expandDiagram v.val m = .ok Rw → mkDiagram v.val m = .ok Rw

/-- **(E)** (Propositions 10.9 and 10.14 of notes/10-kk.md): at a column of the official run
where the marker rule and the official rule emit different pairs, the marker list is smaller by
(E). The context reads the official output left of the column. -/
def HypE : Prop :=
  ∀ (v : Expr), WyPto.Dyn.Generated v → ∀ m, 0 < m → ∀ (Ro M : Mountain) (col : Column)
    (t : Cell) (root : Ref) (X : Nat) (a b : List Emit),
    Official.expandDiagram v.val m = .ok Ro →
    Canonical.build v.val = .ok M → M[M.size - 1]? = some col → col.back? = some t →
    t.left = some root → official t.row ≠ 0 → root.column < M.size - 1 →
    M.size - 1 ≤ X → X < Ro.size → AgreeBefore M Ro root (official t.row) X →
    emitsO mkOracles (ctxAt M root.column (M.size - 1) (Ro.extract 0 X) X) (official t.row) =
      .ok a →
    emitsO offOracles (ctxAt M root.column (M.size - 1) (Ro.extract 0 X) X) (official t.row) =
      .ok b →
    a ≠ b → EmitLt (ctxAt M root.column (M.size - 1) (Ro.extract 0 X) X) a b

/-- **(PROG) from (R_mk) and (E).** -/
theorem hypPROG_of_Rmk_E (hR : HypRmk) (hE : HypE) : HypPROG := by
  intro v hv m hm Rw Ro hRw hRo
  have hk := hR v hv m hm Rw hRw
  have hRo' : expandDiagramO offOracles v.val m = .ok Ro := by
    rw [expandDiagramO_off]; exact hRo
  have hd := diagramO_mtLt hk hRo' (by
    intro M col t root X c1 c2 hM hcol ht hroot hτ _ hcr hX0 hXs hagree hc1 hc2 hne
    rw [copyColumnO_eq] at hc1 hc2
    obtain ⟨a, ha, hc1⟩ := Official.Reconstruction.bind_ok hc1
    obtain ⟨b, hb, hc2⟩ := Official.Reconstruction.bind_ok hc2
    have hab : a ≠ b := by
      rintro rfl
      rw [hc1, Except.ok.injEq] at hc2
      exact hne hc2
    exact assemble_colLt hc1 hc2
      (hE v hv m hm Ro M col t root X a b hRo hM hcol ht hroot hτ hcr hX0 hXs hagree ha hb hab))
  rcases hd with he | hlt
  · subst he
    exact MtLt.irrefl _
  · exact fun h => MtLt.asymm hlt h

/-- **The top theorem with (R_mk) and (E).** -/
theorem omegaType_eq_weak_of_Rmk_E_TR (hR : HypRmk) (hE : HypE) (htr : WyPto.Chain.HypTRw) :
    WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_PROG_TR (hypPROG_of_Rmk_E hR hE) htr

end WyPto.Cmp

#print axioms WyPto.Cmp.hypPROG_of_Rmk_E
#print axioms WyPto.Cmp.omegaType_eq_weak_of_Rmk_E_TR
