import OneYBounds.Weak

/-!
# `T_{<ω}` inside third-order recursion along `ω₁`

upper.md §7. The recursion of `Top` bounded by a numeral `L` has length
`ω₁ · (L+1)` on the layers up to `L`. It is obtained by `L+1` recursions of
length `ω₁`, one for each layer.

* `LtBlock c Y X`: `Y` is below `X` in the order of the countable ordinals,
  where the tuples of layers below `c` form one block below all the others.
  Its length is `1 + ω₁ = ω₁`.
* `blockStF`: on the layers below `c`, the class parameter `Tp`; on the layers
  from `c` on, the stage of `Top` bounded by `c`.
* `step`: if `Tp` solves the recursion of `Top` on the layers below `c`, the
  recursion of `blockStF` along `LtBlock c` solves the recursion of `Top` up to
  layer `c`.
* `theoryPlus` (`Π²₀-CA₀⁺` of upper.md §7): Π²₀-CA₀ with the recursion of every
  class-free operator along `LtBlock c` (length `ω₁`) and along the layer
  order `LtLayer` (length `ω`).

Result: every model of `theoryPlus` is a model of `T_{<ω}` (`models_omega`), so
|1-Y| ≤ |T_{<ω}| ≤ |Π²₀-CA₀⁺| ≤ |third-order ATR₀| (`ptoOmega_le_ptoPlus`,
`oneY_le_ptoPlus`, `ptoPlus_le_ptoATR`).
-/

namespace OneYBounds.Plus

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Arith (Tm Fm push push_zero push_succ)
open Arith3
open ClassRec (Lt Stage RecFix)
open Form Check Supply SoundForm Keys Resemble CodeForm Top Weak
open Z2BM4.DiagramColumns (Num Real below member pair succ column)
open Z2BM4.OrdinalChart (Code Minimum IsWellOrder IsoGraph InitialIso)

/-! ## The block order and the stage -/

section Defs

variable {M : Structure.{0,0,0,0} sig₃}
local notation "M₂" => Reduct.reduct M

/-- `X` encodes a tuple whose layer is below `c`. -/
def Low (X : Real M₂) (c : Num M₂) : Prop :=
  ∃ (f o : Real M₂) (l a b : Num M₂), Enc X l ⟨f, o⟩ a b ∧ below l c

/-- The order of the countable ordinals with the layers below `c` as a block at
the bottom. -/
def LtBlock (c : Num M₂) (Y X : Real M₂) : Prop :=
  ∃ (f' o' : Real M₂) (l' a' b' : Num M₂), Enc Y l' ⟨f', o'⟩ a' b' ∧
    IsWellOrder (Code.mk f' o') ∧ member a' f' ∧
    ∃ (f o : Real M₂) (l a b : Num M₂), Enc X l ⟨f, o⟩ a b ∧ IsWellOrder (Code.mk f o) ∧
      member a f ∧ ((below l' c ∧ ¬ below l c) ∨
        (¬ below l' c ∧ ¬ below l c ∧ Z2BM4.OrdinalChart.Below ⟨f', o'⟩ a' ⟨f, o⟩ a))

end Defs

/-- `LtBlock c` with `Y`, `X` the set variables `0`, `1` and `c` the number
variable `0`. -/
def ltBlockFm : Fm :=
  .exS (.exS (
   .ex (.ex (.ex (
    .and (encF 2 1 0 (.var 2) (.var 1) (.var 0)) (
    .and (woF 1 0) (
    .and (.mem (.var 1) 1) (
     .exS (.exS (
      .ex (.ex (.ex (
       .and (encF 5 1 0 (.var 2) (.var 1) (.var 0)) (
       .and (woF 1 0) (
       .and (.mem (.var 1) 1) (
        .or (.and (.lt (.var 5) (.var 6)) (.not (.lt (.var 2) (.var 6))))
          (.and (.not (.lt (.var 5) (.var 6))) (.and (.not (.lt (.var 2) (.var 6)))
            (belowOF 3 2 1 0 (.var 4) (.var 1))))
       )))
      )))
     ))
    )))
   )))
  ))

/-- `Low X c` with `X` the set variable `0`. -/
def lowF (c : Tm) : Fm3 :=
  .exS (.exS (.ex (.ex (.ex (.base (.and (encF 2 1 0 (.var 2) (.var 1) (.var 0))
    (.lt (.var 2) (Tm.liftN 3 c))))))))

/-- The stage: below layer `c` the class `Tp` (class variable `1`), from layer
`c` on the stage of `Top` bounded by `c` (`c` the number variable `0`). -/
def blockStF : Fm3 :=
  .or (.and (lowF (.var 0)) (.memC 0 1)) (.and (.not (lowF (.var 0))) (stageBF (.var 0)))

theorem blockStF_CF : blockStF.CF := by
  simp only [blockStF, lowF, stageBF, aboveF, stageF, satKF, needsTopF, topRF, Fm3.CF, and_self]

section Meaning

variable {M : Structure.{0,0,0,0} sig₃} (hM : Theory.Models M (theory₃ 0))
local notation "M₂" => Reduct.reduct M

variable {ν : Nat → Num (Reduct.reduct M)} {μ : Nat → Real (Reduct.reduct M)} {ρ : Nat → Cls M}

theorem holds_ltBlockFm (Y X : Real M₂) :
    ltBlockFm.holds (M := M₂) ν (push Y (push X μ)) ↔ LtBlock (ν 0) Y X := by
  simp only [ltBlockFm, Fm.holds, holds_encF, holds_woF, holds_belowOF, Arith.Tm.val, push_zero,
    push_succ]
  rfl

theorem holds_lowF (c : Tm) (X : Real M₂) (ρ' : Nat → Cls M) :
    (lowF c).holds ν (push X μ) ρ' ↔ Low X (c.val ν) := by
  simp only [lowF, Fm3.holds, Fm.holds, holds_encF, Tm.val_liftN_succ, Tm.liftN_zero,
    Arith.Tm.val, push_zero, push_succ]
  rfl

include hM in
theorem holds_blockStF (X : Real M₂) (H Tp : Cls M) :
    blockStF.holds ν (push X μ) (push H (push Tp ρ)) ↔
      (Low X (ν 0) ∧ inCls X Tp) ∨ (¬ Low X (ν 0) ∧ (Above X (ν 0) ∨ StageTop H X)) := by
  simp only [blockStF, Fm3.holds, holds_lowF, holds_stageBF hM, Arith.Tm.val, push_zero,
    push_succ]

end Meaning

/-! ## One layer -/

section Step

variable {M : Structure.{0,0,0,0} sig₃} (hM : Theory.Models M (theory₃ 0))
local notation "M₂" => Reduct.reduct M
include hM

/-- The block order is transitive. -/
theorem block_trans {c : Num M₂} {X Y Z : Real M₂} (h1 : LtBlock c Z Y) (h2 : LtBlock c Y X) :
    LtBlock c Z X := by
  obtain ⟨f'', o'', l'', a'', b'', ez, wz, az, f', o', l', a', b', ey, wy, ay, hzy⟩ := h1
  have hy : ¬ below l' c := by rcases hzy with ⟨-, h⟩ | ⟨-, h, -⟩ <;> exact h
  obtain ⟨f₁, o₁, l₁, a₁, b₁, ey₁, -, -, f, o, l, a, b, ex, wx, ax, hyx⟩ := h2
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := enc_eq hM ey₁ ey
  refine ⟨f'', o'', l'', a'', b'', ez, wz, az, f, o, l, a, b, ex, wx, ax, ?_⟩
  rcases hyx with ⟨h, -⟩ | ⟨-, hx, hb'⟩
  · exact absurd h hy
  · rcases hzy with ⟨hz, -⟩ | ⟨hz, -, hb⟩
    · exact .inl ⟨hz, hx⟩
    · exact .inr ⟨hz, hx, below_trans hM wy wx hb hb'⟩

/-- Every nonempty class has a minimal member for the block order. -/
theorem block_wf (c : Num M₂) (D : Cls M) (hD : ∃ Y, inCls Y D) :
    ∃ Y, inCls Y D ∧ ∀ Z, LtBlock c Z Y → ¬ inCls Z D := by
  have hM₂ := Reduct.reduct_models _ hM
  by_cases hlow : ∃ Y, inCls Y D ∧ ∃ (f o : Real M₂) (l a b : Num M₂), Enc Y l ⟨f, o⟩ a b ∧
      IsWellOrder (Code.mk f o) ∧ member a f ∧ below l c
  · -- a member in the block is minimal
    obtain ⟨Y, hY, f, o, l, a, b, e, -, -, hl⟩ := hlow
    refine ⟨Y, hY, fun Z hZ _ => ?_⟩
    obtain ⟨_, _, _, _, _, -, -, -, f₁, o₁, l₁, a₁, b₁, e₁, -, -, h⟩ := hZ
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := enc_eq hM e₁ e
    rcases h with ⟨-, h⟩ | ⟨-, h, -⟩ <;> exact h hl
  by_cases hval : ∃ Y, inCls Y D ∧ ∃ (f o : Real M₂) (l a b : Num M₂), Enc Y l ⟨f, o⟩ a b ∧
      IsWellOrder (Code.mk f o) ∧ member a f
  · obtain ⟨Y₀, hY₀, f₀, o₀, l₀, a₀, b₀, e₀, w₀, fa₀⟩ := hval
    -- the points of `(f₀, o₀)` up to `a₀` whose type is that of a valid member
    let qF : Fm3 := .and (.base (.or (.eq (.var 0) (.var 1)) (wltF 0 1 (.var 0) (.var 1))))
      (.exS (.and (.memC 0 0) (.base (.exS (.exS (.ex (.ex (.ex (.and
        (encF 2 1 0 (.var 2) (.var 1) (.var 0))
        (.and (woF 1 0) (.and (.mem (.var 1) 1) (initIsoF 1 0 3 4 (.var 1) (.var 3)))))))))))))
    obtain ⟨Q, hQ⟩ := Arith3.setOfCF hM qF (⟨trivial, trivial, trivial⟩)
      (push a₀ (fun _ => a₀)) (push f₀ (push o₀ (fun _ => o₀))) (push D (fun _ => D))
      (fun d => (d = a₀ ∨ (Code.mk f₀ o₀).lt d a₀) ∧ ∃ Y, inCls Y D ∧
        ∃ (f o : Real M₂) (l a b : Num M₂), Enc Y l ⟨f, o⟩ a b ∧ IsWellOrder (Code.mk f o) ∧
          member a f ∧ InitialIso ⟨f, o⟩ a ⟨f₀, o₀⟩ d)
      (fun d => by
        simp only [qF, Fm3.holds, Fm.holds, holds_encF, holds_woF, holds_wltF, holds_initIsoF,
          Arith.Tm.val, push_zero, push_succ])
    obtain ⟨d₀, fd₀, qd₀, dmin⟩ := w₀.minimum Q ⟨a₀, fa₀, (hQ a₀).mpr ⟨.inl rfl, Y₀, hY₀, f₀, o₀,
      l₀, a₀, b₀, e₀, w₀, fa₀, Z2BM4.OrdinalChart.InitialIso.refl hM₂ _ _⟩⟩
    obtain ⟨hd₀, Y₁, hY₁, f₁, o₁, l₁, a₁, b₁, e₁, w₁, fa₁, iso₁⟩ := (hQ d₀).mp qd₀
    refine ⟨Y₁, hY₁, fun Z hZ hZD => ?_⟩
    obtain ⟨f', o', l', a', b', ez, wz, az, f, o, l, a, b, ey, -, -, hzy⟩ := hZ
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := enc_eq hM ey e₁
    rcases hzy with ⟨hz, -⟩ | ⟨-, -, hb⟩
    · exact hlow ⟨Z, hZD, f', o', l', a', b', ez, wz, az, hz⟩
    · obtain ⟨r, rd, iso⟩ := Z2BM4.OrdinalChart.pullBelow hM₂ w₁.trans w₀.trans hb iso₁
      refine dmin r rd ((hQ r).mpr ⟨.inr ?_, Z, hZD, f', o', l', a', b', ez, wz, az, iso⟩)
      rcases hd₀ with rfl | h
      · exact rd
      · exact w₀.trans rd h
  · obtain ⟨Y, hY⟩ := hD
    refine ⟨Y, hY, fun Z hZ hZD => hval ?_⟩
    obtain ⟨f', o', l', a', b', ez, wz, az, -⟩ := hZ
    exact ⟨Z, hZD, f', o', l', a', b', ez, wz, az⟩

/-- A low tuple is not above. -/
theorem not_above_of_low {X : Real M₂} {c : Num M₂} (h : Low X c) : ¬ Above X c := by
  have hM₂ := Reduct.reduct_models _ hM
  obtain ⟨f, o, l, a, b, e, hl⟩ := h
  rintro ⟨f', o', l', a', b', e', hl'⟩
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := enc_eq hM e' e
  exact Z2BM4.DiagramPairing.below_irrefl hM₂ _ (Z2BM4.DiagramPairing.below_trans hM₂ hl hl')

/-- An earlier stage of a low tuple is low. -/
theorem low_of_ltTop {Y X : Real M₂} {c : Num M₂} (hY : LtTop Y X) (hX : Low X c) : Low Y c := by
  have hM₂ := Reduct.reduct_models _ hM
  obtain ⟨f', o', l', a', b', ey, -, -, f, o, l, a, b, ex, -, -, h⟩ := hY
  obtain ⟨f₁, o₁, l₁, a₁, b₁, e₁, hl⟩ := hX
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := enc_eq hM e₁ ex
  rcases h with h | ⟨rfl, -⟩
  · exact ⟨f', o', l', a', b', ey, Z2BM4.DiagramPairing.below_trans hM₂ h hl⟩
  · exact ⟨f', o', l', a', b', ey, hl⟩

/-- An earlier stage of a tuple of layer `c` is below it in the block order. -/
theorem ltBlock_of_ltTop {Y X : Real M₂} {c : Num M₂} (hY : LtTop Y X) (hl : ¬ Low X c)
    (ha : ¬ Above X c) : LtBlock c Y X := by
  have hM₂ := Reduct.reduct_models _ hM
  obtain ⟨f', o', l', a', b', ey, wy, ay, f, o, l, a, b, ex, wx, ax, h⟩ := hY
  have hlc : ¬ below l c := fun h' => hl ⟨f, o, l, a, b, ex, h'⟩
  have hcl : ¬ below c l := fun h' => ha ⟨f, o, l, a, b, ex, h'⟩
  have heq : l = c := by
    rcases Z2BM4.DiagramPairing.below_trichotomy hM₂ l c with h' | h' | h'
    · exact absurd h' hlc
    · exact h'
    · exact absurd h' hcl
  subst heq
  refine ⟨f', o', l', a', b', ey, wy, ay, f, o, l, a, b, ex, wx, ax, ?_⟩
  rcases h with h | ⟨rfl, hb⟩
  · exact .inl ⟨h, hlc⟩
  · exact .inr ⟨hlc, hlc, hb⟩

/-- One layer: from a solution `Tp` of the recursion of `Top` below layer `c`, the
recursion of `blockStF` along `LtBlock c` gives `Top` up to layer `c`. -/
theorem step (fix : RecFix M (.base ltBlockFm) blockStF) (c : Num M₂) (Tp : Cls M)
    (hTp : ∀ X, Low X c → (inCls X Tp ↔ StageTop Tp X)) :
    ∃ F : Cls M, ∀ X, inCls X F ↔ Above X c ∨ StageTop F X := by
  let ν : Nat → Num M₂ := fun _ => c
  let μ : Nat → Real M₂ := fun _ => Classical.choice (M.nonempty _)
  let ρ : Nat → Cls M := fun _ => Tp
  have hlt : ∀ Y X, Lt (.base ltBlockFm) ν μ ρ Y X ↔ LtBlock c Y X := by
    intro Y X
    unfold Lt
    exact holds_ltBlockFm Y X
  have hst : ∀ H X, Stage blockStF ν μ ρ H X ↔
      (Low X c ∧ inCls X Tp) ∨ (¬ Low X c ∧ (Above X c ∨ StageTop H X)) := by
    intro H X
    unfold Stage
    exact holds_blockStF hM (ρ := ρ) X H Tp
  have trans : ∀ X Y Z, Lt (.base ltBlockFm) ν μ ρ Z Y → Lt (.base ltBlockFm) ν μ ρ Y X →
      Lt (.base ltBlockFm) ν μ ρ Z X := fun X Y Z h1 h2 =>
    (hlt Z X).mpr (block_trans hM ((hlt Z Y).mp h1) ((hlt Y X).mp h2))
  have wf : ∀ D : Cls M, (∃ Y, inCls Y D) →
      ∃ Y, inCls Y D ∧ ∀ Z, Lt (.base ltBlockFm) ν μ ρ Z Y → ¬ inCls Z D := by
    intro D hD
    obtain ⟨Y, hY, hmin⟩ := block_wf hM c D hD
    exact ⟨Y, hY, fun Z hZ => hmin Z ((hlt Z Y).mp hZ)⟩
  have loc : ∀ H H' X, (∀ Y, Lt (.base ltBlockFm) ν μ ρ Y X → (inCls Y H ↔ inCls Y H')) →
      (Stage blockStF ν μ ρ H X ↔ Stage blockStF ν μ ρ H' X) := by
    intro H H' X hHH
    rw [hst, hst]
    by_cases hl : Low X c
    · simp only [hl, true_and, not_true_eq_false, false_and, or_false]
    by_cases ha : Above X c
    · simp only [hl, ha, false_and, not_false_eq_true, true_or, and_self, or_true]
    rw [stage_local hM H H' X fun Y hY => hHH Y ((hlt Y X).mpr (ltBlock_of_ltTop hM hY hl ha))]
  obtain ⟨F, hF⟩ := fix trans wf loc
  have hF' : ∀ X, inCls X F ↔ (Low X c ∧ inCls X Tp) ∨ (¬ Low X c ∧ (Above X c ∨ StageTop F X)) :=
    fun X => (hF X).trans (hst F X)
  refine ⟨F, fun X => ?_⟩
  by_cases hl : Low X c
  · have hagree : ∀ Y, LtTop Y X → (inCls Y Tp ↔ inCls Y F) := by
      intro Y hY
      have hYl := low_of_ltTop hM hY hl
      rw [hF' Y]
      simp only [hYl, true_and, not_true_eq_false, false_and, or_false]
    rw [hF' X]
    simp only [hl, true_and, not_true_eq_false, false_and, or_false, not_above_of_low hM hl,
      false_or]
    exact (hTp X hl).trans (stage_local hM Tp F X hagree)
  · rw [hF' X]
    simp only [hl, false_and, not_false_eq_true, true_and, false_or]

/-- For each numeral `L`, the recursion of `Top` up to layer `L`, by `L+1` steps. -/
theorem exists_topL (fix : RecFix M (.base ltBlockFm) blockStF) :
    ∀ L : Nat, ∃ T : Cls M, ∀ X, inCls X T ↔ Above X (numV L) ∨ StageTop T X := by
  have hM₂ := Reduct.reduct_models _ hM
  intro L
  induction L with
  | zero =>
    refine step hM fix _ (Classical.choice (M.nonempty _)) fun X hX => ?_
    obtain ⟨_, _, l, _, _, -, hl⟩ := hX
    exact absurd hl (Z2BM4.DiagramColumns.below_zero hM₂ l)
  | succ L ih =>
    obtain ⟨T, hT⟩ := ih
    refine step hM fix _ T fun X hX => ?_
    have hna : ¬ Above X (numV L) := by
      obtain ⟨f, o, l, a, b, e, hl⟩ := hX
      rintro ⟨f', o', l', a', b', e', hl'⟩
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := enc_eq hM e' e
      rcases (Z2BM4.DiagramColumns.below_succ hM₂ _ (numV L)).mp hl with h | rfl
      · exact Z2BM4.DiagramPairing.below_irrefl hM₂ _ (Z2BM4.DiagramPairing.below_trans hM₂ h hl')
      · exact Z2BM4.DiagramPairing.below_irrefl hM₂ _ hl'
    rw [hT X]
    simp only [hna, false_or]

end Step

/-! ## The theory -/

/-- The recursions of `Π²₀-CA₀⁺`: every class-free operator along the block
order (length `ω₁`) and along the layer order (length `ω`). -/
def PlusPair (lt _st : Fm3) : Prop := lt = .base ltBlockFm ∨ lt = .base Top.ltLayerFm

/-- `Π²₀-CA₀⁺` of upper.md §7. -/
def theoryPlus : Theory sig₃ := theoryRec PlusPair

/-- |Π²₀-CA₀⁺|. -/
noncomputable def ptoPlus : Ordinal.{0} := ptoIn theoryPlus (fullModel_models PlusPair)

/-- The recursion of `Top` bounded by a numeral holds in every model of `Π²₀-CA₀⁺`. -/
theorem recFix_topL {M : Structure.{0,0,0,0} sig₃} (hM : Theory.Models M theoryPlus) (L : Nat) :
    RecFix M (.base Top.ltFm) (Top.stageBF (nm L)) := by
  intro ν μ ρ _ _ _
  obtain ⟨T, hT⟩ := exists_topL (models_base hM)
    (recFix_of_models (A := PlusPair) hM (lt := .base ltBlockFm) (st := blockStF) (.inl rfl)
      trivial blockStF_CF) L
  refine ⟨T, fun X => (hT X).trans ?_⟩
  unfold Stage
  rw [Top.holds_stageBF (models_base hM), val_nm]

/-- Every model of `Π²₀-CA₀⁺` is a model of `T_{<ω}`. -/
theorem models_omega {M : Structure.{0,0,0,0} sig₃} (hM : Theory.Models M theoryPlus) :
    Theory.Models M theoryOmega := by
  intro s hs
  cases hs with
  | base h => exact hM _ (.base h)
  | recur hA hlt hst =>
    rename_i lt st
    have hfix : RecFix M lt st := by
      rcases hA with ⟨hl, L, hs⟩ | ⟨hl, hs⟩
      · subst hl hs
        exact @recFix_topL M hM L
      · subst hl hs
        exact recFix_of_models (A := PlusPair) hM (lt := .base Top.ltLayerFm) (st := Val.stageValF)
          (.inr rfl) trivial Val.stageValF_CF
    exact recSentence_true @hfix

/-- |T_{<ω}| ≤ |Π²₀-CA₀⁺|. -/
theorem ptoOmega_le_ptoPlus : ptoOmega ≤ ptoPlus := by
  apply Ordinal.iSup_le
  intro p
  let q : PresentationIn theoryPlus :=
    { p with derivation := derive₃ fun M hM => p.derivation.sound (models_omega hM) Env.empty }
  exact presentation_le_ptoIn _ q

/-- |Π²₀-CA₀⁺| ≤ |third-order ATR₀|: the axioms of `Π²₀-CA₀⁺` are axioms of
third-order ATR₀. -/
theorem ptoPlus_le_ptoATR : ptoPlus ≤ ptoATR := by
  apply Ordinal.iSup_le
  intro p
  let q : PresentationIn theoryATR :=
    { p with derivation := mapDerivation (fun {s} h => match s, h with
        | _, .base h => .base h
        | _, .recur _ hlt hst => .recur trivial hlt hst) p.derivation }
  exact presentation_le_ptoIn _ q

open OneY.Numeric in
/-- |1-Y| ≤ |Π²₀-CA₀⁺|. -/
theorem oneY_le_ptoPlus (wo : Por.StrictWellOrder GeneratedExpr GeneratedLt) :
    oneYType wo ≤ ptoPlus :=
  (oneY_le_ptoOmega wo).trans ptoOmega_le_ptoPlus

end OneYBounds.Plus
