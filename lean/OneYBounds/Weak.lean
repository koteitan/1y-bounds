import OneYBounds.Main
import OneYBounds.Layer

/-!
# Upper bounds by theories between Π²₀-CA₀ and Π²₁-CA₀

upper.md §6–7. Lemma C' uses Π²₁ comprehension only for two transfinite
recursions of class-free operators along a class-well-founded relation (`Top`
and `VC`, through `ClassRec.exists_fix`). So the proof goes through in weaker
theories that add such recursions to Π²₀-CA₀ as an axiom schema.

* `recF lt st` says: if `lt` is transitive and well-founded on classes and `st`
  is local, the recursion of `st` along `lt` has a solution. Its universal
  closure is `recSentence lt st`.
* `theoryRec A` is `theory₃ 0` (Π²₀-CA₀) with `recSentence lt st` for the
  class-free pairs `(lt, st)` in `A`.
* `theoryATR` takes every class-free pair: third-order ATR₀ (recursion of Π²₀
  operators along class-well-founded relations).
* `theory1Y` takes only the two pairs of Lemma C' (`T_1Y` of upper.md §7):
  `Top` along the stage order `LtTop` (length `ω₁ · ω`) and `VC` along the layer
  order `LtLayer` (rank `ω`).
* `ptoIn T` is the proof-theoretic ordinal of a theory `T` that is true in the
  full model, defined as `pto₃` is.

* `theoryOmega` takes the recursion of `VC` and, for each numeral `L`, the
  recursion of `Top` with the layers bounded by `L` (`T_{<ω}`).

Results: |1-Y| ≤ |T_{<ω}| ≤ |T_1Y|, and |1-Y| < |T_1Y| ≤ |third-order ATR₀| ≤ |Π²₁-CA₀|
(`oneY_lt_pto1Y`, `pto1Y_le_ptoATR`, `ptoATR_le_pto₃`).
-/

namespace OneYBounds.Weak

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open L3
open Arith (push)
open Arith3
open ClassRec (Lt Stage RecFix s1 s2)
open Form (nm numV val_nm)

/-! ## The recursion axiom as a formula -/

/-- Set renaming for `Lt Y X` with `Z`, `Y`, `X` the set variables `0`, `1`, `2`. -/
def t1 : Nat → Nat
  | 0 => 1
  | 1 => 2
  | j + 2 => j + 3

/-- Class renaming for `Stage H X` with `H'`, `H` the class variables `0`, `1`. -/
def c1 : Nat → Nat
  | 0 => 1
  | j + 1 => j + 2

/-- `lt` is transitive. -/
def transF (lt : Fm3) : Fm3 :=
  .allS (.allS (.allS (.imp (lt.rn id s1 id) (.imp (lt.rn id t1 id) (lt.rn id s2 id)))))

/-- Every nonempty class has an `lt`-minimal member. -/
def wfF (lt : Fm3) : Fm3 :=
  .allC (.imp (.exS (.memC 0 0))
    (.exS (.and (.memC 0 0) (.allS (.imp (lt.rn id id (· + 1)) (.not (.memC 0 0)))))))

/-- The stage at `X` depends only on the members of the class below `X`. -/
def locF (lt st : Fm3) : Fm3 :=
  .allC (.allC (.allS (.imp
    (.allS (.imp (lt.rn id id (· + 2)) (.iff (.memC 0 1) (.memC 0 0))))
    (.iff (st.rn id id c1) (st.rn id id (up (· + 1)))))))

/-- A class `T` with `X ∈ T ↔ Stage T X`. -/
def fixF (st : Fm3) : Fm3 := .exC (.allS (.iff (.memC 0 0) st))

/-- The recursion axiom for the pair `(lt, st)`. -/
def recF (lt st : Fm3) : Fm3 := .imp (transF lt) (.imp (wfF lt) (.imp (locF lt st) (fixF st)))

section Holds

variable {M : Structure.{0,0,0,0} sig₃} (lt st : Fm3) (ν : Nat → Num M) (μ : Nat → Real M)
  (ρ : Nat → Cls M)

theorem holds_transF :
    (transF lt).holds ν μ ρ ↔ ∀ X Y Z, Lt lt ν μ ρ Z Y → Lt lt ν μ ρ Y X → Lt lt ν μ ρ Z X := by
  have e1 : ∀ X Y Z : Real M,
      (fun j => push Z (push Y (push X μ)) (s1 j)) = push Z (push Y μ) := by
    intro X Y Z; funext j; rcases j with _ | _ | j <;> rfl
  have e2 : ∀ X Y Z : Real M,
      (fun j => push Z (push Y (push X μ)) (t1 j)) = push Y (push X μ) := by
    intro X Y Z; funext j; rcases j with _ | _ | j <;> rfl
  have e3 : ∀ X Y Z : Real M,
      (fun j => push Z (push Y (push X μ)) (s2 j)) = push Z (push X μ) := by
    intro X Y Z; funext j; rcases j with _ | _ | j <;> rfl
  simp only [transF, Fm3.holds, Fm3.holds_rn, e1, e2, e3]
  exact Iff.rfl

theorem holds_wfF :
    (wfF lt).holds ν μ ρ ↔ ∀ D : Cls M, (∃ Y, inCls Y D) →
      ∃ Y, inCls Y D ∧ ∀ Z, Lt lt ν μ ρ Z Y → ¬ inCls Z D := by
  simp only [wfF, Fm3.holds, Fm3.holds_rn]
  exact Iff.rfl

theorem holds_locF :
    (locF lt st).holds ν μ ρ ↔ ∀ H H' X, (∀ Y, Lt lt ν μ ρ Y X → (inCls Y H ↔ inCls Y H')) →
      (Stage st ν μ ρ H X ↔ Stage st ν μ ρ H' X) := by
  have e1 : ∀ H H' : Cls M, (fun K => push H' (push H ρ) (c1 K)) = push H ρ := by
    intro H H'; funext K; rcases K with _ | K <;> rfl
  have e2 : ∀ H H' : Cls M, (fun K => push H' (push H ρ) (up (· + 1) K)) = push H' ρ := by
    intro H H'; funext K; rcases K with _ | K <;> rfl
  simp only [locF, Fm3.holds, Fm3.holds_rn, e1, e2]
  exact Iff.rfl

theorem holds_fixF :
    (fixF st).holds ν μ ρ ↔ ∃ T : Cls M, ∀ X, inCls X T ↔ Stage st ν μ ρ T X := by
  simp only [fixF, Fm3.holds]
  exact Iff.rfl

theorem holds_recF :
    (recF lt st).holds ν μ ρ ↔
      ((∀ X Y Z, Lt lt ν μ ρ Z Y → Lt lt ν μ ρ Y X → Lt lt ν μ ρ Z X) →
        (∀ D : Cls M, (∃ Y, inCls Y D) → ∃ Y, inCls Y D ∧ ∀ Z, Lt lt ν μ ρ Z Y → ¬ inCls Z D) →
        (∀ H H' X, (∀ Y, Lt lt ν μ ρ Y X → (inCls Y H ↔ inCls Y H')) →
          (Stage st ν μ ρ H X ↔ Stage st ν μ ρ H' X)) →
        ∃ T : Cls M, ∀ X, inCls X T ↔ Stage st ν μ ρ T X) := by
  simp only [recF, Fm3.holds]
  rw [holds_transF, holds_wfF, holds_locF, holds_fixF]

end Holds

/-! ## The recursion axiom as a sentence -/

/-- A formula with all its variables free. -/
def closeF (p : Fm3) : OpenFormula sig₃ (ctx p.nv p.sv p.cv) :=
  p.write (numT p.nv p.sv p.cv) (setT p.nv p.sv p.cv) (clsT p.nv p.sv p.cv)

theorem closeF_read {M : Structure.{0,0,0,0} sig₃} (p : Fm3) (ν : Nat → M.Carrier N)
    (μ : Nat → M.Carrier S) (ρ : Nat → Cls M) :
    (closeF p).satisfies (quoteEnv p.nv p.sv p.cv ν μ ρ) ↔ p.holds ν μ ρ := by
  unfold closeF
  refine (Fm3.read p _ _ _ _).trans ?_
  apply p.holds_congr
  · intro j hj; exact numT_eval _ _ _ ν μ ρ j hj
  · intro X hX; exact setT_eval _ _ _ ν μ ρ X (Nat.lt_succ_of_lt hX)
  · intro K hK; exact clsT_eval _ _ _ ν μ ρ K (Nat.lt_succ_of_lt hK)

/-- The universal closure of the recursion axiom. -/
def recSentence (lt st : Fm3) : Sentence sig₃ :=
  Metatheory.Formula.forall_close (closeF (recF lt st))

/-- A universal closure is true in a structure when its body holds under every
assignment of the parameters. -/
theorem forall_close_of_all {M : Structure.{0,0,0,0} sig₃} {F : SortContext sig₃}
    (a : OpenFormula sig₃ F) (all : ∀ η : Env M [] F, a.satisfies η) :
    (Metatheory.Formula.forall_close a).TrueIn M := by
  induction F with
  | nil => exact all Env.empty
  | cons s F ih =>
    rw [Metatheory.Formula.forall_close_cons]
    apply ih
    intro η
    exact (Formula.satisfies_forallFreeTop η a).mpr (fun x => all (η.pushFree x))

/-- The recursion sentence is true in a structure in which the recursion has a
solution. -/
theorem recSentence_true {M : Structure.{0,0,0,0} sig₃} {lt st : Fm3} (h : RecFix M lt st) :
    (recSentence lt st).TrueIn M := by
  apply forall_close_of_all
  intro η
  unfold closeF
  rw [Fm3.read]
  exact (holds_recF lt st _ _ _).mpr fun trans wf loc => h trans wf loc

/-- A structure in which the recursion sentence is true solves the recursion. -/
theorem recFix_of_true {M : Structure.{0,0,0,0} sig₃} {lt st : Fm3}
    (h : (recSentence lt st).TrueIn M) : RecFix M lt st := by
  intro ν μ ρ trans wf loc
  have h0 := Reduct.of_forall_close _ h (quoteEnv _ _ _ ν μ ρ)
  exact (holds_recF lt st ν μ ρ).mp ((closeF_read (recF lt st) ν μ ρ).mp h0) trans wf loc

/-! ## The theories -/

/-- Π²₀-CA₀ with the recursion axioms of the class-free pairs in `A`. -/
inductive theoryRec (A : Fm3 → Fm3 → Prop) : Theory sig₃ where
  | base {s : Sentence sig₃} : theory₃ 0 s → theoryRec A s
  | recur {lt st : Fm3} : A lt st → lt.CF → st.CF → theoryRec A (recSentence lt st)

/-- Third-order ATR₀: Π²₀-CA₀ with the recursion of every class-free operator
along every class-free, class-well-founded relation. -/
def theoryATR : Theory sig₃ := theoryRec fun _ _ => True

/-- The two recursions of Lemma C' (`Top` and `VC`). The bound of the layers of
`Top` is the number variable `0`, a parameter of the recursion. `Top` runs along
the stage order (length `ω₁ · ω`), `VC` along the layer order (rank `ω`). -/
def OneYPair (lt st : Fm3) : Prop :=
  (lt = .base Top.ltFm ∧ st = Top.stageBF (.var 0)) ∨
    (lt = .base Top.ltLayerFm ∧ st = Val.stageValF)

/-- T_1Y of upper.md §7: Π²₀-CA₀ with the two recursions of Lemma C'. -/
def theory1Y : Theory sig₃ := theoryRec OneYPair

/-- The recursions of Lemma C' with a numeral `L` as the bound of the layers of
`Top`. -/
def OmegaPair (lt st : Fm3) : Prop :=
  (lt = .base Top.ltFm ∧ ∃ L : Nat, st = Top.stageBF (nm L)) ∨
    (lt = .base Top.ltLayerFm ∧ st = Val.stageValF)

/-- `T_{<ω}`: Π²₀-CA₀ with the recursion of `VC` and the recursions of `Top`
bounded by the numerals. -/
def theoryOmega : Theory sig₃ := theoryRec OmegaPair

variable {A : Fm3 → Fm3 → Prop}

theorem models_base {M : Structure.{0,0,0,0} sig₃} (hM : Theory.Models M (theoryRec A)) :
    Theory.Models M (theory₃ 0) :=
  fun _ h => hM _ (.base h)

theorem recFix_of_models {M : Structure.{0,0,0,0} sig₃} (hM : Theory.Models M (theoryRec A))
    {lt st : Fm3} (hA : A lt st) (hlt : lt.CF) (hst : st.CF) : RecFix M lt st :=
  recFix_of_true (hM _ (.recur hA hlt hst))

/-- Every model of Π²₁-CA₀ is a model of `theoryRec A`. -/
theorem models_of_one {M : Structure.{0,0,0,0} sig₃} (hM : Theory.Models M (theory₃ 1)) :
    Theory.Models M (theoryRec A) := by
  intro s hs
  cases hs with
  | base h => exact hM _ (theory₃_step h)
  | recur _ hlt hst => exact recSentence_true (ClassRec.recFix_of_one hM hlt hst)

theorem fullModel_models (A : Fm3 → Fm3 → Prop) : Theory.Models fullModel₃ (theoryRec A) :=
  models_of_one (fullModel₃_models 1)

/-- A model of `T_1Y` has, for every bound of the layers, sets that satisfy the
supply sentence (Lemma C'). -/
theorem lemmaC_1Y {M : Structure.{0,0,0,0} sig₃} (hM : Theory.Models M theory1Y)
    (bd : Z2BM4.DiagramColumns.Num (Reduct.reduct M)) :
    ∃ S : Supply.Data (Reduct.reduct M), Supply.Holds S bd :=
  Supplied.lemmaC_rec M (models_base hM) (.var 0)
    (recFix_of_models (A := OneYPair) hM (lt := .base Top.ltFm) (.inl ⟨rfl, rfl⟩) trivial
      (Top.stageBF_CF _))
    (recFix_of_models (A := OneYPair) hM (lt := .base Top.ltLayerFm) (.inr ⟨rfl, rfl⟩) trivial
      Val.stageValF_CF) fun _ => bd

/-- A model of `T_{<ω}` has, for every numeral `L`, sets that satisfy the supply
sentence for the layers below `L`. -/
theorem lemmaC_omega {M : Structure.{0,0,0,0} sig₃} (hM : Theory.Models M theoryOmega)
    (L : Nat) : ∃ S : Supply.Data (Reduct.reduct M), Supply.Holds S (numV L) := by
  obtain ⟨S, hS⟩ := Supplied.lemmaC_rec M (models_base hM) (nm L)
    (recFix_of_models (A := OmegaPair) hM (lt := .base Top.ltFm) (.inl ⟨rfl, L, rfl⟩) trivial
      (Top.stageBF_CF _))
    (recFix_of_models (A := OmegaPair) hM (lt := .base Top.ltLayerFm) (.inr ⟨rfl, rfl⟩) trivial
      Val.stageValF_CF) fun _ => Z2BM4.DiagramColumns.zero _
  exact ⟨S, by rwa [val_nm] at hS⟩

/-- The recursion of `Top` with the bound `.var 0` gives the recursion with the
bound `nm L`: take `numV L` for the variable. -/
theorem recFix_nm {M : Structure.{0,0,0,0} sig₃} (hM : Theory.Models M (theory₃ 0))
    (h : RecFix M (.base Top.ltFm) (Top.stageBF (.var 0))) (L : Nat) :
    RecFix M (.base Top.ltFm) (Top.stageBF (nm L)) := by
  intro ν μ ρ trans wf loc
  let ν' : Nat → Z2BM4.DiagramColumns.Num (Reduct.reduct M) := fun _ => numV L
  have hlt : ∀ Y X, Lt (.base Top.ltFm) ν' μ ρ Y X ↔ Lt (.base Top.ltFm) ν μ ρ Y X := by
    intro Y X
    unfold Lt
    exact (Top.holds_ltFm Y X).trans (Top.holds_ltFm Y X).symm
  have hst : ∀ H X, Stage (Top.stageBF (.var 0)) ν' μ ρ H X ↔
      Stage (Top.stageBF (nm L)) ν μ ρ H X := by
    intro H X
    unfold Stage
    rw [Top.holds_stageBF hM, Top.holds_stageBF hM, val_nm]
    rfl
  obtain ⟨T, hT⟩ := h (ν := ν')
    (fun X Y Z h1 h2 => (hlt _ _).mpr (trans X Y Z ((hlt _ _).mp h1) ((hlt _ _).mp h2)))
    (fun D hD => by
      obtain ⟨Y, hY, hmin⟩ := wf D hD
      exact ⟨Y, hY, fun Z hZ => hmin Z ((hlt _ _).mp hZ)⟩)
    (fun H H' X hHH => (hst H X).trans ((loc H H' X fun Y hY => hHH Y ((hlt _ _).mpr hY)).trans
      (hst H' X).symm))
  exact ⟨T, fun X => (hT X).trans (hst T X)⟩

/-- Every model of `T_1Y` is a model of `T_{<ω}`. -/
theorem models_omega {M : Structure.{0,0,0,0} sig₃} (hM : Theory.Models M theory1Y) :
    Theory.Models M theoryOmega := by
  intro s hs
  cases hs with
  | base h => exact hM _ (.base h)
  | recur hA hlt hst =>
    rename_i lt st
    -- substitute in `RecFix`, not in the sentence: the elaborator is slow on
    -- `recSentence` of an explicit formula
    have hfix : RecFix M lt st := by
      rcases hA with ⟨hl, L, hs⟩ | ⟨hl, hs⟩
      · subst hl hs
        exact @recFix_nm M (models_base hM)
          (recFix_of_models (A := OneYPair) hM (lt := .base Top.ltFm) (st := Top.stageBF (.var 0))
            (.inl ⟨rfl, rfl⟩) trivial (Top.stageBF_CF _)) L
      · subst hl hs
        exact recFix_of_models (A := OneYPair) hM (lt := .base Top.ltLayerFm) (st := Val.stageValF)
          (.inr ⟨rfl, rfl⟩) trivial Val.stageValF_CF
    exact recSentence_true @hfix

/-! ## Proof-theoretic ordinals of theories true in the full model -/

/-- A recursive linear order on ℕ, presented by an arithmetic formula, with a
derivation of its minimum principle in `T` (as `Presentation₃`). -/
structure PresentationIn (T : Theory sig₃) where
  formula : OpenFormula sig₃ [N, N]
  arithmetic : Item1ComparisonEvidence.Supported (· = N) (fun _ => False) formula
  recursive : ComputablePred (fun p : Nat × Nat => interprets₃ formula p.1 p.2)
  transitive : ∀ {x y z}, interprets₃ formula x y → interprets₃ formula y z →
    interprets₃ formula x z
  comparable : ∀ x y, x = y ∨ interprets₃ formula x y ∨ interprets₃ formula y x
  derivation : HilbertDerivation T [] (minimumPrinciple formula)

namespace PresentationIn

variable {T : Theory sig₃}

abbrev lt (p : PresentationIn T) : Nat → Nat → Prop := interprets₃ p.formula

/-- Soundness in the full model makes the presented order well-founded. -/
theorem wellFounded (hT : Theory.Models fullModel₃ T) (p : PresentationIn T) :
    WellFounded p.lt := by
  have valid : (minimumPrinciple p.formula).TrueIn fullModel₃ := p.derivation.sound hT Env.empty
  have minimum := (Item1CounterexampleSource.satisfies_iff_minimal memNS p.formula
    fullModel₃).mp ((Item1CounterexampleSource.satisfies_iff_minimumSentence memNS
    p.formula fullModel₃).mpr valid)
  have least : ∀ P : Nat → Prop, (∃ n, P n) → ∃ x, P x ∧ ∀ y, p.lt y x → ¬ P y := minimum
  constructor
  intro n
  apply Classical.byContradiction
  intro bad
  obtain ⟨x, hx, none⟩ := least (fun i => ¬ Acc p.lt i) ⟨n, bad⟩
  exact hx (Acc.intro _ fun y hy => Classical.byContradiction (none y hy))

theorem isWellOrder (hT : Theory.Models fullModel₃ T) (p : PresentationIn T) :
    IsWellOrder Nat p.lt where
  wf := p.wellFounded hT
  trichotomous x y noXY noYX :=
    (p.comparable x y).resolve_right (fun h => h.elim noXY noYX)

end PresentationIn

/-- |T|: the supremum of the order types of the presentations for `T`. -/
noncomputable def ptoIn (T : Theory sig₃) (hT : Theory.Models fullModel₃ T) : Ordinal.{0} :=
  ⨆ p : PresentationIn T, @Ordinal.type Nat p.lt (p.isWellOrder hT)

theorem presentation_le_ptoIn {T : Theory sig₃} (hT : Theory.Models fullModel₃ T)
    (p : PresentationIn T) : @Ordinal.type Nat p.lt (p.isWellOrder hT) ≤ ptoIn T hT :=
  Ordinal.le_iSup (fun p : PresentationIn T => @Ordinal.type Nat p.lt (p.isWellOrder hT)) p

/-- |T_1Y|. -/
noncomputable def pto1Y : Ordinal.{0} := ptoIn theory1Y (fullModel_models OneYPair)

/-- |T_{<ω}|. -/
noncomputable def ptoOmega : Ordinal.{0} := ptoIn theoryOmega (fullModel_models OmegaPair)

/-- |third-order ATR₀|. -/
noncomputable def ptoATR : Ordinal.{0} := ptoIn theoryATR (fullModel_models fun _ _ => True)

/-! ## The bounds -/

/-- The order `P` as a presentation for `T_1Y`. -/
noncomputable def presentation1Y : PresentationIn theory1Y where
  formula := Order.formula
  arithmetic := Order.arithmetic
  recursive := Order.recursive
  transitive := Order.transitive
  comparable := Order.comparable
  derivation := derive₃ fun _ hM => LemmaA.minimumPrinciple_true (models_base hM) (lemmaC_1Y hM)

open OneY.Numeric in
/-- |1-Y| < |T_1Y|, given the well-foundedness of the expansion. -/
theorem oneY_lt_pto1Y_of (hWF : WellFounded Step)
    (wo : Por.StrictWellOrder GeneratedExpr GeneratedLt) : oneYType wo < pto1Y :=
  (Child.lt_type (Final.presentation Supplied.lemmaC) rfl wo hWF).trans_le
    (presentation_le_ptoIn _ presentation1Y)

open OneY.Numeric in
/-- |1-Y| < |T_1Y|. -/
theorem oneY_lt_pto1Y (wo : Por.StrictWellOrder GeneratedExpr GeneratedLt) :
    oneYType wo < pto1Y :=
  oneY_lt_pto1Y_of Por.expansion_wellFounded wo

/-- |1-Y| < |T_1Y| for the well-ordering that 1y-wo-por gives. -/
theorem generated_lt_pto1Y : oneYType Por.generated_strictWellOrder < pto1Y :=
  oneY_lt_pto1Y _

/-- The order `P_L` as a presentation for `T_{<ω}`. -/
noncomputable def presentationOmega (L : Nat) : PresentationIn theoryOmega where
  formula := Layer.formulaL L
  arithmetic := Layer.arithmeticL L
  recursive := Layer.recursiveL L
  transitive := Layer.transitiveL L
  comparable := Layer.comparableL L
  derivation := derive₃ fun _ hM => (lemmaC_omega hM L).elim fun _ hS =>
    Layer.minimumPrincipleL_true (models_base hM) L hS

open OneY.Numeric in
/-- |1-Y| ≤ |T_{<ω}|: the rank of the seed `(1, m+1)` is below the order type of
`P_L` with `L` the bound of the layers of its diagram. -/
theorem oneY_le_ptoOmega (wo : Por.StrictWellOrder GeneratedExpr GeneratedLt) :
    oneYType wo ≤ ptoOmega := by
  refine oneYType_le wo Por.expansion_wellFounded fun m => ?_
  let p := presentationOmega (Layer.seedBound m)
  letI := p.isWellOrder (fullModel_models OmegaPair)
  letI := isWellOrder wo
  exact (Layer.typein_seed_lt_type m p.lt (fun x y => Layer.interprets_iffL (Layer.seedBound m) x y)
    Por.expansion_wellFounded).trans_le (presentation_le_ptoIn _ p)

/-- |T_{<ω}| ≤ |T_1Y|: every model of `T_1Y` is a model of `T_{<ω}`. -/
theorem ptoOmega_le_pto1Y : ptoOmega ≤ pto1Y := by
  apply Ordinal.iSup_le
  intro p
  let q : PresentationIn theory1Y :=
    { p with derivation := derive₃ fun M hM => p.derivation.sound (models_omega hM) Env.empty }
  exact presentation_le_ptoIn _ q

/-- |T_1Y| ≤ |third-order ATR₀|: the axioms of `T_1Y` are axioms of third-order ATR₀. -/
theorem pto1Y_le_ptoATR : pto1Y ≤ ptoATR := by
  apply Ordinal.iSup_le
  intro p
  let q : PresentationIn theoryATR :=
    { p with derivation := mapDerivation (fun {s} h => match s, h with
        | _, .base h => .base h
        | _, .recur _ hlt hst => .recur trivial hlt hst) p.derivation }
  exact presentation_le_ptoIn _ q

/-- |third-order ATR₀| ≤ |Π²₁-CA₀|: every model of Π²₁-CA₀ is a model of
third-order ATR₀, so a derivation in third-order ATR₀ gives one in Π²₁-CA₀. -/
theorem ptoATR_le_pto₃ : ptoATR ≤ pto₃ 1 := by
  apply Ordinal.iSup_le
  intro p
  let q : Presentation₃ 1 :=
    { p with derivation := derive₃ fun M hM => p.derivation.sound (models_of_one hM) Env.empty }
  exact presentation_le_pto₃ q

end OneYBounds.Weak
