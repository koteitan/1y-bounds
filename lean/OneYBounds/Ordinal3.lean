import OneYBounds.Theory3
import Mathlib.SetTheory.Ordinal.Family
import Mathlib.Computability.RE

/-!
# The proof-theoretic ordinal |Π²ₖ-CA₀|

The definition is Goucher's definition of |Z₂| (`Z2BM4.z2Ordinal`) and
hzyhhzy's of |Π¹ₙ-CA₀| (`BMSBounds.pto`), written in the three-sorted language:
the supremum of the order types of recursive linear orders on ℕ given by an
arithmetic comparison formula, for which `theory₃ k` has a Hilbert derivation
of the minimum principle.
-/

namespace OneYBounds

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open L3

/-- `interprets₃ φ x y`: the comparison formula `φ` says `x ≺ y` in the full model. -/
def interprets₃ (φ : OpenFormula sig₃ [N, N]) (x y : Nat) : Prop :=
  φ.satisfies (Item1ArithmeticRoot.Order.endpoints (N := N) fullModel₃ x y)

/-- The minimum principle for `φ`: every inhabited set has a `≺`-minimal element. -/
def minimumPrinciple (φ : OpenFormula sig₃ [N, N]) : Sentence sig₃ :=
  Item1CounterexampleSource.minimumSentence memNS φ

/-- A recursive linear order on ℕ, presented by an arithmetic formula, with a
derivation of its minimum principle in Π²ₖ-CA₀. -/
structure Presentation₃ (k : Nat) where
  formula : OpenFormula sig₃ [N, N]
  arithmetic : Item1ComparisonEvidence.Supported (· = N) (fun _ => False) formula
  recursive : ComputablePred (fun p : Nat × Nat => interprets₃ formula p.1 p.2)
  transitive : ∀ {x y z}, interprets₃ formula x y → interprets₃ formula y z →
    interprets₃ formula x z
  comparable : ∀ x y, x = y ∨ interprets₃ formula x y ∨ interprets₃ formula y x
  derivation : HilbertDerivation (theory₃ k) [] (minimumPrinciple formula)

namespace Presentation₃

variable {k : Nat}

abbrev lt (p : Presentation₃ k) : Nat → Nat → Prop := interprets₃ p.formula

/-- Soundness in the full model makes the presented order well-founded. -/
theorem wellFounded (p : Presentation₃ k) : WellFounded p.lt := by
  have valid : (minimumPrinciple p.formula).TrueIn fullModel₃ :=
    p.derivation.sound (fullModel₃_models k) Env.empty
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

instance (p : Presentation₃ k) : IsWellOrder Nat p.lt where
  wf := p.wellFounded
  trichotomous x y noXY noYX :=
    (p.comparable x y).resolve_right (fun h => h.elim noXY noYX)

/-- A presentation for Π²ₖ-CA₀ is one for Π²ₖ₊₁-CA₀. -/
def step (p : Presentation₃ k) : Presentation₃ (k+1) :=
  { p with derivation := mapDerivation theory₃_step p.derivation }

end Presentation₃

/-- |Π²ₖ-CA₀|: the supremum of the order types of the presentations. -/
noncomputable def pto₃ (k : Nat) : Ordinal.{0} :=
  ⨆ p : Presentation₃ k, Ordinal.type p.lt

theorem presentation_le_pto₃ {k : Nat} (p : Presentation₃ k) :
    Ordinal.type p.lt ≤ pto₃ k :=
  Ordinal.le_iSup _ p

theorem pto₃_mono : Monotone pto₃ := by
  apply monotone_nat_of_le_succ
  intro k
  apply Ordinal.iSup_le
  intro p
  exact presentation_le_pto₃ p.step

end OneYBounds
