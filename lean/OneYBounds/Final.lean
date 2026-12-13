import OneYBounds.LemmaA
import OneYBounds.Child
import OneYBounds.Statement

/-!
# The final combination

docs/plan.md §2.5 with two hypotheses that are not proved yet: Lemma C'
(`LemmaC`: the reduct of every model of Π²₁-CA₀ has sets satisfying (S1)–(S4))
and the well-foundedness of the expansion (`WellFounded Step`, proved in
1y-wo-por as `Por.expansion_wellFounded`). From them the goal `UpperBound`
follows (`upperBound`): Lemma A' and completeness give a presentation of the
order `P` for Π²₁-CA₀ (`presentation`), and its order type exceeds |1-Y|.
-/

namespace OneYBounds.Final

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open OneY.Numeric

/-- Lemma C': the reduct of every model of Π²₁-CA₀ has, for every bound `bd`,
sets satisfying the supply sentence with the chain for the layers below `bd`. -/
def LemmaC : Prop :=
  ∀ M : Structure.{0,0,0,0} sig₃, Theory.Models M (theory₃ 1) →
    ∀ bd : Z2BM4.DiagramColumns.Num (Reduct.reduct M),
      ∃ S : Supply.Data (Reduct.reduct M), Supply.Holds S bd

/-- The order `P` as a presentation for Π²₁-CA₀, given Lemma C'. -/
noncomputable def presentation (hC : LemmaC) : Presentation₃ 1 where
  formula := Order.formula
  arithmetic := Order.arithmetic
  recursive := Order.recursive
  transitive := Order.transitive
  comparable := Order.comparable
  derivation := derive₃ fun M hM => LemmaA.minimumPrinciple_true hM (hC M hM)

/-- |1-Y| < |Π²₁-CA₀|, given Lemma C' and the well-foundedness of the expansion. -/
theorem upperBound (hC : LemmaC) (hWF : WellFounded Step) : UpperBound := fun wo =>
  oneYType_lt_pto₃_of_lt_type wo (presentation hC) (Child.lt_type (presentation hC) rfl wo hWF)

end OneYBounds.Final
