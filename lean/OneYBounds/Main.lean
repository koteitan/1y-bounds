import OneYBounds.LemmaC
import Por.WellOrdering

/-!
# The upper bound |1-Y| < |Π²₁-CA₀|

`Supplied.upperBound` proves the target theorem from the well-foundedness of the
1-Y expansion. 1y-wo-por proves that well-foundedness (`Por.expansion_wellFounded`),
so the target theorem holds with no hypothesis (`upperBound`). `generated_lt_pto₃`
states it for the well-ordering that 1y-wo-por gives
(`Por.generated_strictWellOrder`).
-/

namespace OneYBounds

/-- The target theorem of docs/plan.md: |1-Y| < |Π²₁-CA₀|. -/
theorem upperBound : UpperBound := Supplied.upperBound Por.expansion_wellFounded

/-- |1-Y| < |Π²₁-CA₀| for the well-ordering of the generated 1-Y sequences that
1y-wo-por gives. -/
theorem generated_lt_pto₃ : oneYType Por.generated_strictWellOrder < pto₃ 1 :=
  upperBound _

end OneYBounds
