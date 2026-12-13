import OneYBounds.Ordinal3
import OneY.Dynamics

/-!
# The statement of the upper bound |1-Y| < |Π²₁-CA₀|

`GeneratedExpr` is the set of 1-Y sequences generated from the seeds `(1,m)`
and `GeneratedLt` its lexicographic order (Phyrion's definitions, as adapted in
koteitan/1y-wo-por). The order type takes the well-ordering as an argument, in
the way Goucher's `bm4Type` does; 1y-wo-por supplies one as
`OneY.Numeric.generated_strictWellOrder Por.expansion_wellFounded`.
-/

namespace OneYBounds

open OneY.Numeric

/-- The well-order instance determined by a strict well-ordering. -/
theorem isWellOrder (wo : Por.StrictWellOrder GeneratedExpr GeneratedLt) :
    IsWellOrder GeneratedExpr GeneratedLt where
  wf := wo.wellFounded
  trichotomous a b noAB noBA :=
    (wo.trichotomy a b).resolve_right (fun h => h.elim noAB noBA)

/-- |1-Y|: the order type of the generated 1-Y sequences under `<_lex`. -/
noncomputable def oneYType (wo : Por.StrictWellOrder GeneratedExpr GeneratedLt) : Ordinal.{0} :=
  @Ordinal.type GeneratedExpr GeneratedLt (isWellOrder wo)

/-- The target theorem of docs/plan.md: |1-Y| < |Π²₁-CA₀|. -/
def UpperBound : Prop :=
  ∀ wo : Por.StrictWellOrder GeneratedExpr GeneratedLt, oneYType wo < pto₃ 1

/-- The final step of docs/plan.md §2.5 in ordinal form: a presentation for
Π²ₖ-CA₀ whose order type exceeds |1-Y| gives |1-Y| < |Π²ₖ-CA₀|. -/
theorem oneYType_lt_pto₃_of_lt_type {k : Nat} (wo : Por.StrictWellOrder GeneratedExpr GeneratedLt)
    (p : Presentation₃ k) (h : oneYType wo < Ordinal.type p.lt) :
    oneYType wo < pto₃ k :=
  h.trans_le (presentation_le_pto₃ p)

/-- The same step with an explicit map: an order-preserving map of the generated
1-Y sequences below one point of a presentation for Π²ₖ-CA₀ gives |1-Y| < |Π²ₖ-CA₀|. -/
theorem oneYType_lt_pto₃ {k : Nat} (wo : Por.StrictWellOrder GeneratedExpr GeneratedLt)
    (p : Presentation₃ k) (f : GeneratedExpr → Nat) (top : Nat)
    (mono : ∀ a b, GeneratedLt a b → p.lt (f a) (f b))
    (below : ∀ a, p.lt (f a) top) :
    oneYType wo < pto₃ k := by
  letI := isWellOrder wo
  have segment : Ordinal.type GeneratedLt ≤ Ordinal.typein p.lt top := by
    rw [← Ordinal.type_subrel]
    apply Ordinal.type_le_iff'.mpr
    exact ⟨RelEmbedding.ofMonotone (fun a => ⟨f a, below a⟩) (fun a b h => mono a b h)⟩
  calc oneYType wo = Ordinal.type GeneratedLt := rfl
    _ ≤ Ordinal.typein p.lt top := segment
    _ < Ordinal.type p.lt := Ordinal.typein_lt_type _ _
    _ ≤ pto₃ k := presentation_le_pto₃ p

end OneYBounds
