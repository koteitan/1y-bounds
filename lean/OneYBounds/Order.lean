import OneYBounds.TreeStd
import OneYBounds.ArithFree
import OneYBounds.Ordinal3
import OneYBounds.Decide
import Mathlib.Computability.RE

/-!
# The comparison formula of `P`

`Order.formula` is the formula `Tree.ord` of `P`, written as an arithmetic
formula of third-order arithmetic with two free number variables. In the full
model it says `Tree.Ord` of the standard model (`interprets_iff`), so it is a
strict linear order (`transitive`, `comparable`; docs/task.md 1-3-2-3). Its
quantifiers are bounded, so it is decided by a primitive recursive function
(`recursive`; docs/task.md 1-3-2-4).
-/

namespace OneYBounds.Order

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open L3
open Code TreeStd

/-- The formula of `P`: number variable `0` comes before number variable `1`. -/
def ordFm : Arith.Fm := Tree.ord (.var 0) (.var 1)

theorem ordFm_setFree : ordFm.setFree = true := rfl

/-- The comparison formula of `P` in the language of third-order arithmetic. -/
def formula : OpenFormula sig₃ [N, N] := Reduct.formula ordFm.twoF

theorem arithmetic : Item1ComparisonEvidence.Supported (· = N) (fun _ => False) formula :=
  Reduct.formula_supported _ (ordFm.supported_writeA _)

/-- In the full model the formula says `P` of the standard model. -/
theorem interprets_iff (x y : Nat) : interprets₃ formula x y ↔ Tree.Ord (M := Std) x y := by
  unfold interprets₃ formula
  rw [Reduct.satisfies_endpoints]
  exact (Arith.Fm.twoF_read (M := Std) _ ordFm_setFree x y
    (fun _ => Classical.choice (Std.nonempty _))).trans (Tree.holds_ord std_models _ _ _ _)

theorem irreflexive (x : Nat) : ¬ interprets₃ formula x x := by
  rw [interprets_iff]; exact ord_irrefl x

theorem transitive {x y z : Nat} (h1 : interprets₃ formula x y) (h2 : interprets₃ formula y z) :
    interprets₃ formula x z := by
  rw [interprets_iff] at *
  exact ord_trans h1 h2

theorem comparable (x y : Nat) : x = y ∨ interprets₃ formula x y ∨ interprets₃ formula y x := by
  rw [interprets_iff, interprets_iff]
  exact ord_total x y

theorem ordFm_bounded : Decide.Fm.bounded ordFm = true := rfl

theorem ord_iff_evalL (x y : Nat) :
    Tree.Ord (M := Std) x y ↔ Decide.Fm.evalL ordFm [x, y] = true := by
  let μ : Nat → Z2BM4.DiagramColumns.Real Std := fun _ => Classical.choice (Std.nonempty _)
  exact (Tree.holds_ord std_models (.var 0) (.var 1) (fun i => [x, y].getD i 0) μ).symm.trans
    (Decide.Fm.holds_std ordFm ordFm_bounded [x, y] μ)

/-- The order `P` is recursive. -/
theorem recursive : ComputablePred (fun p : Nat × Nat => interprets₃ formula p.1 p.2) := by
  refine ComputablePred.computable_iff.mpr ⟨fun p => Decide.Fm.evalL ordFm [p.1, p.2], ?_, ?_⟩
  · exact ((Decide.Fm.primrec_evalL ordFm).comp (Primrec.list_cons.comp Primrec.fst
      (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))).to_comp
  · funext p
    exact propext ((interprets_iff p.1 p.2).trans (ord_iff_evalL p.1 p.2))

end OneYBounds.Order
