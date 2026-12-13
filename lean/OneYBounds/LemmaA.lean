import OneYBounds.Minimum
import OneYBounds.Order

/-!
# Lemma A'

Lemma A' of docs/plan.md §2.3: in every model of `Z2` with sets satisfying the
supply sentence for every bound of the layers (`Supply.Holds`), the minimum
principle of the order `P`
holds (`minimumSentence_true`). Through the reduct, the same holds for the
translated order in every model of `theory₃ k` whose reduct has such sets
(`minimumPrinciple_true`).
-/

namespace OneYBounds.LemmaA

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

/-- Lemma A' in a model of `Z2`. -/
theorem minimumSentence_true {M : Structure.{0,0,0,0} sig} (hM : Theory.Models M Z2)
    (hS : ∀ bd, ∃ S : Supply.Data M, Supply.Holds S bd) :
    (Item1CounterexampleSource.minimumSentence Reduct.mem2 Order.ordFm.twoF).TrueIn M := by
  refine (Item1CounterexampleSource.satisfies_iff_minimumSentence Reduct.mem2 _ M).mp ?_
  refine (Item1CounterexampleSource.satisfies_iff_minimal Reduct.mem2 _ M).mpr ?_
  intro X hX
  obtain ⟨x, hx, hmin⟩ := Minimum.minimum_all hM hS X hX
  refine ⟨x, hx, fun y hy => hmin y ?_⟩
  exact (Tree.holds_ord hM _ _ _ _).mp
    ((Arith.Fm.twoF_read _ Order.ordFm_setFree y x (fun _ => Classical.choice (M.nonempty _))).mp hy)

/-- Lemma A' in a model of `theory₃ k`, given the sets of the supply sentence in
its reduct. -/
theorem minimumPrinciple_true {k : Nat} {M : Structure.{0,0,0,0} sig₃}
    (hM : Theory.Models M (theory₃ k))
    (hS : ∀ bd, ∃ S : Supply.Data (Reduct.reduct M), Supply.Holds S bd) :
    (minimumPrinciple Order.formula).TrueIn M :=
  (Reduct.trueIn_minimumPrinciple M _).mpr (minimumSentence_true (Reduct.reduct_models M hM) hS)

end OneYBounds.LemmaA
