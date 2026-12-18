import WyPto.Transfer.Agreement
import WyPto.Transfer.Plain

/-!
# The official and weak-magma ω-Y orders

The identity on sequences embeds the weak generated order cofinally
in the official one. Their order types are equal. In particular the two
families of seed ranks are mutually cofinal as sets of ordinals.
-/

namespace WyPto
open OmegaY OmegaY.Expansion

namespace Chain

theorem hypRouteTotals_holds : HypRouteTotals :=
  hypExpandedParents_iff_totals.mp hypExpandedParents_holds

theorem hypUDw_holds : HypUDw :=
  hypUDw_of_cells_parents Cmp.hypRmkCells_holds
    (hypFrameParents_of_expanded hypExpandedParents_holds)

theorem hypE_holds : HypE :=
  hypE_of_66_UD hyp66_holds (hypUD_of_UDw hypUDw_holds)

end Chain

theorem official_of_weak {u : Dynamics.Expr} (hu : Dynamics.Generated u) : Dyn.Generated u :=
  Chain.official_of_weak Chain.hypE_holds hu

def weakEmbedding : (PTO.Before : _ → _ → Prop) ↪r (Dyn.Before : _ → _ → Prop) :=
  Chain.embed Chain.hypE_holds

theorem weakEmbedding_cofinal (s : Dyn.GeneratedExpr) :
    ∃ t, Dyn.Before s (weakEmbedding t) := by
  obtain ⟨n,h⟩ := s.property
  refine ⟨PTO.root (n+1),?_⟩
  change Dyn.Before s (Dyn.root (n+1))
  exact (Ordinal.typein_lt_typein Dyn.Before).mp
    ((Dyn.rho_le_path (s := Dyn.root n) (t := s) h).trans_lt (Dyn.b_strict (Nat.lt_succ_self n)))

theorem b_weak_le (D : Nat) : PTO.b D ≤ Dyn.b D :=
  Chain.b_weak_le Chain.hypE_holds D

theorem omegaType_eq_weak : Dyn.omegaType = PTO.omegaType :=
  Chain.omegaType_eq_weak Chain.hypE_holds

theorem seeds_mutually_cofinal :
    (∀ D, ∃ K, Dyn.b D < PTO.b K) ∧ (∀ K, ∃ D, PTO.b K < Dyn.b D) := by
  constructor
  · intro D
    by_contra! h
    have bound : PTO.omegaType ≤ Dyn.b D := by
      apply (PTO.seeds_cofinal 0).2
      rintro _ ⟨n,rfl⟩
      exact h (n+0)
    rw [← omegaType_eq_weak] at bound
    exact (Dyn.rho_lt (Dyn.root D)).not_ge bound
  · exact fun K => ⟨K+1,(b_weak_le K).trans_lt (Dyn.b_strict (Nat.lt_succ_self K))⟩

open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second

theorem omegaType_eq_woPTO : Dyn.omegaType = woPTO aca₀ PTO.unionTheory :=
  omegaType_eq_weak.trans PTO.omega_exact.2

theorem omegaType_eq_gap :
    Dyn.omegaType = ⨆ k : {k : ℕ // 0 < k}, PTO.Gap.Original.G k.val k.property :=
  omegaType_eq_weak.trans PTO.Gap.Original.positive_sup.symm

end WyPto

#print axioms WyPto.Chain.hypRouteTotals_holds
#print axioms WyPto.official_of_weak
#print axioms WyPto.weakEmbedding_cofinal
#print axioms WyPto.omegaType_eq_weak
#print axioms WyPto.seeds_mutually_cofinal
#print axioms WyPto.omegaType_eq_woPTO
#print axioms WyPto.omegaType_eq_gap
