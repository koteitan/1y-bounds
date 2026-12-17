import WyPto.Cmp.ColumnMono
import WyPto.Total.Skeleton
import WyPto.Tie.TieOneMk
import WyPto.Official.Recon.FinalStageF
import OmegaY.Expansion.ActualCanonicalReconstruction

/-!
# Lemma 10.66 from a comparison of the output mountains (notes/41-lean.md §7)

Both expansions return the values of their output mountain, and both output mountains are the
canonical builds of those values: for the weak expansion by `expandDiagram_reconstruct`
(Phyrion1343/WO-PTO-Lean), for the official expansion by `FinalStageF.reconstructionHolds`.
By `build_colLt` (Lemma 5.6 of notes/07-psi.md, one direction), the first value where the two
outputs differ is the first column where the two mountains differ, and the smaller value has the
`◁`-smaller column. So `Hyp66pos` follows from `HypPROG`: the official output mountain is never
`◁`-before the weak one.
-/

namespace WyPto.Cmp

open OmegaY OmegaY.Canonical
open OmegaY.Expansion.Dynamics (Expr Lex)

/-- Mountains compared column by column: the first column where they differ is `◁`-smaller in
`A`, or `A` ends there. -/
def MtLt (A B : Mountain) : Prop :=
  ∃ X : Nat, (∀ Y : Nat, Y < X → A[Y]? = B[Y]?) ∧
    ((A[X]? = none ∧ ∃ b, B[X]? = some b) ∨
      ∃ a b, A[X]? = some a ∧ B[X]? = some b ∧ ColLt a b)

theorem lex_cases {a b : List Nat} (h : List.Lex (· < ·) a b) :
    (∃ c, b = a ++ c ∧ c ≠ []) ∨
      ∃ p x y ta tb, x < y ∧ a = p ++ x :: ta ∧ b = p ++ y :: tb := by
  induction h with
  | nil => exact Or.inl ⟨_, rfl, by simp⟩
  | @cons x l1 l2 _ ih =>
    rcases ih with ⟨c, hc, hne⟩ | ⟨p, x', y', ta, tb, hxy, ha, hb⟩
    · exact Or.inl ⟨c, by simp [hc], hne⟩
    · exact Or.inr ⟨x :: p, x', y', ta, tb, hxy, by simp [ha], by simp [hb]⟩
  | @rel x l1 y l2 hxy => exact Or.inr ⟨[], x, y, l1, l2, hxy, rfl, rfl⟩

/-- **Lex order of values gives the column order of the built mountains.** -/
theorem mtLt_of_lex {a b : List Nat} {A B : Mountain} (ha : build a = .ok A)
    (hb : build b = .ok B) (h : List.Lex (· < ·) a b) : MtLt A B := by
  rcases lex_cases h with ⟨c, rfl, hne⟩ | ⟨p, x, y, ta, tb, hxy, rfl, rfl⟩
  · refine ⟨a.length, fun Y hY => ?_, Or.inl ⟨?_, ?_⟩⟩
    · exact build_common_prefix (front := a) (leftTail := []) (by simpa using ha) hb hY
    · rw [Array.getElem?_eq_none]
      rw [build_size ha]
    · have hs := build_size hb
      simp only [List.length_append] at hs
      have hc : 0 < c.length := List.length_pos_of_ne_nil hne
      exact ⟨B[a.length], Array.getElem?_eq_getElem (by omega)⟩
  · refine ⟨p.length, fun Y hY => build_common_prefix ha hb hY, Or.inr ?_⟩
    exact build_colLt ha hb hxy

/-- **(PROG)**: the official output mountain is never `◁`-before the weak one. -/
def HypPROG : Prop :=
  ∀ (v : Expr), WyPto.Dyn.Generated v → ∀ m, 0 < m → ∀ Rw Ro : Mountain,
    OmegaY.Expansion.expandDiagram v.val m = .ok Rw →
    Official.expandDiagram v.val m = .ok Ro → ¬ MtLt Ro Rw

/-- **Lemma 10.66 from (PROG).** -/
theorem hyp66pos_of_prog (h : HypPROG) : WyPto.Chain.Hyp66pos := by
  intro v hv m hm hlex
  obtain ⟨Ro, hRo, hvo⟩ := Official.Reconstruction.expand_ok (WyPto.Dyn.next_run v m)
  have hbo := Official.Recon.FinalStageF.reconstructionHolds v.val m Ro _ hRo hvo
  obtain ⟨out, Rw, hRw, hEw, _, hbw, _⟩ :=
    OmegaY.Expansion.expand_total_canonical v.property m
  have hout : out = (OmegaY.Expansion.Dynamics.next v m).val := by
    have := OmegaY.Expansion.Dynamics.next_run v m
    rw [hEw] at this
    exact Except.ok.inj this
  subst hout
  exact h v hv m hm Rw Ro hRw hRo (mtLt_of_lex hbo hbw hlex)

/-- **The top theorem with (PROG).** `|official ω-Y| = |weak ω-Y|` from (PROG) and (TR⁺). -/
theorem omegaType_eq_weak_of_PROG_TR (hp : HypPROG) (htr : WyPto.Chain.HypTRw) :
    WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  WyPto.Chain.omegaType_eq_weak_of_66pos_TR_tie (hyp66pos_of_prog hp) htr

end WyPto.Cmp

#print axioms WyPto.Cmp.hyp66pos_of_prog
#print axioms WyPto.Cmp.omegaType_eq_weak_of_PROG_TR
