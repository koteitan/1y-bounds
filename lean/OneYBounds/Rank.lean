import OneYBounds.Statement

/-!
# The rank argument: |1-Y| is below the order type of a path order

This file proves two items of `docs/task.md`:

* (E2) in a generated sequence `s`, every `t <_lex s` satisfies `t ≤_lex s[N]`
  for some `N`;
* the comparison of order types: a well-order `r` with a node for every seed
  below a top node, and below every node of a nonempty `s` a node of `s[N]`
  for each `N`, has order type greater than |1-Y|.

The second item replaces the general statement about Kleene–Brouwer orders and
tree ranks in docs/plan.md §2.1: only "a child is below its parent" is used.

Both take the well-foundedness of the 1-Y expansion step as a hypothesis; it
is proved in koteitan/1y-wo-por as `Por.expansion_wellFounded`.
-/

namespace OneYBounds

open OneY.Numeric

namespace Gen

/-- The expansion `s[N]` of a generated sequence, as a generated sequence. -/
def expand (s : GeneratedExpr) (N : Nat) : GeneratedExpr :=
  ⟨OneY.Numeric.expand s.val N, by
    obtain ⟨n, h⟩ := s.property
    exact ⟨n, h.tail N⟩⟩

/-- The seed `(1, m+1)` as a generated sequence. -/
def seed (m : Nat) : GeneratedExpr := ⟨ZeroY.Expr.seed m, m, .refl _⟩

theorem lt_of_strictDescent (hWF : WellFounded Step) {t s : GeneratedExpr}
    (h : StrictDescent t.val s.val) : GeneratedLt t s :=
  (generated_exprLt_iff hWF t s).mpr h

/-- An expansion of a nonempty generated sequence is smaller. -/
theorem expand_lt (hWF : WellFounded Step) (s : GeneratedExpr) (hs : s.val.values ≠ [])
    (N : Nat) : GeneratedLt (expand s N) s :=
  lt_of_strictDescent hWF (.single (step_iff_nonempty.mpr ⟨hs, N, rfl⟩))

/-- (E2): everything below a generated sequence `s` lies at or below one of
its expansions `s[N]`. In particular `s` is nonempty. -/
theorem exists_le_expand (hWF : WellFounded Step) {s t : GeneratedExpr}
    (h : GeneratedLt t s) :
    s.val.values ≠ [] ∧ ∃ N, t = expand s N ∨ GeneratedLt t (expand s N) := by
  obtain ⟨b, hpath, hstep⟩ :=
    Relation.TransGen.tail'_iff.mp ((generated_exprLt_iff hWF t s).mp h)
  obtain ⟨hne, N, hN⟩ := step_iff_nonempty.mp hstep
  refine ⟨hne, N, ?_⟩
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hpath with he | hd
  · exact .inl (Subtype.ext (he.symm.trans hN.symm))
  · refine .inr (lt_of_strictDescent hWF ?_)
    change StrictDescent t.val (OneY.Numeric.expand s.val N)
    rw [hN]
    exact hd

/-- Every generated sequence lies at or below a seed. -/
theorem exists_le_seed (hWF : WellFounded Step) (t : GeneratedExpr) :
    ∃ m, t = seed m ∨ GeneratedLt t (seed m) := by
  obtain ⟨m, hm⟩ := t.property
  rcases hm.eq_or_strictDescent with he | hd
  · exact ⟨m, .inl (Subtype.ext he)⟩
  · exact ⟨m, .inr (lt_of_strictDescent hWF hd)⟩

end Gen

/-- The rank of a node bounds the rank of its sequence. `Node b s` says that
the element `b` of the well-order `r` is a node whose sequence is `s`. -/
theorem typein_le_of_node {β : Type} (r : β → β → Prop) [IsWellOrder β r]
    [IsWellOrder GeneratedExpr GeneratedLt] (hWF : WellFounded Step)
    (Node : β → GeneratedExpr → Prop)
    (child : ∀ b s, Node b s → s.val.values ≠ [] →
      ∀ N, ∃ c, Node c (Gen.expand s N) ∧ r c b) :
    ∀ s b, Node b s → Ordinal.typein GeneratedLt s ≤ Ordinal.typein r b := by
  have le_of_le : ∀ {t u : GeneratedExpr}, (t = u ∨ GeneratedLt t u) →
      Ordinal.typein GeneratedLt t ≤ Ordinal.typein GeneratedLt u := by
    rintro t u (rfl | h)
    · exact le_rfl
    · exact ((Ordinal.typein_lt_typein GeneratedLt).mpr h).le
  intro s
  induction s using WellFounded.induction (IsWellFounded.wf : WellFounded GeneratedLt) with
  | _ s ih =>
  intro b hb
  apply le_of_forall_lt
  intro o ho
  obtain ⟨t, rfl⟩ :=
    Ordinal.typein_surj GeneratedLt (ho.trans (Ordinal.typein_lt_type _ _))
  have hts : GeneratedLt t s := (Ordinal.typein_lt_typein GeneratedLt).mp ho
  obtain ⟨hne, N, hle⟩ := Gen.exists_le_expand hWF hts
  obtain ⟨c, hc, hcb⟩ := child b s hb hne N
  exact (le_of_le hle).trans_lt ((ih _ (Gen.expand_lt hWF s hne N) c hc).trans_lt
    ((Ordinal.typein_lt_typein r).mpr hcb))

/-- |1-Y| is at most `o` if the rank of every seed is below `o`. -/
theorem oneYType_le (wo : Por.StrictWellOrder GeneratedExpr GeneratedLt)
    (hWF : WellFounded Step) {o : Ordinal.{0}}
    (h : ∀ m, @Ordinal.typein GeneratedExpr GeneratedLt (isWellOrder wo) (Gen.seed m) < o) :
    oneYType wo ≤ o := by
  letI := isWellOrder wo
  apply le_of_forall_lt
  intro o' ho
  obtain ⟨t, rfl⟩ := Ordinal.typein_surj GeneratedLt ho
  obtain ⟨m, hle⟩ := Gen.exists_le_seed hWF t
  refine lt_of_le_of_lt ?_ (h m)
  rcases hle with rfl | hlt
  · exact le_rfl
  · exact ((Ordinal.typein_lt_typein GeneratedLt).mpr hlt).le

/-- The comparison of order types. `Node b s` says that the element `b` of the
well-order `r` is a node whose sequence is `s`. If every seed has a node below
`root`, and every node of a nonempty `s` has, for each `N`, a node of `s[N]`
below it, then |1-Y| is less than the order type of `r`. -/
theorem oneYType_lt_type {β : Type} (r : β → β → Prop) [IsWellOrder β r]
    (wo : Por.StrictWellOrder GeneratedExpr GeneratedLt) (hWF : WellFounded Step)
    (Node : β → GeneratedExpr → Prop) (root : β)
    (start : ∀ m, ∃ b, Node b (Gen.seed m) ∧ r b root)
    (child : ∀ b s, Node b s → s.val.values ≠ [] →
      ∀ N, ∃ c, Node c (Gen.expand s N) ∧ r c b) :
    oneYType wo < Ordinal.type r := by
  letI := isWellOrder wo
  have le_of_le : ∀ {t u : GeneratedExpr}, (t = u ∨ GeneratedLt t u) →
      Ordinal.typein GeneratedLt t ≤ Ordinal.typein GeneratedLt u := by
    rintro t u (rfl | h)
    · exact le_rfl
    · exact ((Ordinal.typein_lt_typein GeneratedLt).mpr h).le
  have key := typein_le_of_node r hWF Node child
  have top : oneYType wo ≤ Ordinal.typein r root := by
    apply le_of_forall_lt
    intro o ho
    obtain ⟨t, rfl⟩ := Ordinal.typein_surj GeneratedLt ho
    obtain ⟨m, hle⟩ := Gen.exists_le_seed hWF t
    obtain ⟨b, hb, hbr⟩ := start m
    exact (le_of_le hle).trans_lt ((key _ b hb).trans_lt
      ((Ordinal.typein_lt_typein r).mpr hbr))
  exact top.trans_lt (Ordinal.typein_lt_type r root)

end OneYBounds
