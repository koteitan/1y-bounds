import WyPto.Total.CandRows

/-!
# `HypWLink` from the shape of the last column of `M(W(s))` (06-k1 Lemma 5.1)

Of the fields of `WLink`, the decrement `reduced`, the last value `last'` and the length `x0_lt`
follow from the definition of `stepW`, and `root_lt` follows from `top`
(`Preparation.root_row_lt_top`). What is left is 06-k1 Lemma 5.1 (12-leaves Prop. 10.33): the
root of `W(s)` is in column `x₀`, the top of its last column is at row `τ`, and its root row is
the highest row of column `x₀` below `τ`.
-/

namespace WyPto.Chain

open OmegaY OmegaY.Canonical OmegaY.Expansion
open OmegaY.Expansion.Dynamics (Expr)
open WyPto.Mountain

/-- 06-k1 Lemma 5.1 (the mountain of `W(s)`), the part used by `WLink`. -/
def HypWTop : Prop :=
  ∀ (s : Expr) (f : List Nat) (l : Nat), s.val = f ++ [l] → ∀ (hl : 1 < l)
    (p : Preparation f l) (f' : List Nat) (l' : Nat),
    (stepW s (f.length + (f.length - p.root.column))).val = f' ++ [l'] →
    ∀ (p' : Preparation f' l'),
      p'.root.column = p.reduced.size - 1 ∧ p'.lastTop.row = p.lastTop.row ∧
      ∀ (nodes : Column) (i : Nat) (c : Cell), p.reduced[p.reduced.size - 1]? = some nodes →
        nodes[i]? = some c → c.row < p.lastTop.row → c.row ≤ p'.rootCell.row

theorem hypWLink_of_top (h : HypWTop) : HypWLink := by
  intro s f l hs hl p f' l' hW p'
  have hroot := p.root_before_last
  have hlen2 := next_two_length s hs hl p
  have hL : 1 ≤ f.length + (f.length - p.root.column) ∧
      f.length + (f.length - p.root.column) <
        (OmegaY.Expansion.Dynamics.next s 2).val.length := by
    constructor <;> omega
  have hf' : f'.length = f.length + (f.length - p.root.column) := by
    have h1 := stepW_len hL
    rw [hW] at h1
    simp at h1
    omega
  have hl' : 1 < l' := by
    obtain ⟨f2, l2, h2, hl2⟩ := stepW_last hL
    rw [hW] at h2
    have h3 := (List.append_inj' h2 rfl).2
    simp only [List.cons.injEq, and_true] at h3
    omega
  obtain ⟨hcol, htop, hmax⟩ := h s f l hs hl p f' l' hW p'
  exact
    { last' := hl'
      reduced := stepW_reduced_eq_block_one s hs hl p hW p'
      root_col := hcol
      x0_lt := by rw [p.reduced_size_eq, hf']; omega
      top := htop
      root_lt := by rw [← htop]; exact p'.root_row_lt_top hl'
      root_max := hmax }

/-- **|official ω-Y| = |weak ω-Y|** from (6.6), Lemma 5.1 and (TR⁺). -/
theorem omegaType_eq_weak_of_66pos_wtop_TR (h66 : Hyp66pos) (hT : HypWTop) (htr : HypTRw) :
    WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_66pos_wlink_TR h66 (hypWLink_of_top hT) htr

end WyPto.Chain

#print axioms WyPto.Chain.hypWLink_of_top
#print axioms WyPto.Chain.omegaType_eq_weak_of_66pos_wtop_TR
