import WyPto.Total.Frames

/-!
# Self-similarity of the weak expansion: first pieces

For a legal `s = f ⌢ (l)` with `l > 1`, root column `c_r` and `w = |f| - c_r`, let
`L = |f| + w` and `W(s) = s[2]|_L ⌢ (s[2]_L + 1)` (`stepW`). The mountain `reduced` of `W(s)`
(the build of `W(s)` with its last value decreased by 1) is the build of `s[2]|_{L+1}`, and its
columns are the first `L + 1` columns of the mountain of `s[2]` (`expandDiagram s 2`).
-/

namespace WyPto.Chain

open OmegaY OmegaY.Canonical
open OmegaY.Expansion.Dynamics (Expr)

/-- The values of the reduced mountain of `W(s)`. -/
theorem stepW_reduced_values {v : Expr} {L : Nat}
    (h : 1 ≤ L ∧ L < (OmegaY.Expansion.Dynamics.next v 2).val.length)
    {f' : List Nat} {l' : Nat} (hW : (stepW v L).val = f' ++ [l']) :
    f' ++ [l' - 1] = (OmegaY.Expansion.Dynamics.next v 2).val.take (L + 1) := by
  rw [stepW_val h] at hW
  obtain ⟨hf, hl⟩ := List.append_inj' hW.symm rfl
  simp only [List.cons.injEq, and_true] at hl
  subst hf
  subst hl
  rw [Nat.add_sub_cancel, List.take_add_one, List.getElem?_eq_getElem h.2]
  rfl

/-- The columns `≤ L` of the reduced mountain of `W(s)` are those of the mountain of `s[2]`. -/
theorem stepW_reduced_columns {v : Expr} {L : Nat}
    (h : 1 ≤ L ∧ L < (OmegaY.Expansion.Dynamics.next v 2).val.length)
    {f' : List Nat} {l' : Nat} (hW : (stepW v L).val = f' ++ [l'])
    (prep : OmegaY.Expansion.Preparation f' l') {D : Mountain}
    (hD : OmegaY.Expansion.expandDiagram v.val 2 = .ok D) :
    ∀ j, j < L + 1 → prep.reduced[j]? = D[j]? := by
  intro j hj
  obtain ⟨out, D', hD', hout, _, hbuild, _⟩ :=
    OmegaY.Expansion.expand_total_canonical v.property 2
  rw [hD] at hD'
  obtain rfl : D = D' := Except.ok.inj hD'
  have hnext : out = (OmegaY.Expansion.Dynamics.next v 2).val :=
    Except.ok.inj (hout.symm.trans (OmegaY.Expansion.Dynamics.next_run v 2))
  subst hnext
  have hred := prep.reduced_build
  rw [stepW_reduced_values h hW] at hred
  have hsplit := List.take_append_drop (L + 1) (OmegaY.Expansion.Dynamics.next v 2).val
  have hred' : build ((OmegaY.Expansion.Dynamics.next v 2).val.take (L + 1) ++ []) =
      .ok prep.reduced := by rw [List.append_nil]; exact hred
  have hD2 : build ((OmegaY.Expansion.Dynamics.next v 2).val.take (L + 1) ++
      (OmegaY.Expansion.Dynamics.next v 2).val.drop (L + 1)) = .ok D := by
    rw [hsplit]; exact hbuild
  exact build_common_prefix hred' hD2 (by simp; omega)

end WyPto.Chain

#print axioms WyPto.Chain.stepW_reduced_columns
