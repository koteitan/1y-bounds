import WyPto.Transfer.Bound
import WyPto.Transfer.Parents

/-!
# Transporting a bounded (UD) comparison (notes/12-leaves.md, Proposition 10.32)

Compare a and e in parallel with u and e', starting just after the two
bumped positions. At the first discrepancy in either comparison, only the
parent lists of the two target columns are needed. In particular, no
reconstruction statement about the rest of the copy is necessary.
-/

namespace WyPto.Chain

open OmegaY OmegaY.Canonical WyPto.Cmp
open OmegaY.Expansion.Dynamics (Expr Lex next lex_asymm)

/-- At one position in a pair of copies, the same prefix-dependent rule
accounts for the multiplicity of each shifted parent. -/
def CommonCopy (cr w : Nat) (a e u e' : Column) : Prop :=
  ∃ extra : List Endpoint → Nat,
    parents u = repeatParents (shiftParent cr w) extra (a.toList.map RL) ∧
    parents e' = repeatParents (shiftParent cr w) extra (e.toList.map RL)

/-- Compare single values on a common left part of each mountain. -/
theorem CommonCopy.compare {cr w : Nat} {a e u e' : Column}
    (h : CommonCopy cr w a e u e')
    {f g ta te tu te' : List Nat} {i j k l : Nat} {A E U E' : Mountain}
    (ha : build (f ++ i :: ta) = .ok A) (he : build (f ++ j :: te) = .ok E)
    (hu : build (g ++ k :: tu) = .ok U) (he' : build (g ++ l :: te') = .ok E')
    (ca : A[f.length]? = some a) (ce : E[f.length]? = some e)
    (cu : U[g.length]? = some u) (ce' : E'[g.length]? = some e')
    (hij : i ≤ j) (hlk : l ≤ k) : i = j ∧ k = l := by
  obtain ⟨extra, hx, hy⟩ := h
  rcases lt_or_eq_of_le hij with hlt | hEq
  · obtain ⟨c, d, hc, hd, hp⟩ := build_parentLt ha he hlt
    rw [ca, Option.some.injEq] at hc
    rw [ce, Option.some.injEq] at hd
    subst c d
    have hk := (build_parents_iff hu he' cu ce').mp (by
      rw [hx, hy]
      exact hp.repeat_lt (shiftParent_strict cr w) extra)
    omega
  · subst j
    have heq := build_common_prefix (front := f ++ [i]) (leftTail := ta) (rightTail := te)
      (by simpa using ha) (by simpa using he) (show f.length < _ by simp)
    rw [ca, ce, Option.some.injEq] at heq
    subst e
    have hn : ¬ l < k := by
      intro hlt
      have hlex := (build_parents_iff he' hu ce' cu).mpr hlt
      rw [hx, hy] at hlex
      exact List.lex_asymm (fun h => lt_asymm h) hlex hlex
    omega

/-- Only the first pair of positions where either comparison changes.
Both source and target comparisons are between words of sufficient length. -/
def CopyAtDifference (cr w y : Nat) (a e u e' : Expr) : Prop :=
  ∀ q, y < q → q < a.val.length →
    a.val.take q = e.val.take q → u.val.take (q+w) = e'.val.take (q+w) →
    (a.val[q]? ≠ e.val[q]? ∨ u.val[q+w]? ≠ e'.val[q+w]?) →
    ∀ A E U E' : Mountain, build a.val = .ok A → build e.val = .ok E →
      build u.val = .ok U → build e'.val = .ok E' →
    ∀ ca ce cu ce', A[q]? = some ca → E[q]? = some ce →
      U[q+w]? = some cu → E'[q+w]? = some ce' → CommonCopy cr w ca ce cu ce'

private theorem split_build {s f : List Nat} {q : Nat} {M : Mountain}
    (hs : build s = .ok M) (hq : q < s.length) (hf : s.take q = f) :
    build (f ++ s[q] :: s.drop (q+1)) = .ok M := by
  rw [← hf, ← List.drop_eq_getElem_cons hq, List.take_append_drop]
  exact hs

private theorem column_at {s : List Nat} {M : Mountain} (hs : build s = .ok M)
    {q : Nat} (hq : q < s.length) : ∃ c, M[q]? = some c := by
  have h : q < M.size := by rwa [build_size hs]
  exact ⟨_, Array.getElem?_eq_getElem h⟩

theorem CopyAtDifference.transfer {cr w y : Nat} {a e u e' : Expr}
    (h : CopyAtDifference cr w y a e u e')
    (hs : a.val.length ≤ e.val.length) (ht : u.val.length ≤ e'.val.length)
    (hw : u.val.length = a.val.length + w) (hy : y < a.val.length)
    (hsa : a.val.take (y+1) <+: e.val) (htu : u.val.take (y+w+1) <+: e'.val)
    (hge : ¬ Lex e a) : ¬ Lex e' u := by
  intro hlt
  obtain ⟨A, ha, _⟩ := build_total a.property
  obtain ⟨E, he, _⟩ := build_total e.property
  obtain ⟨U, hu, _⟩ := build_total u.property
  obtain ⟨E', he', _⟩ := build_total e'.property
  have aux : ∀ q, y+1 ≤ q → q ≤ a.val.length →
      a.val.take q = e.val.take q ∧ u.val.take (q+w) = e'.val.take (q+w) := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base =>
      intro _
      rw [Nat.add_right_comm y 1 w]
      simpa [List.length_take, min_eq_left (show y+1 ≤ a.val.length by omega),
        min_eq_left (show y+w+1 ≤ u.val.length by omega)] using
        And.intro (List.prefix_iff_eq_take.mp hsa) (List.prefix_iff_eq_take.mp htu)
    | succ q hq ih =>
      intro hq'
      obtain ⟨h1, h2⟩ := ih (by omega)
      have qa : q < a.val.length := hq'
      have qe : q < e.val.length := by omega
      have qu : q+w < u.val.length := by omega
      have qe' : q+w < e'.val.length := by omega
      have hij := le_of_not_gt (fun hl => hge (lex_of_take_lt h1.symm qe qa hl))
      have hlk := le_of_not_gt (fun hl => lex_asymm hlt (lex_of_take_lt h2 qu qe' hl))
      have eq : a.val[q] = e.val[q] ∧ u.val[q+w] = e'.val[q+w] := by
        by_contra hn
        have hd : a.val[q]? ≠ e.val[q]? ∨ u.val[q+w]? ≠ e'.val[q+w]? := by
          simpa [List.getElem?_eq_getElem, qa, qe, qu, qe'] using (not_and_or.mp hn)
        obtain ⟨ca, hca⟩ := column_at ha qa
        obtain ⟨ce, hce⟩ := column_at he qe
        obtain ⟨cu, hcu⟩ := column_at hu qu
        obtain ⟨ce', hce'⟩ := column_at he' qe'
        have hc := h q hq qa h1 h2 hd A E U E' ha he hu he' ca ce cu ce' hca hce hcu hce'
        exact hn (hc.compare (split_build ha qa rfl) (split_build he qe h1.symm)
          (split_build hu qu rfl) (split_build he' qe' h2.symm)
          (by simpa [List.length_take, min_eq_left qa.le] using hca)
          (by simpa [List.length_take, min_eq_left qa.le] using hce)
          (by simpa [List.length_take, min_eq_left qu.le] using hcu)
          (by simpa [List.length_take, min_eq_left qu.le] using hce') hij hlk)
      rw [Nat.add_right_comm q 1 w, List.take_succ_eq_append_getElem qa,
        List.take_succ_eq_append_getElem qe, List.take_succ_eq_append_getElem qu,
        List.take_succ_eq_append_getElem qe', h1, h2, eq.1, eq.2]
      exact ⟨rfl, rfl⟩
  have hf := (aux a.val.length hy le_rfl).2
  rw [← hw, List.take_length] at hf
  exact not_lex_of_prefix (List.prefix_iff_eq_take.mpr hf) hlt

end WyPto.Chain

#print axioms WyPto.Chain.CopyAtDifference.transfer
