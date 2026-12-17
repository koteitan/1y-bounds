import OmegaY.Expansion.FinalHighEventSampling
import OmegaY.Expansion.ActualCanonicalReconstruction
import OmegaY.Expansion.LegalDynamics

/-!
# The block-0 boundary column of an expansion (notes/40-review.md, Lemma 10.309)

The weak-magma expansion of Phyrion1343/WO-PTO-Lean (`expandDiagram`) first builds the
mountain `reduced = M(front ++ [last - 1])` and keeps all of its columns; the copied blocks
are appended to the right (`Preparation.expandDiagram_reduced_preserved`). So for
`t = front ++ [last]` (in the notes `t = a↑x`, `x = front.length`, `a_x = last - 1`) and
`m ≥ 1`, the column `x` of `M(t[m])` is the column `x` of `M(a)`.
-/

namespace WyPto.Mountain

open OmegaY OmegaY.Canonical OmegaY.Expansion

theorem front_cons_of_legal {front : List Nat} {last : Nat} (hLegal : Legal (front ++ [last]))
    (hLast : 1 < last) :
    ∃ middle, front = 1 :: middle ∧ ∀ value ∈ middle, 0 < value := by
  rcases hLegal with h | ⟨rest, hrest, hpos⟩
  · simp at h
  · cases front with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hrest
      omega
    | cons head middle =>
      simp only [List.cons_append, List.cons.injEq] at hrest
      obtain ⟨rfl, rfl⟩ := hrest
      exact ⟨middle, rfl, fun v hv => hpos v (by simp [hv])⟩

/-- The expansion diagram keeps column `x = front.length` of `M(front ++ [last - 1])`. -/
theorem expandDiagram_column_x {front : List Nat} {last : Nat}
    (hLegal : Legal (front ++ [last])) (hLast : 1 < last) {copies : Nat} (hCopies : 0 < copies)
    {mountain reduced : Mountain} (hRun : expandDiagram (front ++ [last]) copies = .ok mountain)
    (hRed : Canonical.build (front ++ [last - 1]) = .ok reduced) :
    mountain[front.length]? = reduced[front.length]? := by
  obtain ⟨middle, rfl, hpos⟩ := front_cons_of_legal hLegal hLast
  obtain ⟨p⟩ := preparation_total middle last hpos hLast
  have he : p.reduced = reduced := Except.ok.inj (p.reduced_build.symm.trans hRed)
  subst he
  have hsize := build_size p.reduced_build
  simp only [List.length_append, List.length_singleton] at hsize
  exact p.expandDiagram_reduced_preserved hLast hCopies hRun _ (by omega)

/-- **Lemma 10.309** (weak-magma form). Let `s = front ++ [last]` be legal with `last > 1`, and
`m ≥ 1`. The column `x = front.length` of `M(s[m])` is the column `x` of
`M(front ++ [last - 1])`: same cells, bottom to top (rows, values, stored parents). -/
theorem next_column_x (s : Dynamics.Expr) {front : List Nat} {last : Nat}
    (hs : s.val = front ++ [last]) (hLast : 1 < last) {copies : Nat} (hCopies : 0 < copies)
    {M R : Mountain} (hM : Canonical.build (Dynamics.next s copies).val = .ok M)
    (hR : Canonical.build (front ++ [last - 1]) = .ok R) :
    M[front.length]? = R[front.length]? := by
  have hLegal : Legal (front ++ [last]) := hs ▸ s.property
  obtain ⟨output, mountain, hDiagram, hExpand, _, hBuild, _⟩ :=
    expand_total_canonical hLegal copies
  have hout : (Dynamics.next s copies).val = output := by
    have h := Dynamics.next_run s copies
    rw [hs, hExpand] at h
    exact (Except.ok.inj h).symm
  rw [hout, hBuild] at hM
  have hMm : mountain = M := Except.ok.inj hM
  subst hMm
  exact expandDiagram_column_x hLegal hLast hCopies hDiagram hR

#print axioms next_column_x

end WyPto.Mountain
