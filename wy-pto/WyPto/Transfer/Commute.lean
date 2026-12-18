import WyPto.Transfer.Local

/-!
# The local parent identity at a fixed pair of positions

The two inner copies use their own bumped-prefix preparations, each
running on a prefix of the original frame. The outer copy keeps the
root and boundary map of the frame. No expanded mountain occurs in
`CommuteAt`.
-/

namespace WyPto.Chain

open OmegaY OmegaY.Canonical OmegaY.Expansion WyPto.Cmp
open OmegaY.Expansion.Dynamics (Expr Lex next)

variable {cr w y q : Nat} {a u : Expr}

/-- Compare the direct copy in U with the copy in A followed by the
frame rule. The left side uses only the source column of the U copy. -/
def CommuteAt (b : LinkedFrames cr w a u) (ha : y < a.val.length)
    (hu : y+w < u.val.length) (q : Nat) : Prop :=
  ∀ (t : Preparation (a.val.take y) (a.val[y]+1))
    (t' : Preparation (u.val.take (y+w)) (u.val[y+w]+1))
    (c c' : Column), LocalCopy t b.p.initial q c →
    ∀ d' : LocalCopy t' b.p'.initial (q+w) c',
      copiedParents b.p'.initial b.p'.initial t'.root d'.shift d'.j d'.refs d'.src =
        copiedParents b.p.initial b.p'.initial b.p.root w q b.refs c

theorem LinkedFrames.length (b : LinkedFrames cr w a u) :
    u.val.length = a.val.length + w := by
  rw [b.hu, b.ha, List.length_append, List.length_append, List.length_singleton,
    List.length_singleton, link_width b.link, b.width]
  omega

private theorem preparations {v : Expr} {i : Nat} (hi : 1 ≤ i) (hv : i < v.val.length) :
    Nonempty (Preparation (v.val.take i) (v.val[i]+1)) := by
  have h := OmegaY.Official.Reconstruction.legal_pos v.property _ (List.getElem_mem hv)
  exact exists_preparation (v := bumpAt v i hi hv) rfl (by omega)

/-- Exact equivalence at an arbitrary pair of columns past the bump with
matching preceding values. No assumption on which values differ. -/
theorem commuteAt_iff (b : LinkedFrames cr w a u) (hy : 1 ≤ y) (ha : y < a.val.length)
    (hu : y+w < u.val.length) {m : Nat} (hm : 0 < m) (hyq : y < q) (hq : q < a.val.length)
    {E E' : Mountain} {ce ce' : Column}
    (he : build (next (bumpAt a y hy ha) m).val = .ok E)
    (he' : build (next (bumpAt u (y+w) (by omega) hu) m).val = .ok E')
    (hs : a.val.take q = (next (bumpAt a y hy ha) m).val.take q)
    (ht : u.val.take (q+w) = (next (bumpAt u (y+w) (by omega) hu) m).val.take (q+w))
    (hc : E[q]? = some ce) (hc' : E'[q+w]? = some ce') :
    CommuteAt b ha hu q ↔
      parents ce' = copiedParents E b.p'.initial b.p.root w q b.refs ce := by
  have hA : build a.val = .ok b.p.initial := b.ha.symm ▸ b.p.initial_build
  have hU : build u.val = .ok b.p'.initial := b.hu.symm ▸ b.p'.initial_build
  have hq' : q+w < u.val.length := by rw [b.length]; omega
  have src := fun t => localCopy_of_bump t hm hyq hq hA he hs hc
  have tgt := fun t' => localCopy_of_bump t' hm (Nat.add_lt_add_right hyq w) hq' hU he' ht hc'
  have heq : copiedParents E b.p'.initial b.p.root w q b.refs ce =
      copiedParents b.p.initial b.p'.initial b.p.root w q b.refs ce := by
    unfold copiedParents
    rw [gapCount_congr (prefix_columns hA he hq hs)]
  rw [heq]
  constructor
  · intro h
    obtain ⟨t⟩ := preparations hy ha
    obtain ⟨t'⟩ := preparations (by omega) hu
    obtain ⟨d⟩ := src t
    obtain ⟨d'⟩ := tgt t'
    exact d'.codes.trans (h t t' ce ce' d d')
  · intro h t t' c c' d d'
    obtain ⟨de⟩ := src t
    obtain ⟨de'⟩ := tgt t'
    rw [← d'.codes, d.unique de, d'.unique de']
    exact h

/-- Only the trigger uses the expansions. Both sides of the resulting
identity are evaluated using the two original frames. -/
theorem expandedParents_iff_commute (b : LinkedFrames cr w a u) (y : Nat) :
    ExpandedParents b y ↔
    ∀ (hy : 1 ≤ y) (ha : y < a.val.length) (hu : y+w < u.val.length),
      let m := a.val.length - y
      let e := next (bumpAt a y hy ha) m
      let e' := next (bumpAt u (y+w) (by omega) hu) m
      ¬ Lex e a → ¬ (u.val <+: e'.val) →
      ∀ q, y < q → q < a.val.length →
        a.val.take q = e.val.take q → u.val.take (q+w) = e'.val.take (q+w) →
        (a.val[q]? ≠ e.val[q]? ∨ u.val[q+w]? ≠ e'.val[q+w]?) → CommuteAt b ha hu q := by
  constructor
  · intro h hy ha hu m e e' hle hnp q hyq hq hs ht hd
    obtain ⟨E, he, _⟩ := build_total e.property
    obtain ⟨E', he', _⟩ := build_total e'.property
    have hm : 0 < m := by unfold m; omega
    have h1 : q < E.size := by
      rw [build_size he]
      have hl : y + m ≤ e.val.length := (bumpAt_next hy ha hm).2
      unfold m at hl
      omega
    have h2 : q+w < E'.size := by
      rw [build_size he']
      have hl : y+w + m ≤ e'.val.length := (bumpAt_next (by omega) hu hm).2
      unfold m at hl
      omega
    exact (commuteAt_iff b hy ha hu hm hyq hq he he' hs ht
      (Array.getElem?_eq_getElem h1) (Array.getElem?_eq_getElem h2)).mpr
        (h hy ha hu hle hnp q hyq hq hs ht hd E E' he he' _ _
          (Array.getElem?_eq_getElem h1) (Array.getElem?_eq_getElem h2))
  · intro h hy ha hu m e e' hle hnp q hyq hq hs ht hd E E' he he' ce ce' hc hc'
    exact (commuteAt_iff b hy ha hu (m := m) (by unfold m; omega) hyq hq he he' hs ht hc hc').mp
      (h hy ha hu hle hnp q hyq hq hs ht hd)

end WyPto.Chain

#print axioms WyPto.Chain.expandedParents_iff_commute
