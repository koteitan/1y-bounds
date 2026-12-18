import WyPto.Transfer.Column
import WyPto.Transfer.Frames

/-!
# Reading the parent list in the first physical block

Only the earlier target columns and the rows selected by the reference
map enter a gap count. This lets us use the history of each individual
copy with the final frame as its target mountain.
-/

namespace WyPto.Chain

open OmegaY OmegaY.Canonical OmegaY.Expansion WyPto.Cmp WyPto.Mountain

theorem gapCount_target_congr {A U V : Mountain} {q w : Nat} {r : Ref} {refs : List Ref}
    (h : ∀ j, j < q+w → U[j]? = V[j]?)
    (href : ∀ row, referenceAt U refs row = referenceAt V refs row) :
    gapCount A U r w q refs = gapCount A V r w q refs := by
  funext xs
  unfold gapCount
  split
  · rename_i p low _ _ _
    split
    · rename_i hv
      have hp : p.column < q := by
        by_contra hn
        simp [markerVia, hn] at hv
      rw [href, h _ (Nat.add_lt_add_right hp w)]
    · rfl
  · rfl

variable {f f' : List Nat} {l l' q : Nat} {p : Preparation f l} {hl : 1 < l}
    {p' : Preparation f' l'} {refs : List Ref}

/-- The references used by the first block. -/
def BlockRefs (p : Preparation f l) (refs : List Ref) : Prop :=
  p.boundaries.mapM (below p.reduced (p.reduced.size - 1)) = .ok refs

theorem blockRefs_exist (p : Preparation f l) (hl : 1 < l) : ∃ refs, BlockRefs p refs := by
  obtain ⟨refs, _, hm, _⟩ := p.physicalBlock_step_history hl 0
  exact ⟨refs, by simpa only [BlockRefs, Preparation.physicalBlock_zero] using hm⟩

theorem link_width (h : WLink p hl p') :
    f'.length = f.length + (f.length - p.root.column) := by
  obtain ⟨_, _, _, st, _⟩ := p.physicalBlock_step_history hl 0
  have hs := st.size_eq
  simp only [← h.reduced, p.reduced_size_eq, p'.reduced_size_eq] at hs
  omega

theorem link_preserves (h : WLink p hl p') : PreservesColumns p.reduced p'.initial := by
  obtain ⟨_, _, _, st, _⟩ := p.physicalBlock_step_history hl 0
  intro j hj
  rw [initial_eq_reduced_of_lt p' h.last' (show j < f'.length by have := h.x0_lt; omega),
    h.reduced]
  exact st.base_ambient _ hj

theorem reduced_block_parents (h : WLink p hl p') (hm : BlockRefs p refs)
    (hq : p.root.column < q) (hql : q ≤ f.length)
    {ca cu : Column} (ha : p.reduced[q]? = some ca)
    (hu : p'.reduced[q + (f.length - p.root.column)]? = some cu) :
    parents cu = copiedParents p.initial p'.initial p.root (f.length - p.root.column) q refs ca := by
  obtain ⟨refs', _, hm', st, hist⟩ := p.physicalBlock_step_history hl 0
  simp only [Preparation.physicalBlock_zero] at hm'
  have he : refs' = refs := Except.ok.inj (hm'.symm.trans hm)
  subst refs'
  obtain ⟨before, column, d, run, pres, src, hno, hpow, hlow, href, read⟩ :=
    st.prior_column_data hist hl hq (by rw [p.reduced_size_eq]; omega)
  have H : ParentScan.Inputs (r := p.root) d p.reduced :=
    ⟨weakLocal_of_ordered p.reduced_valid.toOrdered p.reduced_valid.left_sources,
      p.root_valid, p.markers_built, hq, src, hno, hpow, hlow⟩
  have hs := ParentScan.copyColumn_parents d H run
  have hd := d.destination
  have hf : ∀ row, referenceAt before refs row = referenceAt p'.initial refs row := by
    intro row
    rw [href, p.initial_referenceAt_preserved st.base_ambient hm,
      p.initial_referenceAt_preserved (link_preserves h) hm]
  simp only [p.reduced_size_eq, Nat.add_sub_cancel, Nat.zero_add, Nat.one_mul] at hs hd read
  rw [h.reduced] at hu
  rw [show cu = column from Option.some.inj (hu.symm.trans read),
    show ca = d.sources from Option.some.inj (ha.symm.trans src), hs]
  unfold copiedParents
  rw [gapCount_congr (A := p.initial) (B := p.reduced) (q := q)
    (fun j hj => initial_eq_reduced_of_lt p hl (by omega))]
  rw [gapCount_target_congr (q := q) (w := f.length - p.root.column) _ hf]
  intro j hj
  have hj' : j < before.size := by omega
  rw [initial_eq_reduced_of_lt p' h.last' (show j < f'.length by rw [link_width h]; omega),
    h.reduced, pres j (by simp; omega), Array.getElem?_push, if_neg (ne_of_lt hj')]

end WyPto.Chain

#print axioms WyPto.Chain.reduced_block_parents
