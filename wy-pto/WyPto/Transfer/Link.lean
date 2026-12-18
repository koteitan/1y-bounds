import WyPto.Transfer.Suffix

/-!
# Parent lists for consecutive frames, including the raised last column

The common graft contributes exactly the same unshifted parent codes on
both sides. Cancel it on the right and restore the two tops.
-/

namespace WyPto.Chain

open OmegaY OmegaY.Canonical OmegaY.Expansion WyPto.Cmp WyPto.Mountain

theorem repeatParents_append (φ : Nat → Nat) (g : List Endpoint → Nat) (xs ys : List Endpoint) :
    repeatParents φ g (xs ++ ys) =
      repeatParents φ g xs ++ repeatParents φ (fun t => g (xs ++ t)) ys := by
  induction xs generalizing g with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, repeatParents, ih, List.append_assoc]

private theorem repeat_left {A U : Mountain} {r : Ref} {w q : Nat} {refs : List Ref}
    (pre : List Endpoint) (tail : List Cell)
    (h : ∀ x ∈ tail, ∀ s : Ref, x.left = some s → s.column < r.column) :
    repeatParents (shiftParent r.column w) (fun t => gapCount A U r w q refs (pre ++ t))
      (tail.map RL) = (tail.map RL).map (parentNumber id) := by
  induction tail generalizing pre with
  | nil => rfl
  | cons x xs ih =>
    have hi := ih (pre ++ [RL x]) (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hi
    have he : parentNumber (shiftParent r.column w) (RL x) = parentNumber id (RL x) := by
      cases hl : x.left with
      | none => simp [parentNumber, RL, hl]
      | some s =>
        simp [parentNumber, RL, hl, shiftParent, not_le.mpr (h x (by simp) s hl)]
    have hz : gapCount A U r w q refs (pre ++ [RL x]) = 0 := by
      cases hl : x.left with
      | none => simp [gapCount, RL, hl]
      | some s =>
        have hn : ∀ low, markerVia A r q low s = false := by
          intro low
          exact Bool.eq_false_iff.mpr fun hv =>
            not_le.mpr (h x (by simp) s hl) (markerVia_root_le hv)
        cases hp : pre.reverse <;> simp [gapCount, RL, hl, hp, hn]
    simp only [List.map_cons, repeatParents, hi, he, hz, List.replicate_zero, List.nil_append]

private theorem dec_map (xs : List Cell) : (decrementPrefix xs).map RL = xs.dropLast.map RL := by
  rw [decrementPrefix, List.map_map]
  rfl

variable {f f' : List Nat} {l l' : Nat} {p : Preparation f l} {hl : 1 < l}
    {p' : Preparation f' l'} {refs : List Ref} {a u : Column}

/-- Cancel the common graft in the reduced-column identity. -/
theorem link_last_parents (h : WLink p hl p') (hm : BlockRefs p refs)
    (ha : p.initial[f.length]? = some a) (hu : p'.initial[f'.length]? = some u) :
    parents u = copiedParents p.initial p'.initial p.root (f.length - p.root.column)
      f.length refs a := by
  obtain ⟨b, hb⟩ : ∃ b, p.reduced[f.length]? = some b :=
    ⟨_, Array.getElem?_eq_getElem (by rw [p.reduced_size_eq]; omega)⟩
  obtain ⟨v, hv⟩ : ∃ v, p'.reduced[f'.length]? = some v :=
    ⟨_, Array.getElem?_eq_getElem (by rw [p'.reduced_size_eq]; omega)⟩
  obtain ⟨tail, hb', hv', hleft⟩ := link_suffix h ha hb hu hv
  have hred := reduced_block_parents h hm p.root_before_last le_rfl hb
    (show p'.reduced[f.length + (f.length - p.root.column)]? = some v by
      rw [← link_width h]; exact hv)
  unfold parents copiedParents at hred
  rw [hv', hb', List.map_append, List.map_append, List.map_append, dec_map, dec_map,
    repeatParents_append, repeat_left _ tail hleft] at hred
  have hpre := List.append_cancel_right hred
  unfold parents copiedParents
  rw [last_split hu, last_split ha, List.map_append, List.map_append, List.map_append,
    hpre, repeatParents_append, List.map_singleton]
  simp only [List.map_cons, List.map_nil, repeatParents, gap_top h hm ha hb]
  have hc : p'.root.column = p.root.column + (f.length - p.root.column) := by
    rw [h.root_col, p.reduced_size_eq]
    have := p.root_before_last
    omega
  simp [parentNumber, RL, p.top_left, p'.top_left, shiftParent, hc]

/-- All columns in the copied part of the next frame have the predicted
parents. No generatedness or comparison hypothesis is needed. -/
theorem link_parents (h : WLink p hl p') (hm : BlockRefs p refs) {q : Nat}
    (hq : p.root.column < q) (hql : q ≤ f.length)
    (ha : p.initial[q]? = some a)
    (hu : p'.initial[q + (f.length - p.root.column)]? = some u) :
    parents u = copiedParents p.initial p'.initial p.root (f.length - p.root.column) q refs a := by
  rcases hql.eq_or_lt with rfl | hlt
  · rw [← link_width h] at hu
    exact link_last_parents h hm ha hu
  · rw [initial_eq_reduced_of_lt p hl hlt] at ha
    rw [initial_eq_reduced_of_lt p' h.last' (by rw [link_width h]; omega)] at hu
    exact reduced_block_parents h hm hq hlt.le ha hu

end WyPto.Chain

#print axioms WyPto.Chain.link_parents
