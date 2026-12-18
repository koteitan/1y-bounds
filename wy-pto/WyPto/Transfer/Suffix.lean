import WyPto.Transfer.Block
import OmegaY.Expansion.ReducedHighTail

/-!
# The common suffix at the end of a frame

Decrementing the last value removes its top and grafts the strict upper
suffix of the root. The next frame's root is the lowered penultimate cell,
so the two grafts coincide, including the stored left references.
-/

namespace WyPto.Chain

open OmegaY OmegaY.Canonical OmegaY.Expansion OmegaY.Geometry WyPto.Cmp WyPto.Mountain

variable {f f' : List Nat} {l l' : Nat} {p : Preparation f l} {hl : 1 < l}
    {p' : Preparation f' l'} {a b c : Column}

theorem last_back (ha : p.initial[f.length]? = some a) : a.back? = some p.lastTop := by
  simpa only [ha, Option.bind_some] using p.initial_top

private theorem suffix_drop {A : Mountain} {n : (Frame.ofMountain A).Node}
    {r : Ref} (hr : Frame.ref n = r) (hc : A[r.column]? = some c) :
    upperSuffix A n = c.toList.drop (r.index + 1) := by
  subst r
  unfold upperSuffix
  change A[n.1.val]? = some c at hc
  rw [(Array.getElem?_eq_some_iff.mp hc).2]
  rfl

theorem reduced_list (hl : 1 < l) (ha : p.initial[f.length]? = some a)
    (hb : p.reduced[f.length]? = some b) (hc : p.initial[p.root.column]? = some c) :
    b.toList = decrementPrefix a.toList ++ c.toList.drop (p.root.index+1) := by
  obtain ⟨g⟩ := p.root_geometry hl
  obtain ⟨lower, hrl, _, htail⟩ := p.reduced_exact_root_suffix hl g
  have hidx : g.lower.2.val + 1 = a.size - 1 := by
    have ht := g.top_last
    have htop : p.initial[g.topNode.1.val]? = some a := g.top_column.symm ▸ ha
    change g.topNode.2.val + 1 = (p.initial[g.topNode.1.val]).size at ht
    rw [(Array.getElem?_eq_some_iff.mp htop).2] at ht
    have := (Frame.upper_spec g.lower_upper).2
    omega
  have hb' : p.reduced[(Frame.ref g.lower).column]? = some b := by
    change p.reduced[g.lower.1.val]? = some b
    rwa [g.lower_column]
  rw [suffix_drop hrl hb', suffix_drop g.root_ref hc] at htail
  change b.toList.drop (g.lower.2.val+1) = _ at htail
  rw [hidx] at htail
  obtain ⟨left, old, new, tail, _, _, _, hi, hr, hs, hlist, _⟩ :=
    build_decrement_columns p.initial_build p.reduced_build hl
  have ho : a = old := Option.some.inj (ha.symm.trans (by rw [hi, ← hs]; simp))
  have hn : b = new := Option.some.inj (hb.symm.trans (by rw [hr, ← hs]; simp))
  subst old
  subst new
  have hlen : (decrementPrefix a.toList).length = a.size - 1 := by simp [decrementPrefix]
  rw [← htail, hlist, ← hlen, List.drop_left]

/-- At the old last column, the new root is exactly the cell just below
the old top, with its value lowered by one. -/
theorem link_root_index (h : WLink p hl p') (ha : p.initial[f.length]? = some a)
    (hb : p.reduced[f.length]? = some b) :
    p'.root.index = a.size - 2 ∧
      ∃ x, a[a.size - 2]? = some x ∧ x.row = p'.rootCell.row := by
  obtain ⟨c, hc, _⟩ := cellAt_ok_iff.mp p.initial_root
  have hlist := reduced_list hl ha hb hc
  obtain ⟨nodes, hn, hr⟩ := cellAt_ok_iff.mp p'.initial_root
  rw [h.root_col, h.initial_x0, p.reduced_size_eq, Nat.add_sub_cancel, hb] at hn
  obtain rfl := Option.some.inj hn
  have hva := ColumnCopyData.column_valid_of p.initial_valid ha
  have hvb := ColumnCopyData.column_valid_of p.reduced_valid hb
  have hsz := hva.size_ge_two
  obtain ⟨old, new, top, ho, hnew, ht, above⟩ :=
    above_of_build p.initial_build p.reduced_build hl
  have htop := last_back ha
  rw [ha] at ho
  obtain rfl := Option.some.inj ho
  rw [hb] at hnew
  obtain rfl := Option.some.inj hnew
  rw [htop] at ht
  obtain rfl := Option.some.inj ht
  have hle := above _ _ hr h.root_lt
  let x := a[a.size - 2]'(by omega)
  have hx : a[a.size - 2]? = some x := Array.getElem?_eq_getElem _
  rw [Array.back?_eq_getElem?] at htop
  have hlt := hva.rows_strict _ _ _ _ hx htop (by omega)
  have hdec : b[a.size - 2]? = some (decCell x) := by
    rw [← Array.getElem?_toList, hlist, decrementPrefix_append_getElem?
      (by rw [Array.length_toList]; omega), Array.getElem?_toList, hx]
    rfl
  have hmax := h.root_max b _ _ (by rw [p.reduced_size_eq, Nat.add_sub_cancel]; exact hb) hdec hlt
  have he : p'.root.index = a.size - 2 := by
    by_contra hn
    exact (not_lt_of_ge hmax) (hvb.rows_strict _ _ _ _ hr hdec (by omega))
  rw [he, hdec] at hr
  exact ⟨he, x, hx, by rw [← Option.some.inj hr]; rfl⟩

/-- Both reduced columns end in the very same list. Every stored parent
in that list is strictly to the left of the old root. -/
theorem link_suffix (h : WLink p hl p') {u v : Column}
    (ha : p.initial[f.length]? = some a) (hb : p.reduced[f.length]? = some b)
    (hu : p'.initial[f'.length]? = some u) (hv : p'.reduced[f'.length]? = some v) :
    ∃ tail, b.toList = decrementPrefix a.toList ++ tail ∧
      v.toList = decrementPrefix u.toList ++ tail ∧
      ∀ x ∈ tail, ∀ s : Ref, x.left = some s → s.column < p.root.column := by
  obtain ⟨c, hc, _⟩ := cellAt_ok_iff.mp p.initial_root
  have hb' : p'.initial[p'.root.column]? = some b := by
    rwa [h.root_col, h.initial_x0, p.reduced_size_eq, Nat.add_sub_cancel]
  have hs := reduced_list hl ha hb hc
  refine ⟨_, hs, ?_, ?_⟩
  · have hn := (ColumnCopyData.column_valid_of p.initial_valid ha).size_ge_two
    have he : p'.root.index + 1 = (decrementPrefix a.toList).length := by
      rw [(link_root_index h ha hb).1]; simp [decrementPrefix]; omega
    rw [reduced_list h.last' hu hv hb', hs, he, List.drop_left]
  · intro x hx s hleft
    obtain ⟨i, hi, hi'⟩ := List.getElem_of_mem (List.mem_of_mem_drop hx)
    have hci : c[i]? = some x := by
      rw [← Array.getElem?_toList, List.getElem?_eq_getElem hi, hi']
    exact ((ColumnCopyData.column_valid_of p.initial_valid hc).stored_valid _ _ _ hci hleft).1

private theorem dropLast_of_read {xs : List Cell} {x : Cell}
    (hx : xs[xs.length - 1]? = some x) : xs = xs.dropLast ++ [x] := by
  rw [← List.getLast?_eq_getElem?, List.getLast?_eq_some_iff] at hx
  obtain ⟨ys, rfl⟩ := hx
  rw [List.dropLast_concat]

theorem last_split (ha : p.initial[f.length]? = some a) :
    a.toList = a.toList.dropLast ++ [p.lastTop] := by
  apply dropLast_of_read
  rw [Array.length_toList, Array.getElem?_toList, ← Array.back?_eq_getElem?]
  exact last_back ha

private theorem fill_nil {low high : Row} (h : high ≤ low) (nodes : Column) (j : Nat) :
    fillCells nodes j low high = [] := by
  have hn : ∀ x : Row, ¬ (low ≤ x ∧ x < high) :=
    fun x hx => (not_lt_of_ge h) (lt_of_le_of_lt hx.1 hx.2)
  simp [fillCells, fillChunk, hn]

/-- The root reference selects a row at most the penultimate row.
Hence even if the penultimate cell is a marker, its fill is empty. -/
theorem gap_top (h : WLink p hl p') {refs : List Ref} (hm : BlockRefs p refs)
    (ha : p.initial[f.length]? = some a) (hb : p.reduced[f.length]? = some b) :
    gapCount p.initial p'.initial p.root (f.length - p.root.column) f.length refs
      (a.toList.dropLast.map RL ++ [RL p.lastTop]) = 0 := by
  obtain ⟨_, x, hx, hrow⟩ := link_root_index h ha hb
  have hs : a.toList.dropLast = a.toList.dropLast.dropLast ++ [x] := by
    apply dropLast_of_read
    have hn := (ColumnCopyData.column_valid_of p.initial_valid ha).size_ge_two
    rw [List.getElem?_dropLast, List.length_dropLast, Array.length_toList,
      if_pos (by omega), Array.getElem?_toList]
    simpa only [Nat.sub_sub] using hx
  rw [hs, List.map_append, List.map_singleton, List.append_assoc]
  simp only [gapCount, List.reverse_append, List.reverse_cons, List.reverse_nil, RL,
    p.top_left, List.nil_append, List.cons_append]
  split
  · rename_i hv
    have he : p.rootCell.row = x.row := by
      have hk := lookup_ok_iff.mpr (cellAt_ok_iff.mp p.initial_root)
      simp only [markerVia, hk] at hv
      split at hv
      · exact of_decide_eq_true (Bool.and_eq_true_iff.mp hv).1
      · cases hv
    obtain ⟨c, hc, hr⟩ := cellAt_ok_iff.mp p.initial_root
    obtain ⟨cap, _, s, y, _, hle, hbelow, hy, href, _, hylt, _⟩ :=
      p.initial_referenceAt_root_interval hl hc hr le_rfl hm
    obtain ⟨nodes, hn, hny⟩ := cellAt_ok_iff.mp hy
    rw [below_column hbelow] at hn
    have hmax := h.root_max nodes _ _ hn hny (lt_of_lt_of_le hylt hle)
    rw [p.initial_referenceAt_preserved (link_preserves h) hm, ← he, href]
    simp [fill_nil (show y.row ≤ p.rootCell.row by rw [he, hrow]; exact hmax)]
  · rfl

end WyPto.Chain

#print axioms WyPto.Chain.link_suffix
#print axioms WyPto.Chain.gap_top
