import WyPto.Total.WEq
import WyPto.Mountain.DecrementExit

/-!
# The equality pattern of the source column (12-leaves §7.1 (i))

For `before = M(front ++ [last])` and `after = M(front ++ [last - 1])`, the last column of `after`
has the equality pattern of `top_of_eqPattern` with `k` the node right below the top of
`before`, the father `q` of that top and `τ` the row of the top: the search at threshold `v + 1`
from a node of `after` runs as the search at threshold `v_before` in `before`, and it meets value
`v` exactly when the next node of `before` has value one. For the preparation of `s`, this is the
pattern of column `x₀` of `reduced` with `q = ρ*` (the root) and `τ`: the source side of (TIE).
-/

namespace WyPto.Chain

open OmegaY OmegaY.Canonical OmegaY.Expansion OmegaY.Geometry
open OmegaY.Expansion.Dynamics (Expr)
open WyPto.Mountain

/-- **The equality pattern of a lowered last column.** -/
theorem eqPattern_of_build {front : List Nat} {last : Nat} {before after : Mountain}
    (hBu : build (front ++ [last]) = .ok before) (hAu : build (front ++ [last - 1]) = .ok after)
    (hl : 1 < last) :
    ∃ (old nodes : Column) (top qc : Cell) (q : Ref), before[front.length]? = some old ∧
      after[front.length]? = some nodes ∧ old.back? = some top ∧ top.left = some q ∧
      1 ≤ old.size - 2 ∧ EqPattern after front.length nodes (old.size - 2) q qc top.row := by
  obtain ⟨left, oldColumn, newColumn, tail, _, _, _, hb, ha, hsize, hlist, _, _⟩ :=
    build_decrement_columns hBu hAu hl
  have hF := build_normal_of_success hBu
  have hold : before[front.length]? = some oldColumn := by rw [hb]; simp [← hsize]
  have hnew : after[front.length]? = some newColumn := by rw [ha]; simp [← hsize]
  have hcols : ∀ c, c < front.length → before[c]? = after[c]? := by
    intro c hc
    rw [hb, ha]
    have hc' : c < left.size := by omega
    simp [Array.getElem?_push, Nat.ne_of_lt hc']
  have hLt : front.length < before.size := (Array.getElem?_eq_some_iff.mp hold).1
  have hget : before[front.length]'hLt = oldColumn := (Array.getElem?_eq_some_iff.mp hold).2
  -- the nodes of the last column of `before`
  let node : (i : Nat) → i < oldColumn.size → (Frame.ofMountain before).Node :=
    fun i hi => ⟨⟨front.length, hLt⟩,
      ⟨i, by show i < (before[front.length]'hLt).size; rw [hget]; exact hi⟩⟩
  have hcell : ∀ i (hi : i < oldColumn.size),
      (Frame.ofMountain before).cell (node i hi) = oldColumn[i] := by
    intro i hi
    exact getElem_of_eq_col hget _ hi
  have hupper : ∀ i (hi : i + 1 < oldColumn.size),
      (Frame.ofMountain before).upper (node i (by omega)) = some (node (i + 1) hi) := by
    intro i hi
    have h' : i + 1 < (Frame.ofMountain before).length ⟨front.length, hLt⟩ := by
      show i + 1 < (before[front.length]'hLt).size; rw [hget]; exact hi
    simp only [Frame.upper, node]
    rw [dif_pos h']
  have hnoupper : ∀ i (hi : i < oldColumn.size), i + 1 = oldColumn.size →
      (Frame.ofMountain before).upper (node i hi) = none := by
    intro i hi he
    have h' : ¬ i + 1 < (Frame.ofMountain before).length ⟨front.length, hLt⟩ := by
      show ¬ i + 1 < (before[front.length]'hLt).size; rw [hget]; omega
    simp only [Frame.upper, node]
    rw [dif_neg h']
  -- the decremented column
  have hdec : ∀ i (hi : i + 1 < oldColumn.size), newColumn[i]? = some (decCell oldColumn[i]) := by
    intro i hi
    rw [← Array.getElem?_toList, hlist, decrementPrefix_append_getElem?
      (by simp only [Array.length_toList]; omega), Array.getElem?_toList]
    simp [Array.getElem?_eq_getElem (by omega : i < oldColumn.size)]
  -- one growth step of the last column of `before`, run in `after`
  have step : ∀ i (h1 : 1 ≤ i) (hi : i + 1 < oldColumn.size),
      ∃ p : (Frame.ofMountain before).Node,
        findParentAux after ((decCell oldColumn[i]).value + 1) front.length
            ⟨front.length, i⟩ = .ok (Frame.ref p) ∧
        cellAt after (Frame.ref p) = .ok ((Frame.ofMountain before).cell p) ∧
        oldColumn[i + 1].value = oldColumn[i].value - ((Frame.ofMountain before).cell p).value ∧
        oldColumn[i + 1].row = Row.B oldColumn[i].row ((Frame.ofMountain before).cell p).row ∧
        oldColumn[i + 1].left = some (Frame.ref p) ∧
        ((Frame.ofMountain before).cell p).value < oldColumn[i].value ∧
        1 < oldColumn[i].value := by
    intro i h1 hi
    have hreal : Frame.Real (node i (by omega)) := by show 0 < i; omega
    obtain ⟨p, hP, hrow, hval, hleft⟩ := hF.upper_step _ _ hreal (hupper i hi)
    have hgt := hF.upper_nontrivial _ _ hreal (hupper i hi)
    have hPv := Frame.P_value hF.toOrdered hP
    have hPc := Frame.P_column_lt hF.toOrdered hP
    have hfind := (Executable.findParent_ref_iff hF.toOrdered _ p).mpr hP
    have hcellB : cellAt before ⟨front.length, i⟩ = .ok oldColumn[i] := by
      have h := cellAt_frame_node before (node i (by omega))
      rw [hcell] at h
      exact h
    have hcellA : cellAt after ⟨front.length, i⟩ = .ok (decCell oldColumn[i]) := by
      simp [cellAt, hnew, hdec i hi]
    change findParent before ⟨front.length, i⟩ = .ok (Frame.ref p) at hfind
    simp only [findParent, hcellB, except_bind_ok] at hfind
    have hshape := findParentAux_eq_of_same_shape hcellB hcellA (by simp) (by simp)
      (fun c hc => hcols c hc) oldColumn[i].value front.length
    simp only [Frame.value, Frame.height, hcell] at hval hrow hleft hgt hPv
    refine ⟨p, ?_, ?_, hval, hrow, hleft, hPv.2, hgt⟩
    · have he : (decCell oldColumn[i]).value + 1 = oldColumn[i].value := by
        simp only [decCell_value]; omega
      rw [he, ← hshape]; exact hfind
    · rw [cellAt_eq_of_column_eq (ref := Frame.ref p) (hcols p.1.val hPc).symm]
      exact cellAt_frame_node before p
  -- the column has at least three cells
  have hn2 : 2 ≤ oldColumn.size := by
    have h := hF.toOrdered.length_ge_two ⟨front.length, hLt⟩
    change 2 ≤ (before[front.length]'hLt).size at h
    rw [hget] at h
    exact h
  have htopv : ∀ i (hi : i < oldColumn.size), 1 ≤ i → i + 1 = oldColumn.size →
      oldColumn[i].value ≤ 1 := by
    intro i hi h1 he
    by_contra hn
    have hreal : Frame.Real (node i hi) := by show 0 < i; omega
    have hv : 1 < (Frame.ofMountain before).value (node i hi) := by
      simp only [Frame.value, hcell]; omega
    obtain ⟨v, hv'⟩ := hF.upper_exists _ hreal hv
    rw [hnoupper i hi he] at hv'
    cases hv'
  have hn3 : 3 ≤ oldColumn.size := by
    obtain ⟨u, hRef, _, _, _, hValue⟩ := build_last_bottom_node hBu
    have hu : u = node 1 (by omega) :=
      Executable.ref_injective _ (by rw [hRef]; rfl)
    rw [hu] at hValue
    simp only [Frame.value, hcell] at hValue
    by_contra hn
    have := htopv 1 (by omega) (le_refl _) (by omega)
    omega
  obtain ⟨p, hfp, hcp, hval, hrow, hleft, hlt', hgt1⟩ :=
    step (oldColumn.size - 2) (by omega) (by omega)
  have htop1 := htopv (oldColumn.size - 2 + 1) (by omega) (by omega) (by omega)
  refine ⟨oldColumn, newColumn, oldColumn[oldColumn.size - 2 + 1],
    (Frame.ofMountain before).cell p, Frame.ref p, hold, hnew,
    ?_, hleft, by omega, ?_, ?_⟩
  · rw [Array.back?_eq_getElem?, show oldColumn.size - 1 = oldColumn.size - 2 + 1 by omega]
    exact Array.getElem?_eq_getElem (by omega)
  · intro i c h1 hi hc r rc hr hrc
    have hceq : c = decCell oldColumn[i] :=
      Option.some.inj (hc.symm.trans (hdec i (by omega)))
    subst hceq
    obtain ⟨p', hfp', hcp', hval', _, _, hlt'', _⟩ := step i h1 (by omega)
    rw [hfp'] at hr
    obtain rfl := Except.ok.inj hr
    rw [hcp'] at hrc
    obtain rfl := Except.ok.inj hrc
    obtain ⟨_, _, _, _, _, _, hgt2⟩ := step (i + 1) (by omega) (by omega)
    simp only [decCell_value]
    omega
  · refine ⟨decCell oldColumn[oldColumn.size - 2], hdec _ (by omega), hfp, hcp, ?_, ?_⟩
    · simp only [decCell_value]; omega
    · rw [hrow]; simp

/-- 12-leaves §7.1 (i): the pattern of column `x₀` of `reduced`, with `q = ρ*` and `τ`. -/
theorem source_eqPattern {f : List Nat} {l : Nat} (p : Preparation f l) (hl : 1 < l) :
    ∃ (nodes : Column) (k : Nat), p.reduced[f.length]? = some nodes ∧ 1 ≤ k ∧
      EqPattern p.reduced f.length nodes k p.root p.rootCell p.lastTop.row := by
  obtain ⟨old, nodes, top, qc, q, hold, hnodes, hback, hleft, hk, hE⟩ :=
    eqPattern_of_build p.initial_build p.reduced_build hl
  have htopeq : p.lastTop = top := by
    have h1 := p.initial_top
    rw [hold] at h1
    simp only [Option.bind_some] at h1
    exact Option.some.inj (h1.symm.trans hback)
  have hq : q = p.root := by
    have h1 := p.top_left
    rw [htopeq, hleft] at h1
    exact Option.some.inj h1
  subst hq
  have hqc : qc = p.rootCell := by
    obtain ⟨_, _, _, hqc, _, _⟩ := hE.2
    exact Except.ok.inj (hqc.symm.trans p.restored_root)
  subst hqc
  rw [htopeq]
  exact ⟨nodes, old.size - 2, hnodes, hk, hE⟩

/-- Above the node right below the top, the lowered column has rows at least the top's row
(the graft is the column above the upper neighbour of the father, `father_upper_bound_nodes`). -/
theorem above_of_build {front : List Nat} {last : Nat} {before after : Mountain}
    (hBu : build (front ++ [last]) = .ok before) (hAu : build (front ++ [last - 1]) = .ok after)
    (hl : 1 < last) :
    ∃ (old nodes : Column) (top : Cell), before[front.length]? = some old ∧
      after[front.length]? = some nodes ∧ old.back? = some top ∧
      ∀ (i : Nat) (c : Cell), nodes[i]? = some c → c.row < top.row → i ≤ old.size - 2 := by
  obtain ⟨left, oldColumn, newColumn, tail, _, _, _, hb, ha, hsize, hlist, hexit, _⟩ :=
    build_decrement_columns_exit hBu hAu hl
  have hF := build_normal_of_success hBu
  have hold : before[front.length]? = some oldColumn := by rw [hb]; simp [← hsize]
  have hnew : after[front.length]? = some newColumn := by rw [ha]; simp [← hsize]
  have hvB := ColumnCopyData.column_valid_of (build_valid_of_success hBu) hold
  have hvA := ColumnCopyData.column_valid_of (build_valid_of_success hAu) hnew
  have hn2 := hvB.size_ge_two
  refine ⟨oldColumn, newColumn, oldColumn[oldColumn.size - 1]'(by omega), hold, hnew, ?_, ?_⟩
  · rw [Array.back?_eq_getElem?]; exact Array.getElem?_eq_getElem (by omega)
  intro i c hc hcr
  by_contra hik
  have hlen : newColumn.toList.length = oldColumn.size - 1 + tail.length := by
    rw [hlist]; simp [decrementPrefix]
  have hi : i < newColumn.size := (Array.getElem?_eq_some_iff.mp hc).1
  have hfirst : newColumn[oldColumn.size - 1]? = tail[0]? := by
    rw [← Array.getElem?_toList, hlist, List.getElem?_append_right
      (by simp [decrementPrefix])]
    congr 1
    simp [decrementPrefix]
  rcases hexit with htail | ⟨w, ρ, topN, pplus, hw, hP, hup, hv1, hpp, htail⟩
  · subst htail
    simp only [List.length_nil, Nat.add_zero, Array.length_toList] at hlen
    omega
  · rw [htail] at hfirst
    simp only [List.getElem?_cons_zero] at hfirst
    have hbound := Frame.father_upper_bound_nodes hF hP hup hpp
    obtain ⟨hcolT, hidxT⟩ := Frame.upper_spec hup
    have hcolT' : topN.1.val = front.length := by rw [hcolT, hw, hsize]
    -- the cell of `topN`
    have hreadT := cellAt_frame_node before topN
    obtain ⟨colT, hcolTa, hcellT⟩ := cellAt_ok_iff.mp hreadT
    simp only [Frame.ref] at hcolTa hcellT
    rw [hcolT', hold] at hcolTa
    obtain rfl := Option.some.inj hcolTa
    have hTlt : topN.2.val < oldColumn.size := (Array.getElem?_eq_some_iff.mp hcellT).1
    -- `topN` has no upper neighbour
    have hLt : front.length < before.size := (Array.getElem?_eq_some_iff.mp hold).1
    have hget : before[front.length]'hLt = oldColumn := (Array.getElem?_eq_some_iff.mp hold).2
    let node : (i : Nat) → i < oldColumn.size → (Frame.ofMountain before).Node :=
      fun i hi => ⟨⟨front.length, hLt⟩,
        ⟨i, by show i < (before[front.length]'hLt).size; rw [hget]; exact hi⟩⟩
    have hTN : topN = node topN.2.val hTlt :=
      Executable.ref_injective _ (by simp only [Frame.ref, node, hcolT'])
    have hTlast : topN.2.val = oldColumn.size - 1 := by
      by_contra hne
      have h' : topN.2.val + 1 < (Frame.ofMountain before).length ⟨front.length, hLt⟩ := by
        show topN.2.val + 1 < (before[front.length]'hLt).size; rw [hget]; omega
      have hup' : (Frame.ofMountain before).upper (node topN.2.val hTlt) =
          some ⟨⟨front.length, hLt⟩, ⟨topN.2.val + 1, h'⟩⟩ := by
        simp only [Frame.upper, node]
        rw [dif_pos h']
      rw [← hTN] at hup'
      have hrealT : Frame.Real topN := by show 0 < topN.2.val; omega
      have := hF.upper_nontrivial _ _ hrealT hup'
      omega
    rw [hTlast] at hcellT
    have hTrow : (Frame.ofMountain before).height topN = (oldColumn[oldColumn.size - 1]'(by omega)).row := by
      simp only [Frame.height]
      rw [Option.some.inj ((Array.getElem?_eq_getElem (by omega)).symm.trans hcellT)]
    have hle : ((Frame.ofMountain before).cell pplus).row ≤ c.row := by
      rcases eq_or_lt_of_le (Nat.le_of_not_lt (fun h => hik (by omega)) : oldColumn.size - 1 ≤ i)
        with heq | hlt
      · subst heq
        rw [hfirst] at hc
        rw [Option.some.inj hc]
      · exact le_of_lt (hvA.rows_strict _ _ _ _ hfirst hc hlt)
    have : (Frame.ofMountain before).height topN ≤ c.row :=
      le_trans hbound (by simpa only [Frame.height] using hle)
    rw [hTrow] at this
    exact absurd (lt_of_le_of_lt this hcr) (lt_irrefl _)

/-- 12-leaves §7.1 (i) with `t⁻ = q`: the pattern of column `x₀` of `reduced`, and the node
`t⁻` is the highest node of the column below `τ`. -/
theorem source_eqPattern_max {f : List Nat} {l : Nat} (p : Preparation f l) (hl : 1 < l) :
    ∃ (nodes : Column) (k : Nat), p.reduced[f.length]? = some nodes ∧ 1 ≤ k ∧
      EqPattern p.reduced f.length nodes k p.root p.rootCell p.lastTop.row ∧
      ∀ (i : Nat) (c : Cell), nodes[i]? = some c → c.row < p.lastTop.row → i ≤ k := by
  obtain ⟨old, nodes, top, qc, q, hold, hnodes, hback, hleft, hk, hE⟩ :=
    eqPattern_of_build p.initial_build p.reduced_build hl
  obtain ⟨old', nodes', top', hold', hnodes', hback', habove⟩ :=
    above_of_build p.initial_build p.reduced_build hl
  rw [hold] at hold'
  obtain rfl := Option.some.inj hold'
  rw [hnodes] at hnodes'
  obtain rfl := Option.some.inj hnodes'
  rw [hback] at hback'
  obtain rfl := Option.some.inj hback'
  have htopeq : p.lastTop = top := by
    have h1 := p.initial_top
    rw [hold] at h1
    simp only [Option.bind_some] at h1
    exact Option.some.inj (h1.symm.trans hback)
  have hq : q = p.root := by
    have h1 := p.top_left
    rw [htopeq, hleft] at h1
    exact Option.some.inj h1
  subst hq
  have hqc : qc = p.rootCell := by
    obtain ⟨_, _, _, hqc, _, _⟩ := hE.2
    exact Except.ok.inj (hqc.symm.trans p.restored_root)
  subst hqc
  rw [htopeq]
  exact ⟨nodes, old.size - 2, hnodes, hk, hE, habove⟩

end WyPto.Chain

#print axioms WyPto.Chain.eqPattern_of_build
#print axioms WyPto.Chain.source_eqPattern
#print axioms WyPto.Chain.above_of_build
#print axioms WyPto.Chain.source_eqPattern_max
