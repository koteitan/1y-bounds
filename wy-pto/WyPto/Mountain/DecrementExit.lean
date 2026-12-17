/-
Adapted from Phyrion1343/WO-PTO-Lean, OmegaY/Canonical/DecrementSync.lean and
OmegaY/Canonical/DecrementBuild.lean, revision e198ad45ffc3c8cc697eee354471cd58da20998b
(Apache-2.0).
Changes: the graft suffix `LeftSuffix` is replaced by `ExitSuffix`, which also names the exit
node `w` (just below the top of the last column of `before`), its parent `ρ = P(w)` and the
upper neighbour of `ρ` whose column is copied; the theorems are renamed with `_exit`.
-/
import OmegaY.Canonical.DecrementBuild
import WyPto.Official.Classification.Proofs.ControlDominates
import WyPto.Mountain.Decrement

/-!
# The graft after lowering the last value (notes/18-mkleaf.md, Lemmas 10.73 and 10.94)

Lowering the last value of a legal sequence by one keeps the last column below its top
(values lowered by one) and then, if anything follows, copies the complete column above the
upper neighbour of `ρ = P(q)`, where `q` is the node just below the old top. In the notes,
`q = q_t`, `ρ = ρ_t`: the column above `q_t` in `M(a)` is the column above `ρ_t`, cell for cell
(row, value and stored parent).
-/

namespace WyPto.Mountain

open OmegaY OmegaY.Geometry OmegaY.Canonical

/-- Either no graft, or the complete column above the upper neighbour `pplus` of the parent
`ρ = P(w)` of the node `w` of the last column just below its value-one top. -/
def ExitSuffix (before : Mountain) (column : Nat) (tail : List Cell) : Prop :=
  tail = [] ∨ ∃ w ρ top pplus : (Frame.ofMountain before).Node,
    w.1.val = column ∧ (Frame.ofMountain before).P w = some ρ ∧
    (Frame.ofMountain before).upper w = some top ∧ (Frame.ofMountain before).value top = 1 ∧
    (Frame.ofMountain before).upper ρ = some pplus ∧
    tail = (Frame.ofMountain before).cell pplus :: upperSuffix before pplus

private theorem exit_current_ref {before left : Mountain}
    {u : (Frame.ofMountain before).Node} {target : Column}
    (hColumn : u.1.val = left.size) (hSize : target.size = u.2.val + 1) :
    Frame.ref u = ⟨left.size, target.size - 1⟩ := by
  simp only [Frame.ref, Ref.mk.injEq]
  exact ⟨hColumn, by omega⟩

private theorem exit_prefix_push_columns {before left : Mountain}
    (hColumns : ∀ c, c < left.size → before[c]? = left[c]?) (target : Column) :
    ∀ c, c < left.size → before[c]? = (left.push target)[c]? := by
  intro c hc
  rw [hColumns c hc]
  simp [Array.getElem?_push, Nat.ne_of_lt hc]

theorem growColumn_decrement_sync_exit {values : List Nat} {before left : Mountain}
    (hBuild : build values = .ok before)
    {fuel : Nat} {u : (Frame.ofMountain before).Node} {target : Column}
    (hLarge : 1 < (Frame.ofMountain before).value u)
    (hTop : target.back? = some (decCell ((Frame.ofMountain before).cell u)))
    (hColumn : u.1.val = left.size) (hSize : target.size = u.2.val + 1)
    (hColumns : ∀ c, c < left.size → before[c]? = left[c]?)
    (hEnough : (Frame.ofMountain before).value u - 2 ≤ fuel) :
    ∃ result tail, growColumn left fuel target = .ok result ∧
      result.toList = target.toList ++ decrementPrefix (upperSuffix before u) ++ tail ∧
      ExitSuffix before left.size tail ∧ TopOne result := by
  have hN := build_normal_of_success hBuild
  induction fuel generalizing u target with
  | zero =>
    have hTwo : (Frame.ofMountain before).value u = 2 := by omega
    have hReal := Frame.real_of_value_pos hN.toOrdered (by omega : 0 < (Frame.ofMountain before).value u)
    obtain ⟨v, hv⟩ := hN.upper_exists u hReal hLarge
    have hOne := upper_value_eq_one_of_value_two hN hReal hv hTwo
    have hvReal : Frame.Real v := by
      unfold Frame.Real
      rw [(Frame.upper_spec hv).2]
      omega
    have hSuffix : upperSuffix before u = [(Frame.ofMountain before).cell v] := by
      rw [upperSuffix_of_upper hv, upperSuffix_of_value_one hN hvReal hOne]
    have hCurrent : (decCell ((Frame.ofMountain before).cell u)).value = 1 := by
      change (Frame.ofMountain before).value u - 1 = 1
      omega
    refine ⟨target, [], growColumn_top _ hTop hCurrent, ?_, Or.inl rfl, _, hTop, hCurrent⟩
    simp [hSuffix, decrementPrefix]
  | succ fuel ih =>
    by_cases hTwo : (Frame.ofMountain before).value u = 2
    · have hReal := Frame.real_of_value_pos hN.toOrdered (by omega : 0 < (Frame.ofMountain before).value u)
      obtain ⟨v, hv⟩ := hN.upper_exists u hReal hLarge
      have hOne := upper_value_eq_one_of_value_two hN hReal hv hTwo
      have hvReal : Frame.Real v := by
        unfold Frame.Real
        rw [(Frame.upper_spec hv).2]
        omega
      have hSuffix : upperSuffix before u = [(Frame.ofMountain before).cell v] := by
        rw [upperSuffix_of_upper hv, upperSuffix_of_value_one hN hvReal hOne]
      have hCurrent : (decCell ((Frame.ofMountain before).cell u)).value = 1 := by
        change (Frame.ofMountain before).value u - 1 = 1
        omega
      refine ⟨target, [], growColumn_top _ hTop hCurrent, ?_, Or.inl rfl, _, hTop, hCurrent⟩
      simp [hSuffix, decrementPrefix]
    · let oldCell := (Frame.ofMountain before).cell u
      let newCell := decCell oldCell
      have hNewValue : 1 < newCell.value := by
        change 1 < (Frame.ofMountain before).value u - 1
        omega
      have hOldValue : (Frame.ofMountain before).value u = newCell.value + 1 := by
        change (Frame.ofMountain before).value u = (Frame.ofMountain before).value u - 1 + 1
        omega
      have hRef := exit_current_ref hColumn hSize
      have hRead : cellAt (left.push target) (Frame.ref u) = .ok newCell := by
        rw [hRef]
        exact cellAt_current_top hTop
      obtain ⟨step⟩ := build_decrement_step hBuild hNewValue hOldValue hRead rfl
        (show (Frame.ofMountain before).height u = newCell.row from rfl)
        (show ((Frame.ofMountain before).cell u).left = newCell.left from rfl)
        (fun c hc => exit_prefix_push_columns hColumns target c (by omega))
      let next := decrementNextCell newCell ((Frame.ofMountain before).cell step.newParent)
        (Frame.ref step.newParent)
      have hFind : findParent (left.push target) ⟨left.size, target.size - 1⟩ =
          .ok (Frame.ref step.newParent) := by simpa only [hRef] using step.new_parent
      have hBounds := difference_value_bounds hTop hFind step.parent_read
      have hNextPos : 0 < next.value := hBounds.1
      have hNextSmall : next.value < newCell.value := hBounds.2
      have hRun : growColumn left (fuel + 1) target =
          growColumn left fuel (target.push next) := by
        rw [growColumn_step fuel hTop (by change newCell.value ≠ 1; omega)
          (by change newCell.value ≠ 0; omega)]
        simp only [hFind, step.parent_read, except_bind_ok]
        rfl
      have hUpperReal : Frame.Real step.oldUpper := by
        unfold Frame.Real
        rw [(Frame.upper_spec step.source_upper).2]
        omega
      rcases step.cases with ⟨hSame, hSmall, hRow, hLeft, hValue⟩ |
        ⟨hEqual, hParentOfParent, pplus, hPplus, hNextEq⟩
      · have hNextEq : next = decCell ((Frame.ofMountain before).cell step.oldUpper) :=
          decCell_eq_of_fields hRow hLeft hValue
        have hUpperLarge : 1 < (Frame.ofMountain before).value step.oldUpper := by
          change next.value + 1 = (Frame.ofMountain before).value step.oldUpper at hValue
          omega
        have hUpperColumn : step.oldUpper.1.val = left.size :=
          (congrArg Fin.val (Frame.upper_spec step.source_upper).1).trans hColumn
        have hUpperSize : (target.push next).size = step.oldUpper.2.val + 1 := by
          rw [Array.size_push, (Frame.upper_spec step.source_upper).2]
          omega
        have hFuel : (Frame.ofMountain before).value step.oldUpper - 2 ≤ fuel := by
          change next.value + 1 = (Frame.ofMountain before).value step.oldUpper at hValue
          omega
        obtain ⟨result, tail, hResult, hList, hTail, hTopOne⟩ := ih hUpperLarge
          (target := target.push next) (by rw [← hNextEq]; exact Array.back?_push)
          hUpperColumn hUpperSize hFuel
        refine ⟨result, tail, hRun.trans hResult, ?_, hTail, hTopOne⟩
        rw [upperSuffix_of_upper step.source_upper,
          decrementPrefix_cons (upperSuffix_nonempty hN hUpperReal hUpperLarge)]
        simpa only [Array.toList_push, hNextEq, List.append_assoc,
          List.singleton_append] using hList
      · have hP := (Executable.findParent_ref_iff hN.toOrdered u step.oldParent).mp step.old_parent
        have hNextCell : next = (Frame.ofMountain before).cell pplus := hNextEq
        obtain ⟨recorded, hRecorded, _hr, hOldUpperValue, _hl⟩ := hN.upper_step u step.oldUpper
          (Frame.real_of_value_pos hN.toOrdered (by omega)) step.source_upper
        have heRecorded : recorded = step.oldParent := Option.some.inj (hRecorded.symm.trans hP)
        subst recorded
        have hOldUpperOne : (Frame.ofMountain before).value step.oldUpper = 1 := by
          rw [hOldUpperValue, hOldValue, hEqual]
          omega
        have hSuffix : upperSuffix before u = [(Frame.ofMountain before).cell step.oldUpper] := by
          rw [upperSuffix_of_upper step.source_upper,
            upperSuffix_of_value_one hN hUpperReal hOldUpperOne]
        have hpLeft : pplus.1.val < left.size := by
          have hlt := Frame.P_column_lt hN.toOrdered hP
          rw [(congrArg Fin.val (Frame.upper_spec hPplus).1)]
          omega
        have hpReal : Frame.Real pplus := by
          unfold Frame.Real
          rw [(Frame.upper_spec hPplus).2]
          omega
        have hpValue : (Frame.ofMountain before).value pplus = next.value :=
          (congrArg Cell.value hNextEq).symm
        obtain ⟨result, hResult, hList, hTopOne⟩ := growColumn_graft_transfer hN hpReal
          (target := target.push next) (by rw [← hNextEq]; exact Array.back?_push)
          hpLeft.le (fun c hc => hColumns c (hc.trans hpLeft))
          (fuel := fuel) (by rw [hpValue]; omega)
        refine ⟨result, (Frame.ofMountain before).cell pplus :: upperSuffix before pplus,
          hRun.trans hResult, ?_, Or.inr ⟨u, step.oldParent, step.oldUpper, pplus, hColumn, hP,
            step.source_upper, hOldUpperOne, hPplus, rfl⟩, hTopOne⟩
        simpa [hSuffix, decrementPrefix, Array.toList_push, hNextCell, List.append_assoc] using hList


private theorem exit_column_eq_two_cells_drop {column : Column} {a b : Cell}
    (ha : column[0]? = some a) (hb : column[1]? = some b) :
    column.toList = [a, b] ++ column.toList.drop 2 := by
  obtain ⟨hZero, hA⟩ := Array.getElem?_eq_some_iff.mp ha
  obtain ⟨hOne, hB⟩ := Array.getElem?_eq_some_iff.mp hb
  have he0 : column.toList = column[0] :: column.toList.drop 1 :=
    List.drop_eq_getElem_cons (l := column.toList) (i := 0) hZero
  have he1 : column.toList.drop 1 = column[1] :: column.toList.drop 2 :=
    List.drop_eq_getElem_cons (l := column.toList) (i := 1) hOne
  calc
    column.toList = column[0] :: column.toList.drop 1 := he0
    _ = [a, b] ++ column.toList.drop 2 := by rw [he1, hA, hB]; rfl

private theorem exit_upperSuffix_eq_drop_two {before : Mountain}
    {u : (Frame.ofMountain before).Node} {column : Column}
    (hColumn : before[u.1.val]? = some column) (hIndex : u.2.val = 1) :
    upperSuffix before u = column.toList.drop 2 := by
  have hc : u.1.val < before.size := u.1.isLt
  have hRead : before[u.1.val] = column := (Array.getElem?_eq_some_iff.mp hColumn).2
  change (before[u.1.val]'hc).toList.drop (u.2.val + 1) = column.toList.drop 2
  rw [hRead, hIndex]

/-- Complete actual-build comparison, including the shared validated front.
Both build successes are explicit inputs; they are supplied independently by
the canonical totality theorem for the two legal sequences. -/
theorem build_decrement_columns_exit {front : List Nat} {last : Nat} {before after : Mountain}
    (hBefore : build (front ++ [last]) = .ok before)
    (hAfter : build (front ++ [last - 1]) = .ok after) (hlast : 1 < last) :
    ∃ (left : Mountain) (oldColumn newColumn : Column) (tail : List Cell),
      build front = .ok left ∧
      buildColumn left last = .ok oldColumn ∧
      buildColumn left (last - 1) = .ok newColumn ∧
      before = left.push oldColumn ∧ after = left.push newColumn ∧
      left.size = front.length ∧
      newColumn.toList = decrementPrefix oldColumn.toList ++ tail ∧
      ExitSuffix before left.size tail ∧ TopOne newColumn := by
  obtain ⟨left, oldColumn, newColumn, hFront, hOldColumn, hBeforeShape,
      hNewColumn, hAfterShape, hSize, hPrefixes⟩ := build_split_common_front hBefore hAfter
  obtain ⟨u, hRef, hReal, hCell, _, hValue⟩ := build_last_bottom_node hBefore
  have hIndex : u.2.val = 1 := congrArg Ref.index hRef
  have hColumn : u.1.val = left.size := (congrArg Ref.column hRef).trans hSize.symm
  have hLarge : 1 < (Frame.ofMountain before).value u := by rw [hValue]; exact hlast
  let target := initialColumn left.size (last - 1)
  have hTop : target.back? = some (decCell ((Frame.ofMountain before).cell u)) := by
    rw [hCell, ← hSize]
    rfl
  have hTargetSize : target.size = u.2.val + 1 := by simp [target, initialColumn, hIndex]
  have hEnough : (Frame.ofMountain before).value u - 2 ≤ (last - 1) - 1 := by
    rw [hValue]
    omega
  obtain ⟨result, tail, hResult, hList, hTail, hTopOne⟩ := growColumn_decrement_sync_exit
    hBefore hLarge hTop hColumn hTargetSize (fun c hc => (hPrefixes c hc).1) hEnough
  have hNewRun : growColumn left ((last - 1) - 1) target = .ok newColumn := by
    simpa only [buildColumn, show last - 1 ≠ 0 by omega, ↓reduceIte, target] using hNewColumn
  have heResult : result = newColumn := Except.ok.inj (hResult.symm.trans hNewRun)
  subst result
  have hOldRun : growColumn left (last - 1) (initialColumn left.size last) = .ok oldColumn := by
    simpa only [buildColumn, show last ≠ 0 by omega, ↓reduceIte] using hOldColumn
  have hPhantom : oldColumn[0]? = some phantom := by
    have hp := growColumn_preserves_cells hOldRun (i := 0)
      (show 0 < (initialColumn left.size last).size by simp [initialColumn])
    simpa [initialColumn] using hp
  have hOldList : oldColumn.toList =
      [phantom, initialBottom left.size last] ++ oldColumn.toList.drop 2 :=
    exit_column_eq_two_cells_drop hPhantom (buildColumn_bottom hOldColumn)
  have hSourceColumn : before[u.1.val]? = some oldColumn := by
    rw [hColumn, hBeforeShape]
    simp
  have hSuffix := exit_upperSuffix_eq_drop_two hSourceColumn hIndex
  have hSuffixNonempty := upperSuffix_nonempty (build_normal_of_success hBefore) hReal hLarge
  have hDropNonempty : oldColumn.toList.drop 2 ≠ [] := by simpa only [hSuffix] using hSuffixNonempty
  have hDecOld : decrementPrefix oldColumn.toList =
      target.toList ++ decrementPrefix (upperSuffix before u) := by
    calc
      decrementPrefix oldColumn.toList =
          [phantom, initialBottom left.size last].map decCell ++
            decrementPrefix (oldColumn.toList.drop 2) :=
        (congrArg decrementPrefix hOldList).trans (decrementPrefix_append hDropNonempty)
      _ = target.toList ++ decrementPrefix (upperSuffix before u) := by
        rw [hSuffix]
        rfl
  refine ⟨left, oldColumn, newColumn, tail, hFront, hOldColumn, hNewColumn,
    hBeforeShape, hAfterShape, hSize, ?_, hTail, hTopOne⟩
  calc
    newColumn.toList = target.toList ++ decrementPrefix (upperSuffix before u) ++ tail := hList
    _ = decrementPrefix oldColumn.toList ++ tail := by rw [hDecOld, List.append_assoc]

#print axioms build_decrement_columns_exit

theorem not_lt_of_upper_none {F : Frame} {u : F.Node} (h : F.upper u = none) :
    ¬ u.2.val + 1 < F.length u.1 := by
  intro hlt
  unfold Frame.upper at h
  rw [dif_pos hlt] at h
  cases h

/-- In a normal frame, a column has at most one node whose upper neighbour has value one. -/
theorem eq_of_upper_value_one {F : Frame} (hF : F.Normal) {w top w' top' : F.Node}
    (hc : w.1 = w'.1) (ht : F.upper w = some top) (ht' : F.upper w' = some top')
    (h1 : F.value top = 1) (h1' : F.value top' = 1) : w = w' := by
  have last : ∀ {u v : F.Node}, F.upper u = some v → F.value v = 1 →
      u.2.val + 2 = F.length u.1 := by
    intro u v huv hv1
    have hs := Frame.upper_spec huv
    have hvR : Frame.Real v := by unfold Frame.Real; omega
    have hnone : F.upper v = none := by
      cases hv : F.upper v with
      | none => rfl
      | some y => exact absurd (hF.upper_nontrivial v y hvR hv) (by omega)
    have hn := not_lt_of_upper_none hnone
    have hl : F.length v.1 = F.length u.1 := by rw [hs.1]
    have := v.2.isLt
    omega
  have e1 := last ht h1
  have e2 := last ht' h1'
  have hl : F.length w.1 = F.length w'.1 := by rw [hc]
  exact OmegaY.Official.Classification.ControlProof.node_eq_of_index hc (by omega)

/-- **Lemmas 10.73 and 10.94** (notes/18-mkleaf.md). Let `q` be the node of the last column
`x` of `M(t)` just below its value-one top, and `ρ = P(q)`. In `M(a)` (last value lowered by
one) the column `x` is the column of `M(t)` without its top, values lowered by one, followed
either by nothing or, when `ρ` has an upper neighbour `ρ⁺`, by the cells of the column of `ρ`
from `ρ⁺` up, unchanged (rows, values and stored parents). -/
theorem column_above_after_decrement {front : List Nat} {last : Nat} {before after : Mountain}
    (hBefore : build (front ++ [last]) = .ok before)
    (hAfter : build (front ++ [last - 1]) = .ok after) (hlast : 1 < last)
    {q ρ top : (Frame.ofMountain before).Node} (hq : q.1.val = front.length)
    (htop : (Frame.ofMountain before).upper q = some top)
    (hone : (Frame.ofMountain before).value top = 1)
    (hρ : (Frame.ofMountain before).P q = some ρ) :
    ∃ (oldColumn newColumn : Column) (tail : List Cell),
      before[front.length]? = some oldColumn ∧ after[front.length]? = some newColumn ∧
      newColumn.toList = decrementPrefix oldColumn.toList ++ tail ∧
      (tail = [] ∨ ∃ pplus, (Frame.ofMountain before).upper ρ = some pplus ∧
        tail = (Frame.ofMountain before).cell pplus :: upperSuffix before pplus) := by
  have hN := build_normal_of_success hBefore
  obtain ⟨left, oldColumn, newColumn, tail, _, _, _, hb, ha, hsize, hlist, hexit, _⟩ :=
    build_decrement_columns_exit hBefore hAfter hlast
  refine ⟨oldColumn, newColumn, tail, ?_, ?_, hlist, ?_⟩
  · rw [hb, ← hsize]; simp
  · rw [ha, ← hsize]; simp
  · rcases hexit with h | ⟨w, ρ', top', pplus, hw, hwρ, hwtop, hwone, hpplus, htail⟩
    · exact Or.inl h
    · have hwq : w = q := eq_of_upper_value_one hN (Fin.ext (by omega)) hwtop htop hwone hone
      subst hwq
      have : ρ' = ρ := Option.some.inj (hwρ.symm.trans hρ)
      subst this
      exact Or.inr ⟨pplus, hpplus, htail⟩

#print axioms column_above_after_decrement

/-- In `column_above_after_decrement`, the graft is empty only when `ρ` has no upper
neighbour: then the lowered column ends at `q` with value one. -/
theorem tail_nonempty_of_upper {front : List Nat} {last : Nat} {before after : Mountain}
    (hBefore : build (front ++ [last]) = .ok before)
    (hAfter : build (front ++ [last - 1]) = .ok after) (hlast : 1 < last)
    {q ρ top pplus : (Frame.ofMountain before).Node} (hq : q.1.val = front.length)
    (htop : (Frame.ofMountain before).upper q = some top)
    (hone : (Frame.ofMountain before).value top = 1)
    (hρ : (Frame.ofMountain before).P q = some ρ)
    (hpplus : (Frame.ofMountain before).upper ρ = some pplus) :
    ∃ newColumn : Column, after[front.length]? = some newColumn ∧
      newColumn.toList = decrementPrefix (before[q.1.val]'q.1.isLt).toList ++
        ((Frame.ofMountain before).cell pplus :: upperSuffix before pplus) := by
  have hN := build_normal_of_success hBefore
  obtain ⟨left, oldColumn, newColumn, tail, _, _, _, hb, ha, hsize, hlist, hexit, htopOne⟩ :=
    build_decrement_columns_exit hBefore hAfter hlast
  have hold : (before[q.1.val]'q.1.isLt) = oldColumn := by
    have h : before[front.length]? = some oldColumn := by rw [hb, ← hsize]; simp
    rw [← hq] at h
    exact (Array.getElem?_eq_some_iff.mp h).2
  refine ⟨newColumn, by rw [ha, ← hsize]; simp, ?_⟩
  rw [hold]
  rcases hexit with h | ⟨w, ρ', top', pplus', hw, hwρ, hwtop, hwone, hpplus', htail⟩
  · -- an empty graft contradicts `TopOne`
    exfalso
    subst h
    have hρR : Frame.Real ρ :=
      Frame.real_of_value_pos hN.toOrdered (Frame.P_value hN.toOrdered hρ).1
    have hρbig := hN.upper_nontrivial ρ pplus hρR hpplus
    have hqR : Frame.Real q :=
      Frame.real_of_value_pos hN.toOrdered
        (lt_trans (Frame.P_value hN.toOrdered hρ).1 (Frame.P_value hN.toOrdered hρ).2)
    obtain ⟨p, hp, _, hval, _⟩ := hN.upper_step q top hqR htop
    have hpρ : p = ρ := Option.some.inj (hp.symm.trans hρ)
    subst hpρ
    -- the last cell of `newColumn` is the lowered cell of `q`
    have hs := Frame.upper_spec htop
    have htopR : Frame.Real top := by unfold Frame.Real; omega
    have hnone : (Frame.ofMountain before).upper top = none := by
      cases hv : (Frame.ofMountain before).upper top with
      | none => rfl
      | some y => exact absurd (hN.upper_nontrivial top y htopR hv) (by omega)
    have hn := not_lt_of_upper_none hnone
    have hlen : q.2.val + 2 = oldColumn.size := by
      have hl : (Frame.ofMountain before).length top.1 = oldColumn.size := by
        rw [hs.1, ← hold]; rfl
      have := top.2.isLt
      omega
    obtain ⟨c, hback, hc1⟩ := htopOne
    have hnsize : newColumn.size = q.2.val + 1 := by
      have := congrArg List.length hlist
      simp only [Array.length_toList, List.append_nil, decrementPrefix, List.length_map,
        List.length_dropLast] at this
      omega
    have hget : newColumn[q.2.val]? = oldColumn[q.2.val]?.map decCell := by
      rw [← Array.getElem?_toList, hlist, decrementPrefix_append_getElem?
        (by simp only [Array.length_toList]; omega), Array.getElem?_toList]
    have hqcell : oldColumn[q.2.val]? = some ((Frame.ofMountain before).cell q) := by
      rw [← hold]
      simp only [Frame.cell, Frame.ofMountain]
      exact Array.getElem?_eq_getElem q.2.isLt
    rw [Array.back?_eq_getElem?, hnsize, Nat.add_sub_cancel, hget, hqcell] at hback
    have hcv := congrArg Cell.value (Option.some.inj hback)
    simp only [decCell_value] at hcv
    change (Frame.ofMountain before).value q - 1 = c.value at hcv
    omega
  · have hwq : w = q := eq_of_upper_value_one hN (Fin.ext (by omega)) hwtop htop hwone hone
    subst hwq
    have : ρ' = ρ := Option.some.inj (hwρ.symm.trans hρ)
    subst this
    have : pplus' = pplus := Option.some.inj (hpplus'.symm.trans hpplus)
    subst this
    rw [hlist, htail]

#print axioms tail_nonempty_of_upper

end WyPto.Mountain
