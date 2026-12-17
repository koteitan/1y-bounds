import WyPto.Cmp.Block0
import WyPto.Mountain.CopyCongr

/-!
# (R_mk) at one column as a comparison of cell lists (notes/44-rmk-lean.md §4, (R0))

Both rules make a column with Phyrion's `finish` (sort by row, values from the top):

* the marker rule (`assemble`) finishes the phantom followed by one cell per emitted pair
  (row, parent column) — the parent is the highest node of the shifted parent column below the
  row (`cellOfEmit`);
* the weak rule (`copyColumn`) finishes the cells it collects marker by marker (`weakCells`).

`finish` depends only on the set of its input cells when their rows are distinct
(`Mountain.finish_congr`). So `HypRmkCol` follows from `HypRmkCells`: the weak cells are a
permutation of the phantom and the marker cells.
-/

namespace WyPto.Cmp

open OmegaY OmegaY.Canonical OmegaY.Official
open OmegaY.Expansion.Dynamics (Expr)

/-- The cell `assemble` makes from one emitted pair. -/
def cellOfEmit (ctx : Context) (em : Emit) : Result Cell := do
  let row := stored em.row
  match em.leftColumn with
  | some p =>
    let q := if ctx.rootColumn ≤ p then p + ctx.width * ctx.block else p
    let ref ← liftE (Expansion.below ctx.result q row)
    pure (⟨row, 0, some ref⟩ : Cell)
  | none =>
    if em.row = 0 then pure (⟨row, 0, some ⟨ctx.result.size - 1, 0⟩⟩ : Cell)
    else throw .missingParent

/-- The cells the weak rule collects before `finish` (the loop of `Expansion.copyColumn`). -/
def weakCells (mountain : Mountain) (marked : Array (List Ref)) (references : List Ref)
    (sourceColumn shift rootColumn : Nat) : Expansion.Result (List Cell) := do
  let sources ← Expansion.columnAt mountain sourceColumn
  let sourceMarkers := marked[sourceColumn]?.getD []
  let markerIndices := sourceMarkers.map Ref.index
  let mut cells := []
  for marker in sourceMarkers do
    let cell ← Expansion.lookup mountain marker
    let copied ← Expansion.copyEdge mountain marker shift rootColumn cell.row
    let target ← Expansion.referenceAt mountain references cell.row
    let upperPath ← Expansion.contour mountain sourceColumn markerIndices shift rootColumn
      marker.index target cell (sources.toList.drop (marker.index + 1))
    let gapCells ← Expansion.fill mountain ⟨sourceColumn, marker.index + 1⟩ shift cell.row target
    cells := cells ++ [copied] ++ upperPath ++ gapCells
  return cells

theorem copyColumn_eq_weakCells (mountain : Mountain) (marked : Array (List Ref))
    (references : List Ref) (sourceColumn shift rootColumn : Nat) :
    Expansion.copyColumn mountain marked references sourceColumn shift rootColumn =
      weakCells mountain marked references sourceColumn shift rootColumn >>=
        Expansion.finish mountain := by
  simp only [Expansion.copyColumn, weakCells, bind_assoc, pure_bind]


theorem forIn_check_all {α ε : Type} (Q : α → Prop) [DecidablePred Q]
    (bad : Except ε (ForInStep Unit)) :
    ∀ (xs : List α), (∀ x ∈ xs, Q x) →
      forIn xs () (fun x _ => if ¬ Q x then bad else Except.ok (ForInStep.yield ()))
        = Except.ok ()
  | [], _ => rfl
  | a :: as, h => by
    simp only [List.forIn_cons]
    rw [if_neg (not_not.mpr (h a (by simp)))]
    exact forIn_check_all Q bad as (fun x hx => h x (by simp [hx]))

/-- **`assemble` as `finish`** when the emitted rows increase. -/
theorem assemble_eq_finish {ctx : Context} {emits : List Emit} (hne : emits ≠ [])
    (hsort : emits.Pairwise (fun e e' => e.row < e'.row)) :
    assemble ctx emits = (emits.mapM (cellOfEmit ctx)) >>= fun cells =>
      liftE (Expansion.finish ctx.result (phantom :: cells)) := by
  have hE : emits.isEmpty = false := by
    cases emits with
    | nil => exact absurd rfl hne
    | cons _ _ => rfl
  unfold assemble
  simp only [hE, Bool.false_eq_true, if_false]
  simp only [throw, throwThe, MonadExceptOf.throw, pure, Except.pure]
  rw [forIn_check_all (fun pair : Emit × Emit => pair.1.row < pair.2.row) _ (emits.zip emits.tail)
    (fun pr hpr => Total.pairwise_zip_tail hsort pr hpr)]
  rfl

theorem forIn_overlap_ok {ε : Type} (bad : ε) :
    ∀ (xs : List (Cell × Cell)) (r : Unit),
      forIn xs () (fun pair _ => if pair.1.row = pair.2.row then Except.error bad
        else Except.ok (ForInStep.yield ())) = Except.ok r →
      ∀ p ∈ xs, p.1.row ≠ p.2.row
  | [], _, _, p, hp => by simp at hp
  | a :: as, r, h, p, hp => by
    simp only [List.forIn_cons] at h
    by_cases ha : a.1.row = a.2.row
    · rw [if_pos ha] at h; cases h
    · rw [if_neg ha] at h
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ha
      · exact forIn_overlap_ok bad as r h p hp'

theorem nodup_rows_of_sorted : ∀ (l : List Cell),
    l.Pairwise (fun a b => decide (a.row ≤ b.row) = true) →
    (∀ p ∈ l.zip l.tail, p.1.row ≠ p.2.row) → (l.map Cell.row).Nodup
  | [], _, _ => List.nodup_nil
  | [_], _, _ => by simp
  | a :: b :: t, hs, hd => by
    have hab : a.row < b.row := lt_of_le_of_ne
      (of_decide_eq_true (List.rel_of_pairwise_cons hs (by simp))) (hd (a, b) (by simp))
    have ih := nodup_rows_of_sorted (b :: t) hs.of_cons
      (fun p hp => hd p (List.mem_cons_of_mem _ hp))
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih⟩
    intro hmem
    obtain ⟨c, hc, hce⟩ := List.mem_map.mp hmem
    rcases List.mem_cons.mp hc with rfl | hct
    · exact absurd hce (ne_of_gt hab)
    · have hbc : c.row ≥ b.row := of_decide_eq_true (List.rel_of_pairwise_cons hs.of_cons hct)
      exact absurd hce (ne_of_gt (lt_of_lt_of_le hab hbc))

/-- The rows of the cells of a successful `finish` are distinct. -/
theorem finish_rows_nodup {mountain : Mountain} {cells : List Cell} {col : Column}
    (h : Expansion.finish mountain cells = .ok col) : (cells.map Cell.row).Nodup := by
  let le : Cell → Cell → Bool := fun a b => decide (a.row ≤ b.row)
  have htrans : ∀ a b c : Cell, le a b → le b c → le a c := by
    intro a b c h1 h2
    simp only [le, decide_eq_true_eq] at h1 h2 ⊢
    exact le_trans h1 h2
  have htotal : ∀ a b : Cell, (le a b || le b a) := by
    intro a b
    simp only [le, Bool.or_eq_true, decide_eq_true_eq]
    exact le_total _ _
  have hsorted := List.pairwise_mergeSort htrans htotal cells
  unfold Expansion.finish at h
  cases hv : Expansion.validateColumnRows (cells.mergeSort (fun a b => decide (a.row ≤ b.row))) with
  | error e => simp [hv, bind, Except.bind] at h
  | ok u =>
    unfold Expansion.validateColumnRows at hv
    split at hv
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hv
    · simp only [throw, throwThe, MonadExceptOf.throw, pure, Except.pure, bind, Except.bind] at hv
      split at hv
      · cases hv
      · split at hv
        · cases hv
        · rename_i v hfor
          have hd := forIn_overlap_ok _ _ v hfor
          have hn := nodup_rows_of_sorted _ hsorted hd
          exact ((List.mergeSort_perm cells le).map Cell.row).nodup_iff.mp hn

/-- **(R_mk) at a column `X > x₀`, as cells**: the cells the weak rule collects are a permutation of
the phantom and the cells of the marker rule's emitted pairs, and the emitted rows increase. -/
def HypRmkCells : Prop :=
  ∀ (v : Expr), WyPto.Dyn.Generated v → ∀ (M Mr R : Mountain) (col rc : Column) (t : Cell)
    (root : Ref) (marked : Array (List Ref)),
    Canonical.build v.val = .ok M → M[M.size - 1]? = some col → col.back? = some t →
    t.left = some root → official t.row ≠ 0 → root.column < M.size - 1 →
    M[root.column]? = some rc → Canonical.build (reducedOf v.val) = .ok Mr →
    Expansion.markers Mr root = .ok marked →
    WCols Mr marked (weakBoundaries t root rc) root.column (M.size - 1) R →
    ∀ X (hX : X < R.size), M.size - 1 < X → ∀ (refs : List Ref) (cellsW : List Cell),
      (weakBoundaries t root rc).mapM (Expansion.below (R.extract 0 X)
        (root.column + (M.size - 1 - root.column) * blockOf root.column (M.size - 1) X)) = .ok refs →
      weakCells (R.extract 0 X) marked refs
        (X - (M.size - 1 - root.column) * blockOf root.column (M.size - 1) X)
        (blockOf root.column (M.size - 1) X * (M.size - 1 - root.column)) root.column = .ok cellsW →
      ∃ emits cellsM,
        emitsO mkOracles (ctxAt M root.column (M.size - 1) (R.extract 0 X) X) (official t.row) =
          .ok emits ∧ emits ≠ [] ∧ emits.Pairwise (fun e e' => e.row < e'.row) ∧
        emits.mapM (cellOfEmit (ctxAt M root.column (M.size - 1) (R.extract 0 X) X)) = .ok cellsM ∧
        cellsW.Perm (phantom :: cellsM)

set_option maxHeartbeats 1000000 in
/-- **(R0)**: `HypRmkCol` from the comparison of cell lists. -/
theorem hypRmkCol_of_cells (h : HypRmkCells) : HypRmkCol := by
  intro v hv M Mr R col rc t root marked hM hcol ht hroot hτ hcr hrc hMr hmk hW X hX hX0
  obtain ⟨refs, hrefs, hcopy⟩ := hW.2.2 X hX hX0
  rw [copyColumn_eq_weakCells] at hcopy
  cases hw : weakCells (R.extract 0 X) marked refs
      (X - (M.size - 1 - root.column) * blockOf root.column (M.size - 1) X)
      (blockOf root.column (M.size - 1) X * (M.size - 1 - root.column)) root.column with
  | error e => rw [hw] at hcopy; cases hcopy
  | ok cellsW =>
    rw [hw] at hcopy
    have hfin : Expansion.finish (R.extract 0 X) cellsW = .ok R[X] := hcopy
    obtain ⟨emits, cellsM, hem, hne, hsort, hcells, hperm⟩ :=
      h v hv M Mr R col rc t root marked hM hcol ht hroot hτ hcr hrc hMr hmk hW X hX hX0 refs
        cellsW hrefs hw
    rw [copyColumnO_eq, hem]
    show assemble (ctxAt M root.column (M.size - 1) (R.extract 0 X) X) emits = .ok R[X]
    rw [assemble_eq_finish hne hsort, hcells]
    show liftE (Expansion.finish (R.extract 0 X) (phantom :: cellsM)) = .ok R[X]
    rw [← Mountain.finish_congr hperm (finish_rows_nodup hfin), hfin]
    rfl

/-- **Top theorem**: `|official| = |weak|` from the cell comparison and `HypTRw`. -/
theorem omegaType_eq_weak_of_Cells_TR (h1 : HypRmkCells) (htr : WyPto.Chain.HypTRw) :
    WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_Col_TR (hypRmkCol_of_cells h1) htr

end WyPto.Cmp

#print axioms WyPto.Cmp.hypRmkCol_of_cells
#print axioms WyPto.Cmp.omegaType_eq_weak_of_Cells_TR
