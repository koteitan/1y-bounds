import WyPto.Transfer.WeakPrefix
import WyPto.Mountain.CandEq

/-!
# Recovering weak candidates from the actual finished column

The executable loop collects precisely the marker segments of the local
copy data. Sorting and numerical backfill leave their rows and references
unchanged. Clearing values therefore recovers all candidates up to order.
-/

namespace WyPto.Cmp

open OmegaY OmegaY.Canonical OmegaY.Expansion WyPto.Chain

variable {A : Mountain} {marked : Array (List Ref)} {refs : List Ref}
  {j shift cr : Nat}

theorem weakCells_candidates (d : ColumnCopyData A marked refs j shift cr) :
    weakCells A marked refs j shift cr = .ok d.candidates := by
  let body := fun (m : Ref) (xs : List Cell) => do
    let cell ← lookup A m
    let copied ← copyEdge A m shift cr cell.row
    let target ← referenceAt A refs cell.row
    let upper ← contour A j (d.bucket.map Ref.index) shift cr m.index target cell
      (d.sources.toList.drop (m.index + 1))
    let gap ← fill A ⟨j, m.index + 1⟩ shift cell.row target
    pure (ForInStep.yield (xs ++ [copied] ++ upper ++ gap))
  have hbody : ∀ m ∈ d.bucket, ∀ xs : List Cell, True →
      ∃ ys, body m xs = .ok (.yield ys) ∧ True ∧ ys = xs ++ d.segment m := by
    intro m hm xs _
    refine ⟨xs ++ d.segment m, ?_, trivial, rfl⟩
    have he : body m xs = (do
        let seg ← copySegment A d.sources refs j (d.bucket.map Ref.index) shift cr m.index
        pure (ForInStep.yield (xs ++ seg))) := by
      have heq := d.marker_columns m hm
      cases m with
      | mk c i =>
        change c = j at heq
        subst c
        simp only [body, copySegment, bind_assoc, pure_bind, List.append_assoc]
    rw [he, d.segment_run hm]
    rfl
  obtain ⟨ys, hy, _, he⟩ :=
    forIn_append_projection d.bucket ([] : List Cell) body (fun _ => True) id d.segment trivial hbody
  have hcol : columnAt A j = .ok d.sources := by simp only [columnAt, d.source_column]
  have he' : ys = d.candidates := by simpa [ColumnCopyData.candidates] using he
  subst ys
  unfold weakCells
  rw [hcol]
  exact (show (forIn d.bucket ([] : List Cell) body >>= fun cs => pure cs) = .ok d.candidates by
    rw [hy]; rfl)

def blank (x : Cell) : Cell := ⟨x.row, 0, x.left⟩

theorem weakCells_perm {c : Column} {xs : List Cell}
    (d : ColumnCopyData A marked refs j shift cr)
    (hw : weakCells A marked refs j shift cr = .ok xs)
    (hc : copyColumn A marked refs j shift cr = .ok c) :
    xs.Perm (c.toList.map blank) := by
  rw [weakCells_candidates d] at hw
  cases Except.ok.inj hw
  rw [d.copyColumn_eq_finish] at hc
  have h := (finish_success_spec hc).1
  have hr := WyPto.Mountain.map_rowLeft_of_shape h
  have he := congrArg (List.map (fun x : Row × Option Ref => (⟨x.1, 0, x.2⟩ : Cell))) hr
  simp only [List.map_map] at he
  have hzero : d.candidates.map blank = d.candidates := by
    refine Eq.trans (b := d.candidates.map id) ?_ (List.map_id _)
    apply List.map_congr_left
    intro x hx
    unfold blank
    rw [← WyPto.Mountain.ColumnCopyData.candidate_value d hx]
    rfl
  have hp := ((List.mergeSort_perm d.candidates (fun a b => decide (a.row ≤ b.row))).map blank).symm
  rw [hzero] at hp
  exact hp.trans (List.Perm.of_eq he)

end WyPto.Cmp

#print axioms WyPto.Cmp.weakCells_perm
