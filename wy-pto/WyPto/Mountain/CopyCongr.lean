import OrdinalPTO
import Mathlib.Data.List.Sort

/-!
# Two copy runs with the same candidate cells give the same column

`copyColumn` sorts its candidate cells by row (`finish`). The candidate rows are pairwise
distinct (`ColumnCopyData.candidates_nodup`), so the sorted list, and hence the copied column,
depends only on the set of candidate cells. This reduces the composition law of copies
(11-ss Prop. 10.23) to a comparison of candidate cells: two runs on the same ambient mountain,
possibly with different markers, references, source columns, shifts and root columns.
-/

namespace WyPto.Mountain

open OmegaY OmegaY.Canonical OmegaY.Expansion

theorem pairwise_lt_of_le_of_nodup {l : List Cell}
    (hle : l.Pairwise (fun a b => decide (a.row ≤ b.row) = true))
    (hn : (l.map Cell.row).Nodup) :
    l.Pairwise (fun a b => a.row < b.row) := by
  have hne : l.Pairwise (fun a b => a.row ≠ b.row) := List.pairwise_map.mp hn
  refine (hle.and hne).imp ?_
  rintro a b ⟨h1, h2⟩
  exact lt_of_le_of_ne (of_decide_eq_true h1) h2

theorem mergeSort_rows_eq {l₁ l₂ : List Cell} (hp : l₁.Perm l₂)
    (hn : (l₁.map Cell.row).Nodup) :
    l₁.mergeSort (fun a b => decide (a.row ≤ b.row)) =
      l₂.mergeSort (fun a b => decide (a.row ≤ b.row)) := by
  let le : Cell → Cell → Bool := fun a b => decide (a.row ≤ b.row)
  have htrans : ∀ a b c : Cell, le a b → le b c → le a c := by
    intro a b c h1 h2
    simp only [le, decide_eq_true_eq] at h1 h2 ⊢
    exact le_trans h1 h2
  have htotal : ∀ a b : Cell, (le a b || le b a) := by
    intro a b
    simp only [le, Bool.or_eq_true, decide_eq_true_eq]
    exact le_total _ _
  have hp₁ := List.mergeSort_perm l₁ le
  have hp₂ := List.mergeSort_perm l₂ le
  have hn₁ : ((l₁.mergeSort le).map Cell.row).Nodup := (hp₁.map Cell.row).nodup_iff.mpr hn
  have hn₂ : ((l₂.mergeSort le).map Cell.row).Nodup :=
    ((hp₂.trans hp.symm).map Cell.row).nodup_iff.mpr hn
  have hs₁ := pairwise_lt_of_le_of_nodup (List.pairwise_mergeSort htrans htotal l₁) hn₁
  have hs₂ := pairwise_lt_of_le_of_nodup (List.pairwise_mergeSort htrans htotal l₂) hn₂
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => absurd (lt_trans h₁ h₂) (lt_irrefl _))
    hs₁ hs₂ (hp₁.trans (hp.trans hp₂.symm))

theorem finish_congr {mountain : Mountain} {l₁ l₂ : List Cell} (hp : l₁.Perm l₂)
    (hn : (l₁.map Cell.row).Nodup) : finish mountain l₁ = finish mountain l₂ := by
  unfold finish
  rw [mergeSort_rows_eq hp hn]

/-- Two copy runs on the same ambient mountain with the same candidate cells return the same
column. -/
theorem copyColumn_congr {mountain : Mountain}
    {marked₁ marked₂ : Array (List Ref)} {references₁ references₂ : List Ref}
    {source₁ source₂ shift₁ shift₂ root₁ root₂ : Nat}
    (d₁ : ColumnCopyData mountain marked₁ references₁ source₁ shift₁ root₁)
    (d₂ : ColumnCopyData mountain marked₂ references₂ source₂ shift₂ root₂)
    (h : ∀ cell, cell ∈ d₁.candidates ↔ cell ∈ d₂.candidates) :
    copyColumn mountain marked₁ references₁ source₁ shift₁ root₁ =
      copyColumn mountain marked₂ references₂ source₂ shift₂ root₂ := by
  rw [d₁.copyColumn_eq_finish, d₂.copyColumn_eq_finish]
  have hn₁ := d₁.candidates_nodup
  have hn₂ := d₂.candidates_nodup
  apply finish_congr _ hn₁
  exact (List.perm_ext_iff_of_nodup (List.Nodup.of_map _ hn₁) (List.Nodup.of_map _ hn₂)).mpr h

end WyPto.Mountain

#print axioms WyPto.Mountain.finish_congr
#print axioms WyPto.Mountain.copyColumn_congr
