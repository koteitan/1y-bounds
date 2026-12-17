import WyPto.Total.Item
import WyPto.Official.Recon.CutPredBoundary

/-!
# The boundary condition from the rows of the boundary column

`runItem_run` (`Item.lean`) needs `BoundaryOK` for every item of the tree. Here it is derived
from one fact about the output so far: the boundary column `c_r + w·i` has a node on every row
`< τ` of the root column (BND*). For block `0` the boundary column is the root column itself.

* `rootTop_of_inTree`: a clean item `C` has `C` as the row of the root top of its source region.
* `boundaryOK_of_rows`: BND* and a valid output give `BoundaryOK`.
-/

namespace WyPto.Total

open OmegaY OmegaY.Canonical OmegaY.Official OmegaY.Expansion
open OmegaY.Official.Recon OmegaY.Official.Recon.CutPredMD

theorem InTree.reached {ctx : Context} {τ : Row} {d : Nat} {it : Item}
    (h : InTree ctx τ d it) : Reached ctx τ d it := by
  induction h with
  | root hm => exact .root hm
  | child _ hch hc ih => exact .child ih hch hc

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- The clean row of a child is the row of the root top, or the clean row of the parent. -/
theorem childItems_cleanVal {ctx : Context} {d : Nat} {it : Item} {cs : List Item}
    (h : childItems ctx (d + 2) it = .ok cs) :
    ∀ c ∈ cs, ∀ C, c.clean = some C →
      (∃ r cl, topIn ctx.source ctx.rootColumn (d + 2) it.source = some (r, cl) ∧
        C = official cl.row) ∨ it.clean = some C := by
  unfold childItems at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  generalize hrhoEq : topIn ctx.source ctx.rootColumn (d + 2) it.source = rho at h
  split at h
  · obtain rfl := Except.ok.inj h
    simp
  · split at h
    · cases h
    · rename_i v hv
      split at h
      · split at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
        · obtain rfl := Except.ok.inj h
          intro c hc C hC
          simp only [List.mem_map, List.mem_range] at hc
          obtain ⟨j, _, rfl⟩ := hc
          simp at hC
      · rename_i hasc
        have hvt : v = true := by simpa using hasc
        subst hvt
        obtain ⟨r, cl, rfl⟩ : ∃ r cl, rho = some (r, cl) := by
          cases rho with
          | none => simp [ascends, pure, Except.pure] at hv
          | some p => exact ⟨p.1, p.2, rfl⟩
        split at h
        · split at h
          · obtain rfl := Except.ok.inj h
            intro c hc C hC
            simp only [List.mem_map, List.mem_range] at hc
            obtain ⟨j, _, rfl⟩ := hc
            split_ifs at hC
            all_goals first
              | (simp at hC; done)
              | (left; exact ⟨r, cl, rfl, (Option.some.inj hC).symm⟩)
          · obtain rfl := Except.ok.inj h
            intro c hc C hC
            simp only [List.mem_map, List.mem_filter, List.mem_range] at hc
            obtain ⟨j, _, rfl⟩ := hc
            split_ifs at hC
            all_goals first
              | (simp at hC; done)
              | (left; exact ⟨r, cl, rfl, (Option.some.inj hC).symm⟩)
        · rename_i C0 hclean
          split at h
          · simp [throw, throwThe, MonadExceptOf.throw] at h
          · split at h
            · cases h
            · split at h
              · simp [throw, throwThe, MonadExceptOf.throw] at h
              · obtain rfl := Except.ok.inj h
                intro c hc C hC
                simp only [List.mem_map, List.mem_range] at hc
                obtain ⟨j, _, rfl⟩ := hc
                right
                split_ifs at hC
                all_goals first
                  | (simp at hC; done)
                  | (rw [hclean]; simpa using hC)

/-- **The clean row is the root top.** In the item tree, an item with clean row `C` has `C` as
the row of the top of the root column in its source region. -/
theorem rootTop_of_inTree {ctx : Context} {τ : Row} :
    ∀ {d : Nat} {it : Item}, InTree ctx τ d it → ∀ C, it.clean = some C → RootTop ctx d it C := by
  intro d it h
  induction h with
  | root hm =>
    intro C hC
    simp only [lowerItems, List.mem_flatMap, List.mem_reverse, List.mem_range,
      List.mem_map] at hm
    obtain ⟨k, _, j, _, he⟩ := hm
    obtain ⟨-, rfl⟩ := Prod.mk.inj he.symm
    cases hC
  | @child d0 it0 cs c _ hch hc ih =>
    intro C hC
    have hm : Marked c := Or.inl (by rw [hC]; rfl)
    obtain ⟨ρr, ρc, hρ, _, hsrc⟩ := childItems_marked hch c hc hm
    have hval : official ρc.row = C := by
      rcases childItems_cleanVal hch c hc C hC with ⟨r, cl, h1, h2⟩ | h1
      · rw [hρ] at h1
        cases h1
        exact h2.symm
      · obtain ⟨r, cl, h2, h3⟩ := ih C h1
        rw [hρ] at h2
        cases h2
        exact h3
    refine ⟨ρr, ρc, ?_, hval⟩
    rw [hsrc]
    exact topIn_slot_self hρ (by omega : 2 ≤ d0 + 2)

/-- **`BoundaryOK` from the rows of the boundary column.** If the output is valid and its
boundary column has a node on every row `< τ` of the root column, every item of the tree
satisfies the boundary condition. -/
theorem boundaryOK_of_rows {s : List Nat} {ctx : Context} (hb : Canonical.build s = .ok ctx.source)
    {τ : Row} (hV : MountainValid ctx.result)
    (hrows : ∀ p ∈ realNodes ctx.source ctx.rootColumn, official p.2.row < τ →
      ∃ q ∈ realNodes ctx.result ctx.boundary, official q.2.row = official p.2.row) :
    ∀ d it, InTree ctx τ (d + 2) it → BoundaryOK ctx (d + 2) it := by
  intro d it hT hcl hcb
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp hcl
  obtain ⟨r, cl, hρ, _⟩ := rootTop_of_inTree hT C hC
  have hreach := hT.reached
  have hρin := Classification.topIn_inRegion hρ
  obtain ⟨hρmem, _, _⟩ := RowLaw.topIn_spec hρ
  have hρτ : official cl.row < τ := lt_of_lowerRegion hreach.lower hρin
  have hsame := (gapInv_of_reached hb hreach).clean C hC hcb
  obtain ⟨q, hqmem, hqrow⟩ := hrows (r, cl) hρmem hρτ
  have hqin : inRegion (d + 2) it.target (official q.2.row) = true := by
    rw [Classification.inRegion_iff] at hρin ⊢
    intro k hk
    rw [hqrow, hρin k hk]
    exact hsame k hk
  obtain ⟨bn, hbn⟩ := filter_last_exists
    (P := fun p => inRegion (d + 2) it.target (official p.2.row)) hqmem hqin
  have hbn' : topIn ctx.result ctx.boundary (d + 2) it.target = some bn := hbn
  obtain ⟨hbmem, hbin, hbmax⟩ := RowLaw.topIn_spec hbn'
  have hle : official q.2.row ≤ official bn.2.row :=
    official_mono (realNodes_row_one_le hV hqmem)
      (realNodes_row_le hV hqmem hbmem (hbmax q hqmem hqin))
  have hc := coeff_le_of_le_agree (D := d) hle (fun k hk => by
    rw [(Classification.inRegion_iff _ _ _).mp hqin k (by omega),
      (Classification.inRegion_iff _ _ _).mp hbin k (by omega)])
  refine ⟨bn, hbn', ?_⟩
  rw [hρ]
  change (official cl.row).coeff d ≤ (official bn.2.row).coeff d
  rw [← hqrow]
  exact hc

end WyPto.Total

#print axioms WyPto.Total.rootTop_of_inTree
#print axioms WyPto.Total.boundaryOK_of_rows
