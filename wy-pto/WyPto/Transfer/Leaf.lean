import WyPto.Transfer.LowerPairs

/-!
# Reading the parent column at a reached leaf without running the item program
-/

namespace WyPto.Cmp
open OmegaY OmegaY.Canonical OmegaY.Official OmegaY.Official.Recon
open OmegaY.Expansion (Preparation weakParent)

variable {f : List Nat} {l d : Nat} {p : Preparation f l} {ctx : Context} {it : Item}
  {m : Ref} {x : Cell} {C : Row}

theorem MarkerContext.left (h : MarkerContext p ctx)
    (hn : nodeAt ctx.source ctx.x C = some (m,x)) :
    ∃ r, x.left = some r := by
  obtain ⟨_, k, hb, hk, _⟩ := mem_realNodes_iff.mp (RowLaw.nodeAt_spec hn).1
  have hv := WyPto.Mountain.ColumnCopyData.column_valid_of
    (build_valid_of_success h.run.top.build) hb
  exact hv.stored_exists _ _ hk (by omega) (by have := h.run.xgt; omega)

theorem MarkerContext.clean_parent (h : MarkerContext p ctx)
    (hit : Reach ctx (official p.lastTop.row) d it) (he : it.clean = some C) :
    ∃ m x q, nodeAt ctx.source ctx.x C = some (m,x) ∧
      weakParent p.reduced m = .ok (some q) ∧ p.root.column ≤ q.column ∧
      mkCleanLeft ctx m = .ok q.column := by
  obtain ⟨m,x,hn,hs,hm⟩ := h.clean hit he
  have hx : m.column = ctx.x := (RowLaw.realNodes_column (RowLaw.nodeAt_spec hn).1).1
  have hc := h.run.rootc
  have hg := h.run.xgt
  obtain ⟨_,hg⟩ := WyPto.Mountain.markerGen_of_bucket p hm
  cases hg with
  | root _ hr => omega
  | step _ q _ _ _ hw hq =>
    refine ⟨m,x,q,hn,hw,?_,?_⟩
    · cases hq with
      | root _ hr => exact hr.ge
      | step _ _ _ hr _ _ _ => exact hr.le
    · simp [mkCleanLeft, h.source, (hs.step h.last q).mpr hw, liftE, Except.mapError,
        bind, Except.bind, pure, Except.pure]

/-- The unshifted parent of an ordinary image is the stored left endpoint.
A cut copy uses the in-row parent of the clean node. -/
def leafParent (p : Preparation f l) (ctx : Context) (it : Item) (x : Cell) : Option Nat :=
  match it.clean with
  | none => if it.source = 0 then none else x.left.map Ref.column
  | some C =>
    match nodeAt ctx.source ctx.x C with
    | none => none
    | some (m,y) =>
      if it.cutBottom then
        match weakParent p.reduced m with
        | .ok (some q) => some q.column
        | _ => none
      else y.left.map Ref.column

def leafOutput (p : Preparation f l) (ctx : Context) (it : Item) : List Emit :=
  match nodeAt ctx.source ctx.x it.source with
  | none => []
  | some (_,x) => [⟨it.target, leafParent p ctx it x⟩]

theorem MarkerContext.leaf (h : MarkerContext p ctx)
    (hit : Reach ctx (official p.lastTop.row) 1 it) :
    levelOneO mkOracles ctx it = .ok (leafOutput p ctx it) := by
  cases hn : nodeAt ctx.source ctx.x it.source with
  | none => simp [levelOneO, hn, leafOutput, pure, Except.pure]
  | some z =>
    obtain ⟨m,x⟩ := z
    cases he : it.clean with
    | none =>
      obtain ⟨r,hr⟩ := h.left hn
      simp only [leafOutput, levelOneO, hn]
      by_cases hz : it.source = 0 <;>
        simp [leafParent, he, hz, leftColumn_of hr, hr,
          pure, Except.pure, bind, Except.bind]
    | some C =>
      obtain ⟨a,y,q,ha,hw,_,hq⟩ := h.clean_parent hit he
      obtain ⟨r,hr⟩ := h.left ha
      cases hb : it.cutBottom <;>
        simp [leafOutput, leafParent, levelOneO, he, hn, ha, hb, hw, mkOracles, hq,
          leftColumn_of hr, hr, pure, Except.pure, bind, Except.bind]

theorem MarkerContext.leaf_bucket (h : MarkerContext p ctx)
    (hit : Reach ctx (official p.lastTop.row) 1 it) :
    runItemO (bucketOracles p) ctx 1 it = .ok (leafOutput p ctx it) := by
  rw [← h.item _ _ hit]
  exact h.leaf hit

end WyPto.Cmp

#print axioms WyPto.Cmp.MarkerContext.leaf_bucket
