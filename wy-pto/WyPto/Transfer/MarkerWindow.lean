import WyPto.Transfer.BucketRun
import WyPto.Mountain.Band
import WyPto.Official.Classification.KeyUpper

/-!
# Clean sources and weak fill windows

In a clean subtree the generation returned by the item program is the
generation controlling the weak copy window. Its parent column uses
one fewer generation and the same boundary interval.
-/

namespace WyPto.Cmp

open OmegaY OmegaY.Canonical OmegaY.Official OmegaY.Official.Recon
open OmegaY.Expansion (Preparation ActualRootInterval BucketMem CellAt weakParent)
open WyPto.Mountain (MarkerGen GWindow gwindow_physicalBlock)

variable {f : List Nat} {l : Nat} {p : Preparation f l}
    {ctx : Context} {d b : Nat} {it : Item} {C : Row}

/-- A clean source and its in-row parent use the same target. The two
windows describe the actual rows of both shifted columns before the pop. -/
theorem MarkerContext.clean_windows (h : MarkerContext p ctx)
    (hw : ctx.width = f.length - p.root.column) (hb : ctx.block = b+1)
    (hit : Reach ctx (official p.lastTop.row) d it) (he : it.clean = some C) :
    let start := p.physicalBlock h.last b
    let A := p.physicalBlock h.last (b+1)
    let shift := ctx.width * ctx.block
    ∃ m x q g refs i, ∃ a : ActualRootInterval p start A refs i (stored C),
      nodeAt ctx.source ctx.x C = some (m,x) ∧ BucketMem p.marked ctx.x m ∧
      weakParent p.reduced m = .ok (some q) ∧ p.root.column ≤ q.column ∧
      mkCleanLeft ctx m = .ok q.column ∧
      mkOracles.gens ctx C m x = .ok (g+1) ∧
      GWindow A ctx.boundary (ctx.x + shift) (stored C) a.target.row (g+1) ∧
      GWindow A ctx.boundary (q.column + shift) (stored C) a.target.row g := by
  obtain ⟨m, x, hn, hs, hm⟩ := h.clean hit he
  have hn' := hn
  rw [h.source] at hn'
  obtain ⟨hmem, hx⟩ := RowLaw.nodeAt_spec hn'
  have hmx : m.column = ctx.x := (RowLaw.realNodes_column hmem).1
  obtain ⟨u, _, _, hum, hux⟩ := frameNode_of_realNodes hmem
  have hc : CellAt p.initial m x := by
    rw [← show Geometry.Frame.ref u = m from hum,
      ← show (Geometry.Frame.ofMountain p.initial).cell u = x from hux]
    exact Expansion.frame_ref_cellAt _ _
  obtain ⟨y, hy, hxy⟩ := hs.same_row h.last hc
  have hyC : y.row = stored C := by
    rw [hxy, ← show official x.row = C from hx,
      Classification.stored_official (realNodes_row_one_le p.initial_valid hmem)]
  obtain ⟨refs, _, hmap, state, _⟩ := p.physicalBlock_step_history h.last b
  obtain ⟨i, ⟨a⟩⟩ := state.actual_marker_root_interval h.last hm (cellAt_ok_iff.mpr hy)
    (by rw [hyC]; exact Total.stored_pos _)
  rw [hyC] at a
  obtain ⟨k, hg⟩ := WyPto.Mountain.markerGen_of_bucket p hm
  have hcr := h.run.rootc
  have hlt := h.run.xgt
  have hgen := hg
  cases hg with
  | root _ hh => omega
  | step _ q g _ _ hstep hq =>
    have hqle : p.root.column ≤ q.column := by
      cases hq with
      | root _ hq => exact hq.ge
      | step _ _ _ hq _ _ _ => exact hq.le
    obtain ⟨c, z, _, w, hc, hz, _, _, _, hw', hwz⟩ := Expansion.weakParent_iff_twoLeg.mp hstep
    have hwC : w.row = stored C := by
      have hzy : z = y := Expansion.CellAt.unique ⟨c,hc,hz⟩ hy
      rw [hwz, hzy, hyC]
    refine ⟨m, x, q, g, refs, i, a, hn, hm, hstep, hqle, ?_, ?_, ?_, ?_⟩
    · simp [mkCleanLeft, h.source, (hs.step h.last q).mpr hstep, liftE, Except.mapError,
        bind, Except.bind, pure, Except.pure]
    · simp only [mkOracles, h.source, hcr,
        (markerGen_run hgen h.last hs (by omega : m.column < ctx.x + 1) 0).2, Nat.zero_add]
    · have hy' := gwindow_physicalBlock p h.last b hmap _ _ hgen _ hy a.target.row
        (by rw [hyC]; exact a.ambient_query)
      rw [hyC, hmx, p.reduced_block_width] at hy'
      simpa only [Context.boundary, hcr, hw, hb, Nat.mul_comm] using hy'
    · have hw'' := gwindow_physicalBlock p h.last b hmap _ _ hq _ hw' a.target.row
        (by rw [hwC]; exact a.ambient_query)
      rw [hwC, p.reduced_block_width] at hw''
      simpa only [Context.boundary, hcr, hw, hb, Nat.mul_comm] using hw''

open WyPto.Mountain (exc RowIn gwindow_floor)

/-- In each boundary interval of a clean window, the parent floor
subtracts one fewer generation than the marker count. A row is present
in the output exactly when the excess over this floor is at most one. -/
theorem MarkerContext.clean_floor (h : MarkerContext p ctx)
    (hw : ctx.width = f.length - p.root.column) (hb : ctx.block = b+1)
    (hit : Reach ctx (official p.lastTop.row) d it) (he : it.clean = some C) :
    let start := p.physicalBlock h.last b
    let A := p.physicalBlock h.last (b+1)
    let shift := ctx.width * ctx.block
    ∃ m x j g refs i, ∃ a : ActualRootInterval p start A refs i (stored C),
      nodeAt ctx.source ctx.x C = some (m,x) ∧ mkCleanLeft ctx m = .ok j ∧
      mkOracles.gens ctx C m x = .ok (g+1) ∧
      ∀ boundary k lower upper, A[ctx.boundary]? = some boundary → boundary[k]? = some lower →
        boundary[k+1]? = some upper → stored C ≤ lower.row → upper.row ≤ a.target.row →
        ∀ γ, lower.row ≤ γ → γ < upper.row →
        ∃ η, RowIn A (j+shift) η ∧ lower.row ≤ η ∧ η ≤ γ ∧
          (∀ δ, η < δ → δ ≤ γ → ¬ RowIn A (j+shift) δ) ∧
          exc η γ = exc lower.row γ - g ∧
          (RowIn A (ctx.x+shift) γ ↔ exc η γ ≤ 1) := by
  obtain ⟨m,x,q,g,refs,i,a,hn,_,_,_,hq,hg,hy,hparent⟩ := h.clean_windows hw hb hit he
  refine ⟨m,x,q.column,g,refs,i,a,hn,hq,hg,?_⟩
  intro col k lo up hcol hlow hup hlo hhi γ h1 h2
  have hlt := h1.trans_lt h2
  obtain ⟨η, hm, hle, hη, hmax, hsub⟩ :=
    gwindow_floor hparent hcol hlow hup hlt hlo hhi h1 h2
  refine ⟨η, hm, hle, hη, hmax, hsub, ?_⟩
  rw [(hy col k lo up hcol hlow hup hlt hlo hhi).1 γ h1 h2, hsub]
  omega

end WyPto.Cmp

#print axioms WyPto.Cmp.MarkerContext.clean_windows
#print axioms WyPto.Cmp.MarkerContext.clean_floor
