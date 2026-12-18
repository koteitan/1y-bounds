import WyPto.Transfer.MarkerPath
import WyPto.Official.Recon.JumpLawAscend

/-!
# Agreement between the three executable marker tests and weak markers

A path reaching the actual root column projects to the reference row by
the row shadow theorem. This supplies the first guard of mkAscends.
-/

namespace WyPto.Cmp

open OmegaY OmegaY.Canonical OmegaY.Geometry OmegaY.Expansion
open OmegaY.Official OmegaY.Official.Recon
open WyPto.Mountain (MarkerGen initial_eq_reduced_of_lt)

variable {f : List Nat} {l : Nat} {p : Preparation f l}
    {ctx : Context} {m q r : Ref} {x rc : Cell}

private theorem reference_ascends (hl : 1 < l) (hs : StableEdge p m)
    (hM : ctx.source = p.initial) (hr : ctx.rootColumn = p.root.column)
    (hn : nodeAt ctx.source ctx.x (official rc.row) = some (m, x))
    (he : reachesRoot p.initial p.root.column (m.column+1) m = .ok true) :
    ascends ctx (some (r, rc)) = .ok true := by
  let F := Frame.ofMountain p.initial
  have hN := build_normal_of_success p.initial_build
  rw [hM] at hn
  obtain ⟨hm, hrow⟩ := RowLaw.nodeAt_spec hn
  obtain ⟨u, hu, _, hum, hux⟩ := frameNode_of_realNodes hm
  have hc : CellAt p.initial m x := by
    rw [← show Frame.ref u = m from hum, ← show F.cell u = x from hux]
    exact frame_ref_cellAt _ _
  obtain ⟨y, hy, _⟩ := hs.same_row hl hc
  obtain ⟨a, ha, ⟨z, hz⟩, _, path⟩ := paths_of_reach hl hs ⟨y, hy⟩ he
  have hz' : CellAt p.initial a z := by
    unfold CellAt
    rw [initial_eq_reduced_of_lt p hl (ha.trans_lt p.root_before_last)]
    exact hz
  have hxz := path.row_eq hz' hc
  have hz1 : (1 : Row) ≤ z.row := by
    rw [← hxz]
    exact realNodes_row_one_le p.initial_valid hm
  have hmem := mem_realNodes_of_cellAt p.initial_build (cellAt_ok_iff.mpr hz') hz1
  obtain ⟨b, hb, hbr, hba, hbz⟩ := frameNode_of_realNodes hmem
  have hpath : Frame.ParentPath F u b := by
    apply ((forwardWeakPath_iff_same_row_parentPath hN hbr).mp _).1
    rw [hba, hum]
    exact path
  obtain ⟨w, hw, hwrow, hwle⟩ := JumpLaw.refRow_node p.initial_build hmem
  obtain ⟨s, hscol, hsr, _, hscell⟩ := frameNode_of_realNodes hw
  have hle : F.height s ≤ F.height b := by
    unfold Frame.height
    rw [hscell, hbz]
    exact le_of_not_gt (fun h => (not_lt_of_ge hwle) (official_strictMono hz1 h))
  obtain ⟨v, hv, hvc, _, hvrow, hvs⟩ :=
    Frame.ParentPath.rowShadow hN hpath s hsr (Fin.ext (hscol.trans hb.symm)) hle
  have hvx : v.1.val = ctx.x := (congrArg Fin.val hvc).trans hu
  have hvt := realNodes_of_frameNode v hv
  rw [hvx] at hvt
  have hn' := JumpLaw.nodeAt_eq_of_mem p.initial_build hvt
  have hrw : official (F.cell v).row = referenceRow (official rc.row) := by
    change official (F.height v) = _
    rw [hvrow, Frame.height, hscell, hwrow]
    change referenceRow (official z.row) = _
    rw [← hxz, show official x.row = official rc.row from hrow]
  simp only at hn'
  rw [hrw] at hn'
  apply ascends_of (a := (Frame.ref v, F.cell v))
  · rw [hM]; exact hn'
  rw [hM, hr]
  have hsroot : (Frame.ref s).column = p.root.column := hscol.trans ha
  have hvcol : (Frame.ref v).column = ctx.x := hvx
  exact JumpLaw.reach_path hsroot.ge
    (fw := 1) (by simp [reachesRoot, hsroot, pure, Except.pure])
    ((forwardWeakPath_iff_same_row_parentPath hN hsr).mpr ⟨hvs, hvrow⟩) _ (by omega)

theorem mkAscends_iff_marker (hl : 1 < l) (hs : StableEdge p m)
    (hM : ctx.source = p.initial) (hr : ctx.rootColumn = p.root.column)
    (hn : nodeAt ctx.source ctx.x (official rc.row) = some (m, x))
    (hx : p.root.column < m.column) (hrow : x.row ≤ p.rootCell.row) :
    mkAscends ctx (some (r, rc)) = .ok true ↔ BucketMem p.marked m.column m := by
  have hn' := hn
  rw [hM] at hn'
  have hm := (RowLaw.nodeAt_spec hn').1
  have he : m.column = ctx.x := (RowLaw.realNodes_column hm).1
  obtain ⟨u, _, _, hum, hux⟩ := frameNode_of_realNodes hm
  have hc : CellAt p.initial m x := by
    rw [← show Frame.ref u = m from hum, ← show (Frame.ofMountain p.initial).cell u = x from hux]
    exact frame_ref_cellAt _ _
  rw [hs.marker_iff hl hc hrow hx]
  have heq (ha : ascends ctx (some (r, rc)) = .ok true) :
      mkAscends ctx (some (r, rc)) = reachesRoot p.initial p.root.column (m.column+1) m := by
    simp [mkAscends, ha, hM, hr, he, bind, Except.bind, show
      nodeAt p.initial ctx.x (official rc.row) = some (m, x) from hn']
  constructor
  · intro h
    exact (heq (mkAscends_imp h)).symm.trans h
  · intro h
    exact (heq (reference_ascends hl hs hM hr hn h)).trans h

theorem marker_oracles (hl : 1 < l) (hs : StableEdge p m)
    (hM : ctx.source = p.initial) (hr : ctx.rootColumn = p.root.column)
    (hn : nodeAt ctx.source ctx.x (official rc.row) = some (m, x))
    (hx : p.root.column < m.column) (hrow : x.row ≤ p.rootCell.row)
    (ha : mkAscends ctx (some (r, rc)) = .ok true) :
    ∃ q g, weakParent p.reduced m = .ok (some q) ∧ MarkerGen p q g ∧
      mkCleanLeft ctx m = .ok q.column ∧
      mkGenerations ctx.source ctx.rootColumn (ctx.x+1) m 0 = .ok (g+1) := by
  have hm := (mkAscends_iff_marker hl hs hM hr hn hx hrow).mp ha
  have he : m.column = ctx.x := (RowLaw.realNodes_column (RowLaw.nodeAt_spec hn).1).1
  obtain ⟨g, hg⟩ := WyPto.Mountain.markerGen_of_bucket p hm
  have hrn := (markerGen_run hg hl hs (Nat.lt_succ_self _) 0).2
  cases hg with
  | root _ he => omega
  | step _ q g _ _ hw hq =>
    refine ⟨q, g, hw, hq, ?_, ?_⟩
    · simp [mkCleanLeft, hM, (hs.step hl q).mpr hw, liftE, Except.mapError,
        bind, Except.bind, pure, Except.pure]
    · rw [hM, hr, ← he, hrn, Nat.zero_add]

end WyPto.Cmp

#print axioms WyPto.Cmp.mkAscends_iff_marker
#print axioms WyPto.Cmp.marker_oracles
