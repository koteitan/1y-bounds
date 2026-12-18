import WyPto.Transfer.Compare
import WyPto.Cmp.RmkCells

/-!
# From a local parent comparison to the inclusion of generated words

This combines the bounded witness and the comparison at the first difference
with the frame argument of notes/17-ud.md. The two remaining inputs are
`Cmp.HypRmkCells` and `Chain.HypFrameParents`.
-/

namespace WyPto.Chain

open OmegaY.Expansion.Dynamics (Expr Lex next)
open WyPto.Cmp

/-- The geometry of one frame step, assembled from the tie lemmas. -/
theorem hypWLink_holds : HypWLink := by
  have hone := hypTieOne_of_land (hypTieOneLand_of_path (hypTieOnePath_of_right
    (hypTieOneRight_of (hypTieOneQU_of_raised hypTieOneRaised_holds) hypTieOneMk_holds)))
  have hrest := hypTieRest_of_below
    (hypTieBelow_of_markGap (hypTieMarkGap_of_marker hypTieMarker_holds))
  have ht := hypTieD1_of_res (hypTieRes_of_rest hrest hone)
  exact hypWLink_of_top (hypWTop_of_eq (hypEqD1_of_tie ht))

/-- Unconditional self-similarity of the weak frames. -/
theorem hypSSgen_holds : HypSSgen := by
  have hw := hypWLink_holds
  exact hypSSgen_of_cand (hypRt_of_wlink hw)
    (hypCand_of_rows_left (hypCandRows_of_wlink hw) (hypCandLeft_of_wlink hw))

theorem frame_length {z : Expr} {front : List Nat} {last : Nat}
    (hz : z.val = front ++ [last]) (hlast : 1 < last)
    (p : OmegaY.Expansion.Preparation front last) (k : Nat) :
    let w := front.length - p.root.column
    (Wseq z front.length w k).val.length = front.length + k*w + 1 := by
  obtain ⟨f, l, hW, _, hf, _⟩ := shape_of_gen hypSSgen_holds z hz hlast p rfl k
  simp [hW, hf]

/-- The local comparison needed for one frame transition. The source
comparison is known from (UD). A prefix on the target side needs no work. -/
def FrameParents (cr w y : Nat) (a u : Expr) : Prop :=
  ∀ (hy : 1 ≤ y) (ha : y < a.val.length) (hu : y+w < u.val.length),
    let m := a.val.length - y
    let e := next (bumpAt a y hy ha) m
    let e' := next (bumpAt u (y+w) (by omega) hu) m
    ¬ Lex e a → ¬ (u.val <+: e'.val) → CopyAtDifference cr w y a e u e'

theorem FrameParents.transfer {cr w y : Nat} {a u : Expr} (h : FrameParents cr w y a u)
    (hy : 1 ≤ y) (ha : y+1 < a.val.length) (hw : u.val.length = a.val.length + w) :
    UDat a y → UDat u (y+w) := by
  have hu : y+w+1 < u.val.length := by omega
  rw [udat_iff_bounded hy ha, udat_iff_bounded (by omega) hu,
    show u.val.length - (y+w) = a.val.length - y by omega]
  intro hge hlt
  have hcopy := h hy (by omega) (by omega) hge (fun hp => not_lex_of_prefix hp hlt)
  obtain ⟨hsa, hs⟩ := bumpAt_next (u := a) (m := a.val.length - y) hy (by omega) (by omega)
  obtain ⟨htu, ht⟩ := bumpAt_next (u := u) (y := y+w) (m := a.val.length - y)
    (by omega) (by omega) (by omega)
  exact hcopy.transfer (by omega) (by omega) hw (by omega) hsa htu hge hlt

/-- Parent lists at a single pair of positions of the two bounded comparisons.
The frame root is at `L_k - w` by `shape_of_gen`. -/
def HypFrameParents : Prop :=
  ∀ (z : Expr), OmegaY.Expansion.Dynamics.Generated z → WyPto.Dyn.Generated z → UDprop z →
    ∀ (front : List Nat) (last : Nat), z.val = front ++ [last] → 1 < last →
      ∀ (p : OmegaY.Expansion.Preparation front last),
      let w := front.length - p.root.column
      ∀ k y, front.length + k*w < y+w → y < front.length + k*w →
        FrameParents (front.length + k*w - w) w y
          (Wseq z front.length w k) (Wseq z front.length w (k+1))

theorem hypTRw_of_parents (h : HypFrameParents) : HypTRw := by
  intro z hzg hzo hzu f l hz hl p w k y hlo hhi
  dsimp only [w] at hlo hhi ⊢
  apply (h z hzg hzo hzu f l hz hl p k y hlo hhi).transfer
  · omega
  · rw [frame_length hz hl p k]
    omega
  · rw [frame_length hz hl p (k+1), frame_length hz hl p k, Nat.succ_mul]
    omega

/-- The cell comparison suffices for the pointwise inequality, independently
of the transfer argument. -/
theorem hyp66_of_cells (hc : HypRmkCells) : Hyp66 :=
  hyp66_of_pos (hyp66pos_of_prog (hypPROG_of_Rmk_E
    (hypRmk_of_cols (hypRmkX0_of_mkOff0 hypMkOff0_holds) (hypRmkCol_of_cells hc))
    (hypE_of_M1 (hypM1_of_M1h (hypM1h_of_S2 hypS2_holds)))))

theorem hypUDw_of_cells_parents (hc : HypRmkCells) (hp : HypFrameParents) : HypUDw := by
  have hW := hypWseqOff_of_pos (hypWseqPos_of_eq (hypWseqEq_of_SS
    (hypWseqSS_of_gen hypSSgen_holds (hypTRw_of_parents hp))))
  have hRt : HypWseqRt := fun z hzg hzu =>
    hW z hzg (official_of_UD (hyp66_of_cells hc) z hzu) hzu
  apply hypUDw_of_step
  apply hypUDstep_of_high
  apply hypUDhigh_of_frames
  intro z hzg hzu f l hz hl
  obtain ⟨w, hw, hwx, hb, hSS, hTR⟩ := hypWseq_of_Rt hRt z hzg hzu f l hz hl
  exact ⟨Frames.ofWseq z hz hl w hw hwx hb hSS hTR, rfl⟩

theorem hypE_of_cells_parents (hc : HypRmkCells) (hp : HypFrameParents) : WyPto.Chain.HypE :=
  hypE_of_66_UD (hyp66_of_cells hc) (hypUD_of_UDw (hypUDw_of_cells_parents hc hp))

theorem official_of_weak_of_cells_parents (hc : HypRmkCells) (hp : HypFrameParents)
    {u : Expr} (hu : OmegaY.Expansion.Dynamics.Generated u) : WyPto.Dyn.Generated u :=
  official_of_weak (hypE_of_cells_parents hc hp) hu

theorem omegaType_eq_weak_of_cells_parents (hc : HypRmkCells) (hp : HypFrameParents) :
    WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak (hypE_of_cells_parents hc hp)

end WyPto.Chain

#print axioms WyPto.Chain.hypSSgen_holds
#print axioms WyPto.Chain.hypTRw_of_parents
#print axioms WyPto.Chain.official_of_weak_of_cells_parents
#print axioms WyPto.Chain.omegaType_eq_weak_of_cells_parents
