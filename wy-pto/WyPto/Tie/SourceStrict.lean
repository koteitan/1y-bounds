/-
Adapted from Phyrion, WO-PTO-Lean, OmegaY/Expansion/CommonParentDepthWord.lean
(`build_common_parent_upper_depthWord`), revision e198ad45ffc3c8cc697eee354471cd58da20998b (Apache-2.0).
Changes: the conclusion also states the strict and the equality comparisons; renamed.
-/
import OmegaY.Expansion.CommonParentDepthWord

/-!
# Source common-parent words decide `<` and `=` as well

Phyrion's `build_common_parent_upper_depthWord` states only the non-strict
comparison. The underlying `build_eventDepth_value_comparison` decides all
three, and the backfill step `value = upper value + parent value` cancels the
common parent in each of them. Used for the comparison (C) of
notes/13-tie.md.
-/

namespace OmegaY.Expansion

open Canonical Geometry

theorem build_common_parent_upper_depthWord_all {input : List Nat} {mountain : Mountain}
    (hBuild : Canonical.build input = .ok mountain) (hWidth : 0 < mountain.size)
    {bound : Nat} (hBound : bound < mountain.size)
    {u z parent zUpper : (Frame.ofMountain mountain).Node}
    (hu : u.1.val ≤ bound) (hz : z.1.val ≤ bound)
    (hUP : (Frame.ofMountain mountain).P u = some parent)
    (hZP : (Frame.ofMountain mountain).P z = some parent)
    (hZUpper : (Frame.ofMountain mountain).upper z = some zUpper)
    (hOrder : (Frame.ofMountain mountain).height z ≤ (Frame.ofMountain mountain).height u)
    (hBefore : (Frame.ofMountain mountain).height u < (Frame.ofMountain mountain).height zUpper) :
    let F := Frame.ofMountain mountain
    let hN := build_normal_of_success hBuild
    let front := Frame.eventFrontierNat hN.toOrdered hWidth
    let forests := F.frontierForests (Frame.bottomCandidateMap bound) front bound
    ∃ uUpper event, F.upper u = some uUpper ∧ event < F.lastEvent ∧
      F.height uUpper = F.height zUpper ∧ F.eventCut (event + 1) = F.height uUpper ∧
      Frame.eventFrontier hN.toOrdered event u.1 = u ∧
      Frame.eventFrontier hN.toOrdered event z.1 = z ∧
      Frame.eventFrontier hN.toOrdered (event + 1) u.1 = uUpper ∧
      Frame.eventFrontier hN.toOrdered (event + 1) z.1 = zUpper ∧
      (Forests.DepthWordLt forests (event + 1) F.lastEvent u.1.val z.1.val ↔ F.value u < F.value z) ∧
      (Forests.DepthWordEq forests (event + 1) F.lastEvent u.1.val z.1.val ↔ F.value u = F.value z) ∧
      (Forests.DepthWordLe forests (event + 1) F.lastEvent u.1.val z.1.val ↔ F.value u ≤ F.value z) := by
  let F := Frame.ofMountain mountain
  have hN : F.Normal := build_normal_of_success hBuild
  let front := Frame.eventFrontierNat hN.toOrdered hWidth
  let forests := F.frontierForests (Frame.bottomCandidateMap bound) front bound
  change ∃ uUpper event, F.upper u = some uUpper ∧ event < F.lastEvent ∧
      F.height uUpper = F.height zUpper ∧ F.eventCut (event + 1) = F.height uUpper ∧
      Frame.eventFrontier hN.toOrdered event u.1 = u ∧
      Frame.eventFrontier hN.toOrdered event z.1 = z ∧
      Frame.eventFrontier hN.toOrdered (event + 1) u.1 = uUpper ∧
      Frame.eventFrontier hN.toOrdered (event + 1) z.1 = zUpper ∧
      (Forests.DepthWordLt forests (event + 1) F.lastEvent u.1.val z.1.val ↔ F.value u < F.value z) ∧
      (Forests.DepthWordEq forests (event + 1) F.lastEvent u.1.val z.1.val ↔ F.value u = F.value z) ∧
      (Forests.DepthWordLe forests (event + 1) F.lastEvent u.1.val z.1.val ↔ F.value u ≤ F.value z)
  have hUValues := Frame.P_value hN.toOrdered hUP
  have hZValues := Frame.P_value hN.toOrdered hZP
  have hUReal := Frame.real_of_value_pos hN.toOrdered (hUValues.1.trans hUValues.2)
  have hZReal := Frame.real_of_value_pos hN.toOrdered (hZValues.1.trans hZValues.2)
  obtain ⟨uUpper, hUUpper⟩ := hN.upper_of_parent hUP
  have hRows := hN.common_parent_upper_rows hUP hZP hUUpper hZUpper hOrder hBefore
  obtain ⟨event, hEvent, hCut, hUFront, hUFrontNext⟩ :=
    Frame.upper_at_positive_event hN.toOrdered hUReal hUUpper
  obtain ⟨hZFront, hZFrontNext⟩ :=
    Frame.eventFrontier_pair_of_upper_cut hN.toOrdered hEvent hZUpper (hCut.trans hRows)
  have hCommon : forests (event + 1) u.1.val = forests (event + 1) z.1.val := by
    change Frame.eventParentMap hN.toOrdered hWidth bound event u.1.val =
      Frame.eventParentMap hN.toOrdered hWidth bound event z.1.val
    rw [hN.eventParentMap_at hWidth event u.1 hu, hN.eventParentMap_at hWidth event z.1 hz,
      hUFront, hZFront, hUP, hZP]
  have hCompare := build_eventDepth_value_comparison hBuild hWidth hBound
    (event + 1) u.1.val z.1.val (Nat.succ_le_of_lt hEvent) hu hz hCommon
  have hUValue : F.frontierValue front (event + 1) u.1.val = F.value uUpper := by
    dsimp only [Frame.frontierValue, front]
    rw [Frame.eventFrontierNat_eq hN.toOrdered hWidth _ u.1.isLt, hUFrontNext]
  have hZValue : F.frontierValue front (event + 1) z.1.val = F.value zUpper := by
    dsimp only [Frame.frontierValue, front]
    rw [Frame.eventFrontierNat_eq hN.toOrdered hWidth _ z.1.isLt, hZFrontNext]
  have hUSum : F.value u = F.value uUpper + F.value parent := by
    obtain ⟨actual, hActual, _, hValue, _⟩ := hN.upper_step u uUpper hUReal hUUpper
    have he : actual = parent := Option.some.inj (hActual.symm.trans hUP)
    subst actual
    omega
  have hZSum : F.value z = F.value zUpper + F.value parent := by
    obtain ⟨actual, hActual, _, hValue, _⟩ := hN.upper_step z zUpper hZReal hZUpper
    have he : actual = parent := Option.some.inj (hActual.symm.trans hZP)
    subst actual
    omega
  obtain ⟨hLt, hEq, hLe⟩ := hCompare
  change Forests.DepthWordLt forests (event + 1) F.lastEvent u.1.val z.1.val ↔
    F.frontierValue front (event + 1) u.1.val < F.frontierValue front (event + 1) z.1.val at hLt
  change Forests.DepthWordEq forests (event + 1) F.lastEvent u.1.val z.1.val ↔
    F.frontierValue front (event + 1) u.1.val = F.frontierValue front (event + 1) z.1.val at hEq
  change Forests.DepthWordLe forests (event + 1) F.lastEvent u.1.val z.1.val ↔
    F.frontierValue front (event + 1) u.1.val ≤ F.frontierValue front (event + 1) z.1.val at hLe
  rw [hUValue, hZValue] at hLt hEq hLe
  refine ⟨uUpper, event, hUUpper, hEvent, hRows, hCut, hUFront, hZFront,
    hUFrontNext, hZFrontNext, ?_, ?_, ?_⟩
  · exact hLt.trans ⟨fun h => by omega, fun h => by omega⟩
  · exact hEq.trans ⟨fun h => by omega, fun h => by omega⟩
  · exact hLe.trans ⟨fun h => by omega, fun h => by omega⟩

end OmegaY.Expansion
