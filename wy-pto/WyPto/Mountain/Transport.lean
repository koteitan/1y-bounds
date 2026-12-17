import WyPto.Official.Recon.LowerChainRecon
import WyPto.Official.Classification.Locality

/-!
# Moving parent paths between two canonical mountains

Two canonical mountains that agree on the columns `< B` have the same numerical parents
there, since in a normal frame the parent of a real node is the left endpoint stored on the
cell above it (`Normal.rawParent_eq_P`). A parent step out of a column `≥ B` also moves when
the stored left endpoint above the node is the same in both mountains.
-/

namespace WyPto.Mountain

open OmegaY OmegaY.Geometry OmegaY.Canonical OmegaY.Official

theorem real_of_ref_eq {M M' : Mountain} {u : (Frame.ofMountain M).Node}
    {u' : (Frame.ofMountain M').Node} (hu : Frame.Real u) (h : Frame.ref u' = Frame.ref u) :
    Frame.Real u' := by
  have hidx : u'.2.val = u.2.val := congrArg Ref.index h
  unfold Frame.Real at hu ⊢
  omega

/-- A parent step moves when the stored left endpoint above the node agrees and the parent lies
in the common columns. -/
theorem P_transport_raw {M M' : Mountain} {B : Nat}
    (hN : (Frame.ofMountain M).Normal) (hN' : (Frame.ofMountain M').Normal)
    (hA : Classification.AgreeBelow M M' B) {u p : (Frame.ofMountain M).Node}
    (hu : Frame.Real u) (hp : (Frame.ofMountain M).P u = some p) (hpc : p.1.val < B)
    {u' : (Frame.ofMountain M').Node} (hu' : Frame.ref u' = Frame.ref u)
    (hraw : Reserve.rawParent M' (Frame.ref u) = Reserve.rawParent M (Frame.ref u)) :
    ∃ p' : (Frame.ofMountain M').Node, Frame.ref p' = Frame.ref p ∧
      (Frame.ofMountain M').P u' = some p' := by
  have hfr : (Frame.ofMountain M).rawParent u = some p := (hN.rawParent_eq_P hu).trans hp
  have hres := Recon.LowerChainRecon.reserve_rawParent_of_frame hfr
  rw [← hraw, ← hu'] at hres
  have hpcol : (Frame.ref p).column < B := hpc
  have hcell : Reserve.cell? M' (Frame.ref p) = some ((Frame.ofMountain M).cell p) := by
    rw [← Classification.cell?_congr hA hpcol]
    exact Classification.ControlProof.cell?_ref p
  obtain ⟨p', hp'ref, _⟩ := Recon.LowerChainRecon.node_of_cell hcell
  refine ⟨p', hp'ref, ?_⟩
  rw [← hN'.rawParent_eq_P (real_of_ref_eq hu hu')]
  exact Recon.LowerChainRecon.frame_rawParent_of_reserve (by rw [hp'ref]; exact hres)

/-- A parent step in the common columns moves. -/
theorem P_transport {M M' : Mountain} {B : Nat}
    (hN : (Frame.ofMountain M).Normal) (hN' : (Frame.ofMountain M').Normal)
    (hA : Classification.AgreeBelow M M' B) {u p : (Frame.ofMountain M).Node}
    (hu : Frame.Real u) (hcol : u.1.val < B) (hp : (Frame.ofMountain M).P u = some p)
    {u' : (Frame.ofMountain M').Node} (hu' : Frame.ref u' = Frame.ref u) :
    ∃ p' : (Frame.ofMountain M').Node, Frame.ref p' = Frame.ref p ∧
      (Frame.ofMountain M').P u' = some p' := by
  have hucol : (Frame.ref u).column < B := hcol
  exact P_transport_raw hN hN' hA hu hp
    (lt_trans (Frame.P_column_lt hN.toOrdered hp) hcol) hu'
    (Classification.rawParent_congr hA hucol).symm

/-- A parent path in the common columns moves. -/
theorem ParentPath.transport {M M' : Mountain} {B : Nat}
    (hN : (Frame.ofMountain M).Normal) (hN' : (Frame.ofMountain M').Normal)
    (hA : Classification.AgreeBelow M M' B) {u p : (Frame.ofMountain M).Node}
    (h : Frame.ParentPath (Frame.ofMountain M) u p) :
    Frame.Real u → u.1.val < B → ∀ {u' : (Frame.ofMountain M').Node},
      Frame.ref u' = Frame.ref u →
      ∃ p' : (Frame.ofMountain M').Node, Frame.ref p' = Frame.ref p ∧
        Frame.ParentPath (Frame.ofMountain M') u' p' := by
  induction h with
  | refl _ => exact fun _ _ u' hu' => ⟨u', hu', .refl _⟩
  | @cons u q p hp rest ih =>
    intro hu hcol u' hu'
    obtain ⟨q', hq'ref, hq'⟩ := P_transport hN hN' hA hu hcol hp hu'
    have hqR : Frame.Real q :=
      Frame.real_of_value_pos hN.toOrdered (Frame.P_value hN.toOrdered hp).1
    obtain ⟨p', hp'ref, hpath⟩ :=
      ih hqR (lt_trans (Frame.P_column_lt hN.toOrdered hp) hcol) hq'ref
    exact ⟨p', hp'ref, .cons hq' hpath⟩

/-- A parent path whose first step leaves a column where the stored left endpoint above the
start agrees, and then stays in the common columns, moves. -/
theorem ParentPath.transport_first {M M' : Mountain} {B : Nat}
    (hN : (Frame.ofMountain M).Normal) (hN' : (Frame.ofMountain M').Normal)
    (hA : Classification.AgreeBelow M M' B) {u q p : (Frame.ofMountain M).Node}
    (hu : Frame.Real u) (hq : (Frame.ofMountain M).P u = some q) (hqc : q.1.val < B)
    (rest : Frame.ParentPath (Frame.ofMountain M) q p)
    {u' : (Frame.ofMountain M').Node} (hu' : Frame.ref u' = Frame.ref u)
    (hraw : Reserve.rawParent M' (Frame.ref u) = Reserve.rawParent M (Frame.ref u)) :
    ∃ p' : (Frame.ofMountain M').Node, Frame.ref p' = Frame.ref p ∧
      Frame.ParentPath (Frame.ofMountain M') u' p' := by
  obtain ⟨q', hq'ref, hq'⟩ := P_transport_raw hN hN' hA hu hq hqc hu' hraw
  have hqR : Frame.Real q :=
    Frame.real_of_value_pos hN.toOrdered (Frame.P_value hN.toOrdered hq).1
  obtain ⟨p', hp'ref, hpath⟩ := ParentPath.transport hN hN' hA rest hqR hqc hq'ref
  exact ⟨p', hp'ref, .cons hq' hpath⟩

#print axioms ParentPath.transport
#print axioms ParentPath.transport_first

end WyPto.Mountain
