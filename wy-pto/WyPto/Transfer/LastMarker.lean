import WyPto.Transfer.CapTop
import OmegaY.Expansion.WeakParentPaths

/-!
# Markers of the reduced last column at positive-degree roots
-/

namespace WyPto.Cmp
open OmegaY OmegaY.Canonical OmegaY.Geometry OmegaY.Official OmegaY.Official.Recon
open OmegaY.Expansion (Preparation ForwardWeakPath BucketMem CellAt weakParent_iff_twoLeg
  forwardWeakPath_iff_same_row_parentPath frame_ref_cellAt)

variable {f : List Nat} {l d : Nat} {p : Preparation f l} {u v : Ref} {C : Row}

theorem path_reduced (hl : 1 < l) (hp : ForwardWeakPath p.initial u v)
    (hs : StableEdge p v) : ForwardWeakPath p.reduced u v := by
  induction hp with
  | root => exact .root
  | @step m n _ edge ih =>
    have hw := weakParent_iff_twoLeg.mpr edge
    exact (ih (.inl ((weakParent_iff_twoLeg.mp hw).column_lt.trans_le hs.le))).step
      (weakParent_iff_twoLeg.mp ((hs.step hl m).mp hw))

theorem last_marker (hl : 1 < l) (hC : C ∈ p.boundaries)
    (hpos : 0 < C) (hB : Row.bump C (d+1) ≤ p.lastTop.row) :
    ∃ m x, BucketMem p.marked f.length m ∧ CellAt p.reduced m x ∧ x.row = C := by
  obtain ⟨a,ha,_⟩ := cellAt_ok_iff.mp p.initial_root
  rcases p.boundary_member_cases ha hC with he | ⟨i,x,hi,hx,rfl⟩
  · exact absurd he ((Row.lt_bump _ _).trans_le hB).ne
  have hle := p.root_prefix_row_le ha hx hi
  obtain ⟨g⟩ := p.root_geometry hl
  have hN := build_normal_of_success p.initial_build
  obtain ⟨w,hw,hcell⟩ := Expansion.frame_node_of_cellAt
    (show CellAt p.initial ⟨p.root.column,i⟩ x from ⟨a,ha,hx⟩)
  have hcol : w.1 = g.rootNode.1 := Fin.ext
    ((congrArg Ref.column hw).trans (congrArg Ref.column g.root_ref).symm)
  have hreal : Frame.Real w := by
    show 0 < w.2.val
    rw [show w.2.val = i from congrArg Ref.index hw]
    cases i with
    | succ => omega
    | zero =>
      cases Option.some.inj (hx.symm.trans
        (WyPto.Mountain.ColumnCopyData.column_valid_of p.initial_valid ha).phantom)
      exact absurd hpos (lt_irrefl _)
  have he : (Frame.ofMountain p.initial).height w = x.row := congrArg Cell.row hcell
  obtain ⟨y,_,hy,_,hyrow,hpath⟩ := Frame.P_rowShadow hN g.lower_parent w hreal hcol
    (by rw [he]; exact hle.trans_eq (congrArg Cell.row g.root_cell).symm)
  have hp := (forwardWeakPath_iff_same_row_parentPath hN hreal).mpr ⟨hpath,hyrow⟩
  rw [hw] at hp
  have hycol : (Frame.ref y).column = f.length := (congrArg Fin.val hy).trans g.lower_column
  have her := hyrow.trans he
  have hcy := frame_ref_cellAt p.initial y
  have hs := stableEdge_of_le_root (p := p) hl hycol.le hcy (her.trans_le hle) (by
    change p.lastTop.row ≠ Row.bump ((Frame.ofMountain p.initial).height y) 0
    rw [her]
    exact ((Row.bump_strictMono_exponent x.row (by omega : 0 < d+1)).trans_le hB).ne')
  obtain ⟨z,hz,hzr⟩ := hs.same_row hl hcy
  refine ⟨Frame.ref y,z,p.marker_iff.mpr ?_,hz,hzr.trans her⟩
  exact ⟨hycol,by rw [hycol]; exact p.root_before_last,⟨z,hz⟩,i,hi,path_reduced hl hp hs⟩

end WyPto.Cmp

#print axioms WyPto.Cmp.last_marker
