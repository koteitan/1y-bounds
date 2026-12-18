import WyPto.Transfer.LocalLabels
import OmegaY.Expansion.ActualPhysicalMarkerSearch

/-!
# The copy data and the actual weak column at a marker
-/

namespace WyPto.Cmp
open OmegaY OmegaY.Canonical OmegaY.Expansion OmegaY.Official OmegaY.Official.Recon
open WyPto.Chain

structure ActualColumn {f : List Nat} {l : Nat} (p : Preparation f l)
    (ctx : Context) (c : Column) : Prop extends WeakContext p ctx where
  built : ∃ values A, build values = .ok A ∧ A[ctx.result.size]? = some c
  data : ∃ refs, ∃ d : ColumnCopyData ctx.result p.marked refs ctx.x
      (ctx.width * ctx.block) ctx.rootColumn,
    p.reduced[ctx.x]? = some d.sources ∧
    Expansion.copyColumn ctx.result p.marked refs ctx.x (ctx.width * ctx.block) ctx.rootColumn = .ok c

variable {f : List Nat} {l X n : Nat} {p : Preparation f l} {ctx : Context}
  {c : Column} {it : Item} {m : Ref} {x : Cell} {C : Row}

theorem actualColumn_of_splice (hl : 1 < l) (hn : 0 < n) (hx : f.length < X)
    (hc : (p.spliceMountain hl n)[X]? = some c) :
    ActualColumn p (ctxAt p.initial p.root.column f.length
      ((p.spliceMountain hl n).extract 0 X) X) c := by
  refine ⟨weakContext_of_splice hl hx hc, ?_, ?_⟩
  · obtain ⟨out,M,hD,_,_,hb,_⟩ := expand_total_canonical (build_success_legal p.initial_build) n
    rw [p.expandDiagram_eq_spliceMountain hl hn] at hD
    cases Except.ok.inj hD
    have hX := (Array.getElem?_eq_some_iff.mp hc).1
    exact ⟨out,_,hb,by simpa [ctxAt,min_eq_left hX.le] using hc⟩
  · obtain ⟨a,⟨d⟩,_,ha,_⟩ := localCopy_with_high_rows p hl hx (fun _ _ => rfl) hc
    have he : d.sources = a.src := by
      have hj := a.upper
      have hX := (Array.getElem?_eq_some_iff.mp hc).1
      have hs := d.source_column
      rw [Array.getElem?_extract] at hs
      rw [if_pos (by omega), Nat.zero_add, a.source] at hs
      exact Option.some.inj hs.symm
    have hs : (f.length-p.root.column) * blockOf p.root.column f.length X = a.shift :=
      (Nat.mul_comm _ _).trans (local_block a)
    simp only [ctxAt]
    rw [hs,
      show X - a.shift = a.j by have := a.dest; omega]
    exact ⟨_,d,by rw [he]; exact ha,a.run⟩

theorem StableEdge.shape (hs : StableEdge p m) (hl : 1 < l)
    (hx : CellAt p.initial m x) : ∃ y, CellAt p.reduced m y ∧ SameShape x y := by
  obtain ⟨c,hc,hi⟩ := hx
  rcases hs with h | ⟨h,d,hd,hlt⟩
  · exact ⟨x,⟨c,(WyPto.Mountain.initial_eq_reduced_of_lt p hl h).symm.trans hc,hi⟩,rfl,rfl⟩
  cases Option.some.inj (hc.symm.trans hd)
  rw [h] at hc
  have he := build_decrement_prefix_cell p.initial_build p.reduced_build hl hc (by omega) hi
  rw [← h] at he
  exact ⟨_,cellAt_ok_iff.mp he,rfl,rfl⟩

theorem ActualColumn.ordered (h : ActualColumn p ctx c) : (labels c).Pairwise beforeRow := by
  obtain ⟨_,_,hb,hc⟩ := h.built
  exact labels_ordered (build_valid_of_success hb) hc

theorem ActualColumn.label (h : ActualColumn p ctx c) {i : Nat} {y : Cell}
    (hy : c[i]? = some y) (h1 : (1 : Row) ≤ y.row) : cellLabel y ∈ labels c := by
  obtain ⟨_,_,hb,hc⟩ := h.built
  have hv := WyPto.Mountain.ColumnCopyData.column_valid_of (build_valid_of_success hb) hc
  cases i with
  | zero =>
    rw [Option.some.inj (hy.symm.trans hv.phantom)] at h1
    exact False.elim (not_le.mpr Row.zero_lt_one h1)
  | succ i =>
    exact List.mem_map.mpr ⟨y,List.mem_of_getElem? (i := i)
      (by rw [List.getElem?_tail,Array.getElem?_toList]; exact hy),rfl⟩

theorem ActualColumn.marker (h : ActualColumn p ctx c)
    (hn : nodeAt ctx.source ctx.x C = some (m,x))
    (hs : StableEdge p m) (hm : BucketMem p.marked ctx.x m) :
    (C,parentNumber (shiftParent ctx.rootColumn (ctx.width * ctx.block)) (RL x)) ∈ labels c := by
  rw [h.source] at hn
  obtain ⟨hmem,hrow⟩ := RowLaw.nodeAt_spec hn
  obtain ⟨a,k,ha,hk,hidx⟩ := mem_realNodes_iff.mp hmem
  have hxc : CellAt p.initial m x := by
    change m = _ at hidx
    rw [hidx]
    exact ⟨a,ha,hk⟩
  obtain ⟨y,hy,hyrow,hyl⟩ := hs.shape h.last hxc
  obtain ⟨refs,d,hd,hrun⟩ := h.data
  have hcur := WyPto.Mountain.marker_current_eq d hd hm hy
  obtain ⟨i,z,t,hz,hzr,hcopy,htr,hleft⟩ := d.physical_marker_read hrun hm
  have hr : z.row = x.row := hzr.trans ((congrArg Cell.row hcur).trans hyrow.symm)
  have hc := ParentScan.copy_code (r := ⟨ctx.rootColumn,0⟩) d
    (d.marker_data m hm).current_at hcopy
  have he := h.label hz (by rw [hr]; exact realNodes_row_one_le p.initial_valid hmem)
  change official x.row = C at hrow
  simp only [ParentScan.code, RL, hcur, hleft, htr, hr, ← hyrow, ← hyl] at hc
  simp only [cellLabel,RL,hr,hrow,hc] at he
  exact he

end WyPto.Cmp
#print axioms WyPto.Cmp.ActualColumn.marker
