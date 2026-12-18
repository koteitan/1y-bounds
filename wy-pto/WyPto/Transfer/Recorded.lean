import WyPto.Transfer.LeafCases
import WyPto.Mountain.CandWindow
import WyPto.Mountain.CandLeftAux
import WyPto.Mountain.LeftForm

/-!
# Retaining the weak history at an item context
-/

namespace WyPto.Cmp
open OmegaY OmegaY.Canonical OmegaY.Official OmegaY.Official.Recon
open OmegaY.Expansion (Preparation DynamicBlockState CopyRunHistory ColumnCopyData)
open WyPto.Chain

structure Recorded {f : List Nat} {l : Nat} (p : Preparation f l)
    (ctx : Context) (c : Column) : Prop extends ActualColumn p ctx c where
  history : ∃ block start refs,
    ctx.width * ctx.block = block * (p.reduced.size - 1 - p.root.column) ∧
    DynamicBlockState p block start refs ctx.x ctx.result ∧
    CopyRunHistory p block start refs ctx.x ctx.result ∧
    Expansion.copyColumn ctx.result p.marked refs ctx.x
      (block * (p.reduced.size - 1 - p.root.column)) p.root.column = .ok c

variable {f : List Nat} {l X n : Nat} {p : Preparation f l} {ctx : Context}
  {c : Column} {it : Item} {m : Ref} {x : Cell} {C : Row}

theorem recorded_of_splice (hl : 1 < l) (hn : 0 < n) (hx : f.length < X)
    (hc : (p.spliceMountain hl n)[X]? = some c) :
    Recorded p (ctxAt p.initial p.root.column f.length
      ((p.spliceMountain hl n).extract 0 X) X) c := by
  refine ⟨actualColumn_of_splice hl hn hx hc,?_⟩
  obtain ⟨a,_,_,_,_,⟨b,start,hb,st,hist⟩,_⟩ := localCopy_with_high_rows p hl hx (fun _ _ => rfl) hc
  have hs : (f.length-p.root.column) * blockOf p.root.column f.length X = a.shift :=
    (Nat.mul_comm _ _).trans (local_block a)
  simp only [ctxAt]
  rw [hs, show X - a.shift = a.j by have := a.dest; omega]
  exact ⟨b,start,a.refs,hb,st,hist,by rw [← hb]; exact a.run⟩

open WyPto.Mountain (CandRow CandWindow MarkerGen cand_window marker_current_eq sourceParent_eq_weak)
open OmegaY.Expansion (BucketMem CellAt weakParent referenceAt ActualRootInterval)

theorem Recorded.window (h : Recorded p ctx c)
    (hn : nodeAt ctx.source ctx.x C = some (m,x))
    (hs : StableEdge p m) (hm : BucketMem p.marked ctx.x m)
    {g : Nat} (hg : MarkerGen p m g) {q : Ref} (hw : weakParent p.reduced m = .ok (some q)) :
    ∃ start refs i, ∃ a : ActualRootInterval p start ctx.result refs i (stored C),
      a.reference.column = ctx.boundary ∧
      p.boundaries.mapM (Expansion.below ctx.result ctx.boundary) = .ok refs ∧
      CandWindow ctx.result ctx.boundary (fun r => r ∈ c.toList.map Cell.row)
        (stored C) a.target.row g ∧
      CandWindow ctx.result ctx.boundary
        (fun r => (official r,q.column + ctx.width * ctx.block + 1) ∈ labels c ∨ r = stored C)
        (stored C) a.target.row g := by
  obtain ⟨block,start,refs,hwid,st,hist,hrun⟩ := h.history
  have hu : ctx.x < p.reduced.size := by have := h.upper; rw [p.reduced_size_eq]; omega
  obtain ⟨d,_,_,_⟩ := st.column_data h.last hu
  have hd : p.reduced[ctx.x]? = some d.sources :=
    (st.base_ambient ctx.x hu).symm.trans d.source_column
  rw [h.source] at hn
  obtain ⟨hmem,hrow⟩ := RowLaw.nodeAt_spec hn
  have hmx : m.column = ctx.x := (RowLaw.realNodes_column hmem).1
  obtain ⟨b,k,hb,hk,hidx⟩ := mem_realNodes_iff.mp hmem
  have hx : CellAt p.initial m x := by
    change m = _ at hidx
    rw [hidx]
    exact ⟨b,hb,hk⟩
  obtain ⟨y,hy,he⟩ := hs.same_row h.last hx
  have hyC : y.row = stored C := by
    rw [he,← show official x.row = C from hrow,
      Classification.stored_official (realNodes_row_one_le p.initial_valid hmem)]
  obtain ⟨i,⟨a⟩⟩ := st.actual_marker_root_interval h.last hm (cellAt_ok_iff.mpr hy)
    (by rw [hyC]; exact Total.stored_pos _)
  rw [hyC] at a
  have hκ := a.ambient_query
  conv at hκ => lhs; rw [← hyC]
  have hwnd := cand_window p h.last st hist hu d hg hmx hy hκ
  have hbdy : ctx.boundary = p.root.column + block * (p.reduced.size-1-p.root.column) := by
    rw [Context.boundary,h.run.rootc,hwid]
  rw [← hbdy, hyC] at hwnd
  refine ⟨start,refs,i,a,?_,?_,?_,?_⟩
  · rw [a.reference_column,hbdy,st.start_size]; omega
  · rw [show ctx.boundary = start.size - 1 by rw [hbdy, st.start_size]; omega,
      show Expansion.below ctx.result (start.size-1) = Expansion.below start (start.size-1) from
        funext (st.start_preserved.below (by rw [st.start_size]; omega))]
    exact st.reference_map
  · have heq : (fun r => r ∈ c.toList.map Cell.row) = CandRow d := by
      funext r
      exact propext ((Expansion.finish_rows_mem_iff
        (d.copyColumn_eq_finish.symm.trans hrun) r).trans List.mem_map)
    rw [heq]
    exact hwnd
  have hc := marker_current_eq d hd hm hy
  have hp := sourceParent_eq_weak d hd hm hw
  have ht := (d.marker_data m hm).reference
  rw [hc] at ht
  have htarget := Except.ok.inj (ht.symm.trans hκ)
  intro col j u v hcol hju hjv huv hlo hhi
  obtain ⟨hinter,htop⟩ := hwnd col j u v hcol hju hjv huv hlo hhi
  have forward : ∀ r, stored C ≤ r → r ≤ a.target.row → CandRow d r →
      (official r,q.column + ctx.width * ctx.block + 1) ∈ labels c ∨ r = stored C := by
    intro r hr hr' hrmem
    rcases hr.eq_or_lt with heq | hlt
    · exact .inr heq.symm
    obtain ⟨z,hz,rfl⟩ := hrmem
    obtain ⟨_,j,hj⟩ := WyPto.Mountain.cand_gap_leftBelow d hm hz
      (by rw [hc,hyC]; exact hlt) (by rw [htarget]; exact hr')
    obtain ⟨t,w,hwt,hwr,hwl⟩ := Expansion.finish_candidate_read
      (d.copyColumn_eq_finish.symm.trans hrun) hz
    have hlabel := h.label hwt (by rw [← hwr]; exact (JumpLaw.one_le_stored _).trans hr)
    left
    simpa [cellLabel,RL,parentNumber,← hwr,← hwl,hj,hp,hwid] using hlabel
  refine ⟨?_,forward v.row (hlo.trans huv.le) hhi htop⟩
  intro r hr hr'
  rw [← hinter r hr hr']
  refine ⟨?_,forward r (hlo.trans hr) (hr'.le.trans hhi)⟩
  rintro (hl | rfl)
  · obtain ⟨w,hw',hw''⟩ := List.mem_map.mp hl
    have hwe : w.row = r := by
      have h' : official w.row = official r := congrArg Prod.fst hw''
      obtain ⟨idx,hidx⟩ := List.mem_iff_getElem?.mp hw'
      rw [List.getElem?_tail,Array.getElem?_toList] at hidx
      obtain ⟨_,A,hb',hb''⟩ := h.built
      have hmem' : (⟨ctx.result.size,idx+1⟩,w) ∈ realNodes A ctx.result.size :=
        mem_realNodes_iff.mpr ⟨c,idx,hb'',hidx,rfl⟩
      exact JumpLaw.official_inj_of_one_le
        (realNodes_row_one_le (build_valid_of_success hb') hmem')
        ((JumpLaw.one_le_stored _).trans (hlo.trans hr)) h'
    apply List.mem_map.mp
    rw [← Expansion.finish_rows_mem_iff (d.copyColumn_eq_finish.symm.trans hrun)]
    exact List.mem_map.mpr ⟨w,List.mem_of_mem_tail hw',hwe⟩
  · exact (hinter _ hr hr').mpr (by rw [le_antisymm hlo hr]; simp)

end WyPto.Cmp
#print axioms WyPto.Cmp.Recorded.window
