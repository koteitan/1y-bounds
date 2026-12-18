import WyPto.Transfer.CleanCost

/-!
# Necessary excess bounds for actual weak rows
-/

namespace WyPto.Cmp
open OmegaY OmegaY.Canonical OmegaY.Official OmegaY.Official.Recon
open WyPto.Mountain (exc CandWindow col_bracket)
open OmegaY.Expansion (Preparation ActualRootInterval)

variable {f : List Nat} {l d i g : Nat} {p : Preparation f l} {ctx : Context}
  {C T : Row} {start : Mountain} {refs : List Ref} {P : Row → Prop}
  {it : Item} {z : Label} {c : Column} {m : Ref} {x : Cell}

theorem cost_of_window (h : WeakContext p ctx)
    (a : ActualRootInterval p start ctx.result refs i (stored C))
    (ha : a.reference.column = ctx.boundary)
    (hw : CandWindow ctx.result ctx.boundary P (stored C) a.target.row g)
    (hC : ∃ q ∈ realNodes ctx.result ctx.boundary, official q.2.row = C)
    (hlo : C < T) (hhi : stored T ≤ a.target.row) (he : P (stored T)) :
    Cost ctx T g := by
  obtain ⟨q,hq,hqC⟩ := hC
  have heq : q.2.row = stored C := by
    rw [← hqC, Classification.stored_official (realNodes_row_one_le h.valid hq)]
  obtain ⟨b,k,hb,hk,_⟩ := mem_realNodes_iff.mp hq
  obtain ⟨b',hb',hi⟩ := cellAt_ok_iff.mp a.target_ambient_read
  rw [ha] at hb'
  cases Option.some.inj (hb'.symm.trans hb)
  have cv := WyPto.Mountain.ColumnCopyData.column_valid_of h.valid hb
  have hlt := stored_strictMono hlo
  have hklt : k+1 < a.reference.index := by
    by_contra! hle
    rcases hle.eq_or_lt with h' | h'
    · rw [h'] at hi
      rw [Option.some.inj (hi.symm.trans hk),heq] at hhi
      exact (not_le.mpr hlt) hhi
    · have := cv.rows_strict _ _ _ _ hi hk h'
      rw [heq] at this
      exact (not_le.mpr hlt) (hhi.trans this.le)
  have witness : ∀ (j : Nat) (y : Cell), b[j]? = some y → stored C ≤ y.row →
      y.row ≤ stored T → exc y.row (stored T) ≤ g → Cost ctx T g := by
    intro j y hj h0 h1 h2
    cases j with
    | zero =>
      rw [Option.some.inj (hj.symm.trans cv.phantom)] at h0
      exact False.elim (not_le.mpr (Total.stored_pos C) h0)
    | succ j =>
      exact ⟨(⟨ctx.boundary,j+1⟩,y),mem_realNodes_iff.mpr ⟨b,j,hb,hj,rfl⟩,h1,h2⟩
  rcases hhi.eq_or_lt with ht | ht
  · exact witness _ _ hi a.target_lower ht.ge (by rw [ht]; simp)
  have hread : b[k+1+(a.reference.index-(k+1))]? = some a.target := by
    rw [Nat.add_sub_of_le hklt.le]; exact hi
  obtain ⟨r,u,v,hu,hv,huT,hTv,hqu,hva⟩ := col_bracket cv.rows_strict hk
    (heq.trans_lt hlt).le _ _ hread ht
  have hlo' := heq.symm.trans_le hqu
  exact witness r _ hu hlo' huT
    (((hw b r u v hb hu hv (huT.trans_lt hTv) hlo' hva).1 _ huT hTv).mp he)

theorem ActualColumn.row_mem (h : ActualColumn p ctx c) (hz : z ∈ labels c) :
    stored z.1 ∈ c.toList.map Cell.row := by
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
  obtain ⟨_,A,hb,hc⟩ := h.built
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hw
  rw [List.getElem?_tail,Array.getElem?_toList] at hi
  have hm : (⟨ctx.result.size,i+1⟩,w) ∈ realNodes A ctx.result.size :=
    mem_realNodes_iff.mpr ⟨c,i,hc,hi,rfl⟩
  exact List.mem_map.mpr ⟨w,List.mem_of_mem_tail hw,
    (Classification.stored_official (realNodes_row_one_le (build_valid_of_success hb) hm)).symm⟩

theorem CopySite.clean_cost_bound (h : CopySite p ctx c) (hstart : CleanStart p ctx)
    (hit : Reach ctx (official p.lastTop.row) d it) (he : it.clean = some C)
    (hn : nodeAt ctx.source ctx.x C = some (m,x)) (hg : WyPto.Mountain.MarkerGen p m g)
    (hz : z ∈ labels c) (hi : region d it z = true) (hlt : C < z.1) :
    Cost ctx z.1 g := by
  obtain ⟨m',x',hn',hs,hm⟩ := h.clean hit he
  cases Option.some.inj (hn'.symm.trans hn)
  obtain ⟨m',x',q,hn',hw,_⟩ := h.clean_parent hit he
  cases Option.some.inj (hn'.symm.trans hn)
  obtain ⟨_,_,_,a,ha,hmap,hwin,_⟩ := h.window hn hs hm hg hw
  have hhi := ((h.clean_band hstart hit he hn hg).1 _ hi).2 _
    ⟨_,hmap,a.ambient_query⟩
  have hC : ∃ u ∈ realNodes ctx.result ctx.boundary, official u.2.row = C := by
    obtain ⟨r,y,ht,hy⟩ := (h.info hit).cleanTop _ he
    obtain ⟨hu,hin,_⟩ := RowLaw.topIn_spec ht
    rw [← hy]
    exact h.root_rows hu (reach_lt hit _ hin)
  exact cost_of_window h.toWeakContext a ha hwin hC hlt hhi (h.row_mem hz)

end WyPto.Cmp
#print axioms WyPto.Cmp.CopySite.clean_cost_bound
