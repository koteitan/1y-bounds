import WyPto.Transfer.Expanded
import OmegaY.Expansion.ActualHighRows

/-!
# Reading a bumped expansion from the undisturbed frame

At column q of an expansion agreeing with the frame strictly before q,
all earlier reads can be made in the frame. The source may be in any
block, including a temporary last column kept by the next block.
-/

namespace WyPto.Chain

open OmegaY OmegaY.Canonical OmegaY.Expansion WyPto.Cmp
open OmegaY.Expansion.Dynamics (Expr next next_run)

variable {f : List Nat} {l m q : Nat} {A : Mountain} {c : Column}

/-- A single copy run, using exactly the prefix of A at q. -/
structure LocalCopy (p : Preparation f l) (A : Mountain) (q : Nat) (c : Column) where
  j : Nat
  shift : Nat
  refs : List Ref
  src : Column
  right : p.root.column < j
  upper : j ≤ f.length
  dest : j + shift = q
  block : ∃ i, 0 < i ∧ shift = i * (f.length - p.root.column)
  source : A[j]? = some src
  selected : p.boundaries.mapM (below A (p.root.column + shift)) = .ok refs
  run : copyColumn (A.extract 0 q) p.marked refs j shift p.root.column = .ok c
  codes : parents c = copiedParents A A p.root shift j refs src

theorem locateBlock {r x : Nat} (hr : r < x) (hx : x < q)
    (hq : q < x + m * (x - r)) :
    ∃ b j, b+1 ≤ m ∧ r < j ∧ j ≤ x ∧ j + (b+1) * (x-r) = q := by
  induction m with
  | zero => simp at hq; omega
  | succ m ih =>
    by_cases h : q < x + m * (x-r)
    · obtain ⟨b, j, hb, hj⟩ := ih h
      exact ⟨b, j, by omega, hj⟩
    by_cases he : q = x + m * (x-r)
    · cases m with
      | zero => simp at he; omega
      | succ m => exact ⟨m, x, by omega, hr, le_rfl, he.symm⟩
    rw [Nat.succ_mul] at hq
    refine ⟨m, q - (m+1)*(x-r), le_rfl, ?_⟩
    rw [Nat.succ_mul]
    omega

theorem preserved_until (p : Preparation f l) (hl : 1 < l) {i : Nat} (hi : i ≤ m) :
    PreservesColumns (p.physicalBlock hl i) (p.physicalBlock hl m) := by
  induction m, hi using Nat.le_induction with
  | base => exact fun _ _ => rfl
  | succ m _ ih =>
    obtain ⟨_, _, _, st, _⟩ := p.physicalBlock_step_history hl m
    exact ih.trans st.start_preserved

theorem localCopy_with_high_rows (p : Preparation f l) (hl : 1 < l) (hq : f.length < q)
    (hpre : ∀ i, i < q → A[i]? = (p.spliceMountain hl m)[i]?)
    (hc : (p.spliceMountain hl m)[q]? = some c) :
    ∃ d : LocalCopy p A q c,
      Nonempty (ColumnCopyData (A.extract 0 q) p.marked d.refs d.j d.shift p.root.column) ∧
      (∀ i, i < d.j → A[i]? = p.reduced[i]?) ∧ p.reduced[d.j]? = some d.src ∧
      RootRowsInColumn p A (p.root.column + d.shift) ∧
      (∃ block start, d.shift = block * (p.reduced.size - 1 - p.root.column) ∧
        DynamicBlockState p block start d.refs d.j (A.extract 0 q) ∧
        CopyRunHistory p block start d.refs d.j (A.extract 0 q)) ∧
      ∀ row, p.lastTop.row ≤ row →
        (row ∈ c.toList.map Cell.row ↔ row ∈ d.src.toList.map Cell.row) := by
  have hbound := (Array.getElem?_eq_some_iff.mp hc).1
  have hsize := hbound
  rw [p.spliceMountain_size, Splice.blockWidth] at hsize
  obtain ⟨b, j, hb, hj, hu, he⟩ := locateBlock p.root_before_last hq hsize
  obtain ⟨refs, _, hm, st, hist⟩ := p.physicalBlock_step_history hl b
  obtain ⟨before, col, d, run, pres, src, hno, hpow, hlow, href, read⟩ :=
    st.prior_column_data hist hl hj (by rw [p.reduced_size_eq]; omega)
  have H : ParentScan.Inputs (r := p.root) d p.reduced :=
    ⟨weakLocal_of_ordered p.reduced_valid.toOrdered p.reduced_valid.left_sources,
      p.root_valid, p.markers_built, hj, src, hno, hpow, hlow⟩
  have codes := ParentScan.copyColumn_parents d H run
  rw [← p.reduced_block_width] at he
  have hassoc : ∀ i, i ≤ q →
      (p.spliceMountain hl m)[i]? = (p.physicalBlock hl (b+1))[i]? := by
    intro i hi
    have hi' : i < (p.physicalBlock hl (b+1)).size := by rw [st.size_eq]; have := p.reduced_size_eq; omega
    exact ((PreservesColumns.pop_prefix (p.physicalBlock hl m)) i (by
      change i < (p.spliceMountain hl m).size; omega)).symm.trans
        (preserved_until p hl hb i hi')
  have ha : ∀ i, i < q → A[i]? = (p.physicalBlock hl (b+1))[i]? :=
    fun i hi => (hpre i hi).trans (hassoc i hi.le)
  have hs : PreservesColumns (p.physicalBlock hl b) A := by
    intro i hi
    have := st.start_size
    exact (ha i (by omega)).trans (st.start_preserved i hi)
  have hr := st.base_preserved.trans hs
  have hd : before.size = q := d.destination.symm.trans he
  have hba : PreservesColumns before A := by
    intro i hi
    exact (ha i (by omega)).trans (((PreservesColumns.push before col).trans pres) i hi)
  have hbefore : A.extract 0 q = before := by
    have ht := extract_eq_of_getElem? (A := A) (B := before) (n := q)
      (by have := hba.size_le; omega) hd.ge (fun i hi => hba i (by omega))
    simpa [← hd] using ht
  have hcol : c = col := by
    rw [he] at read
    exact Option.some.inj (hc.symm.trans ((hassoc q le_rfl).trans read))
  subst col
  refine ⟨⟨j, _, refs, d.sources, hj, hu, he, ⟨b+1, by omega, by rw [p.reduced_block_width]⟩,
    hr.column_read src, ?_, by rw [hbefore]; exact run, ?_⟩, ?_⟩
  · have hlast : (p.physicalBlock hl b).size - 1 =
        p.root.column + (b+1) * (p.reduced.size-1-p.root.column) := by
      rw [st.start_size]; omega
    rw [← hlast, show below A ((p.physicalBlock hl b).size-1) =
      below (p.physicalBlock hl b) ((p.physicalBlock hl b).size-1) from
        funext (hs.below (by rw [st.start_size]; omega))]
    exact hm
  · rw [codes]
    unfold copiedParents
    rw [gapCount_congr (A := A) (B := p.reduced) (q := j)
      (fun i hi => hr i (by rw [p.reduced_size_eq]; omega))]
    have heq : ∀ row, referenceAt before refs row = referenceAt A refs row := by
      intro row
      rw [href, st.referenceAt_preserved, hs.referenceAt (RootRowsInColumn.references_valid st.boundary_rows hm)]
    rw [gapCount_target_congr (q := j)
      (w := (b+1) * (p.reduced.size-1-p.root.column)) (fun i hi => (hba i (by omega)).symm) heq]

  · refine ⟨?_, fun i hi => hr i (by dsimp only at hi; rw [p.reduced_size_eq]; omega), src, ?_, ?_, ?_⟩
    · dsimp only
      rw [hbefore]
      exact ⟨d⟩
    · have hbdy : RootRowsInColumn p A ((p.physicalBlock hl b).size - 1) := RootRowsInColumn.preserve st.boundary_rows hs
      rw [show (p.physicalBlock hl b).size - 1 =
        p.root.column + (b+1) * (p.reduced.size-1-p.root.column) by
        rw [st.start_size]; omega] at hbdy
      exact @hbdy
    · obtain ⟨U, v, state, _, hp⟩ := hist j hj (by rw [p.reduced_size_eq]; omega)
      have hU : U.size = q := state.size_eq.trans he
      have heU : A.extract 0 q = U := by
        have hE := extract_eq_of_getElem? (A := A) (B := U) (n := q)
          (by have := hba.size_le; omega) hU.ge (fun i hi =>
            (ha i hi).trans (((PreservesColumns.push U v).trans hp) i (by omega)))
        simpa [← hU] using hE
      dsimp only
      rw [heU]
      refine ⟨b+1,_,rfl,state,?_⟩
      intro i hi hij
      obtain ⟨V, z, sv, runV, hpV⟩ := hist i hi (by rw [p.reduced_size_eq]; omega)
      refine ⟨V,z,sv,runV,?_⟩
      intro k hk
      have hku : k < U.size := by
        rw [Array.size_push, sv.size_eq] at hk
        rw [state.size_eq]
        omega
      exact (((PreservesColumns.push U v).trans hp) k hku).symm.trans (hpV k hk)
    · obtain ⟨t, ht, hrows⟩ := st.copied_column_high_rows hist hl hj
        (by rw [p.reduced_size_eq]; omega) src
      cases Option.some.inj (ht.symm.trans read)
      exact hrows

theorem localCopy_with_data (p : Preparation f l) (hl : 1 < l) (hq : f.length < q)
    (hpre : ∀ i, i < q → A[i]? = (p.spliceMountain hl m)[i]?)
    (hc : (p.spliceMountain hl m)[q]? = some c) :
    ∃ d : LocalCopy p A q c,
      Nonempty (ColumnCopyData (A.extract 0 q) p.marked d.refs d.j d.shift p.root.column) := by
  obtain ⟨d, hd, _⟩ := localCopy_with_high_rows p hl hq hpre hc
  exact ⟨d, hd⟩

theorem localCopy_of_splice (p : Preparation f l) (hl : 1 < l) (hq : f.length < q)
    (hpre : ∀ i, i < q → A[i]? = (p.spliceMountain hl m)[i]?)
    (hc : (p.spliceMountain hl m)[q]? = some c) :
    Nonempty (LocalCopy p A q c) := by
  obtain ⟨d, _⟩ := localCopy_with_data p hl hq hpre hc
  exact ⟨d⟩

theorem align_shifts {r x s s' j j' : Nat}
    (h : r < j) (hx : j ≤ x) (h' : r < j') (hx' : j' ≤ x) (he : j+s = j'+s')
    (hs : ∃ i, 0 < i ∧ s = i*(x-r)) (hs' : ∃ i, 0 < i ∧ s' = i*(x-r)) :
    s = s' := by
  obtain ⟨i, _, hi⟩ := hs
  obtain ⟨i', _, hi'⟩ := hs'
  rcases lt_trichotomy i i' with hlt | hlt | hlt
  · have := Nat.mul_le_mul_right (x-r) (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at this
    omega
  · rw [hi, hi', hlt]
  · have := Nat.mul_le_mul_right (x-r) (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at this
    omega

/-- A column read is independent of which history supplied its data. -/
theorem LocalCopy.unique {p : Preparation f l} {c' : Column}
    (d : LocalCopy p A q c) (d' : LocalCopy p A q c') : c = c' := by
  have he := align_shifts d.right d.upper d'.right d'.upper
    (d.dest.trans d'.dest.symm) d.block d'.block
  have hj : d.j = d'.j := by have := d.dest; have := d'.dest; omega
  have hm := d.selected
  rw [he, d'.selected] at hm
  have hrun := d.run
  rw [he, hj, ← Except.ok.inj hm, d'.run] at hrun
  exact (Except.ok.inj hrun).symm

theorem localCopy_of_next {v : Expr} (hv : v.val = f ++ [l]) (hl : 1 < l)
    (p : Preparation f l) (hm : 0 < m) (hq : f.length < q) {E : Mountain}
    (he : build (next v m).val = .ok E)
    (hpre : ∀ i, i < q → A[i]? = E[i]?) (hc : E[q]? = some c) :
    Nonempty (LocalCopy p A q c) := by
  obtain ⟨out, M, hD, hrun, _, hbuild, _⟩ := expand_total_canonical v.property m
  have ho : out = (next v m).val := Except.ok.inj (hrun.symm.trans (next_run v m))
  rw [ho, he] at hbuild
  rw [hv, p.expandDiagram_eq_spliceMountain hl hm] at hD
  have hE : E = p.spliceMountain hl m := (Except.ok.inj hbuild).trans (Except.ok.inj hD).symm
  subst E
  exact localCopy_of_splice p hl hq hpre hc

theorem prefix_columns {s t : List Nat} {E : Mountain} (hs : build s = .ok A)
    (ht : build t = .ok E) (hq : q < s.length) (h : s.take q = t.take q) :
    ∀ j, j < q → A[j]? = E[j]? := by
  intro j hj
  apply build_common_prefix (front := s.take q) (leftTail := s.drop q) (rightTail := t.drop q)
  · rwa [List.take_append_drop]
  · rwa [h, List.take_append_drop]
  · simpa only [List.length_take, min_eq_left hq.le] using hj

theorem localCopy_of_bump {a : Expr} {y : Nat} {hy : 1 ≤ y} {ha : y < a.val.length}
    (p : Preparation (a.val.take y) (a.val[y] + 1)) (hm : 0 < m)
    (hyq : y < q) (hq : q < a.val.length) {E : Mountain}
    (hA : build a.val = .ok A) (he : build (next (bumpAt a y hy ha) m).val = .ok E)
    (hpre : a.val.take q = (next (bumpAt a y hy ha) m).val.take q) (hc : E[q]? = some c) :
    Nonempty (LocalCopy p A q c) := by
  have hpos := OmegaY.Official.Reconstruction.legal_pos a.property _ (List.getElem_mem ha)
  exact localCopy_of_next rfl (by omega) p hm
    (by rw [List.length_take, min_eq_left ha.le]; exact hyq)
    he (prefix_columns hA he hq hpre) hc

end WyPto.Chain

#print axioms WyPto.Chain.LocalCopy.unique
#print axioms WyPto.Chain.localCopy_of_bump
