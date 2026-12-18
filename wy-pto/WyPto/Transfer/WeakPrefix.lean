import WyPto.Transfer.Local

/-!
# Realising a partial weak execution inside a canonical expansion

A column of a partially executed block can become the last column removed
by the final pop. Taking more blocks keeps this column. Determinism then
identifies the entire partial execution with a canonical prefix.
-/

namespace WyPto.Cmp

open OmegaY OmegaY.Canonical OmegaY.Expansion WyPto.Chain
open OmegaY.Expansion.Dynamics (Expr)
open OmegaY.Official (official blockColumns)

variable {M Mr R S : Mountain} {marked : Array (List Ref)}
    {bs : List Row} {cr x0 : Nat}

/-- Two runs with the same input agree up to the end of the shorter one. -/
theorem WCols.prefix (hR : WCols Mr marked bs cr x0 R)
    (hS : WCols Mr marked bs cr x0 S) (hle : R.size ≤ S.size) :
    PreservesColumns R S := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hl : i ≤ x0
    · exact getElem?_of_extract_eq (hS.2.1.trans hR.2.1.symm) (by omega) hS.1 hR.1
    have he : S.extract 0 i = R.extract 0 i :=
      extract_eq_of_getElem? (by omega) hi.le (fun j hj => ih j hj (hj.trans hi))
    obtain ⟨a, ha, hca⟩ := hR.2.2 i hi (by omega)
    obtain ⟨b, hb, hcb⟩ := hS.2.2 i (hi.trans_le hle) (by omega)
    rw [he, ha] at hb
    rw [he, ← Except.ok.inj hb, hca] at hcb
    rw [Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem (hi.trans_le hle)]
    exact congrArg some (Except.ok.inj hcb).symm

variable {v : Expr} {col rc : Column} {t : Cell} {root : Ref}
    {f : List Nat} {l : Nat}

/-- Keep the temporary last column as part of a longer, finished weak diagram. -/
theorem WCols.realise (hM : build v.val = .ok M)
    (hcol : M[M.size-1]? = some col) (ht : col.back? = some t) (hr : t.left = some root)
    (hrc : M[root.column]? = some rc) (hMr : build (reducedOf v.val) = .ok Mr)
    (hm : markers Mr root = .ok marked)
    (hR : WCols Mr marked (weakBoundaries t root rc) root.column (M.size-1) R)
    (hv : v.val = f ++ [l]) (hl : 1 < l) (p : Preparation f l) :
    ∃ out, build out = .ok (p.spliceMountain hl (R.size+1)) ∧
      PreservesColumns R (p.spliceMountain hl (R.size+1)) := by
  obtain ⟨out, E, hD, _, _, hb, _⟩ := expand_total_canonical v.property (R.size+1)
  obtain ⟨N, c, u, r, d, Nr, mk, S, hN, hc, hu, hr', hcr, hd, hNr, hmk, hS, hsz, hpop⟩ :=
    weak_run hD (by simp [hv]) (by simp [hv]; omega) (by omega)
  cases Except.ok.inj (hM.symm.trans hN)
  cases Option.some.inj (hcol.symm.trans hc)
  cases Option.some.inj (ht.symm.trans hu)
  cases Option.some.inj (hr.symm.trans hr')
  cases Option.some.inj (hrc.symm.trans hd)
  cases Except.ok.inj (hMr.symm.trans hNr)
  cases Except.ok.inj (hm.symm.trans hmk)
  have hlen := Nat.le_mul_of_pos_left (R.size+1) (show 0 < M.size-1-root.column by omega)
  have hpre := hR.prefix hS (by omega)
  rw [hv, p.expandDiagram_eq_spliceMountain hl (by omega)] at hD
  have he := Except.ok.inj hD
  rw [he]
  refine ⟨out, hb, ?_⟩
  rw [hpop]
  intro i hi
  exact (PreservesColumns.pop_prefix S i (by rw [Array.size_pop]; omega)).symm.trans (hpre i hi)


theorem prepare_of_top (hM : build v.val = .ok M)
    (hcol : M[M.size-1]? = some col) (ht : col.back? = some t) (hr : t.left = some root)
    (hτ : official t.row ≠ 0) (hMr : build (reducedOf v.val) = .ok Mr)
    (hm : markers Mr root = .ok marked) :
    ∃ f l, v.val = f ++ [l] ∧ 1 < l ∧
      ∃ p : Preparation f l, p.initial = M ∧ p.root = root ∧ p.lastTop = t ∧
        p.marked = marked ∧ M.size-1 = f.length := by
  have hn : v.val ≠ [] := by
    have hs := (Array.getElem?_eq_some_iff.mp hcol).1
    rw [build_size hM] at hs
    exact List.ne_nil_of_length_pos (by omega)
  obtain ⟨f, l, hv⟩ : ∃ f l, v.val = f ++ [l] :=
    ⟨_, _, (List.dropLast_append_getLast hn).symm⟩
  have hl : 1 < l := by
    have hpos := OmegaY.Official.Reconstruction.legal_pos v.property l (by simp [hv])
    by_contra h
    have he : l = 1 := by omega
    exact hτ (tau_zero_of_last_one (front := f) (by rw [← he, ← hv]; exact hM) hcol ht)
  obtain ⟨p⟩ := exists_preparation hv hl
  have hlen : M.size-1 = f.length := by simp [build_size hM, hv]
  have hi : p.initial = M := Except.ok.inj (p.initial_build.symm.trans (hv ▸ hM))
  have htop := p.initial_top
  rw [hi, ← hlen, hcol, Option.bind_some, ht] at htop
  have hroot := p.top_left
  rw [← Option.some.inj htop, hr] at hroot
  have hm' := p.markers_built
  have he : p.reduced = Mr := by
    rw [hv, reducedOf_eq (by simp), List.dropLast_concat, List.getLast_concat] at hMr
    exact Except.ok.inj (p.reduced_build.symm.trans hMr)
  rw [he, ← Option.some.inj hroot, hm] at hm'
  exact ⟨f, l, hv, hl, p, hi, (Option.some.inj hroot).symm, (Option.some.inj htop).symm,
    (Except.ok.inj hm').symm, hlen⟩

variable {p : Preparation f l} {X : Nat} {c : Column}

theorem local_block (d : LocalCopy p R X c) :
    blockOf p.root.column f.length X * (f.length-p.root.column) = d.shift := by
  obtain ⟨i, hi, he⟩ := d.block
  have hj : d.j ∈ blockColumns p.root.column f.length (i+1) i := by
    have := d.right
    have := d.upper
    rw [blockColumns, if_neg hi.ne', if_pos (by omega), List.mem_range'_1]
    omega
  have hb := blockOf_spec p.root_before_last hj
  rw [Nat.mul_comm, ← he, d.dest] at hb
  rw [hb, he]

theorem local_refs (d : LocalCopy p R X c) {refs : List Ref}
    (hr : p.boundaries.mapM (below (R.extract 0 X)
      (p.root.column + (f.length-p.root.column)*blockOf p.root.column f.length X)) = .ok refs) :
    refs = d.refs := by
  rw [Nat.mul_comm, local_block d] at hr
  have he : below (R.extract 0 X) (p.root.column+d.shift) =
      below R (p.root.column+d.shift) := by
    funext ceil
    apply below_congr
    have := d.dest
    have := d.right
    simp [Array.getElem?_extract, show p.root.column + d.shift < X by omega]
  rw [he, d.selected] at hr
  exact (Except.ok.inj hr).symm

end WyPto.Cmp

#print axioms WyPto.Cmp.WCols.realise
#print axioms WyPto.Cmp.prepare_of_top
