import WyPto.Transfer.FrameCuts

/-!
# The root of an incremented prefix in the original mountain

The root column is the destination of the first equality search in
the column where the prefix ends. This description only reads up to
that column, even when the prefix is part of a much larger mountain.
-/

namespace WyPto.Chain

open OmegaY OmegaY.Canonical OmegaY.Expansion OmegaY.Geometry WyPto.Mountain
open OmegaY.Expansion.Dynamics (Expr)

variable {A B : Mountain} {k j : Nat} {u v : (Frame.ofMountain A).Node}

structure FirstTie (A : Mountain) (u : (Frame.ofMountain A).Node) (k : Nat) : Prop where
  real : Frame.Real u
  lands : Lands A u k
  below : ∀ v : (Frame.ofMountain A).Node, v.1.val = u.1.val → Frame.Real v →
    v.2.val < u.2.val → NoEqAt A v

theorem FirstTie.unique (hu : FirstTie A u k) (hv : FirstTie A v j)
    (hc : u.1.val = v.1.val) : u = v ∧ k = j := by
  obtain ⟨r, c, hf, hrc, heq, rfl⟩ := hu.lands
  obtain ⟨r', c', hf', hrc', heq', rfl⟩ := hv.lands
  rcases lt_trichotomy u.2.val v.2.val with h | h | h
  · exact False.elim (hv.below u hc hu.real h r c hf hrc heq)
  · have he : u = v := Executable.ref_injective _ (congrArg₂ Ref.mk hc h)
    subst v
    rw [hf] at hf'
    exact ⟨rfl, congrArg Ref.column (Except.ok.inj hf')⟩
  · exact False.elim (hu.below v hc.symm hv.real h r' c' hf' hrc' heq')

theorem FirstTie.preserve (hu : FirstTie A u k) (hA : (Frame.ofMountain A).Ordered)
    (h : PreservesColumns A B) : FirstTie B (h.mapNode u) k := by
  refine ⟨h.mapNode_real hu.real, h.lands hu.lands, ?_⟩
  intro w hw hreal hi
  rw [h.mapNode_column] at hw
  rw [h.mapNode_index] at hi
  have hc : (Frame.ref w).column < A.size := hw.trans_lt u.1.isLt
  have hread := (h.cellAt hc).symm.trans (cellAt_frame_node B w)
  obtain ⟨v, hv, _⟩ := Canonical.frame_node_of_cellAt hread
  have he : h.mapNode v = w := Executable.ref_injective _ ((h.mapNode_ref v).trans hv)
  have hc' : v.1.val = w.1.val := congrArg Ref.column hv
  have hi' : v.2.val = w.2.val := congrArg Ref.index hv
  rw [← he]
  exact h.noEqAt hA (hu.below v (hc'.trans hw) (by unfold Frame.Real; rw [hi']; exact hreal)
    (hi'.trans_lt hi))

theorem index_lt_iff_height_lt (hA : (Frame.ofMountain A).Ordered)
    (hc : u.1.val = v.1.val) :
    u.2.val < v.2.val ↔ (Frame.ofMountain A).height u < (Frame.ofMountain A).height v :=
  (cellAt_row_lt_iff hA (cellAt_ok_iff.mp (cellAt_frame_node A u))
    (cellAt_ok_iff.mp (cellAt_frame_node A v)) hc).symm

theorem firstTie_reduced {f : List Nat} {l : Nat} (t : Preparation f l) (hl : 1 < l) :
    ∃ u : (Frame.ofMountain t.reduced).Node,
      u.1.val = f.length ∧ FirstTie t.reduced u t.root.column ∧
      Row.B ((Frame.ofMountain t.reduced).height u) t.rootCell.row = t.lastTop.row ∧
      findParentAux t.reduced ((Frame.ofMountain t.reduced).value u + 1)
        u.1.val (Frame.ref u) = .ok t.root := by
  obtain ⟨xs, i, hxs, hi, hpat⟩ := source_eqPattern t hl
  obtain ⟨c, hc, hf, hr, hv, hB⟩ := hpat.2
  have hc' : cellAt t.reduced ⟨f.length,i⟩ = .ok c := cellAt_ok_iff.mpr ⟨xs, hxs, hc⟩
  obtain ⟨u, hu, hcell⟩ := Canonical.frame_node_of_cellAt hc'
  have hx : u.1.val = f.length := congrArg Ref.column hu
  have he : u.2.val = i := congrArg Ref.index hu
  refine ⟨u, hx, ?_, by rw [Frame.height, hcell]; exact hB,
    by rw [Frame.value, hcell, hu, hx]; exact hf⟩
  refine ⟨by unfold Frame.Real; omega, ⟨t.root, t.rootCell, ?_, hr, ?_, rfl⟩, ?_⟩
  · rw [Frame.value, hcell, hu, hx]; exact hf
  · rw [Frame.value, hcell]; exact hv
  intro v hcol hvreal hvi
  have hy := hcol.trans hx
  have href : Frame.ref v = ⟨f.length,v.2.val⟩ := congrArg₂ Ref.mk hy rfl
  obtain ⟨ys, hys, hvc⟩ := cellAt_ok_iff.mp (cellAt_frame_node t.reduced v)
  rw [href] at hys
  change t.reduced[f.length]? = some ys at hys
  obtain rfl := Option.some.inj (hys.symm.trans hxs)
  intro r x hfind hread
  rw [href, hy] at hfind
  exact hpat.1 v.2.val _ hvreal (hvi.trans_eq he) hvc r x hfind hread

theorem firstTie_bump {a : Expr} {y : Nat} {hy : y < a.val.length}
    (t : Preparation (a.val.take y) (a.val[y]+1))
    (hA : build a.val = .ok A) (h : ∀ j, j ≤ y → A[j]? = B[j]?) :
    ∃ u : (Frame.ofMountain B).Node, u.1.val = y ∧ FirstTie B u t.root.column ∧
      Row.B ((Frame.ofMountain B).height u) t.rootCell.row = t.lastTop.row ∧
      findParentAux B ((Frame.ofMountain B).value u + 1)
        u.1.val (Frame.ref u) = .ok t.root := by
  have hpos := OmegaY.Official.Reconstruction.legal_pos a.property _ (List.getElem_mem hy)
  obtain ⟨u, hu, ht, hB, hf⟩ := firstTie_reduced t (by omega)
  have hs : (a.val.take y).length = y := by rw [List.length_take, min_eq_left hy.le]
  have hp : PreservesColumns t.reduced B := by
    intro i hi
    rw [t.reduced_size_eq, hs] at hi
    rw [← h i (by omega)]
    have hb := t.reduced_build
    rw [Nat.add_sub_cancel, ← List.take_succ_eq_append_getElem hy] at hb
    apply build_common_prefix (front := a.val.take (y+1)) (leftTail := a.val.drop (y+1))
      (rightTail := [])
    · rwa [List.take_append_drop]
    · rwa [List.append_nil]
    · rwa [List.length_take, min_eq_left (show y+1 ≤ a.val.length from hy)]
  refine ⟨hp.mapNode u, (hp.mapNode_column u).trans (hu.trans hs),
    ht.preserve t.reduced_valid.toOrdered hp, by rw [hp.mapNode_height, hB], ?_⟩
  have hx : (Frame.ref u).column < t.reduced.size := u.1.isLt
  rw [Frame.value, hp.mapNode_cell, hp.mapNode_column, hp.mapNode_ref]
  exact (findParentAux_eq_of_left_columns (cellAt_eq_of_column_eq (hp _ hx))
    (fun i hi => hp i (hi.trans hx)) _ _).trans hf

end WyPto.Chain

#print axioms WyPto.Chain.firstTie_bump
