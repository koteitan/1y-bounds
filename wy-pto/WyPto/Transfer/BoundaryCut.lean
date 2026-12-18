import WyPto.Transfer.LowerRoot
import OmegaY.Expansion.ActualHighRootValue

/-!
# The last column at a cut exposing the root

Below the old penultimate row we project its original parent edge and
transfer the resulting path through the decrement. From that row to the
old top the frontier is the decremented penultimate cell itself.
-/

namespace WyPto.Chain

open OmegaY OmegaY.Canonical OmegaY.Expansion OmegaY.Geometry OmegaY.Geometry.Frame

variable {f : List Nat} {l : Nat} {p : Preparation f l}
  {b z : (Frame.ofMountain p.reduced).Node} {cut : Row}

private theorem front_max {F : Frame} (hF : F.Ordered) {u v : F.Node}
    (hcut : (1 : Row) ≤ cut) (hf : frontierAt hF cut hcut u.1 = u)
    (hc : v.1 = u.1) (hv : F.height v ≤ cut) : v.2.val ≤ u.2.val := by
  have hm := (frontierAt_spec hF hcut u.1).2.2.2.1
  rcases v with ⟨c,i⟩
  dsimp only at hc
  subst c
  exact (show i.val ≤ (frontierAt hF cut hcut u.1).2.val from hm i hv).trans_eq
    (congrArg (fun x : F.Node => x.2.val) hf)

private theorem before_lower_path (hl : 1 < l) (g : RootGeometry p)
    (hcut : (1 : Row) ≤ cut) (hc : cut < (Frame.ofMountain p.initial).height g.lower)
    (hz : Frame.ref z = p.root)
    (hzf : frontierAt p.reduced_valid.toOrdered cut hcut z.1 = z)
    (hb : b.1.val = f.length)
    (hbf : frontierAt p.reduced_valid.toOrdered cut hcut b.1 = b) :
    ParentPath (Frame.ofMountain p.reduced) b z := by
  let F := Frame.ofMountain p.initial
  let G := Frame.ofMountain p.reduced
  have hF := (build_normal_of_success p.initial_build).toOrdered
  have hG := p.reduced_valid.toOrdered
  have hzref := g.root_ref.trans hz.symm
  have hzc : z.1.val = p.root.column := congrArg Ref.column hz
  have hfront := frontierAt_of_same_column hG hF hcut hzf hzref
    (build_changed_last_preserves_prefix p.initial_build p.reduced_build
      (hzc.trans_lt p.root_before_last))
  have proj := build_parent_path_cut_projection p.initial_build
    ((Nat.zero_le _).trans_lt g.lower.1.isLt) g.lower_real
    (.cons g.lower_parent (.refl _)) hcut hc.le
  rw [hfront] at proj
  let d := frontierAt hF cut hcut g.lower.1
  have spec := frontierAt_spec hF hcut g.lower.1
  have hd : d.1 = g.lower.1 := spec.1
  have hdc := (congrArg Fin.val hd).trans g.lower_column
  have hdlo : F.height d ≤ cut := spec.2.2.1
  have hdlt := (index_lt_iff_height_lt hF (congrArg Fin.val hd)).mpr (hdlo.trans_lt hc)
  have hlen := p.initial_below_top_index hl d hdc ((hdlo.trans_lt hc).trans g.lower_lt_top)
  obtain ⟨up, hu⟩ : ∃ up, F.upper d = some up := by
    rw [Frame.upper, dif_pos hlen]; exact ⟨_, rfl⟩
  have hup : cut < F.height up := spec.2.2.2.2 _ hu
  have huc : up.1 = g.lower.1 := (Frame.upper_spec hu).1.trans hd
  have hule : F.height up ≤ F.height g.lower := by
    by_contra! h
    have hlt := (index_lt_iff_height_lt hF (congrArg Fin.val huc.symm)).mpr h
    have := (Frame.upper_spec hu).2
    omega
  have belowD : below p.initial f.length (F.height up) = .ok (Frame.ref d) := by
    have hcol : p.initial[d.1.val]? = some p.initial[d.1.val] := Array.getElem?_eq_getElem d.1.isLt
    have hread : p.initial[d.1.val][d.2.val]? = some (F.cell d) := Array.getElem?_eq_getElem d.2.isLt
    have hnext : p.initial[d.1.val][d.2.val+1]? = some (F.cell up) := by
      obtain ⟨ns, hns, h⟩ := cellAt_ok_iff.mp (cellAt_frame_node p.initial up)
      have he : ns = p.initial[d.1.val] := Option.some.inj (hns.symm.trans
        (by simpa only [Frame.ref, (Frame.upper_spec hu).1] using hcol))
      simpa only [he, Frame.ref, (Frame.upper_spec hu).2] using h
    rw [← hdc]
    exact below_eq_of_adjacent p.initial_valid hcol hread hnext (hdlo.trans_lt hup) le_rfl
  obtain ⟨hsel, hread, raw⟩ := p.decrement_projected_path hl g hdc
    ((congrArg Ref.column g.root_ref).trans_lt p.root_before_last)
    belowD (hdlo.trans_lt hup) hule proj
  have hbi : b.2.val ≤ d.2.val := by
    obtain ⟨ns, hns, hcell⟩ := cellAt_ok_iff.mp (cellAt_frame_node p.reduced b)
    have hbrow : G.height b ≤ cut := by
      simpa only [hbf] using (frontierAt_spec hG hcut b.1).2.2.1
    have he : p.reduced.size - 1 = (Frame.ref b).column := by rw [p.reduced_size_eq]; exact hb.symm
    rw [he] at hsel
    exact below_max_index hns hsel hcell (hbrow.trans_lt hup)
  obtain ⟨d', hd', hdcell⟩ := Canonical.frame_node_of_cellAt hread
  have hdc' : d'.1.val = b.1.val := (congrArg Ref.column hd').trans (hdc.trans hb.symm)
  have hdi : d'.2.val = d.2.val := congrArg Ref.index hd'
  have hdi' := front_max hG hcut hbf (Fin.ext hdc') (by
    rw [Frame.height, hdcell]; exact hdlo)
  have he : Frame.ref b = Frame.ref d := congrArg₂ Ref.mk (hb.trans hdc.symm) (by omega)
  have hbr : Real b := hbf ▸ (frontierAt_spec hG hcut b.1).2.1
  exact raw.toParentPath hG (bound := p.reduced.size)
    (fun _ _ hr => (build_normal_of_success p.reduced_build).rawParent_eq_P hr)
    he (hz.trans g.root_ref.symm) hbr b.1.isLt

private theorem lower_front_value (hl : 1 < l) (g : RootGeometry p)
    (hcut : (1 : Row) ≤ cut) (hc : (Frame.ofMountain p.initial).height g.lower ≤ cut)
    (ht : cut < p.lastTop.row)
    (hb : b.1.val = f.length)
    (hbf : frontierAt p.reduced_valid.toOrdered cut hcut b.1 = b) :
    (Frame.ofMountain p.reduced).value b = p.rootCell.value := by
  obtain ⟨m, hm, hmcell, _⟩ := p.reduced_exact_root_suffix hl g
  have hmc : m.1.val = f.length := (congrArg Ref.column hm).trans g.lower_column
  have hmi : m.2.val = g.lower.2.val := congrArg Ref.index hm
  have hle := front_max p.reduced_valid.toOrdered hcut hbf (Fin.ext (hmc.trans hb.symm)) (by
    rw [Frame.height, hmcell]; exact hc)
  obtain ⟨old, nodes, top, qc, q, ho, hn, htop, hleft, _, hpat⟩ :=
    eqPattern_of_build p.initial_build p.reduced_build hl
  obtain ⟨old', nodes', top', ho', hn', ht', hmax⟩ :=
    above_of_build p.initial_build p.reduced_build hl
  obtain rfl := Option.some.inj (ho.symm.trans ho')
  obtain rfl := Option.some.inj (hn.symm.trans hn')
  obtain rfl := Option.some.inj (htop.symm.trans ht')
  have het : p.lastTop = top := by
    have h := p.initial_top
    rw [ho] at h
    exact Option.some.inj (h.symm.trans (by simpa using htop))
  have heq : q = p.root := by
    have h := p.top_left
    rw [het, hleft] at h
    exact Option.some.inj h
  obtain ⟨c, hi, _, hqc, hv, _⟩ := hpat.2
  rw [heq] at hqc
  have hec := Except.ok.inj (hqc.symm.trans p.restored_root)
  have hsize : old.size = g.topNode.2.val + 1 := by
    refine Eq.trans ?_ g.top_last.symm
    have hcol : p.initial[g.topNode.1.val]? = some old := by rw [g.top_column]; exact ho
    exact (congrArg Array.size (Array.getElem?_eq_some_iff.mp hcol).2).symm
  have hidx := (Frame.upper_spec g.lower_upper).2
  have hread := cellAt_frame_node p.reduced b
  obtain ⟨ns, hns, hcell⟩ := cellAt_ok_iff.mp hread
  have hns' : ns = nodes := Option.some.inj
    (hns.symm.trans (by simpa only [Frame.ref, hb] using hn))
  subst ns
  have hlow : (Frame.ofMountain p.reduced).height b ≤ cut := by
    simpa only [hbf] using (frontierAt_spec p.reduced_valid.toOrdered hcut b.1).2.2.1
  have hbi : b.2.val ≤ old.size - 2 := hmax _ _ hcell (hlow.trans_lt (ht.trans_eq (congrArg Cell.row het)))
  have hindex : (Frame.ref b).index = old.size - 2 := by change b.2.val = _; omega
  rw [hindex, hi] at hcell
  rw [Frame.value, ← Option.some.inj hcell, ← hec, hv]

/-- In the first block the last frontier below the old top either
reaches the original root or has its value. -/
theorem root_front_low (hl : 1 < l)
    (hcut : (1 : Row) ≤ cut) (ht : cut < p.lastTop.row)
    (hz : Frame.ref z = p.root)
    (hzf : frontierAt p.reduced_valid.toOrdered cut hcut z.1 = z)
    (hb : b.1.val = f.length)
    (hbf : frontierAt p.reduced_valid.toOrdered cut hcut b.1 = b) :
    ParentPath (Frame.ofMountain p.reduced) b z ∨
      (Frame.ofMountain p.reduced).value b = (Frame.ofMountain p.reduced).value z := by
  obtain ⟨g⟩ := p.root_geometry hl
  rcases lt_or_ge cut ((Frame.ofMountain p.initial).height g.lower) with hc | hc
  · exact .inl (before_lower_path hl g hcut hc hz hzf hb hbf)
  have hc' := cellAt_frame_node p.reduced z
  rw [hz, p.restored_root] at hc'
  exact .inr ((lower_front_value hl g hcut hc ht hb hbf).trans (congrArg Cell.value (Except.ok.inj hc')))

end WyPto.Chain

#print axioms WyPto.Chain.root_front_low
