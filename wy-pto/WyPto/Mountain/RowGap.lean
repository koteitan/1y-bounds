import WyPto.Mountain.SkipChain
import WyPto.Mountain.Decrement
import WyPto.Official.Recon.CutPredFloor

/-!
# A row of the root-side column between two chained rows (notes/39-edge.md, Lemma 10.307)

`before = M(t)` with `t = front ++ [last]`, `after = M(a)` with `a = front ++ [last - 1]`,
`x = front.length`. In `M(t)` let `q` be a node of column `x` with parent `ρ = P(q)`, let `er`
be a node of the column of `ρ` at a row `E' ≤ row ρ`, let `xg` be the node of column `x` at a
row `γ < E'`, and let `g` be a node at row `γ` of a column `c` right of the column of `ρ`. If
in `M(a)` the node of column `x` at row `γ` has a `P` path to the node `(c, γ)`, then column
`c` has a row in `(γ, E']`.

In the notes: `q = q_t`, `ρ = ρ_t`, the column of `ρ` is the root column `r`, `c = c_r`, and
`γ ∈ Asc^a_mk(x)` gives the path in `M(a)`.
-/

namespace WyPto.Mountain

open OmegaY OmegaY.Geometry OmegaY.Canonical OmegaY.Official

theorem index_lt_of_height_lt {F : Frame} (hF : F.Ordered) {a b : F.Node} (hc : a.1 = b.1)
    (hh : F.height a < F.height b) : a.2.val < b.2.val := by
  by_contra hn
  rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hn) with hlt | heq
  · exact absurd hh (not_lt_of_gt
      (Classification.ControlProof.height_lt_of_index hF hc.symm hlt))
  · have : b = a := Classification.ControlProof.node_eq_of_index hc.symm heq
    subst this
    exact lt_irrefl _ hh

/-- **Lemma 10.307.** -/
theorem row_between_of_after_path {front : List Nat} {last : Nat} {before after : Mountain}
    (hBefore : build (front ++ [last]) = .ok before)
    (hAfter : build (front ++ [last - 1]) = .ok after) (hlast : 1 < last)
    {q ρ er xg g : (Frame.ofMountain before).Node}
    (hq : q.1.val = front.length) (hρ : (Frame.ofMountain before).P q = some ρ)
    (herR : Frame.Real er) (her : er.1 = ρ.1)
    (herh : (Frame.ofMountain before).height er ≤ (Frame.ofMountain before).height ρ)
    (hxgR : Frame.Real xg) (hxg : xg.1 = q.1)
    (hxgh : (Frame.ofMountain before).height xg < (Frame.ofMountain before).height er)
    (hgR : Frame.Real g)
    (hg : (Frame.ofMountain before).height g = (Frame.ofMountain before).height xg)
    (hcol : ρ.1.val < g.1.val)
    {xa ga : (Frame.ofMountain after).Node} (hxa : Frame.ref xa = Frame.ref xg)
    (hga : Frame.ref ga = Frame.ref g)
    (hpath : Frame.ParentPath (Frame.ofMountain after) xa ga) :
    ∃ w : (Frame.ofMountain before).Node, Frame.Real w ∧ w.1 = g.1 ∧
      (Frame.ofMountain before).height g < (Frame.ofMountain before).height w ∧
      (Frame.ofMountain before).height w ≤ (Frame.ofMountain before).height er := by
  have hN : (Frame.ofMountain before).Normal := build_normal_of_success hBefore
  have hN' : (Frame.ofMountain after).Normal := build_normal_of_success hAfter
  obtain ⟨hA, hraw⟩ := decrement_agree hBefore hAfter hlast
  -- the same-row path `(x, E') ⇝ (r, E')` in `M(t)`
  obtain ⟨ex, hexR, hexc, _, hexh, hexpath⟩ :=
    (Frame.ParentPath.cons hρ (.refl ρ)).rowShadow hN er herR her herh
  -- in `M(t)` there is no path `(x, γ) ⇝ (c, γ)` unless column `c` has a row in `(γ, E']`
  by_contra hne
  have hgap : ∀ w : (Frame.ofMountain before).Node, Frame.Real w → w.1 = g.1 → (Frame.ofMountain before).height g < (Frame.ofMountain before).height w →
      (Frame.ofMountain before).height ex < (Frame.ofMountain before).height w := by
    intro w hwR hwc hgw
    rw [hexh]
    by_contra hle
    exact hne ⟨w, hwR, hwc, hgw, le_of_not_gt hle⟩
  have hno : ¬ Frame.ParentPath (Frame.ofMountain before) xg g :=
    no_path_of_row_gap hN hexR hexpath hexh.symm
      (by rw [show er.1 = ρ.1 from her]; exact hcol) hgR
      (by rw [hg, hexh]; exact hxgh) hgap hxgR (hxg.trans hexc.symm) hg.symm
  -- move the `M(a)` path to `M(t)`
  cases hpath with
  | refl =>
    exact hno (by
      rw [Recon.LowerChainRecon.ref_inj (hxa.symm.trans hga)]
      exact .refl _)
  | @cons _ qa _ hqa rest =>
    have hxaR : Frame.Real xa := real_of_ref_eq hxgR hxa
    have hxacol : xa.1.val = front.length := by
      have := congrArg Ref.column hxa
      exact this.trans (congrArg Fin.val hxg |>.trans hq)
    -- the stored parent above `(x, γ)` agrees: `(x, γ)` lies below `q`, which has an upper
    have hrq : (Frame.ofMountain before).height xg < (Frame.ofMountain before).height q :=
      lt_of_lt_of_le hxgh (herh.trans (Frame.P_height_le hN.toOrdered hρ))
    have hidx : xg.2.val < q.2.val := index_lt_of_height_lt hN.toOrdered hxg hrq
    obtain ⟨qu, hqu⟩ := hN.upper_of_parent hρ
    have hqlen : q.2.val + 1 < (Frame.ofMountain before).length q.1 := by
      have hs := Frame.upper_spec hqu
      have hl : (Frame.ofMountain before).length qu.1 =
          (Frame.ofMountain before).length q.1 := by rw [hs.1]
      have := qu.2.isLt
      omega
    let w2 : (Frame.ofMountain before).Node := ⟨q.1, ⟨xg.2.val + 2, by omega⟩⟩
    have hsome : (Reserve.cell? before ⟨front.length, xg.2.val + 2⟩).isSome := by
      have h := Classification.ControlProof.cell?_ref w2
      have hr : Frame.ref w2 = ⟨front.length, xg.2.val + 2⟩ := by
        simp only [Frame.ref, w2, hq]
      rw [hr] at h
      rw [h]
      rfl
    have hrefxa : Frame.ref xa = ⟨front.length, xg.2.val⟩ := by
      rw [hxa]; simp only [Frame.ref, hxg, hq]
    have hraw' : Reserve.rawParent before (Frame.ref xa) =
        Reserve.rawParent after (Frame.ref xa) := by
      rw [hrefxa]; exact (hraw _ hsome).symm
    have hqac : qa.1.val < front.length :=
      hxacol ▸ Frame.P_column_lt hN'.toOrdered hqa
    obtain ⟨p', hp'ref, hp'path⟩ :=
      ParentPath.transport_first hN' hN hA.symm hxaR hqa hqac rest hxa.symm hraw'
    have : p' = g := Recon.LowerChainRecon.ref_inj (hp'ref.trans hga)
    subst this
    exact hno hp'path

#print axioms row_between_of_after_path

/-- Lemma 10.49, first part: a row of the root column below `τ = row q⁺` is at most `row ρ`. -/
theorem height_le_root_of_lt_top {F : Frame} (hF : F.Normal) {q ρ top w : F.Node}
    (hρ : F.P q = some ρ) (htop : F.upper q = some top) (hw : w.1 = ρ.1)
    (hwt : F.height w < F.height top) : F.height w ≤ F.height ρ := by
  have hidx := Recon.CutPredMD.root_index_le hF hρ htop w hw hwt
  rcases Nat.lt_or_eq_of_le hidx with hlt | heq
  · exact (Classification.ControlProof.height_lt_of_index hF.toOrdered hw hlt).le
  · exact le_of_eq (congrArg F.height (Classification.ControlProof.node_eq_of_index hw heq))

/-- **Lemma 10.307**, with `E' < τ(t)` (the row of the node above `q_t`). -/
theorem row_between_of_after_path' {front : List Nat} {last : Nat} {before after : Mountain}
    (hBefore : build (front ++ [last]) = .ok before)
    (hAfter : build (front ++ [last - 1]) = .ok after) (hlast : 1 < last)
    {q ρ top er xg g : (Frame.ofMountain before).Node}
    (hq : q.1.val = front.length) (hρ : (Frame.ofMountain before).P q = some ρ)
    (htop : (Frame.ofMountain before).upper q = some top)
    (herR : Frame.Real er) (her : er.1 = ρ.1)
    (herh : (Frame.ofMountain before).height er < (Frame.ofMountain before).height top)
    (hxgR : Frame.Real xg) (hxg : xg.1 = q.1)
    (hxgh : (Frame.ofMountain before).height xg < (Frame.ofMountain before).height er)
    (hgR : Frame.Real g)
    (hg : (Frame.ofMountain before).height g = (Frame.ofMountain before).height xg)
    (hcol : ρ.1.val < g.1.val)
    {xa ga : (Frame.ofMountain after).Node} (hxa : Frame.ref xa = Frame.ref xg)
    (hga : Frame.ref ga = Frame.ref g)
    (hpath : Frame.ParentPath (Frame.ofMountain after) xa ga) :
    ∃ w : (Frame.ofMountain before).Node, Frame.Real w ∧ w.1 = g.1 ∧
      (Frame.ofMountain before).height g < (Frame.ofMountain before).height w ∧
      (Frame.ofMountain before).height w ≤ (Frame.ofMountain before).height er :=
  row_between_of_after_path hBefore hAfter hlast hq hρ herR her
    (height_le_root_of_lt_top (build_normal_of_success hBefore) hρ htop her herh)
    hxgR hxg hxgh hgR hg hcol hxa hga hpath

#print axioms row_between_of_after_path'

/-- Lemma 10.19 (i) (notes/11-ss.md), frame part: every row `C < τ` of the root column (the
column of `ρ = P(q)`, `τ` = row of the node above `q`) has a node of the column of `q` at row
`C` with a `P` path to the root-column node at row `C`. -/
theorem root_rows_reached {F : Frame} (hF : F.Normal) {q ρ top w : F.Node}
    (hρ : F.P q = some ρ) (htop : F.upper q = some top) (hwR : Frame.Real w) (hw : w.1 = ρ.1)
    (hwt : F.height w < F.height top) :
    ∃ v : F.Node, Frame.Real v ∧ v.1 = q.1 ∧ F.height v = F.height w ∧
      Frame.ParentPath F v w := by
  obtain ⟨v, hvR, hvc, _, hvh, hvp⟩ :=
    (Frame.ParentPath.cons hρ (.refl ρ)).rowShadow hF w hwR hw
      (height_le_root_of_lt_top hF hρ htop hw hwt)
  exact ⟨v, hvR, hvc, hvh, hvp⟩

#print axioms root_rows_reached

end WyPto.Mountain
