import OmegaY.Geometry.RootInterval
import OmegaY.Geometry.PathBranch

/-!
# Rows below a skipping same-row chain (notes/39-edge.md, Lemma 10.298)

In a normal frame, let the same-row `P` chain from `u` (row `C`) reach a column left of `r'`
without passing column `r'`, and let `d0` be the highest node of column `r'` at row at most `C`.
Then no node of the column of `u` has a `P` path to a node of column `r'` at the same row,
for any row at least the row of `d0`.

The proof uses Phyrion's root intervals (`Frame.root_interval_parent`) and same-row shadows
(`Frame.ParentPath.rowShadow`) of Phyrion1343/WO-PTO-Lean.
-/

namespace WyPto.Mountain

open OmegaY OmegaY.Geometry OmegaY.Geometry.Frame

variable {F : Frame}

theorem height_lt_of_upper (hF : F.Ordered) {p q : F.Node} (h : F.upper p = some q) :
    F.height p < F.height q := by
  obtain ⟨hcol, hindex⟩ := upper_spec h
  rcases q with ⟨c, j⟩
  dsimp only at hcol hindex
  subst c
  exact (hF.rows_strict p.1) (show p.2 < j by change p.2.val < j.val; omega)

theorem real_of_upper {p q : F.Node} (h : F.upper p = some q) : Real q := by
  obtain ⟨_, hindex⟩ := upper_spec h
  unfold Real
  omega

theorem bump_zero_le_of_lt {a b : Row} (h : a < b) : Row.bump a 0 ≤ b :=
  (Row.bump_mono_exponent a (Nat.zero_le _)).trans (Row.bump_last_le h)

/-- Hypotheses of Lemma 10.298: the same-row chain `u ⇝ v` skips column `r' = col d0`, and
`d0` is the highest node of column `r'` at row at most `row u`. -/
structure SkipChain (F : Frame) (u v d0 : F.Node) : Prop where
  path : ParentPath F u v
  height_eq : F.height v = F.height u
  column_lt : v.1.val < d0.1.val
  avoid : ∀ w : F.Node, w.1 = d0.1 → ParentPath F u w → ParentPath F w v → False
  real_d0 : Real d0
  d0_le : F.height d0 ≤ F.height u
  d0_max : ∀ w : F.Node, Real w → w.1 = d0.1 → F.height w ≤ F.height u →
    F.height w ≤ F.height d0

/-- One step of a path that ends at its starting height keeps that height. -/
theorem height_eq_of_flat (hF : F.Ordered) {w q v : F.Node}
    (hp : F.P w = some q) (rest : ParentPath F q v) (hw : F.height w = F.height v) :
    F.height q = F.height w :=
  le_antisymm (P_height_le hF hp) (hw ▸ rest.height_le hF)

/-- A path at a constant row above the root stays in the root interval. -/
theorem rootInterval_of_flat (hF : F.Normal) {root : F.Node} {cap : Row} (hR : Real root)
    (hCap : Row.bump (F.height root) 0 < cap)
    (hBarrier : ∀ upper, F.upper root = some upper → cap ≤ F.height upper)
    {w v : F.Node} (hwv : ParentPath F w v) :
    F.height root < F.height v → RootInterval F root cap w → F.height w = F.height v →
      RootInterval F root cap v := by
  induction hwv with
  | refl _ => exact fun _ h _ => h
  | @cons w q v hp rest ih =>
    intro hlow hw hwh
    have hqh : F.height q = F.height w := height_eq_of_flat hF.toOrdered hp rest hwh
    rcases root_interval_parent hF hR hCap hBarrier hp hw with hq | ⟨hb, _⟩
    · exact ih hlow hq (hqh.trans hwh)
    · have : F.height root < F.height q := by rw [hqh, hwh]; exact hlow
      exact absurd hb.2 (not_lt_of_ge this.le)

/-- Lemma 10.298, rows `E = D₀`. -/
theorem SkipChain.no_path_at_d0 (hF : F.Normal) {u v d0 : F.Node} (hs : SkipChain F u v d0)
    {e : F.Node} (heR : Real e) (he : e.1 = u.1) (heh : F.height e = F.height d0) :
    ¬ ParentPath F e d0 := by
  intro hpath
  rcases eq_or_lt_of_le hs.d0_le with hC | hC
  · -- `D₀ = C`: the path from `u` meets `(r', C)`, which the chain avoids
    have heu : e = u := node_eq_of_column_height hF.toOrdered he (heh.trans hC)
    subst e
    rcases hpath.comparable hs.path with hdv | hvd
    · exact hs.avoid d0 rfl hpath hdv
    · have := hvd.column_le hF.toOrdered
      exact absurd hs.column_lt (not_lt_of_ge this)
  · -- `D₀ < C`: the chain stays in the root interval of `d0` with cap `C + 1`
    set cap : Row := Row.bump (F.height u) 0
    have hCap : Row.bump (F.height d0) 0 < cap :=
      lt_of_le_of_lt (bump_zero_le_of_lt hC) (Row.lt_bump _ _)
    have hBarrier : ∀ upper, F.upper d0 = some upper → cap ≤ F.height upper := by
      intro upper hup
      have hlt := height_lt_of_upper hF.toOrdered hup
      have hcol := (upper_spec hup).1
      apply bump_zero_le_of_lt
      by_contra hn
      have hle := hs.d0_max upper (real_of_upper hup) hcol (le_of_not_gt hn)
      exact absurd hlt (not_lt_of_ge hle)
    have hu : RootInterval F d0 cap u :=
      ⟨⟨e, heR, he, heh, hpath⟩, hs.d0_le, Row.lt_bump _ _⟩
    have hv := rootInterval_of_flat hF hs.real_d0 hCap hBarrier hs.path
      (by rw [hs.height_eq]; exact hC) hu hs.height_eq.symm
    have := hv.1.column_le hF.toOrdered
    exact absurd hs.column_lt (not_lt_of_ge this)

/-- **Lemma 10.298.** Under a skipping same-row chain, no node of the column of `u` has a `P`
path to a node of column `r'` at the same row, for rows at least the row of `d0`. -/
theorem SkipChain.no_path (hF : F.Normal) {u v d0 : F.Node} (hs : SkipChain F u v d0)
    {e root : F.Node} (heR : Real e) (he : e.1 = u.1) (hroot : root.1 = d0.1)
    (hE : F.height d0 ≤ F.height root) (heh : F.height e = F.height root) :
    ¬ ParentPath F e root := by
  intro hpath
  rcases eq_or_lt_of_le hE with hEq | -
  · have hrd : root = d0 := node_eq_of_column_height hF.toOrdered hroot hEq.symm
    subst root
    exact hs.no_path_at_d0 hF heR he heh hpath
  · -- `E > D₀`: shadow the path down to row `D₀`
    obtain ⟨e', he'R, he'c, _, he'h, he'path⟩ :=
      hpath.rowShadow hF d0 hs.real_d0 hroot.symm hE
    exact hs.no_path_at_d0 hF he'R (he'c.trans he) he'h he'path

#print axioms SkipChain.no_path

theorem ParentPath.real_end (hF : F.Ordered) {u w : F.Node} (h : ParentPath F u w)
    (hu : Real u) : Real w := by
  induction h with
  | refl _ => exact hu
  | cons hp _ ih => exact ih (real_of_value_pos hF (P_value hF hp).1)

/-- The frame part of Lemma 10.307 (notes/39-edge.md). Let a same-row path go from `ex` to a
node `er` left of column `c = col g`, and let column `c` have no row in `(row g, row ex]`.
Then the node of the column of `ex` at the row of `g` has no `P` path to `g`. -/
theorem no_path_of_row_gap (hF : F.Normal) {ex er g xg : F.Node} (hexR : Real ex)
    (hpath : ParentPath F ex er) (hh : F.height er = F.height ex)
    (hcol : er.1.val < g.1.val) (hg : Real g) (hgE : F.height g < F.height ex)
    (hgap : ∀ w : F.Node, Real w → w.1 = g.1 → F.height g < F.height w →
      F.height ex < F.height w)
    (hxgR : Real xg) (hxg : xg.1 = ex.1) (hxgh : F.height xg = F.height g) :
    ¬ ParentPath F xg g := by
  have hs : SkipChain F ex er g :=
    { path := hpath
      height_eq := hh
      column_lt := hcol
      avoid := by
        intro w hwc hew hwe
        have h1 := hew.height_le hF.toOrdered
        have h2 := hwe.height_le hF.toOrdered
        have hwh : F.height w = F.height ex := le_antisymm h1 (hh ▸ h2)
        have := hgap w (ParentPath.real_end hF.toOrdered hew hexR) hwc (by rw [hwh]; exact hgE)
        rw [hwh] at this
        exact lt_irrefl _ this
      real_d0 := hg
      d0_le := hgE.le
      d0_max := by
        intro w hwR hwc hwle
        by_contra hn
        exact absurd (hgap w hwR hwc (lt_of_not_ge hn)) (not_lt_of_ge hwle) }
  exact hs.no_path hF hxgR hxg rfl le_rfl hxgh

#print axioms no_path_of_row_gap

end WyPto.Mountain
