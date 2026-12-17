import WyPto.Cmp.M1High
import WyPto.Official.Recon.CutPredBoundary
import WyPto.Official.Recon.SRTTree
import WyPto.Official.Classification.Proofs.SeamClean

/-!
# (M1) of level `≥ 3` from the leaf (S₂) (notes/10-kk.md, Proposition 10.14)

`m1High` proves an (M1) item of level `≥ 3` from the (M1) items of lower levels, for an aligned
item, from two facts about the root top `ρ = (c_r, C)` of its region and the node `u = (x, C)`:

* (HB) the boundary column of the output has a node of every root row below `τ`
  (`boundaryRootRowsHolds`), so its top in a region of `C` is at least as high as `C`, and the
  clean copy of `u` has at least one generation (`generations_ge`, since `x > c_r`);
* (S₂) the node `(x, C⁺)` right above `u` in its level-2 region, if it exists, has its parent
  column left of the parent column of `u`.

Here (HB) is proved, the (M1) items are aligned (`reach_aligned`), and the levels are put
together by induction (level 2 is `m1Level2`). The leaf left is (S₂) (`HypS2`).
-/

namespace WyPto.Cmp

open OmegaY OmegaY.Canonical OmegaY.Official
open OmegaY.Expansion.Dynamics (Expr)

/-- In a later block, the source column is right of the root column, and the boundary column is
left of the output column. -/
theorem ctxAt_cols {M P : Mountain} {cr x0 X : Nat} (hcr : cr < x0)
    (hblk : (ctxAt M cr x0 P X).block ≠ 0) :
    cr < (ctxAt M cr x0 P X).x ∧ (ctxAt M cr x0 P X).boundary < X := by
  simp only [ctxAt, Context.boundary] at hblk ⊢
  unfold blockOf at hblk ⊢
  split at hblk
  · exact absurd rfl hblk
  rename_i hX
  simp only [hX, if_false]
  have h1 := Nat.div_mul_le_self (X - x0 - 1) (x0 - cr)
  generalize (X - x0 - 1) / (x0 - cr) = q at h1 ⊢
  have h2 : (x0 - cr) * (q + 1) = q * (x0 - cr) + (x0 - cr) := by
    rw [Nat.mul_succ, Nat.mul_comm]
  rw [h2]
  generalize q * (x0 - cr) = Q at h1 ⊢
  constructor <;> omega

/-- **(HB)**: the clean copy of `u = (x, C)` reaches up to `C + 1` in every region of `C`. -/
theorem hb_of_boundary {s : List Nat} {n : Nat} {Ro M : Mountain} {col : Column} {t : Cell}
    {root : Ref} (hrun : Official.expandDiagram s n = .ok Ro) (hM : Canonical.build s = .ok M)
    (hcol : M[M.size - 1]? = some col) (ht : col.back? = some t) (hroot : t.left = some root)
    (hcr : root.column < M.size - 1) {X : Nat} (hXs : X < Ro.size)
    (hblk : (ctxAt M root.column (M.size - 1) (Ro.extract 0 X) X).block ≠ 0)
    {ρr : Ref} {ρc : Cell} (hρm : (ρr, ρc) ∈ realNodes M root.column)
    (hρτ : official ρc.row < official t.row) {uRef : Ref} {uc : Cell}
    (hn : nodeAt M (ctxAt M root.column (M.size - 1) (Ro.extract 0 X) X).x (official ρc.row) =
      some (uRef, uc)) :
    ∀ e S g, 2 ≤ e → inRegion e S (official ρc.row) = true →
      generations M root.column (official ρc.row)
        ((ctxAt M root.column (M.size - 1) (Ro.extract 0 X) X).x + 1) uRef uc 0 = .ok g →
      (official ρc.row).coeff (e - 2) + 1 ≤
        heightOf e (topIn (Ro.extract 0 X)
          (ctxAt M root.column (M.size - 1) (Ro.extract 0 X) X).boundary e S) + g := by
  intro e S g he hin hg
  obtain ⟨hx, hbd⟩ := ctxAt_cols hcr hblk
  -- at least one generation
  have hum := (Recon.RowLaw.nodeAt_spec hn).1
  obtain ⟨_, k, _, _, hu1⟩ := Recon.mem_realNodes_iff.mp hum
  have hg1 := (generations_ge _ _ _ _ _ hg).2 (by simp only at hu1; rw [hu1]; exact hx)
  -- the boundary column has a node at the row `C`
  have hBR := Recon.CutPredMD.boundaryRootRowsHolds s n Ro hrun M col t root hM hcol ht hroot hcr
    (ctxAt M root.column (M.size - 1) (Ro.extract 0 X) X).block (Nat.pos_of_ne_zero hblk)
  obtain ⟨q, hq, hqrow⟩ := hBR (by
    have : (ctxAt M root.column (M.size - 1) (Ro.extract 0 X) X).boundary < Ro.size := by omega
    simpa [Context.boundary, ctxAt] using this) (ρr, ρc) hρm hρτ
  obtain ⟨e, rfl⟩ : ∃ e', e = e' + 2 := ⟨e - 2, by omega⟩
  have hinq : inRegion (e + 2) S (official q.2.row) = true := by rw [hqrow]; exact hin
  obtain ⟨qt, hqt, hle⟩ := Recon.LRC.SRT.coeff_le_top
    (Classification.Proofs.ChainCorr.NonTop.SeamD.validR hrun) hq hinq
  have htopeq : topIn (Ro.extract 0 X) (ctxAt M root.column (M.size - 1) (Ro.extract 0 X) X).boundary
      (e + 2) S = topIn Ro (root.column + (M.size - 1 - root.column) *
        (ctxAt M root.column (M.size - 1) (Ro.extract 0 X) X).block) (e + 2) S := by
    unfold topIn
    rw [Recon.CutPredMD.realNodes_extract hbd]
    rfl
  rw [htopeq, hqt]
  obtain ⟨qr, qc⟩ := qt
  rw [hqrow] at hle
  have hh : heightOf (e + 2) (some (qr, qc)) = (official qc.row).coeff e := rfl
  simp only [show e + 2 - 2 = e by omega]
  dsimp only at hle
  omega

/-- The shape of an (M1) item: the marker run uses case 1 there, which is only possible for an
item without clean source, offset and cut bottom. -/
theorem m1_item_shape {ctx : Context} {d : Nat} {it : Item} {a : List Emit} (hd : 2 ≤ d)
    (hmk : mkAscends ctx (topIn ctx.source ctx.rootColumn d it.source) = .ok false)
    (hoff : ascends ctx (topIn ctx.source ctx.rootColumn d it.source) = .ok true)
    (ha : runItemO mkOracles ctx d it = .ok a) :
    it.clean = none ∧ it.offset = 0 ∧ it.cutBottom = false := by
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
  cases hrho : topIn ctx.source ctx.rootColumn (d + 2) it.source with
  | none => rw [hrho] at hoff; simp [ascends, pure, Except.pure] at hoff
  | some ρ =>
  obtain ⟨ρr, ρc⟩ := ρ
  rw [hrho] at hmk hoff
  have hρS : inRegion (d + 2) it.source (official ρc.row) = true :=
    Classification.topIn_inRegion hrho
  cases hn : nodeAt ctx.source ctx.x (official ρc.row) with
  | none => simp [mkAscends, hoff, hn, bind, Except.bind, pure, Except.pure] at hmk
  | some uu =>
  obtain ⟨hum, hurow⟩ := Recon.RowLaw.nodeAt_spec hn
  have huS : inRegion (d + 2) it.source (official uu.2.row) = true := by rw [hurow]; exact hρS
  cases htop : topIn ctx.source ctx.x (d + 2) it.source with
  | none =>
    exfalso
    unfold topIn at htop
    rw [List.getLast?_eq_none_iff, List.filter_eq_nil_iff] at htop
    have := htop _ hum
    simp [huS] at this
  | some aa =>
  rw [runItemO] at ha
  try simp only [bind, Except.bind, pure, Except.pure] at ha
  cases hcm : childItemsO mkOracles ctx (d + 2) it with
  | error err => rw [hcm] at ha; cases ha
  | ok cm =>
  unfold childItemsO at hcm
  simp only [mkOracles, hrho, htop, hmk, bind, Except.bind, Bool.false_eq_true,
    not_false_eq_true, if_true] at hcm
  by_cases hthr : it.clean.isSome = true ∨ ¬it.offset = 0 ∨ it.cutBottom = true
  · simp [hthr, throw, throwThe, MonadExceptOf.throw] at hcm
  · simp only [not_or, not_not, Bool.not_eq_true] at hthr
    obtain ⟨h1, h2, h3⟩ := hthr
    refine ⟨?_, h2, h3⟩
    cases hc : it.clean with
    | none => rfl
    | some _ => rw [hc] at h1; simp at h1

/-- **The leaf (S₂)** (10-kk Proposition 10.14, the base of the descent): at an (M1) item of level
`≥ 3` of a later block, with root top `ρ = (c_r, C)` and `u = (x, C)`, a node `(x, C⁺)` right
above `u` in the level-2 region of `ρ` has its parent column left of the parent column of `u`.
(On all samples such a node does not exist.) -/
def S2At (M Ro : Mountain) (root : Ref) (τ : Row) (X : Nat) : Prop :=
  ∀ (d : Nat) (it : Item),
    Reach (ctxAt M root.column (M.size - 1) (Ro.extract 0 X) X) τ d it → 3 ≤ d →
    mkAscends (ctxAt M root.column (M.size - 1) (Ro.extract 0 X) X)
      (topIn M root.column d it.source) = .ok false →
    ascends (ctxAt M root.column (M.size - 1) (Ro.extract 0 X) X)
      (topIn M root.column d it.source) = .ok true →
    (ctxAt M root.column (M.size - 1) (Ro.extract 0 X) X).block ≠ 0 →
    ∀ ρr ρc uRef uc, topIn M root.column d it.source = some (ρr, ρc) →
    nodeAt M (ctxAt M root.column (M.size - 1) (Ro.extract 0 X) X).x (official ρc.row) =
      some (uRef, uc) →
    ∀ S', topIn M root.column 2 S' = some (ρr, ρc) →
    ∀ w ∈ realNodes M (ctxAt M root.column (M.size - 1) (Ro.extract 0 X) X).x,
    official w.2.row = slot 2 S' ((official ρc.row).coeff 0 + 1) →
    ∀ l l', w.2.left = some l → uc.left = some l' → l.column < l'.column

/-- (S₂) at every column of the official run where the two rules agree before. -/
def HypS2 : Prop :=
  ∀ (v : Expr), WyPto.Dyn.Generated v → ∀ m, 0 < m → ∀ (Ro M : Mountain) (col : Column)
    (t : Cell) (root : Ref) (X : Nat),
    Official.expandDiagram v.val m = .ok Ro →
    Canonical.build v.val = .ok M → M[M.size - 1]? = some col → col.back? = some t →
    t.left = some root → official t.row ≠ 0 → root.column < M.size - 1 →
    M.size - 1 ≤ X → X < Ro.size → AgreeBefore M Ro root (official t.row) X →
    S2At M Ro root (official t.row) X

set_option maxHeartbeats 1000000 in
/-- **(M1) at one column from (S₂) there**: (E) item by item, and strictly at the items of
level `≥ 3` in a later block. -/
theorem m1_of_S2At {s : List Nat} {m : Nat} {Ro M : Mountain} {col : Column} {t : Cell}
    {root : Ref} {X : Nat} (hRo : Official.expandDiagram s m = .ok Ro)
    (hM : Canonical.build s = .ok M) (hcol : M[M.size - 1]? = some col)
    (ht : col.back? = some t) (hroot : t.left = some root) (hτ : official t.row ≠ 0)
    (hcr : root.column < M.size - 1) (hXs : X < Ro.size)
    (h : S2At M Ro root (official t.row) X) :
    (∀ D, HypM1ItemLe (ctxAt M root.column (M.size - 1) (Ro.extract 0 X) X) (official t.row) D) ∧
    (∀ (d : Nat) (it : Item) (a b : List Emit),
      Reach (ctxAt M root.column (M.size - 1) (Ro.extract 0 X) X) (official t.row) d it → 3 ≤ d →
      mkAscends (ctxAt M root.column (M.size - 1) (Ro.extract 0 X) X)
        (topIn M root.column d it.source) = .ok false →
      ascends (ctxAt M root.column (M.size - 1) (Ro.extract 0 X) X)
        (topIn M root.column d it.source) = .ok true →
      runItemO mkOracles (ctxAt M root.column (M.size - 1) (Ro.extract 0 X) X) d it = .ok a →
      runItemO offOracles (ctxAt M root.column (M.size - 1) (Ro.extract 0 X) X) d it = .ok b →
      (ctxAt M root.column (M.size - 1) (Ro.extract 0 X) X).block ≠ 0 →
      EmitLt (ctxAt M root.column (M.size - 1) (Ro.extract 0 X) X) a b) := by
  have hb : build s = .ok (ctxAt M root.column (M.size - 1) (Ro.extract 0 X) X).source := hM
  set ctx := ctxAt M root.column (M.size - 1) (Ro.extract 0 X) X with hctx
  have hMD : ∀ d it, Reach ctx (official t.row) (d + 2) it → ∀ ρ,
      topIn ctx.source ctx.rootColumn (d + 2) it.source = some ρ →
      heightOf (d + 2) (some ρ) < heightOf (d + 2)
        (topIn ctx.source ctx.lastColumn (d + 2) it.source) := by
    intro d it hr ρ hρ
    obtain ⟨ρr, ρc⟩ := ρ
    exact Classification.Proofs.CopyShape.md_source s M hM col t hcol ht root hroot hτ d
      it.source (reach_lt hr) ρr ρc hρ
  have high : ∀ D, HypM1ItemLe ctx (official t.row) (D + 2) → ∀ (it : Item) (a b : List Emit),
      Reach ctx (official t.row) (D + 3) it →
      mkAscends ctx (topIn ctx.source ctx.rootColumn (D + 3) it.source) = .ok false →
      ascends ctx (topIn ctx.source ctx.rootColumn (D + 3) it.source) = .ok true →
      runItemO mkOracles ctx (D + 3) it = .ok a → runItemO offOracles ctx (D + 3) it = .ok b →
      EmitLe ctx a b ∧ (ctx.block ≠ 0 → EmitLt ctx a b) := by
    intro D ih it a b hr hmk hoff ha hb'
    obtain ⟨hcl, hof, hcb⟩ := m1_item_shape (by omega) hmk hoff ha
    cases hrho : topIn ctx.source ctx.rootColumn (D + 3) it.source with
    | none =>
      rw [hrho] at hoff
      simp [ascends, pure, Except.pure] at hoff
    | some ρ =>
    have hal := (reach_aligned hb hMD hr hcb).resolve_right (by rw [hrho]; simp)
    obtain ⟨S, T, cl, o, cb⟩ := it
    simp only at hcl hof hcb hal
    subst hcl hof hcb hal
    refine m1High hb (d := D + 3) (by omega) ih hr hmk hoff
      (by rw [hrho]; exact hMD (D + 1) _ hr ρ hrho) ?_ ?_ ha hb'
    · intro hblk ρr ρc uRef uc hρ hn e S' g he hin hg
      have hρm := (Recon.RowLaw.topIn_spec hρ).1
      have hρτ := reach_lt hr _ (Classification.topIn_inRegion hρ)
      exact hb_of_boundary hRo hM hcol ht hroot hcr hXs hblk hρm hρτ hn e S' g he hin hg
    · intro hblk ρr ρc uRef uc hρ hn S' hS' w hw hwrow l l' hl hl'
      exact h (D + 3) _ hr (by omega) hmk hoff hblk ρr ρc uRef uc hρ hn S' hS' w hw hwrow
        l l' hl hl'
  have key : ∀ D, HypM1ItemLe ctx (official t.row) D := by
    intro D
    induction D with
    | zero => intro d it a b _ hd hdD; omega
    | succ D ih =>
      intro d it a b hr hd hdD hmk hoff ha hb'
      rcases Nat.lt_or_ge d (D + 1) with hlt | hge
      · exact ih d it a b hr hd (by omega) hmk hoff ha hb'
      obtain rfl : d = D + 1 := by omega
      rcases Nat.lt_or_ge (D + 1) 3 with h2 | h3
      · obtain rfl : D = 1 := by omega
        apply m1Level2 hb hmk hoff _ ha hb'
        cases hρ : topIn ctx.source ctx.rootColumn 2 it.source with
        | none =>
          rw [hρ] at hoff
          simp [ascends, pure, Except.pure] at hoff
        | some ρ => exact le_of_lt (hMD 0 it hr ρ hρ)
      obtain ⟨D, rfl⟩ : ∃ D', D = D' + 2 := ⟨D - 2, by omega⟩
      exact (high D ih it a b hr hmk hoff ha hb').1
  refine ⟨key, ?_⟩
  intro d it a b hr hd hmk hoff ha hb' hblk
  obtain ⟨D, rfl⟩ : ∃ D', d = D' + 3 := ⟨d - 3, by omega⟩
  exact (high D (key _) it a b hr hmk hoff ha hb').2 hblk

/-- **(M1) of level `≥ 3` from (S₂).** -/
theorem hypM1h_of_S2 (h : HypS2) : HypM1h := by
  intro v hv m hm Ro M col t root X hRo hM hcol ht hroot hτ hcr hX0 hXs hag
  intro d it a b hr hd hmk hoff ha hb'
  exact (m1_of_S2At hRo hM hcol ht hroot hτ hcr hXs
    (h v hv m hm Ro M col t root X hRo hM hcol ht hroot hτ hcr hX0 hXs hag)).1 d d it a b hr
    (by omega) le_rfl hmk hoff ha hb'

/-- **Top theorem**: `|official| = |weak|` from `HypRmk`, (S₂) and `HypTRw`. -/
theorem omegaType_eq_weak_of_Rmk_S2_TR (hR : HypRmk) (hS2 : HypS2)
    (htr : WyPto.Chain.HypTRw) : WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_Rmk_M1h_TR hR (hypM1h_of_S2 hS2) htr

end WyPto.Cmp

#print axioms WyPto.Cmp.hb_of_boundary
#print axioms WyPto.Cmp.hypM1h_of_S2
#print axioms WyPto.Cmp.omegaType_eq_weak_of_Rmk_S2_TR
