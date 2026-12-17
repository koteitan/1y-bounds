import WyPto.Cmp.EmitsLe
import WyPto.Official.Classification.Proofs.ChainCorrStartCopy
import WyPto.Official.Classification.Proofs.CopyShapeItems
import WyPto.Total.Column

/-!
# Level-2 regions (notes/10-kk.md, Fact 10.3 and Proposition 10.9, case (M1))

Inside a region of level 2 (rows agreeing at every exponent `≥ 1`), the node above a node of the
same region is one step higher: the bump is at exponent `0` (`region2_step`).
-/

namespace WyPto.Cmp

open OmegaY OmegaY.Canonical OmegaY.Official

theorem coeff_zero_pos_of_finite {a : Row} (ha1 : (1 : Row) ≤ a) (hfin : isFinite a = true) :
    1 ≤ a.coeff 0 := by
  by_contra h0
  have hz : a = 0 := Row.ext fun k => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp; omega
    · simp only [Row.coeff_zero]; exact (Recon.isFinite_iff'' a).mp hfin k hk
  rw [hz] at ha1
  exact absurd ha1 (not_le.mpr Row.zero_lt_one)

/-- **One step inside a level-2 region.** If a stored row `a ≥ 1` and the row `B(a, b)` of the node
above it have official rows in the same region of level 2, the bump is at exponent `0` and the
official row goes up by one. -/
theorem region2_step {S a b : Row} (ha1 : (1 : Row) ≤ a)
    (h1 : inRegion 2 S (official a) = true) (h2 : inRegion 2 S (official (Row.B a b)) = true) :
    Row.jump a b = 0 ∧ (official (Row.B a b)).coeff 0 = (official a).coeff 0 + 1 := by
  rw [Classification.inRegion_iff] at h1 h2
  have hj : Row.jump a b = 0 := by
    by_contra hne
    have he := h2 (Row.jump a b) (by omega)
    rw [← h1 (Row.jump a b) (by omega), Recon.coeff_official_pos _ (by omega),
      Recon.coeff_official_pos _ (by omega)] at he
    simp only [Row.B, Row.coeff_bump_at] at he
    omega
  refine ⟨hj, ?_⟩
  have hB : Row.B a b = Row.bump a 0 := by simp only [Row.B, hj]
  rw [hB]
  have hfin : isFinite (Row.bump a 0) = isFinite a := by
    apply Bool.eq_iff_iff.mpr
    rw [Recon.isFinite_iff'', Recon.isFinite_iff'']
    constructor
    · intro h k hk
      have := h k hk
      rwa [Row.coeff_bump_high (by omega)] at this
    · intro h k hk
      rw [Row.coeff_bump_high (by omega)]
      exact h k hk
  rw [Recon.RowLaw.coeff_official, Recon.RowLaw.coeff_official, hfin]
  by_cases hf : isFinite a = true
  · simp only [hf, and_self, if_true, Row.coeff_bump_at]
    have := coeff_zero_pos_of_finite ha1 hf
    omega
  · have hf' : isFinite a = false := by simpa using hf
    simp [hf', Row.coeff_bump_at]

/-- A row strictly between two rows of a level-2 region lies in the region. -/
theorem inRegion2_between {S a m c : Row} (ha : inRegion 2 S a = true) (hc : inRegion 2 S c = true)
    (ham : a < m) (hmc : m < c) : inRegion 2 S m = true := by
  rw [Classification.inRegion_iff] at ha hc ⊢
  obtain ⟨i, hi, hlt⟩ := Row.lt_iff.mp ham
  obtain ⟨i', hi', hlt'⟩ := Row.lt_iff.mp hmc
  have hac : ∀ k, 1 ≤ k → a.coeff k = c.coeff k := fun k hk => by
    rw [ha k (by omega), hc k (by omega)]
  have hi0 : i = 0 := by
    by_contra hne
    rcases Nat.lt_trichotomy i i' with h | h | h
    · have := hi i' h
      rw [hac i' (by omega)] at this
      omega
    · subst h
      rw [hac i (by omega)] at hlt
      omega
    · have := hi' i h
      rw [← hac i (by omega)] at this
      omega
  intro k hk
  rw [← ha k hk]
  exact (hi k (by omega)).symm

theorem cell?_lower {M : Mountain} {c j : Nat} {x : Cell} (h : Reserve.cell? M ⟨c, j + 1⟩ = some x) :
    ∃ y, Reserve.cell? M ⟨c, j⟩ = some y := by
  unfold Reserve.cell? at h ⊢
  cases hcol : M[c]? with
  | none => simp [hcol] at h
  | some col =>
    simp only [hcol, Option.bind_eq_bind, Option.bind_some] at h ⊢
    have hj : j + 1 < col.size := (Array.getElem?_eq_some_iff.mp h).1
    exact ⟨col[j], Array.getElem?_eq_getElem (by omega)⟩

/-- **The nodes of a column in a level-2 region are consecutive** (10-kk Fact 10.2 for level 2):
going up `t` cells inside the region raises the official row by `t` at exponent `0`. -/
theorem region2_run {values : List Nat} {M : Mountain} (hb : build values = .ok M) {c i : Nat}
    {S : Row} {ci : Cell} (hci : Reserve.cell? M ⟨c, i⟩ = some ci) (hi : 1 ≤ i)
    (hS : inRegion 2 S (official ci.row) = true) :
    ∀ (t : Nat) {ct : Cell}, Reserve.cell? M ⟨c, i + t⟩ = some ct →
      inRegion 2 S (official ct.row) = true →
      (official ct.row).coeff 0 = (official ci.row).coeff 0 + t
  | 0, ct, hct, _ => by
      rw [Nat.add_zero, hci, Option.some.injEq] at hct
      subst hct; rfl
  | t + 1, ct, hct, hSt => by
      have hV := build_valid_of_success hb
      obtain ⟨cm, hcm⟩ := cell?_lower (j := i + t) hct
      obtain ⟨colc, hcolc, hlt1, hcm'⟩ := Classification.Proofs.ChainCorr.cell?_column hcm
      obtain ⟨_, hcolc', hlt2, hct'⟩ := Classification.Proofs.ChainCorr.cell?_column hct
      rw [hcolc] at hcolc'
      cases hcolc'
      have hc : c < M.size := (Array.getElem?_eq_some_iff.mp hcolc).1
      have hcol : M[c] = colc := by
        rw [Array.getElem?_eq_getElem hc] at hcolc; exact Option.some.inj hcolc
      have hVc := hV c hc
      rw [hcol] at hVc
      -- rows of the column are at least `1` above the phantom
      have hone : ∀ (j : Nat) (y : Cell), colc[j]? = some y → 1 ≤ j → (1 : Row) ≤ y.row := by
        intro j y hy hj
        obtain ⟨z, hz⟩ : ∃ z, colc[1]? = some z := ⟨colc[1]'(by have := hVc.size_ge_two; omega),
          Array.getElem?_eq_getElem _⟩
        rcases Nat.eq_or_lt_of_le hj with h | h
        · subst h; rw [hz, Option.some.injEq] at hy; subst hy; rw [hVc.bottom_row z hz]
        · rw [← hVc.bottom_row z hz]; exact le_of_lt (hVc.rows_strict 1 j z y hz hy h)
      have hcmc : colc[i + t]? = some cm := by rw [← hcm']; exact Array.getElem?_eq_getElem hlt1
      have hctc : colc[i + (t + 1)]? = some ct := by
        rw [← hct']; exact Array.getElem?_eq_getElem hlt2
      have hcic : colc[i]? = some ci := by
        obtain ⟨_, hcolc'', hlt0, hci'⟩ := Classification.Proofs.ChainCorr.cell?_column hci
        rw [hcolc] at hcolc''; cases hcolc''
        rw [← hci']; exact Array.getElem?_eq_getElem hlt0
      -- the middle cell lies in the region
      have hSm : inRegion 2 S (official cm.row) = true := by
        rcases Nat.eq_zero_or_pos t with rfl | htp
        · rw [Nat.add_zero, hcic, Option.some.injEq] at hcmc; subst hcmc; exact hS
        · apply inRegion2_between hS hSt
          · exact Recon.official_strictMono (hone i ci hcic hi)
              (hVc.rows_strict i (i + t) ci cm hcic hcmc (by omega))
          · exact Recon.official_strictMono (hone (i + t) cm hcmc (by omega))
              (hVc.rows_strict (i + t) (i + (t + 1)) cm ct hcmc hctc (by omega))
      have ih := region2_run hb hci hi hS t hcm hSm
      -- the step from `cm` to `ct`
      obtain ⟨_, _, parent, _, _, _, hrow, _, _⟩ := build_steps hb c hc (i + t) cm ct
        (by rw [hcol]; exact hcmc) (by rw [hcol]; exact hctc) (by omega)
      rw [hrow] at hSt
      have hst := (region2_step (hone (i + t) cm hcmc (by omega)) hSm hSt).2
      rw [hrow, hst, ih]
      omega

theorem antitone_of_step {p : Nat → Nat} {N : Nat} (hp : ∀ t, t < N → p (t + 1) ≤ p t) :
    ∀ {a b : Nat}, a ≤ b → b ≤ N → p b ≤ p a := by
  intro a b hab hbN
  induction b with
  | zero => have : a = 0 := by omega
            subst this; exact le_refl _
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with h | h
    · subst h; exact le_refl _
    · exact le_trans (hp b (by omega)) (ih (by omega) (by omega))

/-- **The rows above the root slot in a level-2 (M1) item** (10-kk Proposition 10.9): the marker
rule copies the nodes `u^{+t}` of `x` with left columns `p_t`, the official rule makes `Δ` more
stages and takes `p_{max(0, t - Δ)}`. As `p` does not increase, the marker list is equal or
(E)-smaller. -/
theorem stairs_emitLe {ctx : Context} (T : Row) (hR N Δ : Nat) (p : Nat → Nat)
    (hp : ∀ t, t < N → p (t + 1) ≤ p t) :
    EmitLe ctx ((List.range (N + 1)).map fun t => (⟨slot 2 T (hR + t), some (p t)⟩ : Emit))
      ((List.range (N + Δ + 1)).map fun t => (⟨slot 2 T (hR + t), some (p (t - Δ))⟩ : Emit)) := by
  apply emitLe_of_pointwise
  · simp
  · intro s h1 h2; simp
  · intro s h1 h2 hne
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range] at hne ⊢
    have hle : p s ≤ p (s - Δ) := antitone_of_step hp (by omega) (by omega)
    have hne' : p s ≠ p (s - Δ) := by
      intro he; apply hne; rw [he]
    exact legColumn_lt (lt_of_le_of_ne hle hne')

theorem eq_slot2 {S r : Row} {j : Nat} (h : inRegion 2 S r = true) (hc : r.coeff 0 = j) :
    r = slot 2 S j :=
  Recon.RowLaw.inRegion_one_iff.mp (Recon.RowLaw.inRegion_slot_iff (d := 0) |>.mpr ⟨h, hc⟩)

/-- **The run of a column through a level-2 region** (10-kk Fact 10.2): from a region node `u` of
column `x` up to the top `a` of the region in `x`, every height is taken, by consecutive cells. -/
theorem colRun {values : List Nat} {M : Mountain} (hb : build values = .ok M) {x : Nat} {S : Row}
    {u a : Ref × Cell} (hu : u ∈ realNodes M x) (huS : inRegion 2 S (official u.2.row) = true)
    (ha : topIn M x 2 S = some a) :
    (official u.2.row).coeff 0 ≤ (official a.2.row).coeff 0 ∧
    ∀ t, t ≤ (official a.2.row).coeff 0 - (official u.2.row).coeff 0 →
      ∃ v ∈ realNodes M x, v.1.index = u.1.index + t ∧
        official v.2.row = slot 2 S ((official u.2.row).coeff 0 + t) := by
  have hV := build_valid_of_success hb
  obtain ⟨ham, haS, hmax⟩ := Recon.RowLaw.topIn_spec ha
  have hiu := hmax u hu huS
  obtain ⟨hux, hu1, hucell⟩ := Classification.mem_realNodes hu
  obtain ⟨hax, ha1, hacell⟩ := Classification.mem_realNodes ham
  obtain ⟨col, hcol, hia, hcola⟩ := Classification.Proofs.ChainCorr.cell?_column hacell
  rw [hax] at hcol
  have huref : u.1 = ⟨x, u.1.index⟩ := by rw [← hux]
  have haref : a.1 = ⟨x, a.1.index⟩ := by rw [← hax]
  -- cells between `u` and `a`
  have hcellk : ∀ k (hk : k ≤ a.1.index), Reserve.cell? M ⟨x, k⟩ = some (col[k]'(by omega)) := by
    intro k hk
    simp [Reserve.cell?, hcol, Array.getElem?_eq_getElem (show k < col.size by omega)]
  have hmemk : ∀ k (_ : 1 ≤ k) (hk : k ≤ a.1.index),
      ((⟨x, k⟩ : Ref), col[k]'(by omega)) ∈ realNodes M x := fun k hk1 hk =>
    Classification.Proofs.CopyShape.mem_realNodes_of_cell' (hcellk k hk) hk1
  have hregk : ∀ k (hk1 : u.1.index ≤ k) (hk : k ≤ a.1.index),
      inRegion 2 S (official (col[k]'(by omega)).row) = true := by
    intro k hk1 hk
    have hm := hmemk k (by omega) hk
    rcases Nat.eq_or_lt_of_le hk1 with h | h
    · have : col[k]'(by omega) = u.2 := by
        subst h
        have := hcellk _ hk
        rw [← huref, hucell] at this
        exact (Option.some.inj this).symm
      rw [this]; exact huS
    rcases Nat.eq_or_lt_of_le hk with h' | h'
    · have : col[k]'(by omega) = a.2 := by
        subst h'
        have := hcellk _ hk
        rw [← haref, hacell] at this
        exact (Option.some.inj this).symm
      rw [this]; exact haS
    exact inRegion2_between huS haS (Total.realNodes_official_lt hV hu hm h)
      (Total.realNodes_official_lt hV hm ham h')
  have hrun := region2_run hb (by rw [← huref]; exact hucell) hu1 huS
  -- the height of `a`
  have hTa : (official a.2.row).coeff 0 =
      (official u.2.row).coeff 0 + (a.1.index - u.1.index) := by
    have := hrun (a.1.index - u.1.index) (ct := a.2)
      (by rw [show u.1.index + (a.1.index - u.1.index) = a.1.index by omega, ← haref]; exact hacell)
      haS
    exact this
  refine ⟨by omega, fun t ht => ?_⟩
  have htk : u.1.index + t ≤ a.1.index := by omega
  refine ⟨(⟨x, u.1.index + t⟩, col[u.1.index + t]'(by omega)), hmemk _ (by omega) htk, rfl, ?_⟩
  have hreg := hregk (u.1.index + t) (by omega) htk
  exact eq_slot2 hreg (hrun t (hcellk _ htk) hreg)

/-- A level-1 item without clean copy whose source node exists emits one pair, with the left column
of the source node. -/
theorem levelOneO_single {O : Oracles} {ctx : Context} {src tgt : Row} {off : Nat} {cb : Bool}
    {r : Ref} {c : Cell} {out : List Emit} (hn : nodeAt ctx.source ctx.x src = some (r, c))
    (h0 : src ≠ 0) (h : levelOneO O ctx ⟨src, tgt, none, off, cb⟩ = .ok out) :
    ∃ l, c.left = some l ∧ out = [⟨tgt, some l.column⟩] := by
  simp only [levelOneO, hn] at h
  rw [if_neg h0] at h
  cases hl : c.left with
  | none =>
    simp [leftColumn, Expansion.leftOf, hl, liftE, Except.mapError, bind, Except.bind, pure,
      Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  | some l =>
    rw [Recon.leftColumn_of hl] at h
    simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    exact ⟨l, rfl, h.symm⟩

/-- An official level-1 item with clean copy `C` emits one pair, with the left column of `(x, C)`. -/
theorem levelOneO_clean {ctx : Context} {src tgt C : Row} {off : Nat} {cb : Bool} {r' : Ref}
    {c' : Cell} {r : Ref} {c : Cell} {out : List Emit}
    (hs : nodeAt ctx.source ctx.x src = some (r', c')) (hn : nodeAt ctx.source ctx.x C = some (r, c))
    (h : levelOneO offOracles ctx ⟨src, tgt, some C, off, cb⟩ = .ok out) :
    ∃ l, c.left = some l ∧ out = [⟨tgt, some l.column⟩] := by
  simp only [levelOneO, hs, hn, offOracles] at h
  cases hl : c.left with
  | none =>
    simp [leftColumn, Expansion.leftOf, hl, liftE, Except.mapError, bind, Except.bind, pure,
      Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  | some l =>
    rw [Recon.leftColumn_of hl] at h
    simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    exact ⟨l, rfl, h.symm⟩

theorem flatten_singletons {α : Type} {f : Nat → α} :
    ∀ (L : List (List α)), (∀ k (hk : k < L.length), L[k] = [f k]) →
      L.flatten = (List.range L.length).map f
  | [], _ => rfl
  | x :: L, h => by
    have h0 := h 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    have ih := flatten_singletons (f := fun k => f (k + 1)) L (fun k hk => by
      have := h (k + 1) (by simp; omega)
      simpa using this)
    rw [List.flatten_cons, h0, ih, List.length_cons, List.range_succ_eq_map]
    simp [List.map_map, Function.comp_def]

theorem emitLe_prepend {ctx : Context} {A B : List Emit} (h : EmitLe ctx A B) (P : List Emit) :
    EmitLe ctx (P ++ A) (P ++ B) := by
  rcases h with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (h.prepend P)

theorem levelOneO_none (O O' : Oracles) (ctx : Context) {it : Item} (h : it.clean = none) :
    levelOneO O ctx it = levelOneO O' ctx it := by
  unfold levelOneO
  cases nodeAt ctx.source ctx.x it.source <;> simp [h]

theorem getElem_of_cell? {M : Mountain} {c k : Nat} {cell : Cell}
    (h : Reserve.cell? M ⟨c, k⟩ = some cell) : ∃ hc : c < M.size, M[c][k]? = some cell := by
  obtain ⟨col, hcol, hk, hget⟩ := Classification.Proofs.ChainCorr.cell?_column h
  have hc : c < M.size := (Array.getElem?_eq_some_iff.mp hcol).1
  refine ⟨hc, ?_⟩
  have hM : M[c] = col := by rw [Array.getElem?_eq_getElem hc] at hcol; exact Option.some.inj hcol
  simp only at hk hget
  rw [hM, Array.getElem?_eq_getElem hk, hget]

theorem slot2_ne_zero {S : Row} {j : Nat} (hj : 1 ≤ j) : slot 2 S j ≠ 0 := by
  intro h
  have := Classification.coeff_slot_at (d := 2) (base := S) (j := j) (le_refl _)
  rw [h] at this
  simp at this
  omega

set_option maxHeartbeats 2000000 in
/-- **(M1) at level 2** (10-kk Proposition 10.9, case (M1)). -/
theorem m1Level2 {values : List Nat} {ctx : Context} (hb : build values = .ok ctx.source)
    {it : Item} {a b : List Emit}
    (hmk : mkAscends ctx (topIn ctx.source ctx.rootColumn 2 it.source) = .ok false)
    (hoff : ascends ctx (topIn ctx.source ctx.rootColumn 2 it.source) = .ok true)
    (hMD : heightOf 2 (topIn ctx.source ctx.rootColumn 2 it.source) ≤
      heightOf 2 (topIn ctx.source ctx.lastColumn 2 it.source))
    (ha : runItemO mkOracles ctx 2 it = .ok a) (hb' : runItemO offOracles ctx 2 it = .ok b) :
    EmitLe ctx a b := by
  -- the root node `ρ` and the node `u = (x, ρ)`
  cases hrho : topIn ctx.source ctx.rootColumn 2 it.source with
  | none => rw [hrho] at hoff; simp [ascends, pure, Except.pure] at hoff
  | some ρ =>
  obtain ⟨ρr, ρc⟩ := ρ
  have hρS : inRegion 2 it.source (official ρc.row) = true := Classification.topIn_inRegion hrho
  rw [hrho] at hmk hoff hMD
  cases hn : nodeAt ctx.source ctx.x (official ρc.row) with
  | none =>
    simp [mkAscends, hoff, hn, bind, Except.bind, pure, Except.pure] at hmk
  | some uu =>
  obtain ⟨uRef, uc⟩ := uu
  have hreach : reachesRoot ctx.source ctx.rootColumn (ctx.x + 1) uRef = .ok false := by
    simpa [mkAscends, hoff, hn, bind, Except.bind, pure, Except.pure] using hmk
  have hR1 : 1 ≤ (official ρc.row).coeff 0 := by
    by_contra h0
    have href : referenceRow (official ρc.row) = official ρc.row := by
      unfold referenceRow; rw [if_neg (by omega)]
    simp only [ascends, href, hn] at hoff
    rw [hoff] at hreach
    cases hreach
  obtain ⟨hum, hurow⟩ := Recon.RowLaw.nodeAt_spec hn
  have huS : inRegion 2 it.source (official uc.row) = true := by rw [hurow]; exact hρS
  -- the top `a` of the region in column `x`
  cases htop : topIn ctx.source ctx.x 2 it.source with
  | none =>
    exfalso
    unfold topIn at htop
    rw [List.getLast?_eq_none_iff, List.filter_eq_nil_iff] at htop
    have := htop _ hum
    simp only at this
    rw [huS] at this
    exact this rfl
  | some aa =>
  obtain ⟨aRef, aCell⟩ := aa
  obtain ⟨hRT, hrun⟩ := colRun hb hum huS htop
  simp only [hurow] at hRT hrun
  -- the children
  simp only [runItemO, bind, Except.bind, pure, Except.pure] at ha hb'
  cases hcm : childItemsO mkOracles ctx 2 it with
  | error e => rw [hcm] at ha; cases ha
  | ok cm =>
  cases hco : childItemsO offOracles ctx 2 it with
  | error e => rw [hco] at hb'; cases hb'
  | ok co =>
  rw [hcm] at ha
  rw [hco] at hb'
  simp only at ha hb'
  cases hom : cm.mapM (levelOneO mkOracles ctx) with
  | error e => rw [hom] at ha; cases ha
  | ok outm =>
  cases hoo : co.mapM (levelOneO offOracles ctx) with
  | error e => rw [hoo] at hb'; cases hb'
  | ok outo =>
  rw [hom] at ha
  rw [hoo] at hb'
  simp only [Except.ok.injEq] at ha hb'
  subst ha hb'
  unfold childItemsO at hcm hco
  simp only [mkOracles, offOracles, hrho, htop, hmk, hoff, bind, Except.bind,
    Bool.false_eq_true, not_false_eq_true, if_true, not_true_eq_false, if_false, ↓reduceIte] at hcm hco
  split at hcm
  · simp [throw, throwThe, MonadExceptOf.throw] at hcm
  rename_i hnot
  simp only [not_or, Bool.not_eq_true, ne_eq, not_not] at hnot
  obtain ⟨hcl, hof, hcbf⟩ := hnot
  have hclnone : it.clean = none := by
    cases hc : it.clean with
    | none => rfl
    | some _ => rw [hc] at hcl; simp at hcl
  simp only [pure, Except.pure, Except.ok.injEq] at hcm
  subst hcm
  rw [hclnone] at hco
  simp only [hcbf, Bool.false_eq_true, not_false_eq_true, if_true, pure, Except.pure,
    Except.ok.injEq] at hco
  subst hco
  -- names
  have hHR : heightOf 2 (some (ρr, ρc)) = (official ρc.row).coeff 0 := rfl
  have hHT : height 2 (official aCell.row) = (official aCell.row).coeff 0 := rfl
  rw [hHR] at hMD
  generalize hcut : heightOf 2 (topIn ctx.source ctx.lastColumn 2 it.source) = hCut at hMD hoo
  rw [hHT] at hom
  rw [hHR, hHT] at hoo
  generalize hRdef : (official ρc.row).coeff 0 = hR at hMD hoo hom hR1 hRT hrun
  generalize hTdef : (official aCell.row).coeff 0 = hT at hoo hom hRT hrun
  have hlift : ((hCut : Int) - (hR : Int)) * (ctx.block : Int) = (((hCut - hR) * ctx.block : Nat) : Int) := by
    rw [Nat.cast_mul, Nat.cast_sub hMD]
  rw [hlift] at hoo
  generalize hΔ : (hCut - hR) * ctx.block = Δ at hoo
  have hlenco : (↑hT + ↑Δ + 1 : Int).toNat = hT + Δ + 1 := by omega
  rw [hlenco] at hoo
  obtain ⟨hlm, hallm⟩ := Classification.mapM_except_spec _ _ _ hom
  obtain ⟨hlo, hallo⟩ := Classification.mapM_except_spec _ _ _ hoo
  simp only [List.length_map, List.length_range] at hlm hlo
  -- the left columns of the nodes of `x` at the slots
  let p : Nat → Nat := fun j => match nodeAt ctx.source ctx.x (slot 2 it.source j) with
    | some (_, c) => (match c.left with | some l => l.column | none => 0)
    | none => 0
  have hmkfact : ∀ t (ht : t ≤ hT - hR), ∃ v ∈ realNodes ctx.source ctx.x,
      v.1.index = uRef.index + t ∧ nodeAt ctx.source ctx.x (slot 2 it.source (hR + t)) = some v ∧
      ∃ l, v.2.left = some l ∧ p (hR + t) = l.column ∧
      ∀ h : hR + t < outm.length, outm[hR + t] = [⟨slot 2 it.target (hR + t), some l.column⟩] := by
    intro t ht
    obtain ⟨v, hv, hvi, hvrow⟩ := hrun t ht
    have hvn : nodeAt ctx.source ctx.x (slot 2 it.source (hR + t)) = some v := by
      rw [← hvrow]; exact Recon.JumpLaw.nodeAt_eq_of_mem hb hv
    have hlen : hR + t < (List.range (hT + 1)).length := by simp; omega
    have h1 := hallm (hR + t) (by simp; omega) (by omega)
    simp only [List.getElem_map, List.getElem_range] at h1
    obtain ⟨vr, vc⟩ := v
    obtain ⟨l, hl, hout⟩ := levelOneO_single hvn (slot2_ne_zero (by omega)) h1
    refine ⟨(vr, vc), hv, hvi, hvn, l, hl, ?_, fun _ => hout⟩
    simp only [p, hvn, hl]
  -- the node `u` is the node of `x` at the root slot
  have hslotR : slot 2 it.source hR = official ρc.row := (eq_slot2 hρS hRdef).symm
  -- the official outputs above the root slot
  have hofffact : ∀ j (hj : hR ≤ j) (hj' : j < outo.length),
      outo[j] = [⟨slot 2 it.target j, some (p (hR + (j - hR - Δ)))⟩] := by
    intro j hj hj'
    have h1 := hallo j (by simp; omega) hj'
    simp only [List.getElem_map, List.getElem_range, if_neg (show ¬ j < hR by omega)] at h1
    by_cases hc : (j : Int) < ↑hR + ↑Δ + 1
    · rw [if_pos hc] at h1
      obtain ⟨v, _, _, hvn, l, hl, hpl, _⟩ := hmkfact 0 (by omega)
      rw [Nat.add_zero, hslotR, hn] at hvn
      cases hvn
      obtain ⟨l', hl', hout⟩ := levelOneO_clean (by rw [hslotR]; exact hn) hn h1
      rw [hl] at hl'
      cases hl'
      rw [hout, show j - hR - Δ = 0 by omega, hpl]
    · rw [if_neg hc] at h1
      have hjt : ((j : Int) - ↑Δ).toNat = hR + (j - hR - Δ) := by omega
      rw [hjt] at h1
      obtain ⟨v, _, _, hvn, l, hl, hpl, _⟩ := hmkfact (j - hR - Δ) (by omega)
      obtain ⟨vr, vc⟩ := v
      obtain ⟨l', hl', hout⟩ := levelOneO_single hvn (slot2_ne_zero (by omega)) h1
      simp only at hl
      rw [hl] at hl'
      cases hl'
      rw [hout, hpl]
  -- the common outputs below the root slot
  have hpre : ∀ j (hj : j < hR) (h1 : j < outm.length) (h2 : j < outo.length), outm[j] = outo[j] := by
    intro j hj h1 h2
    have hm := hallm j (by simp; omega) h1
    have ho := hallo j (by simp; omega) h2
    simp only [List.getElem_map, List.getElem_range, if_pos hj] at hm ho
    rw [levelOneO_none mkOracles offOracles ctx rfl, ho] at hm
    exact (Except.ok.inj hm).symm
  -- monotonicity of the left columns
  have hp : ∀ t, t < hT - hR → p (hR + (t + 1)) ≤ p (hR + t) := by
    intro t ht
    obtain ⟨v, hv, hvi, _, l, hl, hpl, _⟩ := hmkfact t (by omega)
    obtain ⟨w, hw, hwi, _, l', hl', hpl', _⟩ := hmkfact (t + 1) (by omega)
    rw [hpl, hpl']
    obtain ⟨hvx, hv1, hvc⟩ := Classification.mem_realNodes hv
    obtain ⟨hwx, _, hwc⟩ := Classification.mem_realNodes hw
    have hvref : v.1 = ⟨ctx.x, uRef.index + t⟩ := by
      obtain ⟨⟨c1, i1⟩, _⟩ := v
      simp only at hvx hvi ⊢
      rw [hvx, hvi]
    have hwref : w.1 = ⟨ctx.x, uRef.index + t + 1⟩ := by
      obtain ⟨⟨c1, i1⟩, _⟩ := w
      simp only at hwx hwi ⊢
      rw [hwx, hwi]
      rfl
    rw [hvref] at hvc hv1
    rw [hwref] at hwc
    obtain ⟨hc, hvg⟩ := getElem_of_cell? hvc
    obtain ⟨_, hwg⟩ := getElem_of_cell? hwc
    exact parent_column_le_left hb hc hvg hwg (by simp only at hv1; omega) hl' hl
  -- assembly
  rw [← List.take_append_drop hR outm, ← List.take_append_drop hR outo, List.flatten_append,
    List.flatten_append]
  have htake : outm.take hR = outo.take hR := by
    apply List.ext_getElem (by simp; omega)
    intro j h1 h2
    simp only [List.length_take] at h1 h2
    simp only [List.getElem_take]
    exact hpre j (by omega) (by omega) (by omega)
  rw [htake]
  apply emitLe_prepend
  have hdm : (outm.drop hR).flatten =
      (List.range (hT - hR + 1)).map fun t => (⟨slot 2 it.target (hR + t), some (p (hR + t))⟩ : Emit) := by
    have hdlen : (outm.drop hR).length = hT - hR + 1 := by
      simp only [List.length_drop]
      omega
    rw [flatten_singletons (f := fun t => (⟨slot 2 it.target (hR + t), some (p (hR + t))⟩ : Emit)),
      hdlen]
    · intro k hk
      simp only [List.length_drop] at hk
      simp only [List.getElem_drop]
      obtain ⟨_, _, _, _, l, _, hpl, hout⟩ := hmkfact k (by omega)
      rw [hout (by omega), hpl]
  have hdlo : (outo.drop hR).length = hT - hR + Δ + 1 := by
    simp only [List.length_drop]
    omega
  have hdo : (outo.drop hR).flatten =
      (List.range (hT - hR + Δ + 1)).map fun t =>
        (⟨slot 2 it.target (hR + t), some (p (hR + (t - Δ)))⟩ : Emit) := by
    rw [flatten_singletons (f := fun t =>
      (⟨slot 2 it.target (hR + t), some (p (hR + (t - Δ)))⟩ : Emit)), hdlo]
    · intro k hk
      simp only [List.length_drop] at hk
      simp only [List.getElem_drop]
      rw [hofffact (hR + k) (by omega) (by omega), show hR + k - hR - Δ = k - Δ by omega]
  rw [hdm, hdo]
  exact stairs_emitLe (ctx := ctx) it.target hR (hT - hR) Δ (fun t => p (hR + t)) hp

end WyPto.Cmp

#print axioms WyPto.Cmp.region2_run
#print axioms WyPto.Cmp.stairs_emitLe
#print axioms WyPto.Cmp.colRun
#print axioms WyPto.Cmp.m1Level2
