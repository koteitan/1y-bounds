import WyPto.Cmp.ItemTree
import WyPto.Official.Recon.RowLawLower

/-!
# (E) for a whole column (notes/10-kk.md, Propositions 10.8 and 10.9)

The emitted pairs of a column are the outputs of the first items `lowerItems τ` (regions below the
top row `τ`, in row order), followed by the nodes of rows `≥ τ` of the source column, which do not
depend on the oracles. Item by item the marker output is equal or (E)-smaller
(`runItemO_emitLe`, with the (M1) leaf `HypM1Item`), so the whole list is (`emitsO_emitLe`).
-/

namespace WyPto.Cmp

open OmegaY OmegaY.Canonical OmegaY.Official
open OmegaY.Official.Classification (mapM_except_spec)
open OmegaY.Expansion.Dynamics (Expr)

/-! ## The two loops of `emitsO` -/

/-- A loop that appends the outputs of `g` is the flattened `mapM`. -/
theorem forIn_accum {α β ε : Type} (g : α → Except ε (List β))
    (f : α → List β → Except ε (ForInStep (List β)))
    (hf : ∀ x s, (∀ v, g x = .ok v → f x s = .ok (.yield (s ++ v))) ∧
      (∀ e, g x = .error e → f x s = .error e)) :
    ∀ (l : List α) (init r : List β), forIn l init f = .ok r →
      ∃ ys, l.mapM g = .ok ys ∧ r = init ++ ys.flatten
  | [], init, r, h => by
      simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
      exact ⟨[], rfl, by simp [h]⟩
  | x :: l, init, r, h => by
      simp only [List.forIn_cons] at h
      cases hg : g x with
      | error err => simp [(hf x init).2 err hg, bind, Except.bind] at h
      | ok v =>
        simp only [(hf x init).1 v hg, bind, Except.bind] at h
        obtain ⟨ys, hys, hr⟩ := forIn_accum g f hf l (init ++ v) r h
        refine ⟨v :: ys, ?_, by simp [hr]⟩
        simp [List.mapM_cons, hg, hys, bind, Except.bind, pure, Except.pure]

/-- A loop whose body appends a list that does not depend on the accumulator. -/
theorem forIn_indep {α β ε : Type} (P : β → Prop) (f : α → List β → Except ε (ForInStep (List β)))
    (hf : ∀ x, (∃ e : List β, (∀ y ∈ e, P y) ∧ ∀ s, f x s = .ok (.yield (s ++ e))) ∨
      (∀ s, ∃ err, f x s = .error err)) :
    ∀ (l : List α) (v r : List β), forIn l v f = .ok r →
      ∃ U, (∀ y ∈ U, P y) ∧ r = v ++ U ∧ ∀ v' r', forIn l v' f = .ok r' → r' = v' ++ U
  | [], v, r, h => by
      simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
      refine ⟨[], by simp, by simp [h], fun v' r' h' => ?_⟩
      simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h'
      simp [h']
  | x :: l, v, r, h => by
      rcases hf x with ⟨e, hP, he⟩ | herr
      · simp only [List.forIn_cons, he, bind, Except.bind] at h
        obtain ⟨U, hU, hr, hall⟩ := forIn_indep P f hf l (v ++ e) r h
        refine ⟨e ++ U, fun y hy => ?_, by simp [hr], fun v' r' h' => ?_⟩
        · rcases List.mem_append.mp hy with hy | hy
          · exact hP y hy
          · exact hU y hy
        · simp only [List.forIn_cons, he, bind, Except.bind] at h'
          simp [hall (v' ++ e) r' h']
      · obtain ⟨err, herr⟩ := herr v
        simp [List.forIn_cons, herr, bind, Except.bind] at h

/-! ## The regions of the first items -/

theorem lowerRegion {τ : Row} {k j : Nat} {r : Row}
    (h : inRegion (k + 1) (slot (k + 2) τ j) r = true) :
    r.coeff k = j ∧ ∀ e, k < e → r.coeff e = τ.coeff e := by
  have h1 := Recon.RowLaw.inRegion_iff'.mp h
  refine ⟨?_, fun e he => ?_⟩
  · rw [h1 k (by omega)]
    exact Recon.RowLaw.slot_coeff_at k τ j
  · rw [h1 e (by omega)]
    exact Recon.RowLaw.slot_coeff_high he

/-- The regions of the first items are ordered along the list. -/
theorem lowerItems_ordered (τ : Row) :
    (lowerItems τ).Pairwise (fun p p' => ∀ r r', inRegion p.1 p.2.target r = true →
      inRegion p'.1 p'.2.target r' = true → r < r') := by
  unfold lowerItems
  rw [List.pairwise_flatMap]
  refine ⟨fun k _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    refine (List.pairwise_lt_range (n := τ.coeff k)).imp fun {j j'} hjj r r' hr hr' => ?_
    obtain ⟨hrk, hrh⟩ := lowerRegion hr
    obtain ⟨hrk', hrh'⟩ := lowerRegion hr'
    refine Row.lt_iff.mpr ⟨k, fun e he => by rw [hrh e he, hrh' e he], ?_⟩
    omega
  · rw [List.pairwise_reverse]
    refine (List.pairwise_lt_range (n := len τ)).imp fun {k2 k1} hk x hx y hy r r' hr hr' => ?_
    obtain ⟨j1, hj1, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j2, _, rfl⟩ := List.mem_map.mp hy
    simp only [List.mem_range] at hj1
    obtain ⟨hrk, hrh⟩ := lowerRegion hr
    obtain ⟨_, hrh'⟩ := lowerRegion hr'
    refine Row.lt_iff.mpr ⟨k1, fun e he => by rw [hrh e he, hrh' e (by omega)], ?_⟩
    rw [hrk, hrh' k1 hk]
    exact hj1

theorem lowerItems_lt (τ : Row) : ∀ p ∈ lowerItems τ, ∀ r, inRegion p.1 p.2.target r = true →
    r < τ := by
  intro p hp r hr
  obtain ⟨k, j, _, hj, rfl⟩ := Recon.RowLaw.mem_lowerItems hp
  obtain ⟨hrk, hrh⟩ := lowerRegion hr
  exact Row.lt_iff.mpr ⟨k, fun e he => hrh e he, by rw [hrk]; exact hj⟩

/-! ## The whole column -/

/-- **(E) for the emitted pairs of a column**, given the (M1) leaf. -/
theorem emitsO_emitLe {values : List Nat} {ctx : Context} (hb : build values = .ok ctx.source)
    {τ : Row} (hM1 : HypM1Item ctx τ) {a b : List Emit} (ha : emitsO mkOracles ctx τ = .ok a)
    (hb' : emitsO offOracles ctx τ = .ok b) : EmitLe ctx a b := by
  unfold emitsO at ha hb'
  simp only [bind, Except.bind, pure, Except.pure] at ha hb'
  -- the lower loop
  split at ha
  · cases ha
  rename_i lm hlm
  split at hb'
  · cases hb'
  rename_i lo hlo
  obtain ⟨ysm, hysm, rfl⟩ := forIn_accum (fun x : Nat × Item => runItemO mkOracles ctx x.1 x.2) _
    (fun x s => ⟨fun v hv => by simp [hv], fun e he => by simp [he]⟩)
    _ _ _ hlm
  obtain ⟨yso, hyso, rfl⟩ := forIn_accum (fun x : Nat × Item => runItemO offOracles ctx x.1 x.2) _
    (fun x s => ⟨fun v hv => by simp [hv], fun e he => by simp [he]⟩)
    _ _ _ hlo
  -- the upper loop
  split at ha
  · cases ha
  rename_i um hum
  split at hb'
  · cases hb'
  rename_i uo huo
  simp only [Except.ok.injEq] at ha hb'
  subst ha hb'
  have hupper := forIn_indep (ε := Error) (fun y : Emit => τ ≤ y.row) _ ?hf _ _ _ hum
  case hf =>
    intro x
    by_cases hc : τ ≤ official x.2.row
    · cases hl : leftColumn x.2 with
      | error err => exact Or.inr fun s => ⟨err, by simp [hc]⟩
      | ok v => exact Or.inl ⟨[{ row := official x.2.row, leftColumn := some v }],
          by simp [hc], fun s => by simp [hc]⟩
    · exact Or.inl ⟨[], by simp, fun s => by simp [hc]⟩
  obtain ⟨U, hU, hum', hall⟩ := hupper
  have huo' := hall _ _ huo
  rw [hum', huo']
  simp only [List.nil_append]
  -- the lower lists
  obtain ⟨hlm, hallm⟩ := mapM_except_spec _ _ _ hysm
  obtain ⟨hlo, hallo⟩ := mapM_except_spec _ _ _ hyso
  have hlow : EmitLe ctx ysm.flatten yso.flatten := by
    apply flatten_emitLe ysm yso (by omega)
    · intro k hk hk'
      have h1 := hallm k (by omega) hk
      have h2 := hallo k (by omega) hk'
      exact runItemO_emitLe hb hM1 _ _ _ _ (Reach.base (List.getElem_mem (by omega))) h1 h2
    · intro k k' hk hk' hlt x hx y hy
      have hk1 : k < (lowerItems τ).length := by omega
      have hk1' : k' < (lowerItems τ).length := by omega
      have hrx := runItemO_rows _ ctx _ _ _ (hallm k' hk1' hk') x hx
      have hry := runItemO_rows _ ctx _ _ _ (hallo k hk1 hk) y hy
      exact List.pairwise_iff_getElem.mp (lowerItems_ordered τ) k k' hk1 hk1' hlt _ _ hry hrx
  rcases hlow with heq | hlt
  · exact Or.inl (by rw [heq])
  · refine Or.inr (hlt.append U U fun x hx y hy => ?_)
    have hxτ : τ ≤ x.row := hU x (List.mem_of_mem_head? hx)
    obtain ⟨l, hl, hyl⟩ := List.mem_flatten.mp hy
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
    have hk1 : k < (lowerItems τ).length := by omega
    have hry := runItemO_rows _ ctx _ _ _ (hallo k hk1 hk) y hyl
    exact lt_of_lt_of_le (lowerItems_lt τ _ (List.getElem_mem hk1) _ hry) hxτ

/-! ## The top -/

/-- **(M1) at the columns of the official run.** -/
def HypM1 : Prop :=
  ∀ (v : Expr), WyPto.Dyn.Generated v → ∀ m, 0 < m → ∀ (Ro M : Mountain) (col : Column)
    (t : Cell) (root : Ref) (X : Nat),
    Official.expandDiagram v.val m = .ok Ro →
    Canonical.build v.val = .ok M → M[M.size - 1]? = some col → col.back? = some t →
    t.left = some root → official t.row ≠ 0 → root.column < M.size - 1 →
    M.size - 1 ≤ X → X < Ro.size → AgreeBefore M Ro root (official t.row) X →
    HypM1Item (ctxAt M root.column (M.size - 1) (Ro.extract 0 X) X) (official t.row)

/-- **(E) from the (M1) leaf** (10-kk Propositions 10.8, 10.9: (M2), (M3) and the item tree). -/
theorem hypE_of_M1 (h : HypM1) : HypE := by
  intro v hv m hm Ro M col t root X a b hRo hM hcol ht hroot hτ hcr hX0 hXs hag ha hb hne
  rcases emitsO_emitLe (values := v.val) hM
      (h v hv m hm Ro M col t root X hRo hM hcol ht hroot hτ hcr hX0 hXs hag) ha hb with heq | hlt
  · exact absurd heq hne
  · exact hlt

/-- **Top.** `|official ω-Y| = |weak ω-Y|` from (R_mk), the (M1) leaf and (TR⁺). -/
theorem omegaType_eq_weak_of_Rmk_M1_TR (hR : HypRmk) (hM1 : HypM1) (htr : WyPto.Chain.HypTRw) :
    WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_Rmk_E_TR hR (hypE_of_M1 hM1) htr

end WyPto.Cmp

#print axioms WyPto.Cmp.emitsO_emitLe
#print axioms WyPto.Cmp.omegaType_eq_weak_of_Rmk_M1_TR
