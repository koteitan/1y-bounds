import WyPto.Cmp.M1Final
import WyPto.Official.Recon.JumpLawBlock0
import WyPto.Official.Recon.LowerBndRows

/-!
# The leaf (S₂) (notes/10-kk.md, Lemma 10.12, Lemma 10.13, Proposition 10.14)

At the first column `X` where the marker rule and the official rule differ, take an (M1) item of
level `≥ 3`, with root top `ρ = (c_r, C)` and `u = (x, C)`. If the node `w` right above `u` had its
parent column equal to the parent column `c¹` of `u` (it is never larger, (M2)), then the in-row
parent of `u` is `(c¹, C)`, and at the column `X' = c¹ + i·w` (before `X`) the same region is an
(M1) item too (Lemma 10.12: it is reached as an aligned item without clean source). There the
official output is strictly (E)-larger (`m1High`), so the two columns at `X'` differ
(Lemma 10.13), against the choice of `X`.

This file proves:

* `flatten_parts_eq`: equal concatenations of item outputs, item by item (E)-ordered, are equal
  item by item;
* `reach_eq`: if the two rules give the same column, every reached item of level `≥ 2` gives the
  same output in both rules (given the strict (M1) at level `≥ 3`);
-/

namespace WyPto.Cmp

open OmegaY OmegaY.Canonical OmegaY.Official
open OmegaY.Expansion.Dynamics (Expr)

theorem emitLt_irrefl {ctx : Context} (a : List Emit) : ¬ EmitLt ctx a a := by
  rintro ⟨k, _, hk⟩
  rcases hk with ⟨h1, y, h2⟩ | ⟨x, y, h1, h2, h3⟩
  · rw [h1] at h2; cases h2
  · rw [h1, Option.some.injEq] at h2
    subst h2
    rcases h3 with h | ⟨_, h⟩ <;> exact lt_irrefl _ h

/-- **Equal concatenations are equal item by item** when the items are (E)-ordered and separated
by rows. -/
theorem flatten_parts_eq {ctx : Context} (as bs : List (List Emit)) (hlen : as.length = bs.length)
    (hle : ∀ k (ha : k < as.length) (hb : k < bs.length), EmitLe ctx as[k] bs[k])
    (hsep : ∀ k k' (hk : k < bs.length) (hk' : k' < as.length), k < k' →
      ∀ x ∈ as[k'], ∀ y ∈ bs[k], y.row < x.row)
    (heq : as.flatten = bs.flatten) :
    ∀ k (ha : k < as.length) (hb : k < bs.length), as[k] = bs[k] := by
  classical
  by_contra hne
  push Not at hne
  have hex : ∃ k, ∃ (ha : k < as.length) (hb : k < bs.length), as[k] ≠ bs[k] := hne
  let k := Nat.find hex
  obtain ⟨hka, hkb, hk⟩ := Nat.find_spec hex
  have hmin : ∀ j (h1 : j < as.length) (h2 : j < bs.length), j < k → as[j] = bs[j] := by
    intro j h1 h2 hj
    have := Nat.find_min hex hj
    push Not at this
    exact this h1 h2
  have hlt : EmitLt ctx as[k] bs[k] := (hle k hka hkb).resolve_left hk
  have := flatten_emitLt_at as bs k hka hkb
    (fun j h1 h2 hj => Or.inl (hmin j h1 h2 hj)) hlt
    (fun j k' hj hk' hjk _ => hsep j k' hj hk' hjk)
  rw [heq] at this
  exact emitLt_irrefl _ this

set_option maxHeartbeats 1000000 in
/-- **The same column, item by item.** If the two rules emit the same pairs at a column, every
reached item of level `≥ 2` emits the same pairs in both rules, given (E) item by item and the
strict (E) of the (M1) items of level `≥ 3`. -/
theorem reach_eq {values : List Nat} {ctx : Context} (hb : build values = .ok ctx.source)
    {τ : Row} (hM1 : HypM1Item ctx τ)
    (hstrict : ∀ (d : Nat) (it : Item) (a b : List Emit), Reach ctx τ d it → 3 ≤ d →
      mkAscends ctx (topIn ctx.source ctx.rootColumn d it.source) = .ok false →
      ascends ctx (topIn ctx.source ctx.rootColumn d it.source) = .ok true →
      runItemO mkOracles ctx d it = .ok a → runItemO offOracles ctx d it = .ok b →
      EmitLt ctx a b)
    {A : List Emit} (hA : emitsO mkOracles ctx τ = .ok A) (hA' : emitsO offOracles ctx τ = .ok A) :
    ∀ {d : Nat} {it : Item}, Reach ctx τ d it → 2 ≤ d →
      ∃ a, runItemO mkOracles ctx d it = .ok a ∧ runItemO offOracles ctx d it = .ok a := by
  intro d it hr
  induction hr with
  | @base d it h =>
    intro _
    have ha := hA
    have hb' := hA'
    unfold emitsO at ha hb'
    simp only [bind, Except.bind, pure, Except.pure] at ha hb'
    split at ha
    · cases ha
    rename_i lm hlm
    split at hb'
    · cases hb'
    rename_i lo hlo
    obtain ⟨ysm, hysm, rfl⟩ := forIn_accum (fun x : Nat × Item => runItemO mkOracles ctx x.1 x.2)
      _ (fun x s => ⟨fun v hv => by simp [hv], fun e he => by simp [he]⟩) _ _ _ hlm
    obtain ⟨yso, hyso, rfl⟩ := forIn_accum (fun x : Nat × Item => runItemO offOracles ctx x.1 x.2)
      _ (fun x s => ⟨fun v hv => by simp [hv], fun e he => by simp [he]⟩) _ _ _ hlo
    split at ha
    · cases ha
    rename_i um hum
    split at hb'
    · cases hb'
    rename_i uo huo
    simp only [Except.ok.injEq] at ha hb'
    have hupper := forIn_indep (ε := Error) (fun y : Emit => τ ≤ y.row) _ ?hf _ _ _ hum
    case hf =>
      intro x
      by_cases hc : τ ≤ official x.2.row
      · cases hl : leftColumn x.2 with
        | error err => exact Or.inr fun s => ⟨err, by simp [hc]⟩
        | ok v => exact Or.inl ⟨[{ row := official x.2.row, leftColumn := some v }],
            by simp [hc], fun s => by simp [hc]⟩
      · exact Or.inl ⟨[], by simp, fun s => by simp [hc]⟩
    obtain ⟨U, _, hum', hall⟩ := hupper
    have huo' := hall _ _ huo
    rw [hum'] at ha
    rw [huo'] at hb'
    simp only [List.nil_append] at ha hb'
    have hflat : ysm.flatten = yso.flatten := by
      have := ha.trans hb'.symm
      exact List.append_cancel_right this
    obtain ⟨hlm, hallm⟩ := Classification.mapM_except_spec _ _ _ hysm
    obtain ⟨hlo, hallo⟩ := Classification.mapM_except_spec _ _ _ hyso
    have hparts := flatten_parts_eq ysm yso (by omega)
      (fun k hk hk' => runItemO_emitLe hb hM1 _ _ _ _
        (Reach.base (List.getElem_mem (by omega))) (hallm k (by omega) hk) (hallo k (by omega) hk'))
      (fun k k' hk hk' hlt x hx y hy => by
        have hk1 : k < (lowerItems τ).length := by omega
        have hk1' : k' < (lowerItems τ).length := by omega
        have hrx := runItemO_rows _ ctx _ _ _ (hallm k' hk1' hk') x hx
        have hry := runItemO_rows _ ctx _ _ _ (hallo k hk1 hk) y hy
        exact List.pairwise_iff_getElem.mp (lowerItems_ordered τ) k k' hk1 hk1' hlt _ _ hry hrx)
      hflat
    obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem h
    refine ⟨ysm[k]'(by omega), ?_, ?_⟩
    · have := hallm k hk (by omega)
      simp only [hkeq] at this
      exact this
    · have := hallo k hk (by omega)
      simp only [hkeq] at this
      rw [this, hparts k (by omega) (by omega)]
  | @child d it c cs hpar hcs hc ih =>
    intro hd
    obtain ⟨a, ha, hb'⟩ := ih (by omega)
    -- the (M1) decisions agree at the parent
    have hagree : ∀ bm bo, mkAscends ctx (topIn ctx.source ctx.rootColumn (d + 2) it.source)
        = .ok bm → ascends ctx (topIn ctx.source ctx.rootColumn (d + 2) it.source) = .ok bo →
        bm = bo := by
      intro bm bo hbm hbo
      cases bm with
      | true => rw [mkAscends_imp hbm] at hbo; exact Except.ok.inj hbo
      | false =>
        cases bo with
        | false => rfl
        | true =>
          exact absurd (hstrict (d + 2) it a a hpar (by omega) hbm hbo ha hb') (emitLt_irrefl _)
    simp only [runItemO, bind, Except.bind, pure, Except.pure] at ha hb'
    rw [hcs] at ha
    simp only at ha
    cases hco : childItemsO offOracles ctx (d + 2) it with
    | error e => rw [hco] at hb'; cases hb'
    | ok co =>
    rw [hco] at hb'
    simp only at hb'
    cases hom : cs.mapM (runItemO mkOracles ctx (d + 1)) with
    | error e => rw [hom] at ha; cases ha
    | ok outm =>
    cases hoo : co.mapM (runItemO offOracles ctx (d + 1)) with
    | error e => rw [hoo] at hb'; cases hb'
    | ok outo =>
    rw [hom] at ha
    rw [hoo] at hb'
    simp only [Except.ok.injEq] at ha hb'
    obtain ⟨t, ht⟩ := childItemsO_prefix hb hagree hcs hco
    obtain ⟨hlm, hallm⟩ := Classification.mapM_except_spec _ _ _ hom
    obtain ⟨hlo, hallo⟩ := Classification.mapM_except_spec _ _ _ hoo
    have hco_len : co.length = cs.length + t.length := by rw [← ht, List.length_append]
    have hcoget : ∀ k (hk : k < cs.length) (hk' : k < co.length), co[k] = cs[k] := by
      intro k hk hk'
      simp only [← ht]
      exact List.getElem_append_left hk
    have hinc := (childItemsO_targets hco).2
    set as := outm ++ t.map (fun _ => ([] : List Emit)) with has
    have hflat : as.flatten = outm.flatten := by
      rw [has, List.flatten_append]
      have : (t.map (fun _ => ([] : List Emit))).flatten = [] := by
        rw [List.flatten_eq_nil_iff]; intro l hl; simp at hl; exact hl.2
      rw [this, List.append_nil]
    have has_len : as.length = outo.length := by
      rw [has, List.length_append, List.length_map]; omega
    have hasget : ∀ k (hk : k < outm.length) (hk' : k < as.length), as[k] = outm[k] := by
      intro k hk hk'
      simp only [has]; exact List.getElem_append_left hk
    have hparts := flatten_parts_eq as outo has_len
      (by
        intro k hka hkb
        by_cases hkm : k < outm.length
        · rw [hasget k hkm hka]
          have hkc : k < cs.length := by omega
          have hkco : k < co.length := by omega
          have hrm := hallm k hkc hkm
          have hro := hallo k hkco hkb
          rw [hcoget k hkc hkco] at hro
          exact runItemO_emitLe hb hM1 (d + 1) cs[k] outm[k] outo[k]
            (Reach.child hpar hcs (List.getElem_mem hkc)) hrm hro
        · have h1 : as[k] = [] := by
            simp only [has]
            rw [List.getElem_append_right (by omega)]
            simp
          rw [h1]
          exact emitLe_nil ctx _)
      (by
        intro k k' hk hk' hlt x hx y hy
        have hk'm : k' < outm.length := by
          by_contra hn
          have h1 : as[k'] = [] := by
            simp only [has]
            rw [List.getElem_append_right (by omega)]
            simp
          rw [h1] at hx; simp at hx
        rw [hasget k' hk'm hk'] at hx
        have hk'c : k' < cs.length := by omega
        have hkco : k < co.length := by omega
        have hk'co : k' < co.length := by omega
        have hrx := runItemO_rows _ ctx (d + 1) cs[k'] outm[k'] (hallm k' hk'c hk'm) x hx
        have hry := runItemO_rows _ ctx (d + 1) co[k] outo[k] (hallo k hkco hk) y hy
        rw [← hcoget k' hk'c hk'co] at hrx
        obtain ⟨j, j', hjj, hj, hj'⟩ := List.pairwise_iff_getElem.mp hinc k k' hkco hk'co hlt
        rw [hj] at hry
        rw [hj'] at hrx
        exact slot_region_lt (d := d + 2) (by omega) hjj hry hrx)
      (by rw [hflat, ha, ← hb'])
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
    have hkm : k < outm.length := by omega
    have hkco : k < co.length := by omega
    refine ⟨outm[k], hallm k hk hkm, ?_⟩
    have hro := hallo k hkco (by omega)
    rw [hcoget k hk hkco] at hro
    rw [hro, ← hparts k (by omega) (by omega), hasget k hkm (by omega)]


/-! ## The chain of regions (Lemma 10.12) -/

/-- A region with no node of a column at a row of the column. -/
theorem topIn_some_of_mem {M : Mountain} {c d : Nat} {S : Row} {p : Ref × Cell}
    (hp : p ∈ realNodes M c) (hpS : inRegion d S (official p.2.row) = true) :
    ∃ a, topIn M c d S = some a := by
  cases h : topIn M c d S with
  | some a => exact ⟨a, rfl⟩
  | none =>
    have := Recon.RowLaw.topIn_none h p hp
    rw [hpS] at this
    cases this

set_option maxHeartbeats 1000000 in
/-- **One step down the chain** (10-kk Lemma 10.12): the marker children of an aligned item of a
region `B` include the aligned item of the slot of `C`; it has no clean source and no offset if
its root top is `ρ`, because there the marker rule does not ascend. -/
theorem chain_step {values : List Nat} {ctx : Context} (hb : build values = .ok ctx.source)
    {f : Nat} {B : Row} {cl : Option Row} {o : Nat} {cs : List Item}
    (hcs : childItemsO mkOracles ctx (f + 2) ⟨B, B, cl, o, false⟩ = .ok cs)
    {ρr : Ref} {ρc : Cell} (hρm : (ρr, ρc) ∈ realNodes ctx.source ctx.rootColumn)
    (hρB : inRegion (f + 2) B (official ρc.row) = true)
    {l : Ref × Cell} (hlm : l ∈ realNodes ctx.source ctx.x)
    (hlrow : official l.2.row = official ρc.row)
    (hmk : mkAscends ctx (some (ρr, ρc)) = .ok false) (hblk : ctx.block ≠ 0)
    (hMD : ∀ ρ', topIn ctx.source ctx.rootColumn (f + 2) B = some ρ' →
      heightOf (f + 2) (some ρ') < heightOf (f + 2) (topIn ctx.source ctx.lastColumn (f + 2) B))
    (hHB : ∀ ρ', topIn ctx.source ctx.rootColumn (f + 2) B = some ρ' →
      heightOf (f + 2) (some ρ') ≤ heightOf (f + 2) (topIn ctx.result ctx.boundary (f + 2) B)) :
    ∃ cl' o', (⟨slot (f + 2) B ((official ρc.row).coeff f),
        slot (f + 2) B ((official ρc.row).coeff f), cl', o', false⟩ : Item) ∈ cs ∧
      (topIn ctx.source ctx.rootColumn (f + 1) (slot (f + 2) B ((official ρc.row).coeff f)) =
        some (ρr, ρc) → cl' = none ∧ o' = 0) := by
  generalize hj : (official ρc.row).coeff f = j
  have hlB : inRegion (f + 2) B (official l.2.row) = true := by rw [hlrow]; exact hρB
  obtain ⟨⟨aRef, aCell⟩, htop⟩ := topIn_some_of_mem hlm hlB
  obtain ⟨⟨ρer, ρec⟩, hrho⟩ := topIn_some_of_mem hρm hρB
  have hjT : j ≤ (official aCell.row).coeff f := by
    have := topIn_height_ge hb hlm hlB htop
    simp only [show f + 2 - 2 = f by omega, hlrow, hj] at this
    exact this
  have hjR : j ≤ (official ρec.row).coeff f := by
    have := topIn_height_ge hb hρm hρB hrho
    simp only [show f + 2 - 2 = f by omega, hj] at this
    exact this
  have hslot : j = (official ρec.row).coeff f →
      topIn ctx.source ctx.rootColumn (f + 1) (slot (f + 2) B j) = some (ρer, ρec) := by
    intro h
    rw [h]
    exact Classification.Proofs.ChainCorr.Inner.topIn_slot hrho
  have hMDρ := hMD _ hrho
  have hHBρ := hHB _ hrho
  unfold childItemsO at hcs
  simp only [bind, Except.bind, pure, Except.pure] at hcs
  rw [htop, hrho] at hcs
  simp only at hcs
  have hHR : heightOf (f + 2) (some (ρer, ρec)) = (official ρec.row).coeff f := rfl
  have hHT : height (f + 2) (official aCell.row) = (official aCell.row).coeff f := rfl
  rw [hHR] at hcs hMDρ hHBρ
  rw [hHT] at hcs
  generalize hRdef : (official ρec.row).coeff f = hR at hcs hMDρ hHBρ hjR hslot
  generalize hTdef : (official aCell.row).coeff f = hT at hcs hjT
  generalize hCdef : heightOf (f + 2) (topIn ctx.source ctx.lastColumn (f + 2) B) = hC
    at hcs hMDρ
  cases hasc : mkOracles.asc ctx (some (ρer, ρec)) with
  | error e => rw [hasc] at hcs; cases hcs
  | ok v =>
  rw [hasc] at hcs
  simp only at hcs
  by_cases hv : v = true
  swap
  · -- case 1: the marker rule does not ascend
    have hv' : v = false := by simpa using hv
    subst hv'
    simp only [Bool.false_eq_true, not_false_eq_true, if_true] at hcs
    split at hcs
    · cases hcs
    · have hcs := Except.ok.inj hcs
      subst hcs
      refine ⟨none, 0, List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩,
        fun _ => ⟨rfl, rfl⟩⟩
  subst hv
  -- the root top is not `ρ`
  have hne : (ρer, ρec) ≠ (ρr, ρc) := by
    intro h
    rw [h] at hasc
    simp only [mkOracles] at hasc
    rw [hasc] at hmk
    cases hmk
  rw [if_neg (by simp)] at hcs
  have hjslot : j = hR → topIn ctx.source ctx.rootColumn (f + 1) (slot (f + 2) B j) ≠
      some (ρr, ρc) := by
    intro h h'
    rw [hslot h] at h'
    exact hne (Option.some.inj h')
  cases cl with
  | none =>
    -- case 2
    simp only at hcs
    rw [if_pos (by simp)] at hcs
    have hcs := Except.ok.inj hcs
    subst hcs
    have hlift : (1 : Int) ≤ ((hC : Int) - (hR : Int)) * (ctx.block : Int) :=
      Int.mul_pos (by omega) (by omega)
    have hE : 0 ≤ (if f + 2 = 2 then (1 : Int) else 0) := by split <;> omega
    generalize (if f + 2 = 2 then (1 : Int) else 0) = E at hE ⊢
    generalize ((hC : Int) - (hR : Int)) * (ctx.block : Int) = L at hlift ⊢
    by_cases hjl : j < hR
    · refine ⟨none, 0, List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), ?_⟩,
        fun _ => ⟨rfl, rfl⟩⟩
      simp only [hjl, if_true]
    · have hjR' : j = hR := by omega
      have hns := hjslot hjR'
      subst hjR'
      refine ⟨some (official ρec.row), 0, List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), ?_⟩,
        fun h => absurd h hns⟩
      have h2 : (j : Int) < j + L + E := by omega
      simp [h2]
  | some C' =>
    -- case 4
    simp only at hcs
    cases hn : nodeAt ctx.source ctx.x C' with
    | none => rw [hn] at hcs; simp [throw, throwThe, MonadExceptOf.throw] at hcs
    | some cp =>
    rw [hn] at hcs
    simp only at hcs
    cases hg : mkOracles.gens ctx C' cp.1 cp.2 with
    | error e => rw [hg] at hcs; cases hcs
    | ok g =>
    rw [hg] at hcs
    simp only at hcs
    split at hcs
    · cases hcs
    · rename_i hthr
      have hcs := Except.ok.inj hcs
      have ho : o = 0 := by
        by_contra h
        exact hthr ⟨by simp, Or.inr h⟩
      subst ho
      subst hcs
      try rw [if_neg hblk]
      generalize heightOf (f + 2) (topIn ctx.result ctx.boundary (f + 2) B) = hB at hHBρ ⊢
      by_cases hjl : j < hR
      · refine ⟨none, 0, List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), ?_⟩,
          fun _ => ⟨rfl, rfl⟩⟩
        simp [hjl]
      · have hjR' : j = hR := by omega
        have hns := hjslot hjR'
        subst hjR'
        refine ⟨some C', ((j : Int) - hB + (0 : Nat)).toNat,
          List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), ?_⟩, fun h => absurd h hns⟩
        simp


/-! ## Nodes of one column -/

/-- The stored rows of the real nodes are at least `1`. -/
theorem one_le_row {values : List Nat} {M : Mountain} (hb : build values = .ok M) {c : Nat}
    {p : Ref × Cell} (hp : p ∈ realNodes M c) : (1 : Row) ≤ p.2.row := by
  have hV := build_valid_of_success hb
  obtain ⟨col, k, hc, hcell, _⟩ := Recon.mem_realNodes_iff.mp hp
  have hcs : c < M.size := (Array.getElem?_eq_some_iff.mp hc).1
  have hcol : M[c] = col := by
    rw [Array.getElem?_eq_getElem hcs] at hc; exact Option.some.inj hc
  have hVc := hV c hcs
  rw [hcol] at hVc
  obtain ⟨z, hz⟩ : ∃ z, col[1]? = some z :=
    ⟨col[1]'(by have := hVc.size_ge_two; omega), Array.getElem?_eq_getElem _⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [hz, Option.some.injEq] at hcell
    rw [← hcell, hVc.bottom_row z hz]
  · rw [← hVc.bottom_row z hz]
    exact le_of_lt (hVc.rows_strict 1 (k + 1) z p.2 hz hcell (by omega))

/-- A real node of a column is determined by its row. -/
theorem realNodes_eq_of_row {values : List Nat} {M : Mountain} (hb : build values = .ok M)
    {c : Nat} {p q : Ref × Cell} (hp : p ∈ realNodes M c) (hq : q ∈ realNodes M c)
    (h : official p.2.row = official q.2.row) : p = q := by
  have hV := build_valid_of_success hb
  rcases lt_trichotomy p.1.index q.1.index with hlt | heq | hgt
  · exact absurd h (ne_of_lt (Total.realNodes_official_lt hV hp hq hlt))
  · exact Recon.realNodes_index_eq hp hq heq
  · exact absurd h (ne_of_gt (Total.realNodes_official_lt hV hq hp hgt))

theorem inRegion2_slot (S : Row) (j : Nat) : inRegion 2 S (slot 2 S j) = true :=
  ((Recon.RowLaw.inRegion_slot_iff (d := 0)).mp (Classification.inRegion_self _ _)).1

theorem coeff0_slot2 (S : Row) (j : Nat) : (slot 2 S j).coeff 0 = j :=
  ((Recon.RowLaw.inRegion_slot_iff (d := 0)).mp (Classification.inRegion_self _ _)).2

/-- In a level-2 region, the node one row higher is the next cell of the column. -/
theorem next_in_region2 {values : List Nat} {M : Mountain} (hb : build values = .ok M) {c : Nat}
    {S : Row} {p q : Ref × Cell} (hp : p ∈ realNodes M c) (hq : q ∈ realNodes M c)
    (hpS : inRegion 2 S (official p.2.row) = true)
    (hqrow : official q.2.row = slot 2 S ((official p.2.row).coeff 0 + 1)) :
    q.1.index = p.1.index + 1 := by
  have hqS : inRegion 2 S (official q.2.row) = true := by rw [hqrow]; exact inRegion2_slot S _
  obtain ⟨a, ha⟩ := topIn_some_of_mem hq hqS
  have hqa := topIn_height_ge hb hq hqS ha
  have hq0 : (official q.2.row).coeff 0 = (official p.2.row).coeff 0 + 1 := by
    rw [hqrow]; exact coeff0_slot2 S _
  simp only [show 2 - 2 = 0 from rfl] at hqa
  obtain ⟨_, hrun⟩ := colRun hb hp hpS ha
  obtain ⟨v, hv, hvi, hvrow⟩ := hrun 1 (by omega)
  have := realNodes_eq_of_row hb hv hq (by rw [hvrow, hqrow])
  rw [← this, hvi]

/-- **The in-row parent** (10-kk Fact 10.1): if the node `w` right above a real node `u` is in the
same level-2 region, its left end is the in-row parent `P(u)`, a real node of the row of `u`. -/
theorem upper_in_row {values : List Nat} {M : Mountain} (hb : build values = .ok M) {x : Nat}
    {S : Row} {u w : Ref × Cell} (hu : u ∈ realNodes M x) (hw : w ∈ realNodes M x)
    (huS : inRegion 2 S (official u.2.row) = true)
    (hwrow : official w.2.row = slot 2 S ((official u.2.row).coeff 0 + 1))
    {l : Ref} (hl : w.2.left = some l) :
    Expansion.weakParent M u.1 = .ok (some l) ∧
      ∃ lc, (l, lc) ∈ realNodes M l.column ∧ lc.row = u.2.row := by
  have hV := build_valid_of_success hb
  have hidx := next_in_region2 hb hu hw huS hwrow
  obtain ⟨col, k, hc, hcellu, hu1⟩ := Recon.mem_realNodes_iff.mp hu
  obtain ⟨col', k', hc', hcellw, hw1⟩ := Recon.mem_realNodes_iff.mp hw
  rw [hc, Option.some.injEq] at hc'
  subst hc'
  rw [hu1, hw1] at hidx
  simp only at hidx
  obtain rfl : k' = k + 1 := by omega
  have hxs : x < M.size := (Array.getElem?_eq_some_iff.mp hc).1
  have hcol : M[x] = col := by
    rw [Array.getElem?_eq_getElem hxs] at hc; exact Option.some.inj hc
  obtain ⟨_, pref, parent, hpcol, _, hcellp, hrow, _, hleft⟩ := build_steps hb x hxs (k + 1) u.2 w.2
    (by rw [hcol]; exact hcellu) (by rw [hcol]; exact hcellw) (by omega)
  rw [hl, Option.some.injEq] at hleft
  subst hleft
  have hwS : inRegion 2 S (official (Row.B u.2.row parent.row)) = true := by
    rw [← hrow, hwrow]; exact inRegion2_slot S _
  have hj := (region2_step (one_le_row hb hu) huS hwS).1
  have hpr : u.2.row = parent.row := Row.jump_eq_zero.mp hj
  obtain ⟨colp, hcolp, hcellp'⟩ := cellAt_ok_iff.mp hcellp
  refine ⟨?_, parent, ?_, hpr.symm⟩
  · apply Expansion.weakParent_iff_twoLeg.mpr
    refine ⟨col, u.2, w.2, parent, ?_, ?_, ?_, hl, ?_, ⟨colp, hcolp, hcellp'⟩, hpr.symm⟩
    · rw [hu1]; exact hc
    · rw [hu1]; exact hcellu
    · rw [hu1]; exact hcellw
    · rw [hu1]; exact hpcol
  · -- the parent is not the phantom
    have hpi : 1 ≤ l.index := by
      by_contra h0
      have h0 : l.index = 0 := by omega
      have hps : l.column < M.size := (Array.getElem?_eq_some_iff.mp hcolp).1
      have hcolp' : M[l.column] = colp := by
        rw [Array.getElem?_eq_getElem hps] at hcolp; exact Option.some.inj hcolp
      have hVp := hV l.column hps
      rw [hcolp'] at hVp
      rw [h0, hVp.phantom, Option.some.injEq] at hcellp'
      have h1 := one_le_row hb hu
      rw [hpr, ← hcellp'] at h1
      exact absurd (lt_of_lt_of_le Row.zero_lt_one h1) (lt_irrefl _)
    apply Recon.mem_realNodes_iff.mpr
    refine ⟨colp, l.index - 1, hcolp, ?_, ?_⟩
    · rw [show l.index - 1 + 1 = l.index by omega]; exact hcellp'
    · cases l; simp only at hpi ⊢; congr 1; omega


/-- Two regions of one level with a common row have the same tops. -/
theorem topIn_congr {M : Mountain} {c d : Nat} {B S r : Row} (hB : inRegion d B r = true)
    (hS : inRegion d S r = true) : topIn M c d B = topIn M c d S := by
  have : ∀ y, inRegion d B y = inRegion d S y := by
    intro y
    rw [Classification.inRegion_iff] at hB hS
    apply Bool.eq_iff_iff.mpr
    rw [Classification.inRegion_iff, Classification.inRegion_iff]
    constructor
    · intro h k hk; rw [h k hk, ← hB k hk, hS k hk]
    · intro h k hk; rw [h k hk, ← hS k hk, hB k hk]
  unfold topIn
  simp only [this]

set_option maxHeartbeats 1000000 in
/-- **The chain of regions** (10-kk Lemma 10.12): the region of level `d` of the row `C` of `ρ` is
reached by the marker run as an aligned item, without clean source and offset if `ρ` is its root
top. -/
theorem chain_reach {values : List Nat} {ctx : Context} (hb : build values = .ok ctx.source)
    {τ : Row}
    (hok : ∀ f it, Reach ctx τ (f + 2) it → ∃ cs, childItemsO mkOracles ctx (f + 2) it = .ok cs)
    (hMD : ∀ f it, Reach ctx τ (f + 2) it → ∀ ρ',
      topIn ctx.source ctx.rootColumn (f + 2) it.source = some ρ' →
      heightOf (f + 2) (some ρ') < heightOf (f + 2) (topIn ctx.source ctx.lastColumn (f + 2) it.source))
    (hHB : ∀ f it, Reach ctx τ (f + 2) it → ∀ ρ',
      topIn ctx.source ctx.rootColumn (f + 2) it.source = some ρ' →
      heightOf (f + 2) (some ρ') ≤ heightOf (f + 2) (topIn ctx.result ctx.boundary (f + 2) it.source))
    {ρr : Ref} {ρc : Cell} (hρm : (ρr, ρc) ∈ realNodes ctx.source ctx.rootColumn)
    (hρτ : official ρc.row < τ)
    {l : Ref × Cell} (hlm : l ∈ realNodes ctx.source ctx.x)
    (hlrow : official l.2.row = official ρc.row)
    (hmk : mkAscends ctx (some (ρr, ρc)) = .ok false) (hblk : ctx.block ≠ 0)
    {d : Nat} {S : Row} (hd : 2 ≤ d) (hSρ : inRegion d S (official ρc.row) = true)
    (hSτ : ∀ r, inRegion d S r = true → r < τ) :
    ∃ B cl o, Reach ctx τ d ⟨B, B, cl, o, false⟩ ∧ inRegion d B (official ρc.row) = true ∧
      (topIn ctx.source ctx.rootColumn d B = some (ρr, ρc) → cl = none ∧ o = 0) := by
  obtain ⟨p, hp, hpin⟩ := Recon.JumpLaw.lowerItems_cover τ hρτ
  obtain ⟨k, j0, _, _, rfl⟩ := Recon.RowLaw.mem_lowerItems hp
  simp only at hpin
  -- the level of the first item is at least `d`
  have hdk : d ≤ k + 1 := by
    by_contra hlt
    have hτS : inRegion d S τ = true := by
      rw [Classification.inRegion_iff] at hSρ hpin ⊢
      intro m hm
      have h1 := hpin m (by omega)
      have h2 := Classification.coeff_slot_high (d := k + 2) (base := τ) (j := j0) (by omega)
        (show k + 2 - 1 ≤ m by omega)
      rw [← h2, ← h1, hSρ m hm]
    exact lt_irrefl _ (hSτ τ hτS)
  have key : ∀ n e, e + n = k + 1 → d ≤ e → ∃ B cl o, Reach ctx τ e ⟨B, B, cl, o, false⟩ ∧
      inRegion e B (official ρc.row) = true ∧
      (topIn ctx.source ctx.rootColumn e B = some (ρr, ρc) → cl = none ∧ o = 0) := by
    intro n
    induction n with
    | zero =>
      intro e he _
      obtain rfl : e = k + 1 := by omega
      exact ⟨_, none, 0, Reach.base hp, hpin, fun _ => ⟨rfl, rfl⟩⟩
    | succ n ih =>
      intro e he hde
      obtain ⟨B, cl, o, hr, hBρ, _⟩ := ih (e + 1) (by omega) (by omega)
      obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
      have hr' : Reach ctx τ (f + 2) ⟨B, B, cl, o, false⟩ := hr
      have hBρ' : inRegion (f + 2) B (official ρc.row) = true := hBρ
      obtain ⟨cs, hcs⟩ := hok f ⟨B, B, cl, o, false⟩ hr'
      have hMD' : ∀ ρ', topIn ctx.source ctx.rootColumn (f + 2) B = some ρ' →
          heightOf (f + 2) (some ρ') <
            heightOf (f + 2) (topIn ctx.source ctx.lastColumn (f + 2) B) := hMD f ⟨B, B, cl, o, false⟩ hr'
      have hHB' : ∀ ρ', topIn ctx.source ctx.rootColumn (f + 2) B = some ρ' →
          heightOf (f + 2) (some ρ') ≤
            heightOf (f + 2) (topIn ctx.result ctx.boundary (f + 2) B) := hHB f ⟨B, B, cl, o, false⟩ hr'
      obtain ⟨cl', o', hmem, hprop⟩ := chain_step hb hcs hρm hBρ' hlm hlrow hmk hblk hMD' hHB'
      exact ⟨_, cl', o', Reach.child hr' hcs hmem, Recon.CutPredMD.inRegion_slot_own hBρ', hprop⟩
  exact key (k + 1 - d) d (by omega) le_rfl


/-! ## Facts at one column -/

/-- **(BND\*) as heights**: the boundary column of the output is at least as high as the root
column in every region of a root row below `τ`. -/
theorem hb_root {s : List Nat} {n : Nat} {Ro M : Mountain} {col : Column} {t : Cell}
    {root : Ref} (hrun : Official.expandDiagram s n = .ok Ro) (hM : Canonical.build s = .ok M)
    (hcol : M[M.size - 1]? = some col) (ht : col.back? = some t) (hroot : t.left = some root)
    (hcr : root.column < M.size - 1) {X : Nat} (hXs : X < Ro.size)
    (hblk : (ctxAt M root.column (M.size - 1) (Ro.extract 0 X) X).block ≠ 0)
    {ρr : Ref} {ρc : Cell} (hρm : (ρr, ρc) ∈ realNodes M root.column)
    (hρτ : official ρc.row < official t.row) {f : Nat} {B : Row}
    (hin : inRegion (f + 2) B (official ρc.row) = true) :
    heightOf (f + 2) (some (ρr, ρc)) ≤
      heightOf (f + 2) (topIn (Ro.extract 0 X)
        (ctxAt M root.column (M.size - 1) (Ro.extract 0 X) X).boundary (f + 2) B) := by
  obtain ⟨_, hbd⟩ := ctxAt_cols hcr hblk
  have hBR := Recon.CutPredMD.boundaryRootRowsHolds s n Ro hrun M col t root hM hcol ht hroot hcr
    (ctxAt M root.column (M.size - 1) (Ro.extract 0 X) X).block (Nat.pos_of_ne_zero hblk)
  obtain ⟨q, hq, hqrow⟩ := hBR (by
    have : (ctxAt M root.column (M.size - 1) (Ro.extract 0 X) X).boundary < Ro.size := by omega
    simpa [Context.boundary, ctxAt] using this) (ρr, ρc) hρm hρτ
  have hinq : inRegion (f + 2) B (official q.2.row) = true := by rw [hqrow]; exact hin
  obtain ⟨qt, hqt, hle⟩ := Recon.LRC.SRT.coeff_le_top
    (Classification.Proofs.ChainCorr.NonTop.SeamD.validR hrun) hq hinq
  have htopeq : topIn (Ro.extract 0 X) (ctxAt M root.column (M.size - 1) (Ro.extract 0 X) X).boundary
      (f + 2) B = topIn Ro (root.column + (M.size - 1 - root.column) *
        (ctxAt M root.column (M.size - 1) (Ro.extract 0 X) X).block) (f + 2) B := by
    unfold topIn
    rw [Recon.CutPredMD.realNodes_extract hbd]
    rfl
  rw [htopeq, hqt]
  obtain ⟨qr, qc⟩ := qt
  rw [hqrow] at hle
  have hh : heightOf (f + 2) (some (qr, qc)) = (official qc.row).coeff f := rfl
  have hh2 : heightOf (f + 2) (some (ρr, ρc)) = (official ρc.row).coeff f := rfl
  rw [hh, hh2]
  dsimp only at hle
  simpa using hle

/-- In a later block, the source column is at most `x₀`, and the block is left of `X`. -/
theorem blockOf_x_le {cr x0 X : Nat} (hcr : cr < x0) (hblk : blockOf cr x0 X ≠ 0) :
    X - (x0 - cr) * blockOf cr x0 X ≤ x0 ∧ (x0 - cr) * blockOf cr x0 X < X := by
  unfold blockOf at hblk ⊢
  split at hblk
  · exact absurd rfl hblk
  rename_i hX
  simp only [hX, if_false]
  have hw : 0 < x0 - cr := by omega
  have hdm := Nat.div_add_mod (X - x0 - 1) (x0 - cr)
  have hr := Nat.mod_lt (X - x0 - 1) hw
  generalize (X - x0 - 1) / (x0 - cr) = q at hdm ⊢
  generalize (X - x0 - 1) % (x0 - cr) = r at hdm hr
  have h3 : (x0 - cr) * (q + 1) = (x0 - cr) * q + (x0 - cr) := Nat.mul_succ _ _
  rw [h3]
  generalize (x0 - cr) * q = Q at hdm ⊢
  constructor <;> omega

/-- The block of a column `c + w·i` with `c_r < c ≤ x₀` is `i`. -/
theorem blockOf_at {cr x0 c i : Nat} (hc : cr < c) (hcx : c ≤ x0) (hi : i ≠ 0) :
    blockOf cr x0 (c + (x0 - cr) * i) = i := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hw : 0 < x0 - cr := by omega
  have hmul : (x0 - cr) * (j + 1) = (x0 - cr) * j + (x0 - cr) := Nat.mul_succ _ _
  have hgt : ¬ c + (x0 - cr) * (j + 1) ≤ x0 := by
    rw [hmul]; omega
  simp only [blockOf, hgt, if_false]
  have he : c + (x0 - cr) * (j + 1) - x0 - 1 = (c - cr - 1) + (x0 - cr) * j := by
    rw [hmul]; omega
  rw [he, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt (by omega)]
  omega

theorem ascends_some {ctx : Context} {ρr : Ref} {ρc : Cell}
    (h : ascends ctx (some (ρr, ρc)) = .ok true) :
    ∃ a, nodeAt ctx.source ctx.x (referenceRow (official ρc.row)) = some a ∧
      reachesRoot ctx.source ctx.rootColumn (ctx.x + 1) a.1 = .ok true := by
  simp only [ascends] at h
  split at h
  · simp [pure, Except.pure] at h
  · rename_i ref c hn
    exact ⟨(ref, c), hn, h⟩

theorem ascends_of {ctx : Context} {ρr : Ref} {ρc : Cell} {a : Ref × Cell}
    (ha : nodeAt ctx.source ctx.x (referenceRow (official ρc.row)) = some a)
    (h : reachesRoot ctx.source ctx.rootColumn (ctx.x + 1) a.1 = .ok true) :
    ascends ctx (some (ρr, ρc)) = .ok true := by
  obtain ⟨ar, ac⟩ := a
  simp only [ascends, ha]
  exact h

theorem mkAscends_false {ctx : Context} {ρr : Ref} {ρc : Cell} {u : Ref × Cell}
    (hasc : ascends ctx (some (ρr, ρc)) = .ok true)
    (hn : nodeAt ctx.source ctx.x (official ρc.row) = some u) :
    mkAscends ctx (some (ρr, ρc)) =
      reachesRoot ctx.source ctx.rootColumn (ctx.x + 1) u.1 := by
  obtain ⟨ur, uc⟩ := u
  simp only [mkAscends, hasc, hn, bind, Except.bind, pure, Except.pure]
  rfl

/-- A cell of a row at least `1` is a real node. -/
theorem mem_realNodes_of_cellAt {values : List Nat} {M : Mountain} (hb : build values = .ok M)
    {q : Ref} {qc : Cell} (hq : cellAt M q = .ok qc) (h1 : (1 : Row) ≤ qc.row) :
    (q, qc) ∈ realNodes M q.column := by
  have hV := build_valid_of_success hb
  obtain ⟨colp, hcolp, hcellp'⟩ := cellAt_ok_iff.mp hq
  have hpi : 1 ≤ q.index := by
    by_contra h0
    have h0 : q.index = 0 := by omega
    have hps : q.column < M.size := (Array.getElem?_eq_some_iff.mp hcolp).1
    have hcolp' : M[q.column] = colp := by
      rw [Array.getElem?_eq_getElem hps] at hcolp; exact Option.some.inj hcolp
    have hVp := hV q.column hps
    rw [hcolp'] at hVp
    rw [h0, hVp.phantom, Option.some.injEq] at hcellp'
    rw [← hcellp'] at h1
    exact absurd (lt_of_lt_of_le Row.zero_lt_one h1) (lt_irrefl _)
  apply Recon.mem_realNodes_iff.mpr
  refine ⟨colp, q.index - 1, hcolp, ?_, ?_⟩
  · rw [show q.index - 1 + 1 = q.index by omega]; exact hcellp'
  · cases q; simp only at hpi ⊢; congr 1; omega

/-- A run of an item of level `≥ 2` computes its children. -/
theorem childItemsO_of_run {O : Oracles} {ctx : Context} {f : Nat} {it : Item} {a : List Emit}
    (h : runItemO O ctx (f + 2) it = .ok a) : ∃ cs, childItemsO O ctx (f + 2) it = .ok cs := by
  rw [runItemO] at h
  try simp only [bind, Except.bind, pure, Except.pure] at h
  cases hc : childItemsO O ctx (f + 2) it with
  | error e => rw [hc] at h; cases h
  | ok cs => exact ⟨cs, rfl⟩


theorem reachesRoot_le {M : Mountain} {cr f : Nat} {a : Ref} (h : a.column ≤ cr) :
    reachesRoot M cr (f + 1) a = .ok (decide (a.column = cr)) := by
  unfold reachesRoot
  rw [if_pos h]
  rfl

theorem nodeAt_eq_of_mem {values : List Nat} {M : Mountain} (hb : build values = .ok M) {c : Nat}
    {p : Ref × Cell} (hp : p ∈ realNodes M c) : nodeAt M c (official p.2.row) = some p := by
  obtain ⟨p', hp'⟩ := Recon.RowLaw.nodeAt_of_mem hp
  obtain ⟨hm, hrow⟩ := Recon.RowLaw.nodeAt_spec hp'
  rw [hp', realNodes_eq_of_row hb hm hp hrow]

theorem referenceRow_coeff' {ρ : Row} (h : 0 < ρ.coeff 0) (m : Nat) :
    (referenceRow ρ).coeff m = if m = 0 then ρ.coeff 0 - 1 else ρ.coeff m :=
  Recon.LowerBndSrc.referenceRow_coeff h m

set_option maxHeartbeats 4000000 in
/-- **(S₂)** (10-kk Proposition 10.14, the case of the first difference): if the two rules agree
on every column before `X`, then at `X` a node `(x, C⁺)` right above `u = (x, C)` has its parent
column left of the parent column of `u`. Otherwise both parents lie in one column `c₁`, and at the
earlier column `c₁ + w·i` of the same block the (M1) item of the region of `C` emits strictly less
by the marker rule (`m1_of_S2At`), while the two rules agree there. -/
theorem s2At_of_agree {s : List Nat} {m : Nat} {Ro M : Mountain} {col : Column} {t : Cell}
    {root : Ref} (hRo : Official.expandDiagram s m = .ok Ro)
    (hM : Canonical.build s = .ok M) (hcol : M[M.size - 1]? = some col)
    (ht : col.back? = some t) (hroot : t.left = some root) (hτ : official t.row ≠ 0)
    (hcr : root.column < M.size - 1) :
    ∀ X, M.size - 1 ≤ X → X < Ro.size → AgreeBefore M Ro root (official t.row) X →
      S2At M Ro root (official t.row) X := by
  have hb : build s = .ok M := hM
  intro X
  induction X using Nat.strong_induction_on with
  | _ X ih =>
  intro hX0 hXs hag d it hr hd hmk hoff hblk ρr ρc uRef uc hρ hn S' hS' w hw hwrow l l' hl hl'
  by_contra hnlt
  obtain ⟨x, hxdef⟩ : ∃ x, (ctxAt M root.column (M.size - 1) (Ro.extract 0 X) X).x = x :=
    ⟨_, rfl⟩
  obtain ⟨i, hidef⟩ : ∃ i, (ctxAt M root.column (M.size - 1) (Ro.extract 0 X) X).block = i :=
    ⟨_, rfl⟩
  have hi : i ≠ 0 := by rw [← hidef]; exact hblk
  have hcrx : root.column < x := by
    have := (ctxAt_cols (P := Ro.extract 0 X) (X := X) (M := M) hcr hblk).1
    rw [hxdef] at this; exact this
  have hxX : x = X - (M.size - 1 - root.column) * i := by rw [← hxdef, ← hidef]; rfl
  have hiX : blockOf root.column (M.size - 1) X = i := by rw [← hidef]; rfl
  obtain ⟨hxle, hwiX⟩ := blockOf_x_le hcr (by rw [hiX]; exact hi)
  rw [hiX] at hxle hwiX
  -- the nodes at `X`
  rw [hρ] at hmk hoff
  have hρm := (Recon.RowLaw.topIn_spec hρ).1
  have hρd := Classification.topIn_inRegion hρ
  have hρτ : official ρc.row < official t.row := reach_lt hr _ hρd
  have hρS' := Classification.topIn_inRegion hS'
  rw [hxdef] at hn hw
  obtain ⟨hum, hurow⟩ := Recon.RowLaw.nodeAt_spec hn
  have huS' : inRegion 2 S' (official uc.row) = true := by rw [hurow]; exact hρS'
  have hwrow' : official w.2.row = slot 2 S' ((official (uRef, uc).2.row).coeff 0 + 1) := by
    rw [hwrow, hurow]
  obtain ⟨hwpu, lc, hlm, hlrow⟩ := upper_in_row hb hum hw huS' hwrow' hl
  obtain ⟨huc, hu1, hucell⟩ := Classification.mem_realNodes hum
  simp only at huc hu1 hucell
  -- `u` does not reach the root
  have hufalse : reachesRoot M root.column (x + 1) uRef = .ok false := by
    have h1 := mkAscends_false (ctx := ctxAt M root.column (M.size - 1) (Ro.extract 0 X) X)
      (u := (uRef, uc)) hoff (by rw [hxdef]; exact hn)
    rw [hmk, hxdef] at h1
    exact h1.symm
  -- the reference node `a` reaches the root
  obtain ⟨a, ha, harr⟩ := ascends_some hoff
  rw [hxdef] at ha harr
  change nodeAt M x _ = _ at ha
  change reachesRoot M root.column (x + 1) a.1 = _ at harr
  have hC0 : 0 < (official ρc.row).coeff 0 := by
    by_contra h0
    have hr0 : referenceRow (official ρc.row) = official ρc.row := by
      simp only [referenceRow]; rw [if_neg h0]
    rw [hr0, hn, Option.some.injEq] at ha
    subst ha
    rw [hufalse] at harr
    cases harr
  obtain ⟨ham, harow⟩ := Recon.RowLaw.nodeAt_spec ha
  obtain ⟨hac, _, _⟩ := Classification.mem_realNodes ham
  have haS' : inRegion 2 S' (official a.2.row) = true := by
    rw [harow, Classification.inRegion_iff]
    rw [Classification.inRegion_iff] at hρS'
    intro k hk
    rw [referenceRow_coeff' hC0, if_neg (by omega)]
    exact hρS' k hk
  have hua : official (uRef, uc).2.row = slot 2 S' ((official a.2.row).coeff 0 + 1) := by
    rw [harow, referenceRow_coeff' hC0, if_pos rfl, Nat.sub_add_cancel hC0]
    simp only
    rw [hurow]
    exact eq_slot2 hρS' rfl
  obtain ⟨hwpa, lc', hl'm, hl'row⟩ := upper_in_row hb ham hum haS' hua hl'
  -- (M2): the column of `P(u)` is at most the official left column of `u`
  have hM2 : l.column ≤ l'.column := by
    have h1 : mkCleanLeft (ctxAt M root.column (M.size - 1) (Ro.extract 0 X) X) uRef =
        .ok l.column := by
      simp only [mkCleanLeft, show (ctxAt M root.column (M.size - 1) (Ro.extract 0 X) X).source = M
        from rfl, hwpu, liftE, Except.mapError, bind, Except.bind, pure, Except.pure]
    have h2 : leftColumn uc = .ok l'.column := by
      simp [leftColumn, Expansion.leftOf, hl', liftE, Except.mapError, bind, Except.bind, pure,
        Except.pure]
    exact mkCleanLeft_le hb hu1 hucell h1 h2
  have hc1 : l.column = l'.column := by omega
  have hlx : l.column < x := by
    have := Expansion.weakParent_column_lt hwpu; rw [huc] at this; exact this
  -- the parent column is right of the root column
  have hcrl : root.column < l.column := by
    by_contra hle
    have hle : l.column ≤ root.column := by omega
    obtain ⟨f, hf⟩ : ∃ f, x = f + 1 := ⟨x - 1, by omega⟩
    have h1 := Classification.Proofs.CutGap.reachesRoot_step (M := M) (cr := root.column) (f := x)
      (by rw [hac]; omega) hwpa
    rw [harr, hf, reachesRoot_le (by omega)] at h1
    have h2 := Classification.Proofs.CutGap.reachesRoot_step (M := M) (cr := root.column) (f := x)
      (by rw [huc]; omega) hwpu
    rw [hufalse, hf, reachesRoot_le hle] at h2
    have e1 : l'.column = root.column := by simpa using h1
    have e2 : ¬ l.column = root.column := by simpa using h2
    exact e2 (hc1.trans e1)
  -- the earlier column `X' = c₁ + w·i`
  have hw0 : M.size - 1 - root.column ≤ (M.size - 1 - root.column) * i :=
    Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hi)
  have hX'lt : l.column + (M.size - 1 - root.column) * i < X := by omega
  have hX'0 : M.size - 1 ≤ l.column + (M.size - 1 - root.column) * i := by omega
  have hX's : l.column + (M.size - 1 - root.column) * i < Ro.size := by omega
  have hb' := blockOf_at (cr := root.column) (x0 := M.size - 1) hcrl (by omega) hi
  obtain ⟨X', hX'def⟩ : ∃ X', l.column + (M.size - 1 - root.column) * i = X' := ⟨_, rfl⟩
  rw [hX'def] at hX'lt hX'0 hX's hb'
  have hx' : (ctxAt M root.column (M.size - 1) (Ro.extract 0 X') X').x = l.column := by
    show X' - (M.size - 1 - root.column) * blockOf root.column (M.size - 1) X' = l.column
    rw [hb']; omega
  have hblk' : (ctxAt M root.column (M.size - 1) (Ro.extract 0 X') X').block ≠ 0 := by
    show blockOf root.column (M.size - 1) X' ≠ 0
    rw [hb']; exact hi
  -- (M1) at `X'`
  have hag' : AgreeBefore M Ro root (official t.row) X' := fun Y h1 h2 => hag Y h1 (by omega)
  obtain ⟨hM1le, hstr⟩ := m1_of_S2At hRo hM hcol ht hroot hτ hcr hX's (ih X' hX'lt hX'0 hX's hag')
  have hM1 : HypM1Item (ctxAt M root.column (M.size - 1) (Ro.extract 0 X') X') (official t.row) :=
    fun d it a b hr hd => hM1le d d it a b hr hd le_rfl
  -- the two rules agree at `X'`
  obtain ⟨c, hcm, hco⟩ := hag X' hX'0 hX'lt
  rw [copyColumnO_eq] at hcm hco
  obtain ⟨A, hA, hAc⟩ := Reconstruction.bind_ok hcm
  obtain ⟨B, hB, hBc⟩ := Reconstruction.bind_ok hco
  have hAB : A = B := by
    rcases emitsO_emitLe hb hM1 hA hB with h | h
    · exact h
    · exact absurd (assemble_colLt hAc hBc h) (fun h' => ColLt.asymm h' h')
  subst hAB
  have heq : ∀ {d : Nat} {it : Item},
      Reach (ctxAt M root.column (M.size - 1) (Ro.extract 0 X') X') (official t.row) d it → 2 ≤ d →
      ∃ a, runItemO mkOracles (ctxAt M root.column (M.size - 1) (Ro.extract 0 X') X') d it = .ok a ∧
        runItemO offOracles (ctxAt M root.column (M.size - 1) (Ro.extract 0 X') X') d it = .ok a :=
    fun hr hd => reach_eq hb hM1 (fun d it a b hr hd hmk hoff ha hb'' =>
      hstr d it a b hr hd hmk hoff ha hb'' hblk') hA hB hr hd
  -- the marker rule does not ascend at `X'`, the official rule does
  have hl'n : nodeAt M l.column (official lc'.row) = some (l', lc') := by
    rw [hc1]; exact nodeAt_eq_of_mem hb hl'm
  have hasc' : ascends (ctxAt M root.column (M.size - 1) (Ro.extract 0 X') X') (some (ρr, ρc)) =
      .ok true := by
    apply ascends_of (a := (l', lc'))
    · rw [hx']
      show nodeAt M l.column _ = _
      rw [← harow, ← hl'row]; exact hl'n
    · rw [hx']
      show reachesRoot M root.column (l.column + 1) l' = _
      obtain ⟨f, hf⟩ : ∃ f, x = f + 1 := ⟨x - 1, by omega⟩
      have h1 := Classification.Proofs.CutGap.reachesRoot_step (M := M) (cr := root.column) (f := x)
        (by rw [hac]; omega) hwpa
      rw [harr, Classification.Proofs.CutGap.reachesRoot_fuel x (l.column + 1) l'
        (by omega) (by omega)] at h1
      exact h1.symm
  have hln : nodeAt M l.column (official ρc.row) = some (l, lc) := by
    have := nodeAt_eq_of_mem hb hlm
    simp only at this
    rw [hlrow, hurow] at this
    exact this
  have hmk' : mkAscends (ctxAt M root.column (M.size - 1) (Ro.extract 0 X') X') (some (ρr, ρc)) =
      .ok false := by
    rw [mkAscends_false (u := (l, lc)) hasc' (by rw [hx']; exact hln), hx']
    show reachesRoot M root.column (l.column + 1) l = _
    have h2 := Classification.Proofs.CutGap.reachesRoot_step (M := M) (cr := root.column) (f := x)
      (by rw [huc]; omega) hwpu
    rw [hufalse, Classification.Proofs.CutGap.reachesRoot_fuel x (l.column + 1) l
      (by omega) (by omega)] at h2
    exact h2.symm
  -- the chain of regions down to level `d` at `X'`
  obtain ⟨Bs, cl, o, hrB, hBC, _⟩ := chain_reach
    (ctx := ctxAt M root.column (M.size - 1) (Ro.extract 0 X') X') hb
    (fun f it hr => by
      obtain ⟨e, he, _⟩ := heq hr (by omega)
      exact childItemsO_of_run he)
    (fun f it hr ρ hρ => by
      obtain ⟨ρr, ρc⟩ := ρ
      exact Classification.Proofs.CopyShape.md_source s M hM col t hcol ht root hroot hτ f
        it.source (reach_lt hr) ρr ρc hρ)
    (fun f it hr ρ hρ => by
      obtain ⟨ρr', ρc'⟩ := ρ
      exact hb_root hRo hM hcol ht hroot hcr hX's hblk' (Recon.RowLaw.topIn_spec hρ).1
        (reach_lt hr _ (Classification.topIn_inRegion hρ)) (Classification.topIn_inRegion hρ))
    hρm hρτ (l := (l, lc)) (by rw [hx']; exact hlm) (by simp only; rw [hlrow, hurow]) hmk' hblk'
    (by omega) hρd (reach_lt hr)
  have htopB : topIn M root.column d Bs = some (ρr, ρc) := (topIn_congr hBC hρd).trans hρ
  obtain ⟨e, he1, he2⟩ := heq hrB (by omega)
  have hmkB : mkAscends (ctxAt M root.column (M.size - 1) (Ro.extract 0 X') X')
      (topIn M root.column d (⟨Bs, Bs, cl, o, false⟩ : Item).source) = .ok false := by
    rw [show (⟨Bs, Bs, cl, o, false⟩ : Item).source = Bs from rfl, htopB]; exact hmk'
  have hascB : ascends (ctxAt M root.column (M.size - 1) (Ro.extract 0 X') X')
      (topIn M root.column d (⟨Bs, Bs, cl, o, false⟩ : Item).source) = .ok true := by
    rw [show (⟨Bs, Bs, cl, o, false⟩ : Item).source = Bs from rfl, htopB]; exact hasc'
  exact emitLt_irrefl e (hstr d _ e e hrB (by omega) hmkB hascB he1 he2 hblk')

/-- **(S₂) holds.** -/
theorem hypS2_holds : HypS2 := by
  intro v _ m _ Ro M col t root X hRo hM hcol ht hroot hτ hcr hX0 hXs hag
  exact s2At_of_agree hRo hM hcol ht hroot hτ hcr X hX0 hXs hag

/-- **Top theorem**: `|official| = |weak|` from `HypRmk` and `HypTRw`. -/
theorem omegaType_eq_weak_of_Rmk_TR (hR : HypRmk) (htr : WyPto.Chain.HypTRw) :
    WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_Rmk_S2_TR hR hypS2_holds htr

end WyPto.Cmp

#print axioms WyPto.Cmp.reach_eq
#print axioms WyPto.Cmp.s2At_of_agree
#print axioms WyPto.Cmp.hypS2_holds
#print axioms WyPto.Cmp.omegaType_eq_weak_of_Rmk_TR
