import WyPto.Cmp.M1Top

/-!
# (M1) of level `≥ 3` (notes/10-kk.md, Proposition 10.14)

The item-tree induction of `runItemO_emitLe`, bounded by a level `D` (`runItemO_emitLe_le`), so that
the (M1) items can be proved by induction on the level.
-/

namespace WyPto.Cmp

open OmegaY OmegaY.Canonical OmegaY.Official
open OmegaY.Official.Classification (inRegion_iff coeff_slot_high coeff_slot_at inRegion_slot
  inRegion_self mapM_except_spec)

/-- The (M1) leaf up to level `D`. -/
def HypM1ItemLe (ctx : Context) (τ : Row) (D : Nat) : Prop :=
  ∀ (d : Nat) (it : Item) (a b : List Emit), Reach ctx τ d it → 2 ≤ d → d ≤ D →
    mkAscends ctx (topIn ctx.source ctx.rootColumn d it.source) = .ok false →
    ascends ctx (topIn ctx.source ctx.rootColumn d it.source) = .ok true →
    runItemO mkOracles ctx d it = .ok a → runItemO offOracles ctx d it = .ok b → EmitLe ctx a b

/-- **(E) item by item up to level `D`**, given the (M1) leaf up to level `D` (a copy of
`runItemO_emitLe`). (10-kk Proposition 10.9): the cases (M2) and (M3), and every item where the
(M1) decisions agree, by induction on the level; (M1) is the leaf `HypM1Item`. -/
theorem runItemO_emitLe_le {values : List Nat} {ctx : Context} (hb : build values = .ok ctx.source)
    {τ : Row} {D : Nat} (hM1 : HypM1ItemLe ctx τ D) :
    ∀ (d : Nat) (it : Item) (a b : List Emit), d ≤ D → Reach ctx τ d it →
      runItemO mkOracles ctx d it = .ok a → runItemO offOracles ctx d it = .ok b → EmitLe ctx a b
  | 0, _, a, b, _, _, ha, hb' => by
      simp only [runItemO, pure, Except.pure, Except.ok.injEq] at ha hb'
      exact Or.inl (ha.symm.trans hb')
  | 1, it, a, b, _, _, ha, hb' => levelOneO_emitLe hb ha hb'
  | d + 2, it, a, b, hdD, hreach, ha, hb' => by
      -- the (M1) decisions agree, or only the official rule ascends
      by_cases hagree : ∀ bm bo, mkAscends ctx (topIn ctx.source ctx.rootColumn (d + 2) it.source)
          = .ok bm → ascends ctx (topIn ctx.source ctx.rootColumn (d + 2) it.source) = .ok bo →
          bm = bo
      · simp only [runItemO, bind, Except.bind, pure, Except.pure] at ha hb'
        cases hcm : childItemsO mkOracles ctx (d + 2) it with
        | error e => rw [hcm] at ha; cases ha
        | ok cm =>
        cases hco : childItemsO offOracles ctx (d + 2) it with
        | error e => rw [hco] at hb'; cases hb'
        | ok co =>
        rw [hcm] at ha
        rw [hco] at hb'
        simp only at ha hb'
        cases hom : cm.mapM (runItemO mkOracles ctx (d + 1)) with
        | error e => rw [hom] at ha; cases ha
        | ok outm =>
        cases hoo : co.mapM (runItemO offOracles ctx (d + 1)) with
        | error e => rw [hoo] at hb'; cases hb'
        | ok outo =>
        rw [hom] at ha
        rw [hoo] at hb'
        simp only [Except.ok.injEq] at ha hb'
        subst ha hb'
        obtain ⟨t, ht⟩ := childItemsO_prefix hb hagree hcm hco
        obtain ⟨hlm, hallm⟩ := mapM_except_spec _ _ _ hom
        obtain ⟨hlo, hallo⟩ := mapM_except_spec _ _ _ hoo
        have hco_len : co.length = cm.length + t.length := by rw [← ht, List.length_append]
        have hcoget : ∀ k (hk : k < cm.length) (hk' : k < co.length), co[k] = cm[k] := by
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
        rw [← hflat]
        apply flatten_emitLe as outo has_len
        · intro k hka hkb
          by_cases hkm : k < outm.length
          · have h1 : as[k] = outm[k] := by
              simp only [has]; exact List.getElem_append_left hkm
            rw [h1]
            have hkc : k < cm.length := by omega
            have hkco : k < co.length := by omega
            have hrm := hallm k hkc hkm
            have hro := hallo k hkco hkb
            rw [hcoget k hkc hkco] at hro
            exact runItemO_emitLe_le hb hM1 (d + 1) cm[k] outm[k] outo[k] (by omega)
              (Reach.child hreach hcm (List.getElem_mem hkc)) hrm hro
          · have h1 : as[k] = [] := by
              simp only [has]
              rw [List.getElem_append_right (by omega)]
              simp
            rw [h1]
            exact emitLe_nil ctx _
        · intro k k' hk hk' hlt x hx y hy
          have hk'm : k' < outm.length := by
            by_contra hn
            have h1 : as[k'] = [] := by
              simp only [has]
              rw [List.getElem_append_right (by omega)]
              simp
            rw [h1] at hx; simp at hx
          have h1 : as[k'] = outm[k'] := by
            simp only [has]; exact List.getElem_append_left hk'm
          rw [h1] at hx
          have hk'c : k' < cm.length := by omega
          have hkco : k < co.length := by omega
          have hk'co : k' < co.length := by omega
          have hrx := runItemO_rows _ ctx (d + 1) cm[k'] outm[k'] (hallm k' hk'c hk'm) x hx
          have hry := runItemO_rows _ ctx (d + 1) co[k] outo[k] (hallo k hkco hk) y hy
          rw [← hcoget k' hk'c hk'co] at hrx
          obtain ⟨j, j', hjj, hj, hj'⟩ := List.pairwise_iff_getElem.mp hinc k k' hkco hk'co hlt
          rw [hj] at hry
          rw [hj'] at hrx
          exact slot_region_lt (d := d + 2) (by omega) hjj hry hrx
      · -- only the official rule ascends
        push Not at hagree
        obtain ⟨bm, bo, hbm, hbo, hne⟩ := hagree
        cases bm with
        | true => exact absurd (by rw [mkAscends_imp hbm] at hbo; exact Except.ok.inj hbo) hne
        | false =>
          cases bo with
          | false => exact absurd rfl hne
          | true => exact hM1 (d + 2) it a b hreach (by omega) hdD hbm hbo ha hb'

/-- **First strict child.** Children outputs `as` (marker) and `bs` (official): equal or (E)-smaller
before position `k`, (E)-smaller at `k`, and every row of a later marker output above every row of an
earlier official output: then (E)-smaller. -/
theorem flatten_emitLt_at {ctx : Context} :
    ∀ (as bs : List (List Emit)) (k : Nat) (hka : k < as.length) (hkb : k < bs.length),
      (∀ j (h1 : j < as.length) (h2 : j < bs.length), j < k → EmitLe ctx as[j] bs[j]) →
      EmitLt ctx as[k] bs[k] →
      (∀ j k' (hj : j < bs.length) (hk' : k' < as.length), j < k' → j ≤ k →
        ∀ x ∈ as[k'], ∀ y ∈ bs[j], y.row < x.row) →
      EmitLt ctx as.flatten bs.flatten
  | [], _, _, hka, _, _, _, _ => by simp at hka
  | _, [], _, _, hkb, _, _, _ => by simp at hkb
  | a :: as, b :: bs, 0, _, _, _, hk, hsep => by
      simp only [List.getElem_cons_zero] at hk
      simp only [List.flatten_cons]
      refine hk.append _ _ ?_
      intro x hx y hy
      obtain ⟨k', hk', hxk⟩ : ∃ k' : Nat, ∃ hk' : k' < as.length, x ∈ as[k'] := by
        have hmem := List.mem_of_mem_head? hx
        obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp hmem
        obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem hl
        exact ⟨k', hk', hxl⟩
      exact hsep 0 (k' + 1) (by simp) (by simp; omega) (by omega) (le_refl _) x (by simpa using hxk)
        y (by simpa using hy)
  | a :: as, b :: bs, k + 1, hka, hkb, hle, hk, hsep => by
      simp only [List.length_cons] at hka hkb
      have hrest := flatten_emitLt_at as bs k (by omega) (by omega)
        (fun j h1 h2 hj => by
          have := hle (j + 1) (by simp; omega) (by simp; omega) (by omega)
          simpa using this)
        (by simpa using hk)
        (fun j k' hj hk' hjk hjk' x hx y hy => by
          simpa using hsep (j + 1) (k' + 1) (by simp; omega) (by simp; omega) (by omega) (by omega) x
            (by simpa using hx) y (by simpa using hy))
      simp only [List.flatten_cons]
      rcases hle 0 (by simp) (by simp) (by omega) with h0 | h0
      · simp only [List.getElem_cons_zero] at h0
        subst h0
        exact hrest.prepend a
      · simp only [List.getElem_cons_zero] at h0
        refine h0.append _ _ ?_
        intro x hx y hy
        obtain ⟨k', hk', hxk⟩ : ∃ k' : Nat, ∃ hk' : k' < as.length, x ∈ as[k'] := by
          have hmem := List.mem_of_mem_head? hx
          obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp hmem
          obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem hl
          exact ⟨k', hk', hxl⟩
        exact hsep 0 (k' + 1) (by simp) (by simp; omega) (by omega) (by omega) x (by simpa using hxk)
          y (by simpa using hy)

theorem generations_ge {M : Mountain} {cr : Nat} {C : Row} :
    ∀ (fuel : Nat) (ref : Ref) (cell : Cell) (n g : Nat),
      generations M cr C fuel ref cell n = .ok g → n ≤ g ∧ (cr < ref.column → n + 1 ≤ g)
  | 0, _, _, _, _, h => by simp [generations, throw, throwThe, MonadExceptOf.throw] at h
  | fuel + 1, ref, cell, n, g, h => by
      unfold generations at h
      by_cases hc : ref.column ≤ cr
      · rw [if_pos hc] at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        exact ⟨by omega, fun h' => by omega⟩
      · rw [if_neg hc] at h
        simp only [bind, Except.bind] at h
        split at h
        · cases h
        rename_i p _
        split at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
        split at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
        rename_i r c _
        have := (generations_ge fuel r c (n + 1) g h).1
        exact ⟨by omega, fun _ => this⟩

theorem emitLt_single {ctx : Context} {r : Row} {p q : Nat} (h : p < q) :
    EmitLt ctx [⟨r, some p⟩] [⟨r, some q⟩] :=
  ⟨0, fun j hj => by omega, Or.inr ⟨_, _, rfl, rfl, Or.inr ⟨rfl, legColumn_lt h⟩⟩⟩

set_option maxHeartbeats 2000000 in
/-- **The bottom of the descent** (10-kk Proposition 10.14, the band `S₂`): the marker rule copies
the nodes of `x` in a level-2 region `S` (case 1), the official rule copies `u = (x, C)` (case 4).
The outputs agree up to the row `C`; above it the official rule has `(C + 1, col π(u))`, and the
marker rule either nothing in `S` or the node `(x, C + 1)` with a smaller left column (`hS2`). -/
theorem descent2 {values : List Nat} {ctx : Context} (hb : build values = .ok ctx.source)
    {S T : Row} {ρr : Ref} {ρc : Cell} {uRef : Ref} {uc : Cell} {o : Nat} {A B : List Emit}
    (hρ : topIn ctx.source ctx.rootColumn 2 S = some (ρr, ρc))
    (hmk : mkAscends ctx (some (ρr, ρc)) = .ok false) (hoff : ascends ctx (some (ρr, ρc)) = .ok true)
    (hn : nodeAt ctx.source ctx.x (official ρc.row) = some (uRef, uc)) (hblk : ctx.block ≠ 0)
    (hHB : ∀ g, generations ctx.source ctx.rootColumn (official ρc.row) (ctx.x + 1) uRef uc 0 =
      .ok g → (official ρc.row).coeff 0 + 1 ≤ heightOf 2 (topIn ctx.result ctx.boundary 2 T) + g)
    (hS2 : ∀ v ∈ realNodes ctx.source ctx.x,
      official v.2.row = slot 2 S ((official ρc.row).coeff 0 + 1) →
      ∀ l l', v.2.left = some l → uc.left = some l' → l.column < l'.column)
    (ha : runItemO mkOracles ctx 2 ⟨S, T, none, 0, false⟩ = .ok A)
    (hb' : runItemO offOracles ctx 2 ⟨S, T, some (official ρc.row), o, false⟩ = .ok B) :
    EmitLt ctx A B := by
  have hρS : inRegion 2 S (official ρc.row) = true := Classification.topIn_inRegion hρ
  obtain ⟨hum, hurow⟩ := Recon.RowLaw.nodeAt_spec hn
  have huS : inRegion 2 S (official uc.row) = true := by rw [hurow]; exact hρS
  have hR1 : 1 ≤ (official ρc.row).coeff 0 := by
    by_contra h0
    have href : referenceRow (official ρc.row) = official ρc.row := by
      unfold referenceRow; rw [if_neg (by omega)]
    have hreach : reachesRoot ctx.source ctx.rootColumn (ctx.x + 1) uRef = .ok false := by
      simpa [mkAscends, hoff, hn, bind, Except.bind, pure, Except.pure] using hmk
    simp only [ascends, href, hn] at hoff
    rw [hoff] at hreach
    cases hreach
  cases htop : topIn ctx.source ctx.x 2 S with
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
  simp only [runItemO, bind, Except.bind, pure, Except.pure] at ha hb'
  cases hcm : childItemsO mkOracles ctx 2 ⟨S, T, none, 0, false⟩ with
  | error e => rw [hcm] at ha; cases ha
  | ok cm =>
  cases hco : childItemsO offOracles ctx 2 ⟨S, T, some (official ρc.row), o, false⟩ with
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
  simp only [mkOracles, offOracles, hρ, htop, hmk, hoff, hn, bind, Except.bind,
    Bool.false_eq_true, not_false_eq_true, if_true, not_true_eq_false, if_false, ↓reduceIte] at hcm hco
  simp only [Option.isSome_none, Bool.false_eq_true, ne_eq, not_true_eq_false, or_self, if_false,
    pure, Except.pure, Except.ok.injEq] at hcm
  subst hcm
  simp only [pure, Except.pure] at hco
  cases hg : generations ctx.source ctx.rootColumn (official ρc.row) (ctx.x + 1) uRef uc 0 with
  | error e => rw [hg] at hco; cases hco
  | ok g =>
  rw [hg] at hco
  simp only at hco
  split at hco
  · simp [throw, throwThe, MonadExceptOf.throw] at hco
  rename_i hchk
  simp only [true_and, not_or, ne_eq, not_not] at hchk
  obtain ⟨hbsome, ho0⟩ := hchk
  subst ho0
  simp only [Except.ok.injEq, if_neg hblk] at hco
  subst hco
  have hHR : heightOf 2 (some (ρr, ρc)) = (official ρc.row).coeff 0 := rfl
  have hHT : height 2 (official aCell.row) = (official aCell.row).coeff 0 := rfl
  have hHB' := hHB g hg
  generalize hBdef : heightOf 2 (topIn ctx.result ctx.boundary 2 T) = hB at hoo hHB'
  rw [hHR] at hoo
  rw [hHT] at hom
  generalize hRdef : (official ρc.row).coeff 0 = hR at hoo hom hR1 hRT hrun hHB' hS2
  generalize hTdef : (official aCell.row).coeff 0 = hT at hoo hom hRT hrun
  have hlen : ((hB : Int) + (g : Int) - ((0 : Nat) : Int) + 1).toNat = hB + g + 1 := by omega
  rw [hlen] at hoo
  obtain ⟨hlm, hallm⟩ := Classification.mapM_except_spec _ _ _ hom
  obtain ⟨hlo, hallo⟩ := Classification.mapM_except_spec _ _ _ hoo
  simp only [List.length_map, List.length_range] at hlm hlo
  have hslotR : slot 2 S hR = official ρc.row := (eq_slot2 hρS hRdef).symm
  have hu_n : nodeAt ctx.source ctx.x (slot 2 S hR) = some (uRef, uc) := by rw [hslotR]; exact hn
  -- the marker output at the root slot
  obtain ⟨l1, hl1, hmR⟩ : ∃ l1, uc.left = some l1 ∧
      ∀ h : hR < outm.length, outm[hR] = [⟨slot 2 T hR, some l1.column⟩] := by
    have h1 := hallm hR (by simp; omega) (by omega)
    simp only [List.getElem_map, List.getElem_range] at h1
    obtain ⟨l, hl, hout⟩ := levelOneO_single hu_n (slot2_ne_zero hR1) h1
    exact ⟨l, hl, fun _ => hout⟩
  -- the official outputs from the root slot on
  have hoj : ∀ j (hj : hR ≤ j) (hj' : j < outo.length),
      outo[j] = [⟨slot 2 T j, some l1.column⟩] := by
    intro j hj hj'
    have h1 := hallo j (by simp; omega) hj'
    simp only [List.getElem_map, List.getElem_range, if_neg (show ¬ j < hR by omega)] at h1
    obtain ⟨l, hl, hout⟩ := levelOneO_clean hu_n hn h1
    rw [hl1] at hl
    cases hl
    exact hout
  -- the common outputs up to the root slot
  have heqR : ∀ j (hj : j ≤ hR) (h1 : j < outm.length) (h2 : j < outo.length),
      outm[j] = outo[j] := by
    intro j hj h1 h2
    rcases Nat.lt_or_ge j hR with h | h
    · have hm := hallm j (by simp; omega) h1
      have ho := hallo j (by simp; omega) h2
      simp only [List.getElem_map, List.getElem_range, if_pos h] at hm ho
      rw [levelOneO_none mkOracles offOracles ctx rfl, ho] at hm
      exact (Except.ok.inj hm).symm
    · obtain rfl : j = hR := by omega
      rw [hmR h1, hoj j (le_refl _) h2]
  rcases Nat.lt_or_ge hR hT with hN | hN
  · -- the node `(x, C + 1)` is in the region
    obtain ⟨v, hv, _, hvrow⟩ := hrun 1 (by omega)
    have hvn : nodeAt ctx.source ctx.x (slot 2 S (hR + 1)) = some v := by
      rw [← hvrow]; exact Recon.JumpLaw.nodeAt_eq_of_mem hb hv
    have h1 := hallm (hR + 1) (by simp; omega) (by omega)
    simp only [List.getElem_map, List.getElem_range] at h1
    obtain ⟨vr, vc⟩ := v
    obtain ⟨l, hl, hout⟩ := levelOneO_single hvn (slot2_ne_zero (by omega)) h1
    have hlt := hS2 (vr, vc) hv hvrow l l1 hl hl1
    apply flatten_emitLt_at outm outo (hR + 1) (by omega) (by omega)
    · intro j h1 h2 hj
      exact Or.inl (heqR j (by omega) h1 h2)
    · rw [hout, hoj (hR + 1) (by omega) (by omega)]
      exact emitLt_single hlt
    · intro j k' hj hk' hjk _ x hx y hy
      have hrx := runItemO_rows mkOracles ctx 1 _ _ (hallm k' (by simp; omega) hk') x hx
      have hry := runItemO_rows offOracles ctx 1 _ _ (hallo j (by simp; omega) hj) y hy
      simp only [List.getElem_map, List.getElem_range] at hrx hry
      have hyt : inRegion 1 (slot 2 T j) y.row = true := by
        split at hry <;> exact hry
      exact slot_region_lt (d := 2) (le_refl 2) hjk hyt hrx
  · -- the marker rule has nothing above `(x, C)` in the region
    have htake : outm = outo.take (hR + 1) := by
      apply List.ext_getElem (by simp; omega)
      intro j h1 h2
      simp only [List.getElem_take]
      exact heqR j (by omega) h1 (by omega)
    rw [htake]
    conv => rhs; rw [← List.take_append_drop (hR + 1) outo]
    rw [List.flatten_append]
    have hne : (outo.drop (hR + 1)).flatten ≠ [] := by
      intro h
      rw [List.flatten_eq_nil_iff] at h
      have hmem : outo[hR + 1]'(by omega) ∈ outo.drop (hR + 1) :=
        List.mem_iff_getElem.mpr ⟨0, by simp; omega, by simp⟩
      have := h _ hmem
      rw [hoj (hR + 1) (by omega) (by omega)] at this
      simp at this
    have := (emitLt_nil (ctx := ctx) hne).prepend (outo.take (hR + 1)).flatten
    simpa using this

theorem coeff_le_of_region {e : Nat} {S r r' : Row} (h : inRegion e S r = true)
    (h' : inRegion e S r' = true) (hle : r ≤ r') : r.coeff (e - 2) ≤ r'.coeff (e - 2) := by
  rw [Classification.inRegion_iff] at h h'
  by_contra hn
  have hlt : r' < r := Row.lt_iff.mpr ⟨e - 2, fun j hj => by rw [h' j (by omega), h j (by omega)],
    by omega⟩
  exact absurd hle (not_le.mpr hlt)

/-- The top of a region in a column is at least as high as any node of the region. -/
theorem topIn_height_ge {values : List Nat} {M : Mountain} (hb : build values = .ok M) {c e : Nat}
    {S : Row} {u a : Ref × Cell} (hu : u ∈ realNodes M c) (huS : inRegion e S (official u.2.row) = true)
    (ha : topIn M c e S = some a) :
    (official u.2.row).coeff (e - 2) ≤ (official a.2.row).coeff (e - 2) := by
  have hV := build_valid_of_success hb
  obtain ⟨ham, haS, hmax⟩ := Recon.RowLaw.topIn_spec ha
  have hiu := hmax u hu huS
  apply coeff_le_of_region huS haS
  rcases Nat.eq_or_lt_of_le hiu with h | h
  · have := Recon.realNodes_index_eq hu ham h
    rw [this]
  · exact le_of_lt (Total.realNodes_official_lt hV hu ham h)

theorem HypM1ItemLe.mono {ctx : Context} {τ : Row} {D D' : Nat} (h : HypM1ItemLe ctx τ D)
    (hD : D' ≤ D) : HypM1ItemLe ctx τ D' :=
  fun d it a b hr hd hdD => h d it a b hr hd (by omega)

set_option maxHeartbeats 4000000 in
/-- **The descent** (10-kk Proposition 10.14): at every level `e ≥ 2`, in an aligned region `S` with
root top `ρ`, the marker copy of the nodes of `x` (case 1) is (E)-smaller than the official clean
copy of `u = (x, C)` (case 4). -/
theorem descent {values : List Nat} {ctx : Context} (hb : build values = .ok ctx.source) {τ : Row}
    {ρr : Ref} {ρc : Cell} {uRef : Ref} {uc : Cell}
    (hmk : mkAscends ctx (some (ρr, ρc)) = .ok false) (hoff : ascends ctx (some (ρr, ρc)) = .ok true)
    (hn : nodeAt ctx.source ctx.x (official ρc.row) = some (uRef, uc)) (hblk : ctx.block ≠ 0)
    (hHB : ∀ e S g, 2 ≤ e → inRegion e S (official ρc.row) = true →
      generations ctx.source ctx.rootColumn (official ρc.row) (ctx.x + 1) uRef uc 0 = .ok g →
      (official ρc.row).coeff (e - 2) + 1 ≤ heightOf e (topIn ctx.result ctx.boundary e S) + g)
    (hS2 : ∀ S, topIn ctx.source ctx.rootColumn 2 S = some (ρr, ρc) →
      ∀ v ∈ realNodes ctx.source ctx.x,
      official v.2.row = slot 2 S ((official ρc.row).coeff 0 + 1) →
      ∀ l l', v.2.left = some l → uc.left = some l' → l.column < l'.column) :
    ∀ (e : Nat) (S : Row) (o : Nat) (A B : List Emit), 2 ≤ e → HypM1ItemLe ctx τ (e - 1) →
      Reach ctx τ e ⟨S, S, none, 0, false⟩ →
      topIn ctx.source ctx.rootColumn e S = some (ρr, ρc) →
      runItemO mkOracles ctx e ⟨S, S, none, 0, false⟩ = .ok A →
      runItemO offOracles ctx e ⟨S, S, some (official ρc.row), o, false⟩ = .ok B → EmitLt ctx A B
  | 0, _, _, _, _, he, _, _, _, _, _ => by omega
  | 1, _, _, _, _, he, _, _, _, _, _ => by omega
  | 2, S, o, A, B, _, _, _, hρ, ha, hb' => by
      have hρS : inRegion 2 S (official ρc.row) = true := Classification.topIn_inRegion hρ
      exact descent2 hb hρ hmk hoff hn hblk (fun g hg => hHB 2 S g le_rfl hρS hg) (hS2 S hρ) ha hb'
  | e + 3, S, o, A, B, _, hIH, hreach, hρ, ha, hb' => by
      have hρS : inRegion (e + 3) S (official ρc.row) = true := Classification.topIn_inRegion hρ
      obtain ⟨hum, hurow⟩ := Recon.RowLaw.nodeAt_spec hn
      have huS : inRegion (e + 3) S (official uc.row) = true := by rw [hurow]; exact hρS
      cases htop : topIn ctx.source ctx.x (e + 3) S with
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
      have hRT := topIn_height_ge hb hum huS htop
      simp only [hurow, show e + 3 - 2 = e + 1 by omega] at hRT
      rw [runItemO] at ha hb'
      simp only [bind, Except.bind, pure, Except.pure] at ha hb'
      cases hcm : childItemsO mkOracles ctx (e + 3) ⟨S, S, none, 0, false⟩ with
      | error err => rw [hcm] at ha; cases ha
      | ok cm =>
      cases hco : childItemsO offOracles ctx (e + 3) ⟨S, S, some (official ρc.row), o, false⟩ with
      | error err => rw [hco] at hb'; cases hb'
      | ok co =>
      rw [hcm] at ha
      rw [hco] at hb'
      simp only at ha hb'
      cases hom : cm.mapM (runItemO mkOracles ctx (e + 2)) with
      | error err => rw [hom] at ha; cases ha
      | ok outm =>
      cases hoo : co.mapM (runItemO offOracles ctx (e + 2)) with
      | error err => rw [hoo] at hb'; cases hb'
      | ok outo =>
      rw [hom] at ha
      rw [hoo] at hb'
      simp only [Except.ok.injEq] at ha hb'
      subst ha hb'
      have hcm' := hcm
      unfold childItemsO at hcm hco
      simp only [mkOracles, offOracles, hρ, htop, hmk, hoff, hn, bind, Except.bind,
        Bool.false_eq_true, not_false_eq_true, if_true, not_true_eq_false, if_false, ↓reduceIte]
        at hcm hco
      simp only [Option.isSome_none, Bool.false_eq_true, ne_eq, not_true_eq_false, or_self, if_false,
        pure, Except.pure, Except.ok.injEq] at hcm
      subst hcm
      simp only [pure, Except.pure] at hco
      cases hg : generations ctx.source ctx.rootColumn (official ρc.row) (ctx.x + 1) uRef uc 0 with
      | error err => rw [hg] at hco; cases hco
      | ok g =>
      rw [hg] at hco
      simp only at hco
      split at hco
      · simp [throw, throwThe, MonadExceptOf.throw] at hco
      rename_i hchk
      simp only [true_and, not_or, ne_eq, not_not] at hchk
      obtain ⟨_, ho0⟩ := hchk
      subst ho0
      simp only [Except.ok.injEq, if_neg hblk] at hco
      subst hco
      have hHB' := hHB (e + 3) S g (by omega) hρS hg
      simp only [show e + 3 - 2 = e + 1 by omega] at hHB'
      have hHR : heightOf (e + 3) (some (ρr, ρc)) = (official ρc.row).coeff (e + 1) := rfl
      have hHT : height (e + 3) (official aCell.row) = (official aCell.row).coeff (e + 1) := rfl
      generalize hBdef : heightOf (e + 3) (topIn ctx.result ctx.boundary (e + 3) S) = hB at hoo hHB'
      rw [hHR] at hoo
      rw [hHT] at hom hcm'
      generalize hRdef : (official ρc.row).coeff (e + 1) = hR at hoo hom hRT hHB'
      generalize hTdef : (official aCell.row).coeff (e + 1) = hT at hoo hom hRT hcm'
      have hlen : ((hB : Int) + (g : Int) - ((0 : Nat) : Int) + 1).toNat = hB + g + 1 := by omega
      rw [hlen] at hoo
      obtain ⟨hlm, hallm⟩ := Classification.mapM_except_spec _ _ _ hom
      obtain ⟨hlo, hallo⟩ := Classification.mapM_except_spec _ _ _ hoo
      simp only [List.length_map, List.length_range] at hlm hlo
      have hslotρ : topIn ctx.source ctx.rootColumn (e + 2) (slot (e + 3) S hR) = some (ρr, ρc) := by
        have := Classification.Proofs.ChainCorr.Inner.topIn_slot (d := e + 1) hρ
        rw [hRdef] at this
        exact this
      have hmem : ∀ j, j ≤ hT → (⟨slot (e + 3) S j, slot (e + 3) S j, none, 0, false⟩ : Item) ∈
          List.map (fun j => (⟨slot (e + 3) S j, slot (e + 3) S j, none, 0, false⟩ : Item))
            (List.range (hT + 1)) :=
        fun j hj => List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩
      have hkm : hR < outm.length := by omega
      have hko : hR < outo.length := by omega
      apply flatten_emitLt_at outm outo hR hkm hko
      · intro j h1 h2 hj
        have hm := hallm j (by simp; omega) h1
        have ho := hallo j (by simp; omega) h2
        simp only [List.getElem_map, List.getElem_range, if_pos hj] at hm ho
        exact runItemO_emitLe_le hb (hIH.mono (by omega)) (e + 2) _ _ _ (le_refl _)
          (Reach.child hreach hcm' (hmem j (by omega))) hm ho
      · have hm := hallm hR (by simp; omega) hkm
        have ho := hallo hR (by simp; omega) hko
        simp only [List.getElem_map, List.getElem_range, lt_self_iff_false, if_false,
          decide_false] at hm ho
        exact descent hb hmk hoff hn hblk hHB hS2 (e + 2) _ _ _ _ (by omega) (hIH.mono (by omega))
          (Reach.child hreach hcm' (hmem hR hRT)) hslotρ hm ho
      · intro j k' hj hk' hjk _ x hx y hy
        have hrx := runItemO_rows mkOracles ctx (e + 2) _ _ (hallm k' (by simp; omega) hk') x hx
        have hry := runItemO_rows offOracles ctx (e + 2) _ _ (hallo j (by simp; omega) hj) y hy
        simp only [List.getElem_map, List.getElem_range] at hrx hry
        have hyt : inRegion (e + 2) (slot (e + 3) S j) y.row = true := by
          split at hry <;> exact hry
        exact slot_region_lt (d := e + 3) (by omega) hjk hyt hrx

set_option maxHeartbeats 4000000 in
/-- **(M1) of level `≥ 3`** (10-kk Proposition 10.14) for an aligned item, from the descent leaves
`hHB` (boundary height) and `hS2` (the left column at `(x, C + 1)`). -/
theorem m1High {values : List Nat} {ctx : Context} (hb : build values = .ok ctx.source) {τ : Row}
    {d : Nat} (hd : 3 ≤ d) {S : Row} {a b : List Emit}
    (hIH : HypM1ItemLe ctx τ (d - 1)) (hreach : Reach ctx τ d ⟨S, S, none, 0, false⟩)
    (hmk : mkAscends ctx (topIn ctx.source ctx.rootColumn d S) = .ok false)
    (hoff : ascends ctx (topIn ctx.source ctx.rootColumn d S) = .ok true)
    (hMD : heightOf d (topIn ctx.source ctx.rootColumn d S) <
      heightOf d (topIn ctx.source ctx.lastColumn d S))
    (hHB : ctx.block ≠ 0 → ∀ ρr ρc uRef uc, topIn ctx.source ctx.rootColumn d S = some (ρr, ρc) →
      nodeAt ctx.source ctx.x (official ρc.row) = some (uRef, uc) → ∀ e S' g, 2 ≤ e →
      inRegion e S' (official ρc.row) = true →
      generations ctx.source ctx.rootColumn (official ρc.row) (ctx.x + 1) uRef uc 0 = .ok g →
      (official ρc.row).coeff (e - 2) + 1 ≤ heightOf e (topIn ctx.result ctx.boundary e S') + g)
    (hS2 : ctx.block ≠ 0 → ∀ ρr ρc uRef uc, topIn ctx.source ctx.rootColumn d S = some (ρr, ρc) →
      nodeAt ctx.source ctx.x (official ρc.row) = some (uRef, uc) → ∀ S',
      topIn ctx.source ctx.rootColumn 2 S' = some (ρr, ρc) → ∀ v ∈ realNodes ctx.source ctx.x,
      official v.2.row = slot 2 S' ((official ρc.row).coeff 0 + 1) →
      ∀ l l', v.2.left = some l → uc.left = some l' → l.column < l'.column)
    (ha : runItemO mkOracles ctx d ⟨S, S, none, 0, false⟩ = .ok a)
    (hb' : runItemO offOracles ctx d ⟨S, S, none, 0, false⟩ = .ok b) :
    EmitLe ctx a b ∧ (ctx.block ≠ 0 → EmitLt ctx a b) := by
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 3 := ⟨d - 3, by omega⟩
  cases hrho : topIn ctx.source ctx.rootColumn (d + 3) S with
  | none => rw [hrho] at hoff; simp [ascends, pure, Except.pure] at hoff
  | some ρ =>
  obtain ⟨ρr, ρc⟩ := ρ
  have hρS : inRegion (d + 3) S (official ρc.row) = true := Classification.topIn_inRegion hrho
  rw [hrho] at hmk hoff hMD
  cases hn : nodeAt ctx.source ctx.x (official ρc.row) with
  | none =>
    simp [mkAscends, hoff, hn, bind, Except.bind, pure, Except.pure] at hmk
  | some uu =>
  obtain ⟨uRef, uc⟩ := uu
  obtain ⟨hum, hurow⟩ := Recon.RowLaw.nodeAt_spec hn
  have huS : inRegion (d + 3) S (official uc.row) = true := by rw [hurow]; exact hρS
  cases htop : topIn ctx.source ctx.x (d + 3) S with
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
  have hRT := topIn_height_ge hb hum huS htop
  simp only [hurow, show d + 3 - 2 = d + 1 by omega] at hRT
  rw [runItemO] at ha hb'
  simp only [bind, Except.bind, pure, Except.pure] at ha hb'
  cases hcm : childItemsO mkOracles ctx (d + 3) ⟨S, S, none, 0, false⟩ with
  | error err => rw [hcm] at ha; cases ha
  | ok cm =>
  cases hco : childItemsO offOracles ctx (d + 3) ⟨S, S, none, 0, false⟩ with
  | error err => rw [hco] at hb'; cases hb'
  | ok co =>
  rw [hcm] at ha
  rw [hco] at hb'
  simp only at ha hb'
  cases hom : cm.mapM (runItemO mkOracles ctx (d + 2)) with
  | error err => rw [hom] at ha; cases ha
  | ok outm =>
  cases hoo : co.mapM (runItemO offOracles ctx (d + 2)) with
  | error err => rw [hoo] at hb'; cases hb'
  | ok outo =>
  rw [hom] at ha
  rw [hoo] at hb'
  simp only [Except.ok.injEq] at ha hb'
  subst ha hb'
  have hcm' := hcm
  unfold childItemsO at hcm hco
  simp only [mkOracles, offOracles, hrho, htop, hmk, hoff, bind, Except.bind,
    Bool.false_eq_true, not_false_eq_true, if_true, not_true_eq_false, if_false, ↓reduceIte]
    at hcm hco
  simp only [Option.isSome_none, Bool.false_eq_true, ne_eq, not_true_eq_false, or_self, if_false,
    pure, Except.pure, Except.ok.injEq] at hcm hco
  subst hcm hco
  have he0 : (if d + 3 = 2 then (1 : Int) else 0) = 0 := by simp
  rw [he0] at hoo
  have hHR : heightOf (d + 3) (some (ρr, ρc)) = (official ρc.row).coeff (d + 1) := rfl
  have hHT : height (d + 3) (official aCell.row) = (official aCell.row).coeff (d + 1) := rfl
  rw [hHR] at hoo hMD
  rw [hHT] at hom hoo hcm'
  generalize hcut : heightOf (d + 3) (topIn ctx.source ctx.lastColumn (d + 3) S) = hCut at hMD hoo
  generalize hRdef : (official ρc.row).coeff (d + 1) = hR at hoo hom hRT hMD
  generalize hTdef : (official aCell.row).coeff (d + 1) = hT at hoo hom hRT hcm'
  have hlift : ((hCut : Int) - (hR : Int)) * (ctx.block : Int) =
      (((hCut - hR) * ctx.block : Nat) : Int) := by
    rw [Nat.cast_mul, Nat.cast_sub (le_of_lt hMD)]
  rw [hlift] at hoo
  generalize hΔ : (hCut - hR) * ctx.block = Δ at hoo
  have hlenco : ((hT : Int) + (Δ : Int) + 1).toNat = hT + Δ + 1 := by omega
  rw [hlenco] at hoo
  obtain ⟨hlm, hallm⟩ := Classification.mapM_except_spec _ _ _ hom
  obtain ⟨hlo, hallo⟩ := Classification.mapM_except_spec _ _ _ hoo
  simp only [List.length_map, List.length_range] at hlm hlo
  have hmem : ∀ j, j ≤ hT → (⟨slot (d + 3) S j, slot (d + 3) S j, none, 0, false⟩ : Item) ∈
      List.map (fun j => (⟨slot (d + 3) S j, slot (d + 3) S j, none, 0, false⟩ : Item))
        (List.range (hT + 1)) :=
    fun j hj => List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩
  -- separation of the children
  have hsep : ∀ j k' (hj : j < outo.length) (hk' : k' < outm.length), j < k' →
      ∀ x ∈ outm[k'], ∀ y ∈ outo[j], y.row < x.row := by
    intro j k' hj hk' hjk x hx y hy
    have hrx := runItemO_rows mkOracles ctx (d + 2) _ _ (hallm k' (by simp; omega) hk') x hx
    have hry := runItemO_rows offOracles ctx (d + 2) _ _ (hallo j (by simp; omega) hj) y hy
    simp only [List.getElem_map, List.getElem_range] at hrx hry
    have hyt : inRegion (d + 2) (slot (d + 3) S j) y.row = true := by
      split at hry
      · exact hry
      · split at hry <;> exact hry
    exact slot_region_lt (d := d + 3) (by omega) hjk hyt hrx
  -- the children below the root slot
  have hlow : ∀ j (h1 : j < outm.length) (h2 : j < outo.length), j < hR →
      EmitLe ctx outm[j] outo[j] := by
    intro j h1 h2 hj
    have hm := hallm j (by simp; omega) h1
    have ho := hallo j (by simp; omega) h2
    simp only [List.getElem_map, List.getElem_range, if_pos hj] at hm ho
    exact runItemO_emitLe_le hb (hIH.mono (by omega)) (d + 2) _ _ _ (le_refl _)
      (Reach.child hreach hcm' (hmem j (by omega))) hm ho
  by_cases hblk : ctx.block = 0
  · -- block `0`: the official children are the marker children
    refine ⟨?_, fun h => absurd hblk h⟩
    have hΔ0 : Δ = 0 := by rw [← hΔ, hblk, Nat.mul_zero]
    subst hΔ0
    apply flatten_emitLe outm outo (by omega) ?_ (fun j k' hj hk' hjk => hsep j k' hj hk' hjk)
    intro j h1 h2
    rcases Nat.lt_or_ge j hR with hj | hj
    · exact hlow j h1 h2 hj
    · have hm := hallm j (by simp; omega) h1
      have ho := hallo j (by simp; omega) h2
      have hlt : ¬ ((j : Nat) : Int) < (hR : Int) + ((0 : Nat) : Int) + 0 := by omega
      have hsub : (((j : Nat) : Int) - ((0 : Nat) : Int)).toNat = j := by omega
      simp only [List.getElem_map, List.getElem_range, if_neg (show ¬ j < hR by omega), hlt,
        if_false, hsub, hblk, not_true_eq_false, false_and, decide_false] at hm ho
      exact runItemO_emitLe_le hb (hIH.mono (by omega)) (d + 2) _ _ _ (le_refl _)
        (Reach.child hreach hcm' (hmem j (by omega))) hm ho
  · have hΔ1 : 1 ≤ Δ := by
      rw [← hΔ]
      exact Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hblk)
    suffices hlt : EmitLt ctx outm.flatten outo.flatten from ⟨Or.inr hlt, fun _ => hlt⟩
    have hslotρ : topIn ctx.source ctx.rootColumn (d + 2) (slot (d + 3) S hR) = some (ρr, ρc) := by
      have := Classification.Proofs.ChainCorr.Inner.topIn_slot (d := d + 1) hrho
      rw [hRdef] at this
      exact this
    apply flatten_emitLt_at outm outo hR (by omega) (by omega) hlow
    · have hm := hallm hR (by simp; omega) (by omega)
      have ho := hallo hR (by simp; omega) (by omega)
      have hlt : ((hR : Nat) : Int) < (hR : Int) + (Δ : Int) + 0 := by omega
      simp only [List.getElem_map, List.getElem_range, lt_self_iff_false, if_false, hlt, if_true,
        decide_false] at hm ho
      exact descent hb hmk hoff hn hblk (hHB hblk ρr ρc uRef uc hrho hn) (hS2 hblk ρr ρc uRef uc hrho hn)
        (d + 2) _ _ _ _ (by omega) (hIH.mono (by omega))
        (Reach.child hreach hcm' (hmem hR hRT)) hslotρ hm ho
    · exact fun j k' hj hk' hjk _ => hsep j k' hj hk' hjk

/-! ## The (M1) items are aligned -/

/-- Above the root top of a region, its slots have no node of the root column. -/
theorem slot_above_root {values : List Nat} {M : Mountain} (hb : build values = .ok M) {c d : Nat}
    {S : Row} {ρr : Ref} {ρc : Cell} (hρ : topIn M c (d + 2) S = some (ρr, ρc)) {k : Nat}
    (hk : heightOf (d + 2) (some (ρr, ρc)) < k) : topIn M c (d + 1) (slot (d + 2) S k) = none := by
  cases hq : topIn M c (d + 1) (slot (d + 2) S k) with
  | none => rfl
  | some q =>
    exfalso
    obtain ⟨hqm, hqin, _⟩ := Recon.RowLaw.topIn_spec hq
    obtain ⟨hqS, hqk⟩ := Recon.RowLaw.inRegion_slot_iff.mp hqin
    have := topIn_height_ge hb hqm hqS hρ
    simp only [show d + 2 - 2 = d by omega, hqk] at this
    have h2 : heightOf (d + 2) (some (ρr, ρc)) = (official ρc.row).coeff d := rfl
    omega

theorem mkAscends_none (ctx : Context) : mkAscends ctx none = .ok false := by
  simp [mkAscends, ascends, bind, Except.bind, pure, Except.pure]

/-- **Alignment.** Along the marker run, an item without a cut bottom either copies its region to
itself, or its region has no node of the root column. -/
theorem reach_aligned {values : List Nat} {ctx : Context} (hb : build values = .ok ctx.source)
    {τ : Row}
    (hMD : ∀ d it, Reach ctx τ (d + 2) it → ∀ ρ, topIn ctx.source ctx.rootColumn (d + 2) it.source =
      some ρ → heightOf (d + 2) (some ρ) < heightOf (d + 2)
        (topIn ctx.source ctx.lastColumn (d + 2) it.source)) :
    ∀ {d : Nat} {it : Item}, Reach ctx τ d it → it.cutBottom = false →
      it.source = it.target ∨ topIn ctx.source ctx.rootColumn d it.source = none := by
  intro d it hr
  induction hr with
  | base h =>
    intro _
    left
    unfold lowerItems at h
    simp only [List.mem_flatMap, List.mem_map] at h
    obtain ⟨k, _, j, _, hj⟩ := h
    simp only [Prod.mk.injEq] at hj
    obtain ⟨_, rfl⟩ := hj
    rfl
  | @child d it c cs hpar hcs hc ih =>
    intro hcb
    have hMDp := hMD d it hpar
    unfold childItemsO at hcs
    simp only [bind, Except.bind, pure, Except.pure] at hcs
    cases htop : topIn ctx.source ctx.x (d + 2) it.source with
    | none => rw [htop] at hcs; simp at hcs; subst hcs; simp at hc
    | some a =>
    rw [htop] at hcs
    simp only at hcs
    have hcase1 : ∀ n, c ∈ List.map (fun j => (⟨slot (d + 2) it.source j,
        slot (d + 2) it.target j, none, 0, false⟩ : Item)) (List.range n) → it.cutBottom = false →
        c.source = c.target ∨ topIn ctx.source ctx.rootColumn (d + 1) c.source = none := by
      intro n hcm hpcb
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hcm
      rcases ih hpcb with h | h
      · left; simp only [h]
      · right; exact Classification.Proofs.ChainCorr.Inner.Clean.slot_sub_empty h j
    generalize hrho : topIn ctx.source ctx.rootColumn (d + 2) it.source = rho at hcs hMDp ih
    cases hasc : mkOracles.asc ctx rho with
    | error e => rw [hasc] at hcs; cases hcs
    | ok v =>
    rw [hasc] at hcs
    simp only at hcs
    by_cases hv : v = true
    swap
    · have hv' : v = false := by simpa using hv
      subst hv'
      simp only [Bool.false_eq_true, not_false_eq_true, if_true] at hcs
      by_cases hthr : it.clean.isSome = true ∨ ¬it.offset = 0 ∨ it.cutBottom = true
      · simp [hthr, throw, throwThe, MonadExceptOf.throw] at hcs
      · simp only [hthr, if_false, Except.ok.injEq] at hcs
        subst hcs
        simp only [not_or, ne_eq, not_not, Bool.not_eq_true] at hthr
        exact hcase1 _ hc hthr.2.2
    subst hv
    cases rho with
    | none => simp [mkOracles, mkAscends_none] at hasc
    | some ρ =>
    obtain ⟨ρr, ρc⟩ := ρ
    have hal : it.cutBottom = false → it.source = it.target := fun h => (ih h).resolve_right (by simp)
    rw [if_neg (by simp)] at hcs
    have hMDρ := hMDp (ρr, ρc) rfl
    generalize hHR : heightOf (d + 2) (some (ρr, ρc)) = hR at hcs hMDρ
    generalize hHC : heightOf (d + 2) (topIn ctx.source ctx.lastColumn (d + 2) it.source) = hC
      at hcs hMDρ
    have habove : ∀ k, hR < k → topIn ctx.source ctx.rootColumn (d + 1) (slot (d + 2) it.source k) = none :=
      fun k hk => slot_above_root hb hrho (by rw [hHR]; exact hk)
    cases hcl : it.clean with
    | none =>
      rw [hcl] at hcs
      try simp only at hcs
      by_cases hpcb : it.cutBottom = true
      · -- case 3
        rw [if_neg (by simp [hpcb])] at hcs
        have hcs := Except.ok.inj hcs
        subst hcs
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
        simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
        have hE : 0 ≤ (if d + 2 = 2 then (1 : Int) else 0) := by split <;> omega
        generalize (if d + 2 = 2 then (1 : Int) else 0) = E at hcb hE ⊢
        generalize heightOf (d + 2) (topIn ctx.result ctx.boundary (d + 2) it.target) = hB at hcb hj ⊢
        by_cases h1 : (j : Int) < hB + hR + E
        · simp only [h1, if_true] at hcb
          exact absurd hcb (by simp)
        · simp only [h1, if_false, decide_eq_false_iff_not] at hcb ⊢
          right
          exact habove _ (by omega)
      · -- case 2
        have hpcb' : it.cutBottom = false := by simpa using hpcb
        have hST := hal hpcb'
        rw [if_pos (by simp [hpcb'])] at hcs
        have hcs := Except.ok.inj hcs
        subst hcs
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
        have hE : 0 ≤ (if d + 2 = 2 then (1 : Int) else 0) := by split <;> omega
        generalize (if d + 2 = 2 then (1 : Int) else 0) = E at hcb hE ⊢
        by_cases h1 : j < hR
        · left; simp only [h1, if_true, hST]
        · by_cases h2 : (j : Int) < hR + (hC - hR) * ctx.block + E
          · simp only [h1, h2, if_true, if_false, decide_eq_false_iff_not] at hcb ⊢
            left
            simp only [hST]
            congr 1
            omega
          · simp only [h1, h2, if_false, decide_eq_false_iff_not, not_and] at hcb ⊢
            by_cases hblk : ctx.block = 0
            · left
              simp only [hST, hblk, Nat.cast_zero, Int.mul_zero, Int.sub_zero, Int.toNat_natCast]
            · right
              apply habove
              have hj' := hcb hblk
              have hlift : (0 : Int) ≤ ((hC : Int) - (hR : Int)) * (ctx.block : Int) :=
                Int.mul_nonneg (by omega) (by omega)
              omega
    | some C =>
      rw [hcl] at hcs
      try simp only at hcs
      split at hcs
      · simp [throw, throwThe, MonadExceptOf.throw] at hcs
      split at hcs
      · cases hcs
      split at hcs
      · simp [throw, throwThe, MonadExceptOf.throw] at hcs
      have hcs := Except.ok.inj hcs
      subst hcs
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
      by_cases hpcb : it.cutBottom = true
      · simp [hpcb] at hcb
      have hpcb' : it.cutBottom = false := by simpa using hpcb
      have hST := hal hpcb'
      by_cases h1 : j < hR
      · left
        simp only [hpcb', h1, Bool.false_eq_true, if_false, if_true, hST]
      · simp only [hpcb', h1, Bool.false_eq_true, if_false, decide_eq_false_iff_not] at hcb ⊢
        left
        simp only [hST]
        congr 1
        omega

end WyPto.Cmp

#print axioms WyPto.Cmp.runItemO_emitLe_le
#print axioms WyPto.Cmp.flatten_emitLt_at
#print axioms WyPto.Cmp.descent2
#print axioms WyPto.Cmp.descent
#print axioms WyPto.Cmp.m1High
#print axioms WyPto.Cmp.reach_aligned
