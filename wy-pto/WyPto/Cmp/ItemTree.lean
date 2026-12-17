import WyPto.Cmp.Oracles

/-!
# The item tree of the oracle program (notes/10-kk.md §3, Proposition 10.9)

For any oracles:

* the `k`-th child of an item of level `d` with target `T` has target `slot d T j_k`, with `j_k`
  strictly increasing (`childItemsO_targets`);
* every pair emitted by an item of level `d` with target `T` has its row in the region of `T` at
  level `d` (`runItemO_rows`);
* regions of different slots are ordered by the slot (`slot_region_lt`).
-/

namespace WyPto.Cmp

open OmegaY OmegaY.Canonical OmegaY.Official
open OmegaY.Official.Classification (inRegion_iff coeff_slot_high coeff_slot_at inRegion_slot
  inRegion_self mapM_except_spec)

/-- Regions of two slots of a region are ordered by the slot. -/
theorem slot_region_lt {d : Nat} (hd : 2 ≤ d) {T : Row} {k k' : Nat} (hk : k < k') {ρ ρ' : Row}
    (h : inRegion (d - 1) (slot d T k) ρ = true) (h' : inRegion (d - 1) (slot d T k') ρ' = true) :
    ρ < ρ' := by
  rw [inRegion_iff] at h h'
  refine Row.lt_iff.mpr ⟨d - 2, fun j hj => ?_, ?_⟩
  · rw [h j (by omega), h' j (by omega), coeff_slot_high hd (by omega),
      coeff_slot_high hd (by omega)]
  · rw [h (d - 2) (by omega), h' (d - 2) (by omega), coeff_slot_at hd, coeff_slot_at hd]
    exact hk

/-- Every child item takes a slot of the parent's target. -/
def TargetsIn (d : Nat) (T : Row) (cs : List Item) : Prop := ∀ c ∈ cs, ∃ j, c.target = slot d T j

/-- The slots of the children increase along the list. -/
def TargetsInc (d : Nat) (T : Row) (cs : List Item) : Prop :=
  cs.Pairwise (fun c c' => ∃ j j' : Nat, j < j' ∧ c.target = slot d T j ∧ c'.target = slot d T j')

theorem targets_range {d : Nat} {T : Row} {f : Nat → Item} (n : Nat)
    (hf : ∀ j, (f j).target = slot d T j) :
    TargetsIn d T ((List.range n).map f) ∧ TargetsInc d T ((List.range n).map f) := by
  refine ⟨fun c hc => ?_, ?_⟩
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
    exact ⟨j, hf j⟩
  · unfold TargetsInc
    rw [List.pairwise_map]
    exact (List.pairwise_lt_range (n := n)).imp fun {j k} hjk => ⟨j, k, hjk, hf j, hf k⟩

theorem targets_range_filter {d : Nat} {T : Row} {f : Nat → Item} (n h : Nat)
    (hf : ∀ j, (f j).target = slot d T (j - h)) :
    TargetsIn d T (((List.range n).filter (fun j => decide (h ≤ j))).map f) ∧
      TargetsInc d T (((List.range n).filter (fun j => decide (h ≤ j))).map f) := by
  refine ⟨fun c hc => ?_, ?_⟩
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
    exact ⟨j - h, hf j⟩
  · unfold TargetsInc
    rw [List.pairwise_map, List.pairwise_filter]
    refine (List.pairwise_lt_range (n := n)).imp fun {j k} hjk hj hk => ?_
    simp only [decide_eq_true_eq] at hj hk
    exact ⟨j - h, k - h, by omega, hf j, hf k⟩

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem childItemsO_targets {O : Oracles} {ctx : Context} {d : Nat} {it : Item} {cs : List Item}
    (h : childItemsO O ctx d it = .ok cs) : TargetsIn d it.target cs ∧ TargetsInc d it.target cs := by
  unfold childItemsO at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · obtain rfl := Except.ok.inj h
    exact ⟨fun c hc => by simp at hc, List.Pairwise.nil⟩
  · split at h
    · cases h
    · split at h
      · split at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
        · obtain rfl := Except.ok.inj h
          exact targets_range _ fun j => rfl
      · split at h
        · split at h
          · obtain rfl := Except.ok.inj h
            exact targets_range _ fun j => by split_ifs <;> rfl
          · obtain rfl := Except.ok.inj h
            exact targets_range_filter _ _ fun j => by split_ifs <;> rfl
        · split at h
          · simp [throw, throwThe, MonadExceptOf.throw] at h
          · split at h
            · cases h
            · split at h
              · simp [throw, throwThe, MonadExceptOf.throw] at h
              · obtain rfl := Except.ok.inj h
                exact targets_range _ fun j => by split_ifs <;> rfl

theorem levelOneO_rows {O : Oracles} {ctx : Context} {it : Item} {es : List Emit}
    (h : levelOneO O ctx it = .ok es) : ∀ e ∈ es, e.row = it.target := by
  unfold levelOneO at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · obtain rfl := Except.ok.inj h; simp
  · split at h
    · split at h
      · simp [throw, throwThe, MonadExceptOf.throw] at h
      · split at h
        · cases h
        · obtain rfl := Except.ok.inj h; simp
    · split at h
      · obtain rfl := Except.ok.inj h; simp
      · split at h
        · cases h
        · obtain rfl := Except.ok.inj h; simp

/-- **Emitted rows lie in the target region.** -/
theorem runItemO_rows (O : Oracles) (ctx : Context) :
    ∀ (d : Nat) (it : Item) (es : List Emit), runItemO O ctx d it = .ok es →
      ∀ e ∈ es, inRegion d it.target e.row = true
  | 0, _, es, h => by
      simp only [runItemO, pure, Except.pure, Except.ok.injEq] at h
      subst h; simp
  | 1, it, es, h => by
      intro e he
      simp only [runItemO] at h
      rw [levelOneO_rows h e he]
      exact inRegion_self 1 it.target
  | d + 2, it, es, h => by
      intro e he
      simp only [runItemO, bind, Except.bind, pure, Except.pure] at h
      cases hc : childItemsO O ctx (d + 2) it with
      | error err => rw [hc] at h; cases h
      | ok cs =>
        rw [hc] at h
        simp only at h
        cases hm : cs.mapM (runItemO O ctx (d + 1)) with
        | error err => rw [hm] at h; cases h
        | ok outs =>
          rw [hm] at h
          simp only [Except.ok.injEq] at h
          subst h
          obtain ⟨l, hl, hel⟩ := List.mem_flatten.mp he
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
          obtain ⟨hlen, hall⟩ := mapM_except_spec _ _ _ hm
          have hk' : k < cs.length := by omega
          have hrun := hall k hk' hk
          have hreg := runItemO_rows O ctx (d + 1) cs[k] outs[k] hrun e hel
          obtain ⟨j, hj⟩ := (childItemsO_targets hc).1 cs[k] (List.getElem_mem hk')
          rw [hj] at hreg
          exact inRegion_slot (d := d + 2) (by omega) hreg

theorem range_prefix {n m : Nat} (h : n ≤ m) : List.range n <+: List.range m := by
  have hm : m = n + (m - n) := by omega
  rw [hm, List.range_add]
  exact List.prefix_append _ _

set_option linter.unusedSimpArgs false in
/-- **The marker children are a prefix of the official children** when the (M1) decisions agree:
only the generation count of case 4 differs, and it is smaller ((M3), `mkGenerations_le`). -/
theorem childItemsO_prefix {values : List Nat} {ctx : Context} (hb : build values = .ok ctx.source)
    {d : Nat} {it : Item} {cm co : List Item}
    (hasc : ∀ bm bo, mkAscends ctx (topIn ctx.source ctx.rootColumn d it.source) = .ok bm →
      ascends ctx (topIn ctx.source ctx.rootColumn d it.source) = .ok bo → bm = bo)
    (hm : childItemsO mkOracles ctx d it = .ok cm) (ho : childItemsO offOracles ctx d it = .ok co) :
    cm <+: co := by
  unfold childItemsO at hm ho
  simp only [mkOracles, offOracles] at hm ho
  generalize topIn ctx.source ctx.rootColumn d it.source = rho at hm ho hasc
  cases htop : topIn ctx.source ctx.x d it.source with
  | none =>
    simp only [htop, pure, Except.pure, Except.ok.injEq] at hm ho
    subst hm ho; exact List.prefix_refl _
  | some p =>
    obtain ⟨_, aCell⟩ := p
    simp only [htop] at hm ho
    cases ham : mkAscends ctx rho with
    | error e => simp [ham, bind, Except.bind] at hm
    | ok bm =>
      cases hao : ascends ctx rho with
      | error e => simp [hao, bind, Except.bind] at ho
      | ok bo =>
        obtain rfl := hasc bm bo ham hao
        simp only [ham, hao, bind, Except.bind] at hm ho
        cases hcl : it.clean with
        | none =>
          simp only [hcl] at hm ho
          rw [hm] at ho
          exact (Except.ok.inj ho) ▸ List.prefix_refl _
        | some C =>
          by_cases hbm : bm = true
          · subst hbm
            simp only [hcl, Bool.not_true, Bool.false_eq_true, not_true_eq_false, if_false,
              ↓reduceIte] at hm ho
            cases hn : nodeAt ctx.source ctx.x C with
            | none => simp [hn, throw, throwThe, MonadExceptOf.throw] at hm
            | some q =>
              obtain ⟨csRef, cs⟩ := q
              simp only [hn, pure, Except.pure] at hm ho
              cases hgm : mkGenerations ctx.source ctx.rootColumn (ctx.x + 1) csRef 0 with
              | error e => simp [hgm] at hm
              | ok gm =>
                cases hgo : generations ctx.source ctx.rootColumn C (ctx.x + 1) csRef cs 0 with
                | error e => simp [hgo] at ho
                | ok go =>
                  have hle := mkGenerations_le hb hn hgo hgm
                  simp only [hgm, hgo] at hm ho
                  split at hm
                  · simp [throw, throwThe, MonadExceptOf.throw] at hm
                  · split at ho
                    · simp [throw, throwThe, MonadExceptOf.throw] at ho
                    · simp only [pure, Except.pure, Except.ok.injEq] at hm ho
                      subst hm ho
                      apply List.IsPrefix.map
                      apply range_prefix
                      split_ifs <;> omega
          · have hbf : bm = false := by simpa using hbm
            subst hbf
            simp only [hcl, Bool.false_eq_true, not_false_eq_true, if_true, ↓reduceIte] at hm ho
            rw [hm] at ho
            exact (Except.ok.inj ho) ▸ List.prefix_refl _

/-- The items of the run: the first items, and the marker children of reached items (where the two
rules agree, the marker children are also official children). -/
inductive Reach (ctx : Context) (τ : Row) : Nat → Item → Prop
  | base {d : Nat} {it : Item} : (d, it) ∈ lowerItems τ → Reach ctx τ d it
  | child {d : Nat} {it c : Item} {cs : List Item} : Reach ctx τ (d + 2) it →
      childItemsO mkOracles ctx (d + 2) it = .ok cs → c ∈ cs → Reach ctx τ (d + 1) c

/-- **The (M1) leaf** (10-kk Proposition 10.9 for level-2 regions, Proposition 10.14 for higher
ones): at an item of the run where only the official rule ascends, the marker output is equal or
(E)-smaller. -/
def HypM1Item (ctx : Context) (τ : Row) : Prop :=
  ∀ (d : Nat) (it : Item) (a b : List Emit), Reach ctx τ d it → 2 ≤ d →
    mkAscends ctx (topIn ctx.source ctx.rootColumn d it.source) = .ok false →
    ascends ctx (topIn ctx.source ctx.rootColumn d it.source) = .ok true →
    runItemO mkOracles ctx d it = .ok a → runItemO offOracles ctx d it = .ok b → EmitLe ctx a b

/-- **(E) item by item** (10-kk Proposition 10.9): the cases (M2) and (M3), and every item where the
(M1) decisions agree, by induction on the level; (M1) is the leaf `HypM1Item`. -/
theorem runItemO_emitLe {values : List Nat} {ctx : Context} (hb : build values = .ok ctx.source)
    {τ : Row} (hM1 : HypM1Item ctx τ) :
    ∀ (d : Nat) (it : Item) (a b : List Emit), Reach ctx τ d it →
      runItemO mkOracles ctx d it = .ok a → runItemO offOracles ctx d it = .ok b → EmitLe ctx a b
  | 0, _, a, b, _, ha, hb' => by
      simp only [runItemO, pure, Except.pure, Except.ok.injEq] at ha hb'
      exact Or.inl (ha.symm.trans hb')
  | 1, it, a, b, _, ha, hb' => levelOneO_emitLe hb ha hb'
  | d + 2, it, a, b, hreach, ha, hb' => by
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
            exact runItemO_emitLe hb hM1 (d + 1) cm[k] outm[k] outo[k]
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
          | true => exact hM1 (d + 2) it a b hreach (by omega) hbm hbo ha hb'

end WyPto.Cmp

#print axioms WyPto.Cmp.runItemO_rows
#print axioms WyPto.Cmp.runItemO_emitLe
