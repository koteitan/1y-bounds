import WyPto.Total.Bound
import WyPto.Official.Classification.Proofs.ChainCorrCopyMono

/-!
# The emits of an item: order, region and parent column

For a successful `runItem ctx d it = .ok out` of an item of the tree:

* the rows of `out` increase strictly and lie in the target region of `it`;
* every emit is *good*: an emit with a parent column `p` has `p < x`, and an emit without one
  has row `0`.

The second point needs two invariants of the item tree:

* **Z** (`zero_inv`): an uncut item whose source region holds row `0` has row `0` in its target
  region.
* **Level one** (`cut_one`): a cut item of level `1` is clean.
-/

namespace WyPto.Total

open OmegaY OmegaY.Canonical OmegaY.Official OmegaY.Expansion
open OmegaY.Official.Recon OmegaY.Official.Reserve

/-- An emit whose parent column is known: left of `x`, or absent only on row `0`. -/
abbrev EmitGood (ctx : Context) (e : Emit) : Prop :=
  (∀ p, e.leftColumn = some p → p < ctx.x) ∧ (e.leftColumn = none → e.row = 0)

/-! ## Invariant Z -/

/-- An uncut item whose source region holds row `0` has row `0` in its target region. -/
def ZeroInv (d : Nat) (it : Item) : Prop :=
  it.cutBottom = false → inRegion d it.source 0 = true → inRegion d it.target 0 = true

theorem zslot {d : Nat} {S T : Row} {j j' : Nat}
    (hST : inRegion (d + 2) S 0 = true → inRegion (d + 2) T 0 = true) (hjj : j = 0 → j' = 0) :
    inRegion (d + 1) (slot (d + 2) S j) 0 = true →
      inRegion (d + 1) (slot (d + 2) T j') 0 = true := by
  intro h
  obtain ⟨h1, h2⟩ := RowLaw.inRegion_slot_iff.mp h
  rw [Row.coeff_zero] at h2
  exact RowLaw.inRegion_slot_iff.mpr ⟨hST h1, by rw [Row.coeff_zero]; exact (hjj h2.symm).symm⟩

theorem zslot_ne {d : Nat} {S : Row} {j : Nat} (hj : j ≠ 0) :
    inRegion (d + 1) (slot (d + 2) S j) 0 = true → False := by
  intro h
  obtain ⟨_, h2⟩ := RowLaw.inRegion_slot_iff.mp h
  rw [Row.coeff_zero] at h2
  exact hj h2.symm

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem childItems_zero {ctx : Context} {d : Nat} {it : Item} {cs : List Item}
    (h : childItems ctx (d + 2) it = .ok cs) (hP : ZeroInv (d + 2) it) :
    ∀ c ∈ cs, ZeroInv (d + 1) c := by
  unfold childItems at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  generalize hrhoEq : topIn ctx.source ctx.rootColumn (d + 2) it.source = rho at h
  split at h
  · obtain rfl := Except.ok.inj h
    simp
  · split at h
    · cases h
    · rename_i v hv
      split at h
      · split at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
        · rename_i hunm
          obtain rfl := Except.ok.inj h
          have hcut : it.cutBottom = false := by simp at hunm; simpa using hunm.2.2
          intro c hc
          simp only [List.mem_map, List.mem_range] at hc
          obtain ⟨j, _, rfl⟩ := hc
          intro _
          exact zslot (hP hcut) id
      · rename_i hasc
        have hvt : v = true := by simpa using hasc
        subst hvt
        split at h
        · split at h
          · -- case 2
            rename_i _ hcut0
            have hcut : it.cutBottom = false := by simpa using hcut0
            obtain rfl := Except.ok.inj h
            intro c hc
            simp only [List.mem_map, List.mem_range] at hc
            obtain ⟨j, _, rfl⟩ := hc
            intro hcc hz
            generalize hL : ((heightOf (d + 2) (topIn ctx.source ctx.lastColumn (d + 2)
              it.source) : Int) - (heightOf (d + 2) rho : Int)) * (ctx.block : Int) = L at hcc hz ⊢
            have hE0 : (0 : Int) ≤ (if d + 2 = 2 then 1 else 0 : Int) := by split <;> omega
            generalize hE : (if d + 2 = 2 then 1 else 0 : Int) = E at hcc hz hE0 ⊢
            by_cases hj1 : j < heightOf (d + 2) rho
            · rw [if_pos hj1] at hz ⊢
              exact zslot (hP hcut) id hz
            · rw [if_neg hj1] at hcc hz ⊢
              by_cases hj2 : (j : Int) < (heightOf (d + 2) rho : Int) + L + E
              · rw [if_pos hj2] at hcc hz ⊢
                dsimp only at hcc hz ⊢
                simp only [decide_eq_false_iff_not, not_lt] at hcc
                exact zslot (hP hcut) (fun h => by omega) hz
              · rw [if_neg hj2] at hcc hz ⊢
                dsimp only at hcc hz ⊢
                have hjz : ((j : Int) - L).toNat = 0 → j = 0 := by
                  intro h0
                  simp only [decide_eq_false_iff_not, not_and] at hcc
                  by_cases hb0 : ctx.block = 0
                  · have : L = 0 := by rw [← hL, hb0]; simp
                    omega
                  · have := hcc hb0
                    omega
                exact zslot (hP hcut) hjz hz
          · -- case 3
            obtain rfl := Except.ok.inj h
            intro c hc
            simp only [List.mem_map, List.mem_filter, List.mem_range] at hc
            obtain ⟨j, ⟨_, hj⟩, rfl⟩ := hc
            simp only [decide_eq_true_eq] at hj
            intro hcc hz
            generalize hE : (if d + 2 = 2 then 1 else 0 : Int) = E at hcc hz ⊢
            generalize heightOf (d + 2) (topIn ctx.result ctx.boundary (d + 2) it.target) = hB
              at hcc hz ⊢
            have hE0 : (0 : Int) ≤ E := by rw [← hE]; split <;> omega
            by_cases hj1 : (j : Int) < (hB : Int) + (heightOf (d + 2) rho : Int) + E
            · rw [if_pos hj1] at hcc
              simp at hcc
            · rw [if_neg hj1] at hcc hz
              dsimp only at hcc hz
              simp only [decide_eq_false_iff_not] at hcc
              exact (zslot_ne (by omega) hz).elim
        · -- case 4
          rename_i C hclean
          split at h
          · simp [throw, throwThe, MonadExceptOf.throw] at h
          · split at h
            · cases h
            · split at h
              · simp [throw, throwThe, MonadExceptOf.throw] at h
              · obtain rfl := Except.ok.inj h
                intro c hc
                simp only [List.mem_map, List.mem_range] at hc
                obtain ⟨j, _, rfl⟩ := hc
                intro hcc hz
                by_cases hcb : it.cutBottom = true
                · rw [if_pos hcb] at hcc
                  simp at hcc
                · have hcut : it.cutBottom = false := by simpa using hcb
                  rw [if_neg hcb] at hcc hz ⊢
                  by_cases hj : j < heightOf (d + 2) rho
                  · rw [if_pos hj] at hz ⊢
                    exact zslot (hP hcut) id hz
                  · rw [if_neg hj] at hcc hz ⊢
                    dsimp only at hcc hz ⊢
                    simp only [decide_eq_false_iff_not, not_lt] at hcc
                    exact zslot (hP hcut) (fun h => by omega) hz

/-- **Invariant Z** on the item tree. -/
theorem zero_inv {ctx : Context} {τ : Row} :
    ∀ {d : Nat} {it : Item}, InTree ctx τ d it → ZeroInv d it := by
  intro d it h
  induction h with
  | root hm =>
    simp only [lowerItems, List.mem_flatMap, List.mem_reverse, List.mem_range,
      List.mem_map] at hm
    obtain ⟨k, _, j, _, he⟩ := hm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he.symm
    intro _ h0
    exact h0
  | child _ hch hc ih => exact childItems_zero hch ih _ hc

/-! ## Level one -/

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem childItems_cutOne {ctx : Context} {it : Item} {cs : List Item}
    (h : childItems ctx (0 + 2) it = .ok cs) :
    ∀ c ∈ cs, c.cutBottom = true → c.clean.isSome = true := by
  unfold childItems at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · obtain rfl := Except.ok.inj h
    simp
  · split at h
    · cases h
    · rename_i v hv
      split at h
      · split at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
        · obtain rfl := Except.ok.inj h
          intro c hc
          simp only [List.mem_map, List.mem_range] at hc
          obtain ⟨j, _, rfl⟩ := hc
          simp
      · split at h
        · split at h
          · obtain rfl := Except.ok.inj h
            intro c hc hcc
            simp only [List.mem_map, List.mem_range] at hc
            obtain ⟨j, _, rfl⟩ := hc
            generalize ((heightOf (0 + 2) (topIn ctx.source ctx.lastColumn (0 + 2)
              it.source) : Int) - (heightOf (0 + 2) (topIn ctx.source ctx.rootColumn (0 + 2)
              it.source) : Int)) * (ctx.block : Int) = L at hcc ⊢
            generalize heightOf (0 + 2) (topIn ctx.source ctx.rootColumn (0 + 2) it.source) = hR
              at hcc ⊢
            by_cases hj1 : j < hR
            · simp [hj1] at hcc
            · by_cases hj2 : (j : Int) < (hR : Int) + L + 1
              · simp [hj1, hj2]
              · simp [hj1, hj2] at hcc
                omega
          · obtain rfl := Except.ok.inj h
            intro c hc hcc
            simp only [List.mem_map, List.mem_filter, List.mem_range] at hc
            obtain ⟨j, ⟨_, hj⟩, rfl⟩ := hc
            generalize heightOf (0 + 2) (topIn ctx.result ctx.boundary (0 + 2) it.target) = hB
              at hcc ⊢
            generalize heightOf (0 + 2) (topIn ctx.source ctx.rootColumn (0 + 2) it.source) = hR
              at hcc ⊢
            by_cases hj1 : (j : Int) < (hB : Int) + (hR : Int) + 1
            · simp [hj1]
            · simp [hj1] at hcc
              omega
        · split at h
          · simp [throw, throwThe, MonadExceptOf.throw] at h
          · split at h
            · cases h
            · split at h
              · simp [throw, throwThe, MonadExceptOf.throw] at h
              · obtain rfl := Except.ok.inj h
                intro c hc hcc
                simp only [List.mem_map, List.mem_range] at hc
                obtain ⟨j, _, rfl⟩ := hc
                split_ifs at hcc ⊢ <;> simp_all

/-- **A cut item of level `1` is clean.** -/
theorem cut_one {ctx : Context} {τ : Row} {it : Item} (h : InTree ctx τ 1 it)
    (hcut : it.cutBottom = true) : it.clean.isSome = true := by
  cases h with
  | root hm =>
    simp only [lowerItems, List.mem_flatMap, List.mem_reverse, List.mem_range,
      List.mem_map] at hm
    obtain ⟨k, _, j, _, he⟩ := hm
    obtain ⟨-, rfl⟩ := Prod.mk.inj he.symm
    cases hcut
  | child _ hch hc => exact childItems_cutOne hch _ hc hcut

/-! ## The order of the children -/

theorem pairwise_slot_map {D : Nat} {T : Row} {l : List Nat} (hl : l.Pairwise (· < ·))
    {f : Nat → Item} {g : Nat → Nat} (hf : ∀ j ∈ l, (f j).target = slot D T (g j))
    (hg : ∀ j ∈ l, ∀ j' ∈ l, j < j' → g j < g j') :
    (l.map f).Pairwise (fun a b => ∃ k k', a.target = slot D T k ∧ b.target = slot D T k' ∧
      k < k') := by
  rw [List.pairwise_map]
  exact hl.imp_of_mem (fun {a b} ha hb hab => ⟨g a, g b, hf a ha, hf b hb, hg a ha b hb hab⟩)

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- **The children are in the order of their target slots.** -/
theorem childItems_sorted {ctx : Context} {d : Nat} {it : Item} {cs : List Item}
    (h : childItems ctx (d + 2) it = .ok cs) :
    cs.Pairwise (fun a b => ∃ k k', a.target = slot (d + 2) it.target k ∧
      b.target = slot (d + 2) it.target k' ∧ k < k') := by
  unfold childItems at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · obtain rfl := Except.ok.inj h
    simp
  · split at h
    · cases h
    · split at h
      · split at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
        · obtain rfl := Except.ok.inj h
          exact pairwise_slot_map List.pairwise_lt_range (g := id) (fun _ _ => rfl)
            (fun _ _ _ _ h => h)
      · split at h
        · split at h
          · obtain rfl := Except.ok.inj h
            exact pairwise_slot_map List.pairwise_lt_range (g := id)
              (fun _ _ => by split_ifs <;> rfl) (fun _ _ _ _ h => h)
          · obtain rfl := Except.ok.inj h
            refine pairwise_slot_map (List.pairwise_lt_range.filter _)
              (g := fun j => j - heightOf (d + 2) (topIn ctx.source ctx.rootColumn (d + 2)
                it.source)) (fun _ _ => by split_ifs <;> rfl) ?_
            intro j hj j' hj' hlt
            simp only [List.mem_filter, decide_eq_true_eq] at hj hj'
            omega
        · split at h
          · simp [throw, throwThe, MonadExceptOf.throw] at h
          · split at h
            · cases h
            · split at h
              · simp [throw, throwThe, MonadExceptOf.throw] at h
              · obtain rfl := Except.ok.inj h
                exact pairwise_slot_map List.pairwise_lt_range (g := id)
                  (fun _ _ => by split_ifs <;> rfl) (fun _ _ _ _ h => h)

/-! ## Level one -/

theorem leftColumn_lt {M : Mountain} (hV : MountainValid M) {r : Ref} {c : Cell}
    (hc : cell? M r = some c) {p : Nat} (h : leftColumn c = .ok p) : p < r.column := by
  simp only [cell?, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
  obtain ⟨col, hcol, hci⟩ := hc
  obtain ⟨hcs, hcol'⟩ := Array.getElem?_eq_some_iff.mp hcol
  have hCV := hV r.column hcs
  rw [hcol'] at hCV
  cases hl : c.left with
  | none =>
    simp [leftColumn, liftE, Expansion.leftOf, hl, Except.mapError, bind, Except.bind] at h
  | some l =>
    simp [leftColumn, liftE, Expansion.leftOf, hl, Except.mapError, bind, Except.bind, pure,
      Except.pure] at h
    subst h
    exact (hCV.stored_valid _ c l hci hl).1

/-- The emits of a level-one item: at most one, on the target row, and good. -/
theorem levelOne_good {ctx : Context} (hV : MountainValid ctx.source) {it : Item}
    {out : List Emit} (hZ : it.clean = none → it.source = 0 → it.target = 0)
    (h : levelOne ctx it = .ok out) :
    out.length ≤ 1 ∧ ∀ e ∈ out, e.row = it.target ∧ EmitGood ctx e := by
  unfold levelOne at h
  split at h
  · simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp
  · rename_i srcRef src hsrc
    obtain ⟨hsc, hs1, hscell, _⟩ := Classification.nodeAt_spec hsrc
    simp only at hsc hs1 hscell
    split at h
    · rename_i C hcl
      split at h
      · simp [throw, throwThe, MonadExceptOf.throw] at h
      · rename_i csRef cs hnode
        obtain ⟨hcr, hc1, hccell, _⟩ := Classification.nodeAt_spec hnode
        simp only at hcr hc1 hccell
        simp only [bind, Except.bind, pure, Except.pure] at h
        split at h
        · cases h
        · rename_i p hp
          obtain rfl := Except.ok.inj h
          have hlt := leftColumn_lt hV hccell hp
          refine ⟨by simp, ?_⟩
          intro e he
          simp only [List.mem_singleton] at he
          subst he
          refine ⟨rfl, fun q hq => ?_, fun hq => by cases hq⟩
          cases hq
          omega
    · rename_i hcl
      split at h
      · rename_i hs0
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        refine ⟨by simp, ?_⟩
        intro e he
        simp only [List.mem_singleton] at he
        subst he
        refine ⟨rfl, fun q hq => ?_, fun _ => hZ hcl hs0⟩
        cases hq
      · simp only [bind, Except.bind, pure, Except.pure] at h
        split at h
        · cases h
        · rename_i p hp
          obtain rfl := Except.ok.inj h
          have hlt := leftColumn_lt hV hscell hp
          refine ⟨by simp, ?_⟩
          intro e he
          simp only [List.mem_singleton] at he
          subst he
          refine ⟨rfl, fun q hq => ?_, fun hq => by cases hq⟩
          cases hq
          omega

/-! ## The emits of an item -/

/-- **The emits of an item of the tree** increase strictly, lie in its target region and are
good. -/
theorem runItem_props {s : List Nat} {ctx : Context} (hb : Canonical.build s = .ok ctx.source)
    {τ : Row} :
    ∀ (d : Nat) (it : Item) (out : List Emit), InTree ctx τ d it → runItem ctx d it = .ok out →
      out.Pairwise (fun e e' => e.row < e'.row) ∧
        ∀ e ∈ out, (1 ≤ d → inRegion d it.target e.row = true) ∧ EmitGood ctx e
  | 0, it, out, _, h => by
    simp only [runItem, pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp
  | 1, it, out, hT, h => by
    have hV := build_valid_of_success hb
    have hZ : it.clean = none → it.source = 0 → it.target = 0 := by
      intro hcl hs
      have hcut : it.cutBottom = false := by
        cases hc : it.cutBottom
        · rfl
        · have := cut_one hT hc
          rw [hcl] at this
          cases this
      have h0 := zero_inv hT hcut (by rw [hs]; exact RowLaw.inRegion_one_iff.mpr rfl)
      exact (RowLaw.inRegion_one_iff.mp h0).symm
    obtain ⟨hlen, hg⟩ := levelOne_good hV hZ (by simpa [runItem] using h)
    refine ⟨?_, fun e he => ⟨fun _ => by
      rw [(hg e he).1]; exact RowLaw.inRegion_one_iff.mpr rfl, (hg e he).2⟩⟩
    match out, hlen with
    | [], _ => exact List.Pairwise.nil
    | [_], _ => exact List.pairwise_singleton _ _
  | d + 2, it, out, hT, h => by
    simp only [runItem, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i cs hcs
      split at h
      · cases h
      · rename_i outs houts
        obtain rfl := Except.ok.inj h
        have hsorted := childItems_sorted hcs
        have htg := Dimension.childItems_targets ctx (d + 2) it cs hcs
        obtain ⟨hpw, hmem⟩ := Classification.Proofs.ChainCorr.CopyMonoProof.flatten_mapM_pairwise
          (fun e e' : Emit => e.row < e'.row)
          (fun c e => inRegion (d + 1) c.target e.row = true ∧ EmitGood ctx e)
          cs outs houts
          (fun c hc l hl => by
            obtain ⟨h1, h2⟩ := runItem_props hb (d + 1) c l (InTree.child hT hcs hc) hl
            exact ⟨h1, fun e he => ⟨(h2 e he).1 (by omega), (h2 e he).2⟩⟩)
          (hsorted.imp (fun ⟨j, j', hj, hj', hlt⟩ b b' hb hb' => by
            rw [hj] at hb
            rw [hj'] at hb'
            exact Classification.Proofs.ChainCorr.Inner.slot_rows_lt hb.1 hb'.1 hlt))
        refine ⟨hpw, fun e he => ?_⟩
        obtain ⟨c, hc, hreg, hgood⟩ := hmem e he
        obtain ⟨j, hj⟩ := htg c hc
        rw [hj] at hreg
        exact ⟨fun _ => RowLaw.inRegion_of_slot hreg, hgood⟩

end WyPto.Total

#print axioms WyPto.Total.zero_inv
#print axioms WyPto.Total.cut_one
#print axioms WyPto.Total.runItem_props
