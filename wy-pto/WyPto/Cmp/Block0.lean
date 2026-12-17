import WyPto.Cmp.Rmk
import WyPto.Cmp.M1Level2
import WyPto.Total.Item

/-!
# Block 0 of the marker rule (notes/44-rmk-lean.md)

At block `0` the marker rule makes the official column (`HypMkOff0`, proved as `hypMkOff0_holds`).

* No item of the run has a cut bottom, and no item of level `≥ 2` has a clean copy: the case-2
  children of a plain item have no cut bottom when `i = 0`, and the only clean child is made at
  level `2`. So the oracles (M2) and (M3) are never asked a question where they differ.
* (M1): at level `≥ 3`, case 2 with `i = 0` makes the same children as case 1, so the decision does
  not matter. At level `2` case 2 makes one clean child `(S[h_ρ], C)`; it emits the same node as the
  plain child of case 1, because `S[h_ρ] = C` (the row of `ρ`) and `C ≠ 0` when the two decisions
  differ (then `C₀ ≥ 1`, else the reference row is `C` itself and the two tests agree).
-/

namespace WyPto.Cmp

open OmegaY OmegaY.Canonical OmegaY.Official

/-- On a built mountain the marker test succeeds where the official test does, and implies it. -/
theorem mkAscends_run {values : List Nat} {ctx : Context} (hb : build values = .ok ctx.source)
    (rho : Option (Ref × Cell)) :
    ∃ bo bm, ascends ctx rho = .ok bo ∧ mkAscends ctx rho = .ok bm ∧ (bm = true → bo = true) := by
  have hV := build_valid_of_success hb
  obtain ⟨bo, hbo, -⟩ := Total.ascends_run (ctx := ctx) hV rho
  refine ⟨bo, ?_⟩
  cases bo with
  | false =>
    refine ⟨false, hbo, ?_, fun h => absurd h (by simp)⟩
    simp [mkAscends, hbo, bind, Except.bind, pure, Except.pure]
  | true =>
    rcases rho with _ | ⟨_, rc⟩
    · simp [ascends, pure, Except.pure] at hbo
    · cases hn : nodeAt ctx.source ctx.x (official rc.row) with
      | none =>
        exact ⟨true, hbo, by simp [mkAscends, hbo, hn, bind, Except.bind, pure, Except.pure],
          fun _ => rfl⟩
      | some p =>
        obtain ⟨ref, cl⟩ := p
        obtain ⟨hcol, _, hcell, _⟩ := Classification.nodeAt_spec hn
        simp only at hcol hcell
        obtain ⟨bm, hbm, -⟩ := Total.reachesRoot_run hV ctx.rootColumn (ctx.x + 1) ref
          ⟨cl, Total.cellAt_of_cell? hcell⟩ (by omega)
        exact ⟨bm, hbo, by simp [mkAscends, hbo, hn, hbm, bind, Except.bind],
          fun _ => rfl⟩

/-- The children of a plain item at block `0`: those of case 1, except one clean child at level
`2` when the region ascends. -/
def kids0 (ctx : Context) (D : Nat) (it : Item) (b : Bool) (hTop : Nat) : List Item :=
  (List.range (hTop + 1)).map fun j =>
    if b = true ∧ D = 2 ∧ j = heightOf D (topIn ctx.source ctx.rootColumn D it.source) then
      ⟨slot D it.source j, slot D it.target j,
        some (match topIn ctx.source ctx.rootColumn D it.source with
          | none => (0 : Row) | some (_, c) => official c.row), 0, false⟩
    else ⟨slot D it.source j, slot D it.target j, none, 0, false⟩

theorem childItemsO_block0 {O : Oracles} {ctx : Context} (hblk : ctx.block = 0) {D : Nat}
    {it : Item} (hcl : it.clean = none) (hoff : it.offset = 0) (hcb : it.cutBottom = false)
    {aRef : Ref} {aCell : Cell} (htop : topIn ctx.source ctx.x D it.source = some (aRef, aCell))
    {b : Bool} (hasc : O.asc ctx (topIn ctx.source ctx.rootColumn D it.source) = .ok b) :
    childItemsO O ctx D it = .ok (kids0 ctx D it b (height D (official aCell.row))) := by
  unfold childItemsO kids0
  simp only [htop, hasc, hcl, hcb, hoff, hblk, bind, Except.bind]
  cases b with
  | false =>
    simp [pure, Except.pure]
  | true =>
    simp [pure, Except.pure]
    intro a _
    generalize heightOf D (topIn ctx.source ctx.rootColumn D it.source) = h
    by_cases ha : a < h
    · rw [if_pos ha, if_neg (fun hh => by omega)]
    · rw [if_neg ha]
      by_cases hc : D = 2 ∧ a = h
      · obtain ⟨rfl, rfl⟩ := hc
        rw [if_pos (by simp), if_pos ⟨rfl, rfl⟩]
        simp only [lt_irrefl, decide_false, Item.mk.injEq, true_and, and_true]
        cases topIn ctx.source ctx.rootColumn 2 it.source <;> rfl
      · rw [if_neg hc, if_neg]
        intro hh
        apply hc
        by_cases hD : D = 2
        · subst hD; simp at hh; exact ⟨rfl, by omega⟩
        · simp [hD] at hh; omega


theorem mapM_map_congr {α β γ ε : Type} {F : α → Except ε γ} {G : β → Except ε γ}
    {f : Nat → α} {g : Nat → β} :
    ∀ (l : List Nat), (∀ j ∈ l, F (f j) = G (g j)) → (l.map f).mapM F = (l.map g).mapM G
  | [], _ => rfl
  | j :: l, h => by
    simp only [List.map_cons, List.mapM_cons]
    rw [h j (by simp), mapM_map_congr l (fun k hk => h k (by simp [hk]))]

/-- Without a cut bottom the two rules treat a level-1 item alike. -/
theorem levelOneO_cb {ctx : Context} {it : Item} (hcb : it.cutBottom = false) :
    levelOneO mkOracles ctx it = levelOneO offOracles ctx it := by
  unfold levelOneO
  simp [mkOracles, offOracles, hcb]

/-- The clean child `(C, C)` of level 1 emits like the plain child `C` when `C ≠ 0`. -/
theorem levelOneO_clean_plain {ctx : Context} {C T : Row} (hC : C ≠ 0) :
    levelOneO mkOracles ctx ⟨C, T, none, 0, false⟩ =
      levelOneO offOracles ctx ⟨C, T, some C, 0, false⟩ := by
  unfold levelOneO
  cases hn : nodeAt ctx.source ctx.x C with
  | none => simp [hn]
  | some p =>
    obtain ⟨r, c⟩ := p
    simp [hn, hC, offOracles]

set_option maxHeartbeats 1000000 in
/-- **Block `0`, item by item**: the two rules give the same output for every plain item. -/
theorem runItemO_block0 {values : List Nat} {ctx : Context} (hb : build values = .ok ctx.source)
    (hblk : ctx.block = 0) :
    ∀ (d : Nat) (it : Item), it.clean = none → it.offset = 0 → it.cutBottom = false →
      runItemO mkOracles ctx d it = runItemO offOracles ctx d it
  | 0, _, _, _, _ => rfl
  | 1, it, hcl, _, _ => levelOneO_none mkOracles offOracles ctx hcl
  | d + 2, it, hcl, hoff, hcb => by
    have ih := fun it' => runItemO_block0 hb hblk (d + 1) it'
    simp only [runItemO]
    cases htop : topIn ctx.source ctx.x (d + 2) it.source with
    | none =>
      have e : ∀ O : Oracles, childItemsO O ctx (d + 2) it = .ok [] := by
        intro O; unfold childItemsO; simp [htop, pure, Except.pure]
      rw [e, e]; rfl
    | some p =>
      obtain ⟨aRef, aCell⟩ := p
      obtain ⟨bo, bm, hbo, hbm, himp⟩ :=
        mkAscends_run hb (topIn ctx.source ctx.rootColumn (d + 2) it.source)
      rw [childItemsO_block0 (O := mkOracles) hblk hcl hoff hcb htop hbm,
        childItemsO_block0 (O := offOracles) hblk hcl hoff hcb htop hbo]
      have key : (kids0 ctx (d + 2) it bm (height (d + 2) (official aCell.row))).mapM
          (runItemO mkOracles ctx (d + 1)) =
          (kids0 ctx (d + 2) it bo (height (d + 2) (official aCell.row))).mapM
          (runItemO offOracles ctx (d + 1)) := by
        unfold kids0
        apply mapM_map_congr
        intro j _
        rcases d with _ | d
        · -- children of level 1
          show levelOneO mkOracles ctx _ = levelOneO offOracles ctx _
          by_cases hj : j = heightOf 2 (topIn ctx.source ctx.rootColumn 2 it.source)
          · cases bm with
            | true =>
              rw [himp rfl]
              exact levelOneO_cb (by split <;> rfl)
            | false =>
              cases bo with
              | false => exact levelOneO_cb (by split <;> rfl)
              | true =>
                simp only [Bool.false_eq_true, false_and, if_false, hj, and_self, if_true]
                cases hrho : topIn ctx.source ctx.rootColumn 2 it.source with
                | none =>
                  rw [hrho] at hbo
                  simp [ascends, pure, Except.pure] at hbo
                | some ρ =>
                  obtain ⟨ρr, ρc⟩ := ρ
                  rw [hrho] at hbo hbm
                  have hρS : inRegion 2 it.source (official ρc.row) = true :=
                    Classification.topIn_inRegion hrho
                  have hR1 : 1 ≤ (official ρc.row).coeff 0 := by
                    by_contra h0
                    have href : referenceRow (official ρc.row) = official ρc.row := by
                      unfold referenceRow; rw [if_neg (by omega)]
                    cases hn : nodeAt ctx.source ctx.x (official ρc.row) with
                    | none =>
                      simp [mkAscends, hbo, hn, bind, Except.bind, pure, Except.pure] at hbm
                    | some uu =>
                      obtain ⟨uRef, uc⟩ := uu
                      have hreach : reachesRoot ctx.source ctx.rootColumn (ctx.x + 1) uRef =
                          .ok false := by
                        simpa [mkAscends, hbo, hn, bind, Except.bind, pure, Except.pure] using hbm
                      simp only [ascends, href, hn] at hbo
                      rw [hbo] at hreach
                      cases hreach
                  have hslot : slot 2 it.source (heightOf 2 (some (ρr, ρc))) = official ρc.row :=
                    (eq_slot2 hρS rfl).symm
                  rw [hslot]
                  apply levelOneO_clean_plain
                  intro h0
                  rw [h0] at hR1
                  simp at hR1
          · have h1 : ¬ (bm = true ∧ 0 + 2 = 2 ∧ j =
                heightOf (0 + 2) (topIn ctx.source ctx.rootColumn (0 + 2) it.source)) :=
              fun h => hj h.2.2
            have h2 : ¬ (bo = true ∧ 0 + 2 = 2 ∧ j =
                heightOf (0 + 2) (topIn ctx.source ctx.rootColumn (0 + 2) it.source)) :=
              fun h => hj h.2.2
            rw [if_neg h1, if_neg h2]
            exact levelOneO_cb rfl
        · have h1 : ∀ b : Bool, ¬ (b = true ∧ d + 1 + 2 = 2 ∧ j =
              heightOf (d + 1 + 2) (topIn ctx.source ctx.rootColumn (d + 1 + 2) it.source)) :=
            fun _ h => by omega
          rw [if_neg (h1 bm), if_neg (h1 bo)]
          exact ih _ rfl rfl rfl
      simp only [bind, Except.bind, key]

theorem forIn_congr_mem {ε α β : Type} {l : List α} {f g : α → β → Except ε (ForInStep β)}
    (h : ∀ a ∈ l, ∀ b, f a b = g a b) : ∀ init, forIn l init f = forIn l init g := by
  induction l with
  | nil => intro init; rfl
  | cons a l ih =>
    intro init
    simp only [List.forIn_cons]
    rw [h a (by simp) init]
    simp only [ih (fun a' ha' b => h a' (by simp [ha']) b)]

/-- **Block `0`**: the two rules make the same column. -/
theorem copyColumnO_block0 {values : List Nat} {ctx : Context} (hb : build values = .ok ctx.source)
    (hblk : ctx.block = 0) (τ : Row) :
    copyColumnO mkOracles ctx τ = copyColumnO offOracles ctx τ := by
  have hl : ∀ p ∈ lowerItems τ, runItemO mkOracles ctx p.1 p.2 = runItemO offOracles ctx p.1 p.2 := by
    intro p hp
    unfold lowerItems at hp
    simp only [List.mem_flatMap, List.mem_map, List.mem_range, List.mem_reverse] at hp
    obtain ⟨k, _, j, _, rfl⟩ := hp
    exact runItemO_block0 hb hblk _ _ rfl rfl rfl
  unfold copyColumnO
  dsimp only
  congr 1
  apply forIn_congr_mem
  intro a ha b
  obtain ⟨d, it⟩ := a
  simp only
  rw [hl (d, it) ha]

/-- **(R_mk) at block `0`** holds for every sequence. -/
theorem hypMkOff0_holds : HypMkOff0 := by
  intro v _ M col t root hM _ _ _ _ _
  apply copyColumnO_block0 (values := v.val) hM
  show blockOf root.column (M.size - 1) (M.size - 1) = 0
  unfold blockOf
  simp

/-- **Top theorem**: `|official| = |weak|` from (R_mk) at the columns after `x₀` and `HypTRw`. -/
theorem omegaType_eq_weak_of_Col_TR (h1 : HypRmkCol) (htr : WyPto.Chain.HypTRw) :
    WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_Off0_Col_TR hypMkOff0_holds h1 htr

end WyPto.Cmp

#print axioms WyPto.Cmp.copyColumnO_block0
#print axioms WyPto.Cmp.hypMkOff0_holds
#print axioms WyPto.Cmp.omegaType_eq_weak_of_Col_TR
