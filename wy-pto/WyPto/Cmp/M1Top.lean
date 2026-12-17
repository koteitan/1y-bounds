import WyPto.Cmp.M1Level2
import WyPto.Official.Classification.Proofs.CopyShapeMD

/-!
# The (M1) leaf without level 2 (notes/10-kk.md, Propositions 10.9 and 10.14)

The (M1) items of level 2 are proved (`m1Level2`); the bound `h_ρ < h_κ` it needs is the official
fact (MD) (`md_source`), which holds for every region below the top row `τ`, and the reached items
have their source regions below `τ` (`reach_lt`). What is left of the (M1) leaf are the items of
level `≥ 3` (`HypM1Item3`).
-/

namespace WyPto.Cmp

open OmegaY OmegaY.Canonical OmegaY.Official
open OmegaY.Expansion.Dynamics (Expr)

/-- Every child takes a slot of the parent's source. -/
theorem childItemsO_sources {O : Oracles} {ctx : Context} {d : Nat} {it : Item} {cs : List Item}
    (h : childItemsO O ctx d it = .ok cs) : ∀ c ∈ cs, ∃ j, c.source = slot d it.source j := by
  unfold childItemsO at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · obtain rfl := Except.ok.inj h
    intro c hc; simp at hc
  · split at h
    · cases h
    · split at h
      · split at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
        · obtain rfl := Except.ok.inj h
          intro c hc
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
          exact ⟨j, rfl⟩
      · split at h
        · split at h
          · obtain rfl := Except.ok.inj h
            intro c hc
            obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
            split_ifs <;> exact ⟨_, rfl⟩
          · obtain rfl := Except.ok.inj h
            intro c hc
            obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
            split_ifs <;> exact ⟨_, rfl⟩
        · split at h
          · simp [throw, throwThe, MonadExceptOf.throw] at h
          · split at h
            · cases h
            · split at h
              · simp [throw, throwThe, MonadExceptOf.throw] at h
              · obtain rfl := Except.ok.inj h
                intro c hc
                obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
                split_ifs <;> exact ⟨_, rfl⟩

/-- **The reached items lie below the top row.** -/
theorem reach_lt {ctx : Context} {τ : Row} :
    ∀ {d : Nat} {it : Item}, Reach ctx τ d it → ∀ r, inRegion d it.source r = true → r < τ
  | _, _, .base hp => by
      intro r hr
      obtain ⟨k, j, _, _, hpe⟩ := Recon.RowLaw.mem_lowerItems hp
      have := lowerItems_lt τ _ hp r
      simp only [Prod.mk.injEq] at hpe
      obtain ⟨rfl, rfl⟩ := hpe
      exact this hr
  | _, _, .child (d := d) (it := it) hreach hcs hc => by
      intro r hr
      obtain ⟨j, hj⟩ := childItemsO_sources hcs _ hc
      rw [hj] at hr
      exact reach_lt hreach r (Recon.RowLaw.inRegion_slot_iff.mp hr).1

/-- **The (M1) leaf for levels `≥ 3`** (10-kk Proposition 10.14). -/
def HypM1Item3 (ctx : Context) (τ : Row) : Prop :=
  ∀ (d : Nat) (it : Item) (a b : List Emit), Reach ctx τ d it → 3 ≤ d →
    mkAscends ctx (topIn ctx.source ctx.rootColumn d it.source) = .ok false →
    ascends ctx (topIn ctx.source ctx.rootColumn d it.source) = .ok true →
    runItemO mkOracles ctx d it = .ok a → runItemO offOracles ctx d it = .ok b → EmitLe ctx a b

/-- The (M1) leaf from its levels `≥ 3`, given (MD) on the reached items. -/
theorem hypM1Item_of_3 {values : List Nat} {ctx : Context} (hb : build values = .ok ctx.source)
    {τ : Row}
    (hMD : ∀ d it, Reach ctx τ (d + 2) it → ∀ ρ, topIn ctx.source ctx.rootColumn (d + 2) it.source =
      some ρ → heightOf (d + 2) (some ρ) < heightOf (d + 2)
        (topIn ctx.source ctx.lastColumn (d + 2) it.source))
    (h3 : HypM1Item3 ctx τ) : HypM1Item ctx τ := by
  intro d it a b hr hd hmk hoff ha hb'
  rcases Nat.lt_or_ge d 3 with hd3 | hd3
  · obtain rfl : d = 2 := by omega
    apply m1Level2 hb hmk hoff _ ha hb'
    cases hρ : topIn ctx.source ctx.rootColumn 2 it.source with
    | none => rw [hρ] at hoff; simp [ascends, pure, Except.pure] at hoff
    | some ρ => exact le_of_lt (hMD 0 it hr ρ hρ)
  · exact h3 d it a b hr hd3 hmk hoff ha hb'

/-- **(M1) of level `≥ 3` at the columns of the official run.** -/
def HypM1h : Prop :=
  ∀ (v : Expr), WyPto.Dyn.Generated v → ∀ m, 0 < m → ∀ (Ro M : Mountain) (col : Column)
    (t : Cell) (root : Ref) (X : Nat),
    Official.expandDiagram v.val m = .ok Ro →
    Canonical.build v.val = .ok M → M[M.size - 1]? = some col → col.back? = some t →
    t.left = some root → official t.row ≠ 0 → root.column < M.size - 1 →
    M.size - 1 ≤ X → X < Ro.size → AgreeBefore M Ro root (official t.row) X →
    HypM1Item3 (ctxAt M root.column (M.size - 1) (Ro.extract 0 X) X) (official t.row)

theorem hypM1_of_M1h (h : HypM1h) : HypM1 := by
  intro v hv m hm Ro M col t root X hRo hM hcol ht hroot hτ hcr hX0 hXs hag
  apply hypM1Item_of_3 (values := v.val) hM _ (h v hv m hm Ro M col t root X hRo hM hcol ht hroot
    hτ hcr hX0 hXs hag)
  intro d it hr ρ hρ
  obtain ⟨ρr, ρc⟩ := ρ
  exact Classification.Proofs.CopyShape.md_source v.val M hM col t hcol ht root hroot hτ d it.source
    (reach_lt hr) ρr ρc hρ

/-- **Top theorem**: `|official| = |weak|` from `HypRmk`, (M1) of level `≥ 3` and `HypTRw`. -/
theorem omegaType_eq_weak_of_Rmk_M1h_TR (hR : HypRmk) (hM1 : HypM1h)
    (htr : WyPto.Chain.HypTRw) : WyPto.Dyn.omegaType = OmegaY.PTO.omegaType :=
  omegaType_eq_weak_of_Rmk_M1_TR hR (hypM1_of_M1h hM1) htr

end WyPto.Cmp

#print axioms WyPto.Cmp.m1Level2
#print axioms WyPto.Cmp.omegaType_eq_weak_of_Rmk_M1h_TR
