import OneYBounds.Resemble

/-!
# The labels of a well-order code satisfy (S1)–(S3)

For a well-order code `W` of a model of `Z2`, `exists_data` gives sets of the
supply sentence (`Supply.Data`) with the field of `W` as labels and the order of
`W` as `≺`, and with `R` the fixed point of `Resemble.Rule` along the keys of `W`
(`Arith.recursion`). They satisfy (S1) transitivity and well-foundedness, (S2)
`R ⇒ ≺` and weakening, and (S3) finite reflection, for any chain set `ch`.
The chain (S4) is the part of Lemma C' that needs more than `Z2`.
-/

namespace OneYBounds.Construct

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Arith (Tm Fm push)
open Form Check Supply SoundForm Keys Resemble
open Z2BM4.DiagramColumns (Num Real below member pair succ)
open Z2BM4.OrdinalChart (Code Minimum IsWellOrder)

/-! ## Formulas of the sets -/

/-- The element (variable `0`) is in `U` and is a key of `F`. -/
def rrF (U F : Nat) : Fm := .and (.mem (.var 0) U) (inKeysF F)

/-- The element (variable `0`) is a pair `(a, b)` with `a < b`. -/
def prF (F O : Nat) : Fm :=
  .ex (.ex (.and (.eq (.var 2) (pr (.var 1) (.var 0))) (wltF F O (.var 1) (.var 0))))

section Data

variable {M : Structure.{0,0,0,0} sig} (hM : Theory.Models M Z2)
include hM

/-- The data of a well-order code with the chain set `ch`. -/
theorem exists_data (W : Code M) (wo : IsWellOrder W) (ch : Real M) :
    ∃ S : Data M, S.al = W.field ∧ S.ch = ch ∧ (∀ a b, S.Lt a b ↔ W.lt a b) ∧
      ∀ K θ a b, S.R K θ a b ↔ Rule W S.rr K θ a b := by
  obtain ⟨C⟩ := keyCode hM W
  -- the fixed point of the rule along the keys
  obtain ⟨U, hU⟩ := Arith.recursion hM (ruleF 0 1 2) (fun _ => Z2BM4.DiagramColumns.zero M)
    (wμ W) C.code (minimum hM C wo) (trans hM C wo) (irrefl hM C wo) (KeyRule W)
    (fun x H => holds_ruleF hM 0 1 2) (keyRule_local hM C wo)
  -- its keys
  obtain ⟨rr, hrr⟩ := Arith.setOf hM (rrF 0 1) (fun _ => Z2BM4.DiagramColumns.zero M)
    (push U (wμ W)) (fun t => member t U ∧ InKeys W t)
    (fun x => and_congr Iff.rfl (holds_inKeysF 1))
  obtain ⟨pr, hpr⟩ := Arith.setOf hM (prF 0 1) (fun _ => Z2BM4.DiagramColumns.zero M) (wμ W)
    (fun x => ∃ a b, x = pair a b ∧ W.lt a b) (fun x => by
      simp only [prF, Fm.holds, holds_wltF, Arith.Tm.val, Arith.push_zero, Arith.push_succ]; rfl)
  refine ⟨⟨W.field, pr, rr, ch⟩, rfl, rfl, fun a b => ?_, fun K θ a b => ?_⟩
  · show member (pair a b) pr ↔ W.lt a b
    rw [hpr]
    constructor
    · rintro ⟨a', b', h, hlt⟩
      obtain ⟨rfl, rfl⟩ := Z2BM4.DiagramPairing.injective hM h
      exact hlt
    · exact fun h => ⟨a, b, rfl, h⟩
  · show member (key K θ a b) rr ↔ Rule W rr K θ a b
    -- the rule reads `U` and `rr` alike
    have hUrr : ∀ {l x y z : Num M}, member x W.field → member y W.field → member z W.field →
        (RH U l x y z ↔ RH rr l x y z) := by
      intro l x y z fx fy fz
      show member (key l x y z) U ↔ member (key l x y z) rr
      rw [hrr]
      exact ⟨fun h => ⟨h, l, x, y, z, rfl, fx, fy, fz⟩, fun h => h.1⟩
    have rule_iff : Rule W U K θ a b ↔ Rule W rr K θ a b := by
      have tr : ∀ {H₁ H₂ : Real M}, (∀ {l x y z : Num M}, member x W.field → member y W.field →
          member z W.field → (RH H₁ l x y z ↔ RH H₂ l x y z)) →
          Rule W H₁ K θ a b → Rule W H₂ K θ a b := by
        intro H₁ H₂ h ⟨hθa, hab, hr⟩
        have sat : ∀ {γ size al cut nl F}, DiagOK size al cut K nl → Params W F θ a cut K nl →
            member γ W.field → Sat W H₁ γ size al cut nl F → Sat W H₂ γ size al cut nl F :=
          fun hok hpar fγ => sat_transfer hM hok hpar
            (fun l x y z hx hy hz hR => (h hx.1 hy.1 hz.1).mp hR)
            (fun l x y hx hy _ _ hR => (h hx.1 hy.1 fγ).mp hR)
        have sat' : ∀ {γ size al cut nl F}, DiagOK size al cut K nl → Params W F θ a cut K nl →
            member γ W.field → Sat W H₂ γ size al cut nl F → Sat W H₁ γ size al cut nl F :=
          fun hok hpar fγ => sat_transfer hM hok hpar
            (fun l x y z hx hy hz hR => (h hx.1 hy.1 hz.1).mpr hR)
            (fun l x y hx hy _ _ hR => (h hx.1 hy.1 fγ).mpr hR)
        exact ⟨hθa, hab, fun size al cut nl F hok hpar hs =>
          sat hok hpar hab.1 (hr size al cut nl F hok hpar (sat' hok hpar hab.2.1 hs))⟩
      exact ⟨tr hUrr, tr fun fx fy fz => (hUrr fx fy fz).symm⟩
    rw [hrr, ← rule_iff]
    constructor
    · rintro ⟨hu, ht⟩
      obtain ⟨K', θ', a', b', h, hr⟩ := (hU _ ((C.field_iff _).mpr ht)).mp hu
      obtain ⟨rfl, rfl, rfl, rfl⟩ := key_inj hM h
      exact hr
    · intro hr
      have ht : InKeys W (key K θ a b) := by
        refine ⟨K, θ, a, b, rfl, ?_, hr.2.1.1, hr.2.1.2.1⟩
        rcases hr.1 with rfl | h
        · exact hr.2.1.1
        · exact h.1
      exact ⟨(hU _ ((C.field_iff _).mpr ht)).mpr ⟨K, θ, a, b, rfl, hr⟩, ht⟩

/-- (S1)–(S3) for the data of a well-order code. -/
theorem holds_of_data {W : Code M} (wo : IsWellOrder W) {S : Data M} (hal : S.al = W.field)
    (hlt : ∀ a b, S.Lt a b ↔ W.lt a b) (hR : ∀ K θ a b, S.R K θ a b ↔ Rule W S.rr K θ a b) :
    (∀ a b c, S.Lt a b → S.Lt b c → S.Lt a c) ∧
    (∀ X : Real M, (∃ a, S.InA a ∧ member a X) →
      ∃ a, S.InA a ∧ member a X ∧ ∀ b, S.InA b → member b X → ¬ S.Lt b a) ∧
    (∀ k η a b, S.R k η a b → S.Lt a b) ∧
    (∀ k η' η p q, S.Lt η' η → S.R k η p q → S.R k η' p q) ∧
    Reflection S := by
  have inA : ∀ a, S.InA a ↔ member a W.field := fun a => by rw [Data.InA, hal]
  refine ⟨fun a b c hab hbc => (hlt a c).mpr (wo.trans ((hlt a b).mp hab) ((hlt b c).mp hbc)),
    fun X ⟨a, ha, haX⟩ => ?_, fun k η a b h => (hlt a b).mpr ((hR k η a b).mp h).2.1,
    fun k η' η p q h1 h2 => ?_, ?_⟩
  · obtain ⟨p, fp, hpX, hl⟩ := wo.minimum X ⟨a, (inA a).mp ha, haX⟩
    exact ⟨p, (inA p).mpr fp, hpX, fun b _ hbX hbp => hl b ((hlt b p).mp hbp) hbX⟩
  · obtain ⟨hθ, hpq, hr⟩ := (hR k η p q).mp h2
    have h1' := (hlt η' η).mp h1
    refine (hR k η' p q).mpr ⟨.inr ?_, hpq, fun size al cut nl F hok ⟨hf, hb, n, hn, hnm⟩ hs =>
      hr size al cut nl F hok ⟨hf, hb, n, hn, fun idx hi => ?_⟩ hs⟩
    · rcases hθ with rfl | h
      · exact h1'
      · exact wo.trans h1' h
    · obtain ⟨d, hd, l, r, p', rfl, hv⟩ := hnm idx hi
      exact ⟨_, hd, l, r, p', rfl, fun hl => let ⟨v, hv, hvθ⟩ := hv hl; ⟨v, hv, wo.trans hvθ h1'⟩⟩
  · -- finite reflection: the rule at `(K, θ, F cut, β)` applied to `F` itself
    intro size al cut K nl θ β F hok hrep hβ hbβ ⟨t, ht, hRt⟩ ⟨n, hn, hneeds⟩
    obtain ⟨size', al', hd, hf, hval, hinc, hatoms⟩ := hrep
    obtain ⟨rfl, rfl⟩ := Z2BM4.DiagramPairing.injective hM hd
    obtain ⟨-, -, hr⟩ := (hR K θ t β).mp hRt
    have hcut : below cut size := hok.1
    have hpar : Params W F θ t cut K nl := by
      refine ⟨hf, fun i hi => ?_, n, hn, fun idx hi => ?_⟩
      · obtain ⟨a, b, ha, hb, hab⟩ := hinc cut hcut i hi
        rw [hf cut b t hb ht] at hab
        exact ⟨a, ha, (hlt a t).mp hab⟩
      · obtain ⟨d, hd, l, r, p, rfl, hK, -⟩ := hneeds idx hi
        exact ⟨_, hd, l, r, p, rfl, fun hl => let ⟨v, hv, hvθ⟩ := hK hl; ⟨v, hv, (hlt v θ).mp hvθ⟩⟩
    have hsat : Sat W S.rr β size al cut nl F := by
      refine ⟨F, hf, fun i _ v hv => hv, fun i hi => ?_, fun j hj i hi => ?_, hatoms, n, hn,
        fun idx hi => ?_⟩
      · obtain ⟨v, hv, hvβ⟩ := hbβ i hi
        exact ⟨v, hv, (hlt v β).mp hvβ⟩
      · obtain ⟨a, b, ha, hb, hab⟩ := hinc j hj i hi
        exact ⟨a, b, ha, hb, (hlt a b).mp hab⟩
      · obtain ⟨d, hd, l, r, p, rfl, -, hR'⟩ := hneeds idx hi
        exact ⟨_, hd, l, r, p, rfl, hR'⟩
    obtain ⟨G, hfG, hag, hbl, hincG, hatG, hndG⟩ := hr size al cut nl F hok hpar hsat
    refine ⟨G, ⟨size, al, rfl, hfG, fun i hi => ?_, fun j hj i hi => ?_, hatG⟩, hag, t, ht,
      fun i hi => ?_, hndG⟩
    · obtain ⟨v, hv, hvt⟩ := hbl i hi
      exact ⟨v, hv, (inA v).mpr hvt.1⟩
    · obtain ⟨a, b, ha, hb, hab⟩ := hincG j hj i hi
      exact ⟨a, b, ha, hb, (hlt a b).mpr hab⟩
    · obtain ⟨v, hv, hvt⟩ := hbl i hi
      exact ⟨v, hv, (hlt v t).mpr hvt⟩

end Data

end OneYBounds.Construct
