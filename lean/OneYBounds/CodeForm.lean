import OneYBounds.Construct

/-!
# Formulas about well-order codes

Formulas of `Arith.Fm` for the notions of z2_eq_bm4's `OrdinalChart`, with
their meaning in models of `Z2`:

* `woF`: the code is a well-order (`IsWellOrder`);
* `isoF`, `initIsoF`, `belowOF`: an isomorphism graph of strict initial
  segments (`IsoGraph`), its existence (`InitialIso`), and `Below`;
* `fixF`: the set `U` is the fixed point of the rule of `Resemble` on the code;
* `encF`: the set `X` encodes a number `l`, a code and two numbers `a`, `b`
  (`Enc`). Every such tuple has an encoding (`exists_enc`), and an encoding
  determines the numbers and the members of the code's sets (`enc_unique`).

Set variables are given by their indices; number arguments are terms, lifted by
the formula under its own quantifiers.
-/

namespace OneYBounds.CodeForm

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Arith (Tm Fm push)
open Form Check Supply Keys Resemble
open Z2BM4.DiagramColumns (Num Real below member pair succ column)
open Z2BM4.OrdinalChart (Code Minimum IsWellOrder IsoGraph InitialIso)

/-! ## Formulas -/

/-- The code `(Wf, Wo)` is a well-order. -/
def woF (Wf Wo : Nat) : Fm :=
  .and (.all (.not (wltF Wf Wo (.var 0) (.var 0))))
  (.and (.all (.all (.all (.imp (wltF Wf Wo (.var 2) (.var 1))
    (.imp (wltF Wf Wo (.var 1) (.var 0)) (wltF Wf Wo (.var 2) (.var 0)))))))
  (.and (.all (.all (.imp (.mem (.var 1) Wf) (.imp (.mem (.var 0) Wf)
    (.or (.eq (.var 1) (.var 0)) (.or (wltF Wf Wo (.var 1) (.var 0)) (wltF Wf Wo (.var 0) (.var 1))))))))
  (.allS (.imp (.ex (.and (.mem (.var 0) (Wf + 1)) (.mem (.var 0) 0)))
    (.ex (.and (.mem (.var 0) (Wf + 1)) (.and (.mem (.var 0) 0)
      (.all (.imp (wltF (Wf + 1) (Wo + 1) (.var 0) (.var 1)) (.not (.mem (.var 0) 0)))))))))))

/-- `G` is an isomorphism of the strict segments below `a` in `(Af, Ao)` and below
`b` in `(Bf, Bo)`. -/
def isoF (Af Ao Bf Bo G : Nat) (a b : Tm) : Fm :=
  .and (.all (.all (.imp (.mem (pr (.var 1) (.var 0)) G)
    (.and (wltF Af Ao (.var 1) (Tm.liftN 2 a)) (wltF Bf Bo (.var 0) (Tm.liftN 2 b))))))
  (.and (.all (.imp (wltF Af Ao (.var 0) (Tm.liftN 1 a)) (.ex (.mem (pr (.var 1) (.var 0)) G))))
  (.and (.all (.imp (wltF Bf Bo (.var 0) (Tm.liftN 1 b)) (.ex (.mem (pr (.var 0) (.var 1)) G))))
  (.all (.all (.all (.all (.imp (.mem (pr (.var 3) (.var 2)) G) (.imp (.mem (pr (.var 1) (.var 0)) G)
    (.and (.iff (.eq (.var 3) (.var 1)) (.eq (.var 2) (.var 0)))
      (.iff (wltF Af Ao (.var 3) (.var 1)) (wltF Bf Bo (.var 2) (.var 0))))))))))))

/-- The strict segments are isomorphic. -/
def initIsoF (Af Ao Bf Bo : Nat) (a b : Tm) : Fm :=
  .exS (isoF (Af + 1) (Ao + 1) (Bf + 1) (Bo + 1) 0 a b)

/-- The segment below `a` is isomorphic to a strict initial segment of the one below `b`. -/
def belowOF (Af Ao Bf Bo : Nat) (a b : Tm) : Fm :=
  .ex (.and (wltF Bf Bo (.var 0) (Tm.liftN 1 b)) (initIsoF Af Ao Bf Bo (Tm.liftN 1 a) (.var 0)))

/-- `U` is the fixed point of the rule on `(Wf, Wo)`. -/
def fixF (U Wf Wo : Nat) : Fm :=
  .all (.all (.all (.all (.ex (.and (.eq (.var 0) (keyT (.var 4) (.var 3) (.var 2) (.var 1)))
    (.iff (.mem (.var 0) U) (ruleF U Wf Wo)))))))

/-- `X` encodes `l`, the code `(Vf, Vo)`, `a` and `b`. -/
def encF (X Vf Vo : Nat) (l a b : Tm) : Fm :=
  .and (.all (.iff (.mem (pr (nm 0) (.var 0)) X) (.mem (.var 0) Vf)))
  (.and (.all (.iff (.mem (pr (nm 1) (.var 0)) X) (.mem (.var 0) Vo)))
  (.all (.iff (.mem (pr (nm 2) (.var 0)) X)
    (.eq (.var 0) (pr (Tm.liftN 1 l) (pr (Tm.liftN 1 a) (Tm.liftN 1 b)))))))

/-! ## Meaning -/

section Meaning

variable {M : Structure.{0,0,0,0} sig}

/-- `U` is the fixed point of the rule on `W`. -/
def FixOn (W : Code M) (U : Real M) : Prop := ∀ K θ a b, RH U K θ a b ↔ Rule W U K θ a b

/-- `X` encodes `l`, the code `V`, `a` and `b`. -/
def Enc (X : Real M) (l : Num M) (V : Code M) (a b : Num M) : Prop :=
  (∀ k, member (pair (numV 0) k) X ↔ member k V.field) ∧
  (∀ k, member (pair (numV 1) k) X ↔ member k V.order) ∧
  (∀ k, member (pair (numV 2) k) X ↔ k = pair l (pair a b))

variable {ν : Nat → Num M} {μ : Nat → Real M}

theorem holds_woF (Wf Wo : Nat) : (woF Wf Wo).holds ν μ ↔ IsWellOrder (Code.mk (μ Wf) (μ Wo)) := by
  simp only [woF, Fm.holds, holds_wltF, Arith.Tm.val, Arith.push_zero, Arith.push_succ]
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨a, fun {_ _ _} => b _ _ _, c, d⟩,
    fun h => ⟨h.irrefl, fun _ _ _ => h.trans, h.compare, h.minimum⟩⟩

theorem holds_isoF (Af Ao Bf Bo G : Nat) (a b : Tm) :
    (isoF Af Ao Bf Bo G a b).holds ν μ ↔
      IsoGraph (Code.mk (μ Af) (μ Ao)) (a.val ν) (Code.mk (μ Bf) (μ Bo)) (b.val ν) (μ G) := by
  simp only [isoF, Fm.holds, holds_wltF, Tm.val_liftN_succ, Tm.liftN_zero, Arith.Tm.val,
    Arith.push_zero, Arith.push_succ]
  rfl

theorem holds_initIsoF (Af Ao Bf Bo : Nat) (a b : Tm) :
    (initIsoF Af Ao Bf Bo a b).holds ν μ ↔
      InitialIso (Code.mk (μ Af) (μ Ao)) (a.val ν) (Code.mk (μ Bf) (μ Bo)) (b.val ν) := by
  simp only [initIsoF, Fm.holds, holds_isoF, Arith.push_zero, Arith.push_succ]
  rfl

theorem holds_belowOF (Af Ao Bf Bo : Nat) (a b : Tm) :
    (belowOF Af Ao Bf Bo a b).holds ν μ ↔
      Z2BM4.OrdinalChart.Below (Code.mk (μ Af) (μ Ao)) (a.val ν) (Code.mk (μ Bf) (μ Bo)) (b.val ν) := by
  simp only [belowOF, Fm.holds, holds_wltF, holds_initIsoF, Tm.val_liftN_succ, Tm.liftN_zero,
    Arith.Tm.val, Arith.push_zero]
  rfl

theorem holds_encF (X Vf Vo : Nat) (l a b : Tm) :
    (encF X Vf Vo l a b).holds ν μ ↔ Enc (μ X) (l.val ν) (Code.mk (μ Vf) (μ Vo)) (a.val ν) (b.val ν) := by
  simp only [encF, Fm.holds, val_nm, Tm.val_liftN_succ, Tm.liftN_zero, Arith.Tm.val,
    Arith.push_zero]
  rfl

variable (hM : Theory.Models M Z2)
include hM

theorem holds_fixF (U Wf Wo : Nat) :
    (fixF U Wf Wo).holds ν μ ↔ FixOn (Code.mk (μ Wf) (μ Wo)) (μ U) := by
  simp only [fixF, Fm.holds, holds_ruleF hM, Arith.Tm.val, Arith.push_zero, Arith.push_succ]
  refine forall_congr' fun K => forall_congr' fun θ => forall_congr' fun a => forall_congr' fun b => ?_
  constructor
  · rintro ⟨t, rfl, h⟩
    refine h.trans ⟨?_, fun hr => ⟨K, θ, a, b, rfl, hr⟩⟩
    rintro ⟨K', θ', a', b', e, hr⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := key_inj hM e
    exact hr
  · intro h
    refine ⟨key K θ a b, rfl, h.trans ⟨fun hr => ⟨K, θ, a, b, rfl, hr⟩, ?_⟩⟩
    rintro ⟨K', θ', a', b', e, hr⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := key_inj hM e
    exact hr

/-- The fixed point of the rule exists on every well-order code. -/
theorem exists_fix (W : Code M) (wo : IsWellOrder W) : ∃ U, FixOn W U := by
  obtain ⟨S, -, -, -, hR⟩ := Construct.exists_data hM W wo W.field
  exact ⟨S.rr, hR⟩

theorem numV_ne {m n : Nat} (h : m ≠ n) : (numV m : Num M) ≠ numV n := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => exact absurd rfl h
    | succ n => exact fun e => (hM _ .nonzero : ∀ x : Num M, succ x ≠ _) _ e.symm
  | succ m ih =>
    cases n with
    | zero => exact fun e => (hM _ .nonzero : ∀ x : Num M, succ x ≠ _) _ e
    | succ n =>
      exact fun e => ih (fun e' => h (congrArg (· + 1) e'))
        ((hM _ .injective : ∀ x y : Num M, succ x = succ y → x = y) _ _ e)

/-- Every tuple has an encoding. -/
theorem exists_enc (l : Num M) (V : Code M) (a b : Num M) : ∃ X, Enc X l V a b := by
  let p : Fm := .or (.ex (.and (.eq (.var 1) (pr (nm 0) (.var 0))) (.mem (.var 0) 0)))
    (.or (.ex (.and (.eq (.var 1) (pr (nm 1) (.var 0))) (.mem (.var 0) 1)))
      (.eq (.var 0) (pr (nm 2) (pr (.var 1) (pr (.var 2) (.var 3))))))
  obtain ⟨X, hX⟩ := Arith.setOf hM p (push l (push a (fun _ => b))) (push V.field (fun _ => V.order))
    (fun e => (∃ k, e = pair (numV 0) k ∧ member k V.field) ∨
      (∃ k, e = pair (numV 1) k ∧ member k V.order) ∨ e = pair (numV 2) (pair l (pair a b)))
    (fun e => by simp only [p, Fm.holds, val_nm, Arith.Tm.val, Arith.push_zero, Arith.push_succ])
  have inj := fun {x y z w : Num M} (h : pair x y = pair z w) => Z2BM4.DiagramPairing.injective hM h
  have n01 : (numV 0 : Num M) ≠ numV 1 := numV_ne hM (by decide)
  have n02 : (numV 0 : Num M) ≠ numV 2 := numV_ne hM (by decide)
  have n12 : (numV 1 : Num M) ≠ numV 2 := numV_ne hM (by decide)
  refine ⟨X, fun k => ?_, fun k => ?_, fun k => ?_⟩ <;> rw [hX]
  · constructor
    · rintro (⟨k', e, hk⟩ | ⟨k', e, -⟩ | e)
      · obtain ⟨-, rfl⟩ := inj e; exact hk
      · exact absurd (inj e).1 n01
      · exact absurd (inj e).1 n02
    · exact fun hk => .inl ⟨k, rfl, hk⟩
  · constructor
    · rintro (⟨k', e, -⟩ | ⟨k', e, hk⟩ | e)
      · exact absurd (inj e).1 n01.symm
      · obtain ⟨-, rfl⟩ := inj e; exact hk
      · exact absurd (inj e).1 n12
    · exact fun hk => .inr (.inl ⟨k, rfl, hk⟩)
  · constructor
    · rintro (⟨k', e, -⟩ | ⟨k', e, -⟩ | e)
      · exact absurd (inj e).1 n02.symm
      · exact absurd (inj e).1 n12.symm
      · exact (inj e).2
    · rintro rfl; exact .inr (.inr rfl)

/-- An encoding determines its numbers and the members of its code's sets. -/
theorem enc_unique {X : Real M} {l l' a a' b b' : Num M} {V V' : Code M}
    (h : Enc X l V a b) (h' : Enc X l' V' a' b') :
    l = l' ∧ a = a' ∧ b = b' ∧ (∀ k, member k V.field ↔ member k V'.field) ∧
      (∀ k, member k V.order ↔ member k V'.order) := by
  have e : pair l (pair a b) = pair l' (pair a' b') :=
    ((h'.2.2 _).mp ((h.2.2 _).mpr rfl))
  obtain ⟨rfl, e2⟩ := Z2BM4.DiagramPairing.injective hM e
  obtain ⟨rfl, rfl⟩ := Z2BM4.DiagramPairing.injective hM e2
  exact ⟨rfl, rfl, rfl, fun k => (h.1 k).symm.trans (h'.1 k),
    fun k => (h.2.1 k).symm.trans (h'.2.1 k)⟩

end Meaning

end OneYBounds.CodeForm
