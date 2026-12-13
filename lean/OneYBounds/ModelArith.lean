import OneYBounds.Arith

/-!
# Arithmetic in a model of `Z2`

Basic laws of addition and of the order `≤` for the numbers of a model of
Goucher's `Z2`, proved by induction inside the model (`Arith.induction`), and
the bound `v ≤ c` for every value `v` of Gödel's beta relation on a table `c`.
-/

namespace OneYBounds.Model

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Z2BM4.DiagramColumns (Num Real below)
open Arith (Fm Tm push)

variable {M : Structure.{0,0,0,0} sig}

/-- Addition of the model. -/
abbrev add (x y : Num M) : Num M := M.funcInterp Func.add (.cons x (.cons y .nil))

/-- Multiplication of the model. -/
abbrev mul (x y : Num M) : Num M := M.funcInterp Func.mul (.cons x (.cons y .nil))

/-- Zero of the model. -/
abbrev zero (M : Structure.{0,0,0,0} sig) : Num M := Z2BM4.DiagramColumns.zero M

/-- Successor of the model. -/
abbrev succ (x : Num M) : Num M := Z2BM4.DiagramColumns.succ x

/-- `x ≤ y`. -/
def le (x y : Num M) : Prop := ∃ d, add x d = y

variable (hM : Theory.Models M Z2)
include hM

theorem add_zero (x : Num M) : add x (zero M) = x := (hM _ .addZero : ∀ x : Num M, add x (zero M) = x) x

theorem add_succ (x y : Num M) : add x (succ y) = succ (add x y) :=
  (hM _ .addSucc : ∀ x y : Num M, add x (succ y) = succ (add x y)) x y

theorem succ_ne_zero (x : Num M) : succ x ≠ zero M := (hM _ .nonzero : ∀ x : Num M, succ x ≠ zero M) x

theorem succ_inj {x y : Num M} (h : succ x = succ y) : x = y :=
  (hM _ .injective : ∀ x y : Num M, succ x = succ y → x = y) x y h

theorem zero_or_succ (x : Num M) : x = zero M ∨ ∃ y, x = succ y :=
  (hM _ .predecessor : ∀ x : Num M, x = zero M ∨ ∃ y, x = succ y) x

/-- Induction for a predicate of one number given by a formula of the language. -/
theorem ind (p : Fm) (Q : Num M → Prop) (spec : ∀ ν μ x, p.holds (push x ν) μ ↔ Q x)
    (base : Q (zero M)) (step : ∀ x, Q x → Q (succ x)) : ∀ x, Q x :=
  Arith.induction hM p (fun _ => zero M) (fun _ => Classical.choice (M.nonempty _)) Q
    (spec _ _) base step

theorem zero_add : ∀ x : Num M, add (zero M) x = x := by
  refine ind hM (.eq (.add .zero (.var 0)) (.var 0)) _ (fun _ _ _ => by simp [Fm.holds, Tm.val, push])
    (add_zero hM _) fun x ih => ?_
  rw [add_succ hM, ih]

theorem succ_add (x : Num M) : ∀ y : Num M, add (succ x) y = succ (add x y) := by
  intro y
  revert x
  refine ind hM (.all (.eq (.add (.succ (.var 0)) (.var 1)) (.succ (.add (.var 0) (.var 1)))))
    (fun y => ∀ x : Num M, add (succ x) y = succ (add x y))
    (fun _ _ _ => by simp [Fm.holds, Tm.val, push]) (fun x => by rw [add_zero hM, add_zero hM])
    (fun y ih x => by rw [add_succ hM, ih, add_succ hM]) y

theorem add_comm (x : Num M) : ∀ y : Num M, add x y = add y x := by
  intro y
  revert x
  refine ind hM (.all (.eq (.add (.var 0) (.var 1)) (.add (.var 1) (.var 0))))
    (fun y => ∀ x : Num M, add x y = add y x)
    (fun _ _ _ => by simp [Fm.holds, Tm.val, push]) (fun x => by rw [add_zero hM, zero_add hM])
    (fun y ih x => by rw [add_succ hM, ih, succ_add hM]) y

theorem add_assoc (x y : Num M) : ∀ z : Num M, add (add x y) z = add x (add y z) := by
  intro z
  revert x y
  refine ind hM (.all (.all (.eq (.add (.add (.var 1) (.var 0)) (.var 2))
      (.add (.var 1) (.add (.var 0) (.var 2))))))
    (fun z => ∀ x y : Num M, add (add x y) z = add x (add y z))
    (fun _ _ _ => by simp [Fm.holds, Tm.val, push]) (fun x y => by rw [add_zero hM, add_zero hM])
    (fun z ih x y => by rw [add_succ hM, ih, add_succ hM, add_succ hM]) z

theorem le_refl (x : Num M) : le x x := ⟨zero M, add_zero hM x⟩

theorem le_trans {x y z : Num M} (h : le x y) (g : le y z) : le x z := by
  obtain ⟨d, rfl⟩ := h
  obtain ⟨e, rfl⟩ := g
  exact ⟨add d e, (add_assoc hM x d e).symm⟩

omit hM in
theorem le_add_right (x d : Num M) : le x (add x d) := ⟨d, rfl⟩

theorem le_add_left (x d : Num M) : le x (add d x) := ⟨d, add_comm hM x d⟩

theorem below_iff_succ_le {x y : Num M} : below x y ↔ le (succ x) y := by
  constructor
  · rintro ⟨d, hd⟩
    change add x (succ d) = y at hd
    exact ⟨d, by rw [succ_add hM, ← add_succ hM]; exact hd⟩
  · rintro ⟨d, hd⟩
    refine ⟨d, ?_⟩
    show add x (succ d) = y
    rw [add_succ hM, ← succ_add hM]; exact hd

omit hM in
theorem le_of_below {x y : Num M} (h : below x y) : le x y := by
  obtain ⟨d, hd⟩ := h
  exact ⟨succ d, hd⟩

/-- `x ≤ y` exactly when `x < y + 1`. -/
theorem le_iff_below_succ {x y : Num M} : le x y ↔ below x (succ y) := by
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨d, add_succ hM x d⟩
  · rintro ⟨d, hd⟩
    change add x (succ d) = succ y at hd
    exact ⟨d, succ_inj hM (by rw [← add_succ hM]; exact hd)⟩

theorem mul_succ (x y : Num M) : mul x (succ y) = add (mul x y) x :=
  (hM _ .mulSucc : ∀ x y : Num M, mul x (succ y) = add (mul x y) x) x y

theorem zero_le (x : Num M) : le (zero M) x := ⟨x, zero_add hM x⟩

theorem le_mul_self (x : Num M) : le x (mul x x) := by
  rcases zero_or_succ hM x with rfl | ⟨y, rfl⟩
  · exact zero_le hM _
  · rw [mul_succ hM]; exact le_add_left hM _ _

theorem le_pair_left (a b : Num M) : le a (Z2BM4.DiagramColumns.pair a b) :=
  le_add_left hM a _

theorem le_pair_right (a b : Num M) : le b (Z2BM4.DiagramColumns.pair a b) :=
  le_trans hM (le_add_left hM b a)
    (le_trans hM (le_mul_self hM (add a b)) (le_add_right _ a))

/-- Every value of Gödel's beta relation on a table is at most the table. -/
theorem beta_le {c i v : Num M} (h : Z2BM4.DiagramFormula.EntryValue c i v) : le v c := by
  obtain ⟨b, c', hp, q, d, hb, _⟩ := h
  have hvb : le v b := by
    change b = add (mul q _) v at hb
    rw [hb]; exact le_add_left hM v _
  have hbc : le b c := by
    rcases hp with ⟨_, hq⟩ | ⟨_, hq⟩
    · change add (mul c' c') b = c at hq
      rw [← hq]; exact le_add_left hM b _
    · change add (add (mul b b) b) c' = c at hq
      rw [← hq]; exact le_trans hM (le_add_left hM b _) (le_add_right _ _)
  exact le_trans hM hvb hbc

end OneYBounds.Model
