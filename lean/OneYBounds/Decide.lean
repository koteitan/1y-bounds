import OneYBounds.Code
import OneYBounds.Arith
import Mathlib.Computability.Primrec.List

/-!
# Bounded formulas are primitive recursive in the standard model

A formula is bounded (`Fm.bounded`) when its quantifiers are all bounded number
quantifiers and it has no set variable. `Fm.evalL p l` evaluates `p` with the
values `l` of its number variables (a variable past the end of `l` is `0`). It
is primitive recursive in `l` for every `p` (`Fm.primrec_evalL`), and for a
bounded `p` it says exactly that `p` holds in the standard model
(`Fm.holds_std`).
-/

namespace OneYBounds.Decide

open Arith Code

/-- The formula has only bounded number quantifiers and no set variable. -/
def Fm.bounded : Fm → Bool
  | .tt | .ff | .eq _ _ | .lt _ _ | .beta _ _ _ => true
  | .mem _ _ | .all _ | .ex _ | .allS _ | .exS _ => false
  | .not p => Fm.bounded p
  | .and p q | .or p q | .imp p q | .iff p q => Fm.bounded p && Fm.bounded q
  | .ball _ p | .bex _ p => Fm.bounded p

/-- The value of a term under the values `l` of the variables. -/
def Tm.valL (l : List Nat) : Tm → Nat
  | .var i => l.getD i 0
  | .zero => 0
  | .succ a => Tm.valL l a + 1
  | .add a b => Tm.valL l a + Tm.valL l b
  | .mul a b => Tm.valL l a * Tm.valL l b
  | .pair a b => pr (Tm.valL l a) (Tm.valL l b)

/-- `f x` for every `x < n`. -/
def bAll (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => bAll f k && f k

/-- `f x` for some `x < n`. -/
def bAny (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | k + 1 => bAny f k || f k

theorem bAll_iff (f : Nat → Bool) : (n : Nat) → (bAll f n = true ↔ ∀ x, x < n → f x = true)
  | 0 => ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩
  | k + 1 => by
      rw [bAll, Bool.and_eq_true, bAll_iff f k]
      constructor
      · rintro ⟨h1, h2⟩ x hx
        rcases Nat.lt_or_ge x k with h | h
        · exact h1 x h
        · have : x = k := by omega
          subst this; exact h2
      · intro h; exact ⟨fun x hx => h x (by omega), h k (by omega)⟩

theorem bAny_iff (f : Nat → Bool) : (n : Nat) → (bAny f n = true ↔ ∃ x, x < n ∧ f x = true)
  | 0 => ⟨fun h => absurd h (by simp [bAny]), fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)⟩
  | k + 1 => by
      rw [bAny, Bool.or_eq_true, bAny_iff f k]
      constructor
      · rintro (⟨x, hx, h⟩ | h)
        · exact ⟨x, by omega, h⟩
        · exact ⟨k, by omega, h⟩
      · rintro ⟨x, hx, h⟩
        rcases Nat.lt_or_ge x k with h' | h'
        · exact .inl ⟨x, h', h⟩
        · have : x = k := by omega
          subst this; exact .inr h

/-- The truth value of a formula under the values `l` of the number variables;
unbounded quantifiers and set variables are read as false. -/
def Fm.evalL : Fm → List Nat → Bool
  | .tt, _ => true
  | .ff, _ => false
  | .eq a b, l => decide (Tm.valL l a = Tm.valL l b)
  | .lt a b, l => decide (Tm.valL l a < Tm.valL l b)
  | .beta c i v, l => decide (Nat.beta (Tm.valL l c) (Tm.valL l i) = Tm.valL l v)
  | .mem _ _, _ | .all _, _ | .ex _, _ | .allS _, _ | .exS _, _ => false
  | .not p, l => !Fm.evalL p l
  | .and p q, l => Fm.evalL p l && Fm.evalL q l
  | .or p q, l => Fm.evalL p l || Fm.evalL q l
  | .imp p q, l => !Fm.evalL p l || Fm.evalL q l
  | .iff p q, l => Fm.evalL p l == Fm.evalL q l
  | .ball t p, l => bAll (fun x => Fm.evalL p (x :: l)) (Tm.valL l t)
  | .bex t p, l => bAny (fun x => Fm.evalL p (x :: l)) (Tm.valL l t)

/-! ## Primitive recursiveness -/

theorem primrec_pr : Primrec₂ pr :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_add.comp Primrec.fst Primrec.snd)
    (Primrec.nat_add.comp Primrec.fst Primrec.snd)) Primrec.fst

theorem primrec_beta : Primrec₂ Nat.beta :=
  Primrec.nat_mod.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.snd)
      (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))))

theorem Tm.primrec_valL : (t : Tm) → Primrec fun l => Tm.valL l t
  | .var i => (Primrec.list_getD 0).comp Primrec.id (Primrec.const i)
  | .zero => Primrec.const 0
  | .succ a => Primrec.succ.comp (Tm.primrec_valL a)
  | .add a b => Primrec.nat_add.comp (Tm.primrec_valL a) (Tm.primrec_valL b)
  | .mul a b => Primrec.nat_mul.comp (Tm.primrec_valL a) (Tm.primrec_valL b)
  | .pair a b => primrec_pr.comp (Tm.primrec_valL a) (Tm.primrec_valL b)

theorem bAll_rec (f : Nat → Bool) : (n : Nat) →
    Nat.rec (motive := fun _ => Bool) true (fun k acc => acc && f k) n = bAll f n
  | 0 => rfl
  | k + 1 => by
      show (Nat.rec (motive := fun _ => Bool) true (fun k acc => acc && f k) k && f k) = _
      rw [bAll_rec f k]; rfl

theorem bAny_rec (f : Nat → Bool) : (n : Nat) →
    Nat.rec (motive := fun _ => Bool) false (fun k acc => acc || f k) n = bAny f n
  | 0 => rfl
  | k + 1 => by
      show (Nat.rec (motive := fun _ => Bool) false (fun k acc => acc || f k) k || f k) = _
      rw [bAny_rec f k]; rfl

theorem Fm.primrec_evalL : (p : Fm) → Primrec fun l => Fm.evalL p l
  | .tt => Primrec.const true
  | .ff | .mem _ _ | .all _ | .ex _ | .allS _ | .exS _ => Primrec.const false
  | .eq a b => Primrec.eq.decide.comp (Tm.primrec_valL a) (Tm.primrec_valL b)
  | .lt a b => Primrec.nat_lt.decide.comp (Tm.primrec_valL a) (Tm.primrec_valL b)
  | .beta c i v => Primrec.eq.decide.comp
      (primrec_beta.comp (Tm.primrec_valL c) (Tm.primrec_valL i)) (Tm.primrec_valL v)
  | .not p => Primrec.not.comp (Fm.primrec_evalL p)
  | .and p q => Primrec.and.comp (Fm.primrec_evalL p) (Fm.primrec_evalL q)
  | .or p q => Primrec.or.comp (Fm.primrec_evalL p) (Fm.primrec_evalL q)
  | .imp p q => Primrec.or.comp (Primrec.not.comp (Fm.primrec_evalL p)) (Fm.primrec_evalL q)
  | .iff p q => Primrec.beq.comp (Fm.primrec_evalL p) (Fm.primrec_evalL q)
  | .ball t p =>
      (Primrec.nat_rec' (Tm.primrec_valL t) (Primrec.const true)
        (Primrec₂.mk (f := fun (l : List Nat) (q : Nat × Bool) => q.2 && Fm.evalL p (q.1 :: l))
          (Primrec.and.comp (Primrec.snd.comp Primrec.snd)
            ((Fm.primrec_evalL p).comp (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
              Primrec.fst))))).of_eq
        fun l => bAll_rec (fun x => Fm.evalL p (x :: l)) (Tm.valL l t)
  | .bex t p =>
      (Primrec.nat_rec' (Tm.primrec_valL t) (Primrec.const false)
        (Primrec₂.mk (f := fun (l : List Nat) (q : Nat × Bool) => q.2 || Fm.evalL p (q.1 :: l))
          (Primrec.or.comp (Primrec.snd.comp Primrec.snd)
            ((Fm.primrec_evalL p).comp (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
              Primrec.fst))))).of_eq
        fun l => bAny_rec (fun x => Fm.evalL p (x :: l)) (Tm.valL l t)

/-! ## Correctness in the standard model -/

theorem Tm.val_std (l : List Nat) : (t : Tm) →
    t.val (M := Std) (fun i => l.getD i 0) = Tm.valL l t
  | .var _ => rfl
  | .zero => rfl
  | .succ a => congrArg (· + 1) (Tm.val_std l a)
  | .add a b => congrArg₂ (fun x y : Nat => x + y) (Tm.val_std l a) (Tm.val_std l b)
  | .mul a b => congrArg₂ (fun x y : Nat => x * y) (Tm.val_std l a) (Tm.val_std l b)
  | .pair a b => congrArg₂ pr (Tm.val_std l a) (Tm.val_std l b)

theorem push_getD (x : Nat) (l : List Nat) :
    push (α := Nat) x (fun i => l.getD i 0) = fun i => (x :: l).getD i 0 := by
  funext i; cases i <;> rfl

/-- A bounded formula holds in the standard model exactly when it evaluates to
true. -/
theorem Fm.holds_std : (p : Fm) → Fm.bounded p = true → (l : List Nat) →
    (μ : Nat → Z2BM4.DiagramColumns.Real Std) →
    (p.holds (M := Std) (fun i => l.getD i 0) μ ↔ Fm.evalL p l = true)
  | .tt, _, _, _ => by simp [Fm.holds, Fm.evalL]
  | .ff, _, _, _ => by simp [Fm.holds, Fm.evalL]
  | .eq a b, _, l, _ => by
      simp only [Fm.holds, Fm.evalL, Tm.val_std, decide_eq_true_eq]
      exact Iff.rfl
  | .lt a b, _, l, _ => by
      simp only [Fm.holds, Fm.evalL, decide_eq_true_eq, Tm.val_std]
      exact std_below _ _
  | .beta c i v, _, l, _ => by
      simp only [Fm.holds, Fm.evalL, decide_eq_true_eq, Tm.val_std]
      exact std_entry _ _ _
  | .not p, h, l, μ => by
      simp only [Fm.holds, Fm.evalL, Fm.holds_std p h l μ, Bool.not_eq_true']
      cases Fm.evalL p l <;> simp
  | .and p q, h, l, μ => by
      simp only [Fm.bounded, Bool.and_eq_true] at h
      simp only [Fm.holds, Fm.evalL, Fm.holds_std p h.1 l μ, Fm.holds_std q h.2 l μ,
        Bool.and_eq_true]
  | .or p q, h, l, μ => by
      simp only [Fm.bounded, Bool.and_eq_true] at h
      simp only [Fm.holds, Fm.evalL, Fm.holds_std p h.1 l μ, Fm.holds_std q h.2 l μ,
        Bool.or_eq_true]
  | .imp p q, h, l, μ => by
      simp only [Fm.bounded, Bool.and_eq_true] at h
      simp only [Fm.holds, Fm.evalL, Fm.holds_std p h.1 l μ, Fm.holds_std q h.2 l μ]
      cases Fm.evalL p l <;> cases Fm.evalL q l <;> simp
  | .iff p q, h, l, μ => by
      simp only [Fm.bounded, Bool.and_eq_true] at h
      simp only [Fm.holds, Fm.evalL, Fm.holds_std p h.1 l μ, Fm.holds_std q h.2 l μ]
      cases Fm.evalL p l <;> cases Fm.evalL q l <;> simp
  | .ball t p, h, l, μ => by
      simp only [Fm.holds, Fm.evalL, bAll_iff, Tm.val_std]
      refine forall_congr' fun x => imp_congr (std_below x _) ?_
      refine (Fm.holds_congr p (fun j _ => ?_) (fun _ _ => rfl)).trans (Fm.holds_std p h (x :: l) μ)
      cases j <;> rfl
  | .bex t p, h, l, μ => by
      simp only [Fm.holds, Fm.evalL, bAny_iff, Tm.val_std]
      refine exists_congr fun x => and_congr (std_below x _) ?_
      refine (Fm.holds_congr p (fun j _ => ?_) (fun _ _ => rfl)).trans (Fm.holds_std p h (x :: l) μ)
      cases j <;> rfl

end OneYBounds.Decide
