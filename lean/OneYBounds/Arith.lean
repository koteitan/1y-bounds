import Z2BM4.Converse.FirstGap

/-!
# A small internal language for second-order arithmetic

Formulas of Goucher's `sig` are intrinsically scoped (variables are positions
in a sort context), which makes them hard to write by hand. This file gives a
language whose variables are de Bruijn indices that are plain natural numbers:

* `Tm`: number terms with variables `var i`, zero, successor, addition,
  multiplication and the pairing `pair i x = (i + x)² + i` of z2_eq_bm4.
* `Fm`: formulas with equality, order, Gödel's beta relation, membership of a
  number in a set variable, the connectives, quantifiers over numbers and over
  sets, and bounded number quantifiers `∀ x < t` and `∃ x < t`. A number
  quantifier binds number variable `0` and shifts the other number variables
  up by one; a set quantifier does the same for the set variables.

`Fm.holds ν μ` is the meaning in a structure under the values `ν` of the number
variables and `μ` of the set variables. `Fm.write` turns a formula into a
formula of `sig`, and `Fm.read` says that the written formula holds exactly
when the formula holds. From this, every formula gives a set by comprehension in
a model of `Z2` (`comprehension`), and satisfies induction (`induction`) and the
least number principle (`least`).

A formula built from parts that take number terms as arguments passes the
arguments under a number quantifier with `Tm.lift`, so no variable is captured.
-/

namespace OneYBounds.Arith

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Item1StructuralExample (SortName)
open Z2BM4.DiagramFormula (N S NT ST)
open Z2BM4.DiagramColumns (Num Real below member)

/-- Push a value as variable `0`; variable `j` becomes `j + 1`. -/
def push {α : Type} (x : α) (ν : Nat → α) : Nat → α
  | 0 => x
  | j + 1 => ν j

@[simp] theorem push_zero {α : Type} (x : α) (ν : Nat → α) : push x ν 0 = x := rfl

@[simp] theorem push_succ {α : Type} (x : α) (ν : Nat → α) (j : Nat) :
    push x ν (j + 1) = ν j := rfl

/-- Number terms. -/
inductive Tm where
  | var (i : Nat)
  | zero
  | succ (a : Tm)
  | add (a b : Tm)
  | mul (a b : Tm)
  | pair (a b : Tm)

/-- Formulas. In `ball t p` and `bex t p` the bound `t` is outside the binder. -/
inductive Fm where
  | tt
  | ff
  | eq (a b : Tm)
  | lt (a b : Tm)
  | beta (c i v : Tm)
  | mem (a : Tm) (X : Nat)
  | not (p : Fm)
  | and (p q : Fm)
  | or (p q : Fm)
  | imp (p q : Fm)
  | iff (p q : Fm)
  | all (p : Fm)
  | ex (p : Fm)
  | allS (p : Fm)
  | exS (p : Fm)
  | ball (t : Tm) (p : Fm)
  | bex (t : Tm) (p : Fm)

/-- Shift the number variables of a term up by one. -/
def Tm.lift : Tm → Tm
  | .var i => .var (i + 1)
  | .zero => .zero
  | .succ a => .succ a.lift
  | .add a b => .add a.lift b.lift
  | .mul a b => .mul a.lift b.lift
  | .pair a b => .pair a.lift b.lift

/-- The numeral `n`. -/
def Tm.num : Nat → Tm
  | 0 => .zero
  | n + 1 => .succ (Tm.num n)

@[simp] theorem Tm.lift_num : (n : Nat) → (Tm.num n).lift = Tm.num n
  | 0 => rfl
  | n + 1 => by simp only [Tm.num, Tm.lift, Tm.lift_num n]

/-! ## Meaning in a structure -/

section Semantics

variable {M : Structure.{0,0,0,0} sig}

/-- The value of a term. -/
def Tm.val (ν : Nat → Num M) : Tm → Num M
  | .var i => ν i
  | .zero => Z2BM4.DiagramColumns.zero M
  | .succ a => Z2BM4.DiagramColumns.succ (a.val ν)
  | .add a b => M.funcInterp Func.add (.cons (a.val ν) (.cons (b.val ν) .nil))
  | .mul a b => M.funcInterp Func.mul (.cons (a.val ν) (.cons (b.val ν) .nil))
  | .pair a b => Z2BM4.DiagramColumns.pair (a.val ν) (b.val ν)

@[simp] theorem Tm.val_lift (x : Num M) (ν : Nat → Num M) :
    (a : Tm) → a.lift.val (push x ν) = a.val ν
  | .var _ => rfl
  | .zero => rfl
  | .succ a => by simp only [Tm.lift, Tm.val, a.val_lift]
  | .add a b => by simp only [Tm.lift, Tm.val, a.val_lift, b.val_lift]
  | .mul a b => by simp only [Tm.lift, Tm.val, a.val_lift, b.val_lift]
  | .pair a b => by simp only [Tm.lift, Tm.val, a.val_lift, b.val_lift]

/-- The meaning of a formula. -/
def Fm.holds (ν : Nat → Num M) (μ : Nat → Real M) : Fm → Prop
  | .tt => True
  | .ff => False
  | .eq a b => a.val ν = b.val ν
  | .lt a b => below (a.val ν) (b.val ν)
  | .beta c i v => Z2BM4.DiagramFormula.EntryValue (c.val ν) (i.val ν) (v.val ν)
  | .mem a X => member (a.val ν) (μ X)
  | .not p => ¬ p.holds ν μ
  | .and p q => p.holds ν μ ∧ q.holds ν μ
  | .or p q => p.holds ν μ ∨ q.holds ν μ
  | .imp p q => p.holds ν μ → q.holds ν μ
  | .iff p q => (p.holds ν μ ↔ q.holds ν μ)
  | .all p => ∀ x, p.holds (push x ν) μ
  | .ex p => ∃ x, p.holds (push x ν) μ
  | .allS p => ∀ A, p.holds ν (push A μ)
  | .exS p => ∃ A, p.holds ν (push A μ)
  | .ball t p => ∀ x, below x (t.val ν) → p.holds (push x ν) μ
  | .bex t p => ∃ x, below x (t.val ν) ∧ p.holds (push x ν) μ

theorem lt_maxL {j a b : Nat} (h : j < a) : j < max a b :=
  Nat.lt_of_lt_of_le h (Nat.le_max_left a b)

theorem lt_maxR {j a b : Nat} (h : j < b) : j < max a b :=
  Nat.lt_of_lt_of_le h (Nat.le_max_right a b)

/-- A bound on the free number variables of a term. -/
def Tm.nv : Tm → Nat
  | .var i => i + 1
  | .zero => 0
  | .succ a => a.nv
  | .add a b | .mul a b | .pair a b => max a.nv b.nv

/-- A bound on the free number variables of a formula. -/
def Fm.nv : Fm → Nat
  | .tt | .ff => 0
  | .eq a b | .lt a b => max a.nv b.nv
  | .beta c i v => max c.nv (max i.nv v.nv)
  | .mem a _ => a.nv
  | .not p => p.nv
  | .and p q | .or p q | .imp p q | .iff p q => max p.nv q.nv
  | .all p | .ex p => p.nv - 1
  | .allS p | .exS p => p.nv
  | .ball t p | .bex t p => max t.nv (p.nv - 1)

/-- A bound on the free set variables of a formula. -/
def Fm.sv : Fm → Nat
  | .tt | .ff | .eq _ _ | .lt _ _ | .beta _ _ _ => 0
  | .mem _ X => X + 1
  | .not p => p.sv
  | .and p q | .or p q | .imp p q | .iff p q => max p.sv q.sv
  | .all p | .ex p | .ball _ p | .bex _ p => p.sv
  | .allS p | .exS p => p.sv - 1

theorem Tm.val_congr {ν ν' : Nat → Num M} :
    (a : Tm) → (∀ j, j < a.nv → ν j = ν' j) → a.val ν = a.val ν'
  | .var i, h => h i (Nat.lt_succ_self i)
  | .zero, _ => rfl
  | .succ a, h => congrArg Z2BM4.DiagramColumns.succ (a.val_congr h)
  | .add a b, h => by
      have ha := a.val_congr fun j hj => h j (lt_maxL hj)
      have hb := b.val_congr fun j hj => h j (lt_maxR hj)
      simp only [Tm.val, ha, hb]
  | .mul a b, h => by
      have ha := a.val_congr fun j hj => h j (lt_maxL hj)
      have hb := b.val_congr fun j hj => h j (lt_maxR hj)
      simp only [Tm.val, ha, hb]
  | .pair a b, h => by
      have ha := a.val_congr fun j hj => h j (lt_maxL hj)
      have hb := b.val_congr fun j hj => h j (lt_maxR hj)
      simp only [Tm.val, ha, hb]

theorem push_congr {α : Type} {ν ν' : Nat → α} {n : Nat} (h : ∀ j, j < n - 1 → ν j = ν' j)
    (x : α) : ∀ j, j < n → push x ν j = push x ν' j
  | 0, _ => rfl
  | j + 1, hj => h j (by omega)

/-- The meaning depends only on the free variables. -/
theorem Fm.holds_congr :
    (p : Fm) → {ν ν' : Nat → Num M} → {μ μ' : Nat → Real M} →
    (∀ j, j < p.nv → ν j = ν' j) → (∀ X, X < p.sv → μ X = μ' X) →
    (p.holds ν μ ↔ p.holds ν' μ')
  | .tt, _, _, _, _, _, _ => Iff.rfl
  | .ff, _, _, _, _, _, _ => Iff.rfl
  | .eq a b, _, _, _, _, h, _ => by
      simp only [Fm.holds, a.val_congr fun j hj => h j (lt_maxL hj),
        b.val_congr fun j hj => h j (lt_maxR hj)]
  | .lt a b, _, _, _, _, h, _ => by
      simp only [Fm.holds, a.val_congr fun j hj => h j (lt_maxL hj),
        b.val_congr fun j hj => h j (lt_maxR hj)]
  | .beta c i v, _, _, _, _, h, _ => by
      simp only [Fm.holds, c.val_congr fun j hj => h j (lt_maxL hj),
        i.val_congr fun j hj => h j (lt_maxR (lt_maxL hj)),
        v.val_congr fun j hj => h j (lt_maxR (lt_maxR hj))]
  | .mem a X, _, _, _, _, h, h' => by
      simp only [Fm.holds, a.val_congr h, h' X (Nat.lt_succ_self X)]
  | .not p, _, _, _, _, h, h' => not_congr (p.holds_congr h h')
  | .and p q, _, _, _, _, h, h' =>
      and_congr (p.holds_congr (fun j hj => h j (lt_maxL hj)) (fun X hX => h' X (lt_maxL hX)))
        (q.holds_congr (fun j hj => h j (lt_maxR hj)) (fun X hX => h' X (lt_maxR hX)))
  | .or p q, _, _, _, _, h, h' =>
      or_congr (p.holds_congr (fun j hj => h j (lt_maxL hj)) (fun X hX => h' X (lt_maxL hX)))
        (q.holds_congr (fun j hj => h j (lt_maxR hj)) (fun X hX => h' X (lt_maxR hX)))
  | .imp p q, _, _, _, _, h, h' =>
      imp_congr (p.holds_congr (fun j hj => h j (lt_maxL hj)) (fun X hX => h' X (lt_maxL hX)))
        (q.holds_congr (fun j hj => h j (lt_maxR hj)) (fun X hX => h' X (lt_maxR hX)))
  | .iff p q, _, _, _, _, h, h' =>
      iff_congr (p.holds_congr (fun j hj => h j (lt_maxL hj)) (fun X hX => h' X (lt_maxL hX)))
        (q.holds_congr (fun j hj => h j (lt_maxR hj)) (fun X hX => h' X (lt_maxR hX)))
  | .all p, _, _, _, _, h, h' =>
      forall_congr' fun x => p.holds_congr (push_congr h x) h'
  | .ex p, _, _, _, _, h, h' =>
      exists_congr fun x => p.holds_congr (push_congr h x) h'
  | .allS p, _, _, _, _, h, h' =>
      forall_congr' fun A => p.holds_congr h (push_congr h' A)
  | .exS p, _, _, _, _, h, h' =>
      exists_congr fun A => p.holds_congr h (push_congr h' A)
  | .ball t p, _, _, _, _, h, h' => by
      simp only [Fm.holds, t.val_congr fun j hj => h j (lt_maxL hj)]
      exact forall_congr' fun x => imp_congr Iff.rfl
        (p.holds_congr (push_congr (fun j hj => h j (lt_maxR hj)) x) h')
  | .bex t p, _, _, _, _, h, h' => by
      simp only [Fm.holds, t.val_congr fun j hj => h j (lt_maxL hj)]
      exact exists_congr fun x => and_congr Iff.rfl
        (p.holds_congr (push_congr (fun j hj => h j (lt_maxR hj)) x) h')

end Semantics

/-! ## Writing as formulas of `sig` -/

section Syntax

/-- The term of `sig` of a term, for given terms of the variables. -/
def Tm.write {B F : SortContext sig} (ν : Nat → NT B F) : Tm → NT B F
  | .var i => ν i
  | .zero => Term.app (σ := sig) Func.zero .nil
  | .succ a => Term.app (σ := sig) Func.succ (.cons (a.write ν) .nil)
  | .add a b => Term.app (σ := sig) Func.add (.cons (a.write ν) (.cons (b.write ν) .nil))
  | .mul a b => Term.app (σ := sig) Func.mul (.cons (a.write ν) (.cons (b.write ν) .nil))
  | .pair a b => Z2BM4.DiagramColumns.pairAt (a.write ν) (b.write ν)

/-- Bind number variable `0` to the new bound variable. -/
def bindN {B F : SortContext sig} (ν : Nat → NT B F) : Nat → NT (N :: B) F
  | 0 => .bvar .here
  | j + 1 => (ν j).weakenBound N

/-- Bind set variable `0` to the new bound variable. -/
def bindS {B F : SortContext sig} (μ : Nat → ST B F) : Nat → ST (S :: B) F
  | 0 => .bvar .here
  | X + 1 => (μ X).weakenBound S

/-- The formula of `sig` of a formula. -/
def Fm.write : {B F : SortContext sig} → (Nat → NT B F) → (Nat → ST B F) → Fm →
    Formula sig B F
  | _, _, _, _, .tt => .truth
  | _, _, _, _, .ff => .falsum
  | _, _, ν, _, .eq a b => .equal (a.write ν) (b.write ν)
  | _, _, ν, _, .lt a b => Z2BM4.DiagramColumns.belowAt (a.write ν) (b.write ν)
  | _, _, ν, _, .beta c i v => Z2BM4.DiagramFormula.entry (c.write ν) (i.write ν) (v.write ν)
  | _, _, ν, μ, .mem a X => .rel () (.cons (a.write ν) (.cons (μ X) .nil))
  | _, _, ν, μ, .not p => .neg (p.write ν μ)
  | _, _, ν, μ, .and p q => .conj (p.write ν μ) (q.write ν μ)
  | _, _, ν, μ, .or p q => .disj (p.write ν μ) (q.write ν μ)
  | _, _, ν, μ, .imp p q => .imp (p.write ν μ) (q.write ν μ)
  | _, _, ν, μ, .iff p q => .iff (p.write ν μ) (q.write ν μ)
  | _, _, ν, μ, .all p => .forallE N (p.write (bindN ν) (fun X => (μ X).weakenBound N))
  | _, _, ν, μ, .ex p => .existsE N (p.write (bindN ν) (fun X => (μ X).weakenBound N))
  | _, _, ν, μ, .allS p => .forallE S (p.write (fun j => (ν j).weakenBound S) (bindS μ))
  | _, _, ν, μ, .exS p => .existsE S (p.write (fun j => (ν j).weakenBound S) (bindS μ))
  | _, _, ν, μ, .ball t p => .forallE N (.imp
      (Z2BM4.DiagramColumns.belowAt (.bvar .here) ((t.write ν).weakenBound N))
      (p.write (bindN ν) (fun X => (μ X).weakenBound N)))
  | _, _, ν, μ, .bex t p => .existsE N (.conj
      (Z2BM4.DiagramColumns.belowAt (.bvar .here) ((t.write ν).weakenBound N))
      (p.write (bindN ν) (fun X => (μ X).weakenBound N)))

variable {M : Structure.{0,0,0,0} sig}

theorem Tm.read {B F : SortContext sig} (η : Env M B F) (ν : Nat → NT B F) :
    (a : Tm) → (a.write ν).eval η = a.val (fun i => (ν i).eval η)
  | .var _ => rfl
  | .zero => rfl
  | .succ a => congrArg Z2BM4.DiagramColumns.succ (a.read η ν)
  | .add a b => by
      show M.funcInterp Func.add (.cons ((a.write ν).eval η) (.cons ((b.write ν).eval η) .nil)) = _
      rw [a.read η ν, b.read η ν]; rfl
  | .mul a b => by
      show M.funcInterp Func.mul (.cons ((a.write ν).eval η) (.cons ((b.write ν).eval η) .nil)) = _
      rw [a.read η ν, b.read η ν]; rfl
  | .pair a b =>
      (congrArg (Z2BM4.DiagramColumns.pair · _) (a.read η ν)).trans
        (congrArg (Z2BM4.DiagramColumns.pair _) (b.read η ν))

theorem bindN_eval {B F : SortContext sig} (η : Env M B F) (ν : Nat → NT B F) (x : Num M) :
    (fun j => (bindN ν j).eval (η.pushBound x)) = push x (fun j => (ν j).eval η) := by
  funext j
  cases j with
  | zero => rfl
  | succ j => exact Term.eval_weakenBound η x (ν j)

theorem bindS_eval {B F : SortContext sig} (η : Env M B F) (μ : Nat → ST B F) (A : Real M) :
    (fun X => (bindS μ X).eval (η.pushBound A)) = push A (fun X => (μ X).eval η) := by
  funext X
  cases X with
  | zero => rfl
  | succ X => exact Term.eval_weakenBound η A (μ X)

theorem weaken_eval {B F : SortContext sig} {s : SortName} (η : Env M B F)
    {t : SortName} (ν : Nat → Term sig B F t) (x : M.Carrier s) :
    (fun j => ((ν j).weakenBound s).eval (η.pushBound x)) = fun j => (ν j).eval η :=
  funext fun j => Term.eval_weakenBound η x (ν j)

theorem bound_read {B F : SortContext sig} (η : Env M B F) (ν : Nat → NT B F) (t : Tm)
    (x : Num M) :
    (Z2BM4.DiagramColumns.belowAt (.bvar .here) ((t.write ν).weakenBound N)).satisfies
      (η.pushBound x) ↔ below x (t.val fun i => (ν i).eval η) := by
  rw [Z2BM4.DiagramColumns.below_read, Term.eval_weakenBound, t.read η ν]; rfl

/-- A written formula holds exactly when the formula holds. -/
theorem Fm.read : (p : Fm) → {B F : SortContext sig} → (η : Env M B F) →
    (ν : Nat → NT B F) → (μ : Nat → ST B F) →
    ((p.write ν μ).satisfies η ↔ p.holds (fun i => (ν i).eval η) (fun X => (μ X).eval η))
  | .tt, _, _, _, _, _ => Iff.rfl
  | .ff, _, _, _, _, _ => Iff.rfl
  | .eq a b, _, _, η, ν, _ => by
      show (a.write ν).eval η = (b.write ν).eval η ↔ _
      rw [a.read η ν, b.read η ν]; rfl
  | .lt a b, _, _, η, ν, _ => by
      rw [Fm.write, Z2BM4.DiagramColumns.below_read, a.read η ν, b.read η ν]; rfl
  | .beta c i v, _, _, η, ν, _ => by
      rw [Fm.write, Z2BM4.DiagramFormula.entry_read, c.read η ν, i.read η ν, v.read η ν]; rfl
  | .mem a X, _, _, η, ν, μ => by
      show M.relInterp () (.cons ((a.write ν).eval η) (.cons ((μ X).eval η) .nil)) ↔ _
      rw [a.read η ν]; rfl
  | .not p, _, _, η, ν, μ => not_congr (p.read η ν μ)
  | .and p q, _, _, η, ν, μ => and_congr (p.read η ν μ) (q.read η ν μ)
  | .or p q, _, _, η, ν, μ => or_congr (p.read η ν μ) (q.read η ν μ)
  | .imp p q, _, _, η, ν, μ => imp_congr (p.read η ν μ) (q.read η ν μ)
  | .iff p q, _, _, η, ν, μ => iff_congr (p.read η ν μ) (q.read η ν μ)
  | .all p, _, _, η, ν, μ => forall_congr' fun x => by
      rw [p.read, bindN_eval, weaken_eval]
  | .ex p, _, _, η, ν, μ => exists_congr fun x => by
      rw [p.read, bindN_eval, weaken_eval]
  | .allS p, _, _, η, ν, μ => forall_congr' fun A => by
      rw [p.read, bindS_eval, weaken_eval]
  | .exS p, _, _, η, ν, μ => exists_congr fun A => by
      rw [p.read, bindS_eval, weaken_eval]
  | .ball t p, _, _, η, ν, μ => forall_congr' fun x =>
      imp_congr (bound_read η ν t x) (by rw [p.read, bindN_eval, weaken_eval])
  | .bex t p, _, _, η, ν, μ => exists_congr fun x =>
      and_congr (bound_read η ν t x) (by rw [p.read, bindN_eval, weaken_eval])

end Syntax

/-! ## Quoting an environment as free variables -/

section Quote

variable {M : Structure.{0,0,0,0} sig}

/-- The `j`-th of `V` leading variables of sort `s`. -/
def pos (s : SortName) : (V : Nat) → (L : SortContext sig) → (j : Nat) → j < V →
    Variable (List.replicate V s ++ L) s
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, 0, _ => .here
  | V + 1, L, j + 1, h => .there (pos s V L j (Nat.lt_of_succ_lt_succ h))

/-- A variable of `L` after `V` leading variables of sort `s`. -/
def skip (s : SortName) : (V : Nat) → {L : SortContext sig} → {t : SortName} →
    Variable L t → Variable (List.replicate V s ++ L) t
  | 0, _, _, v => v
  | V + 1, _, _, v => .there (skip s V v)

/-- Push the values `vals 0, …, vals (V-1)` as leading free variables. -/
def envR (s : SortName) : (V : Nat) → {L : SortContext sig} → (Nat → M.Carrier s) →
    Env M [] L → Env M [] (List.replicate V s ++ L)
  | 0, _, _, η => η
  | V + 1, _, vals, η => (envR s V (fun j => vals (j + 1)) η).pushFree (vals 0)

theorem envR_pos (s : SortName) : (V : Nat) → {L : SortContext sig} →
    (vals : Nat → M.Carrier s) → (η : Env M [] L) → (j : Nat) → (h : j < V) →
    (envR s V vals η).freeVal (pos s V L j h) = vals j
  | 0, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, _, _, 0, _ => rfl
  | V + 1, _, vals, η, j + 1, _ => envR_pos s V (fun j => vals (j + 1)) η j _

theorem envR_skip (s : SortName) : (V : Nat) → {L : SortContext sig} →
    (vals : Nat → M.Carrier s) → (η : Env M [] L) → {t : SortName} → (v : Variable L t) →
    (envR s V vals η).freeVal (skip s V v) = η.freeVal v
  | 0, _, _, _, _, _ => rfl
  | V + 1, _, vals, η, _, v => envR_skip s V (fun j => vals (j + 1)) η v

/-- The context of `V` number variables and `W` set variables. -/
abbrev ctx (V W : Nat) : SortContext sig := List.replicate V N ++ (List.replicate W S ++ [])

/-- The environment of given values. -/
def quoteEnv (V W : Nat) (ν : Nat → Num M) (μ : Nat → Real M) : Env M [] (ctx V W) :=
  envR N V ν (envR S W μ Env.empty)

/-- The terms of the number variables; variables from `V` on are read as zero. -/
def numT (V W : Nat) (j : Nat) : NT [] (ctx V W) :=
  if h : j < V then .fvar (pos N V _ j h) else Term.app (σ := sig) Func.zero .nil

/-- The terms of the set variables; variables from `W+1` on are read as the first. -/
def setT (V W : Nat) (X : Nat) : ST [] (ctx V (W + 1)) :=
  if h : X < W + 1 then .fvar (skip N V (pos S (W + 1) [] X h))
  else .fvar (skip N V (pos S (W + 1) [] 0 (Nat.succ_pos W)))

theorem numT_eval (V W : Nat) (ν : Nat → Num M) (μ : Nat → Real M) (j : Nat) (h : j < V) :
    (numT V W j).eval (quoteEnv V W ν μ) = ν j := by
  unfold numT
  rw [dif_pos h]
  exact envR_pos N V ν _ j h

theorem setT_eval (V W : Nat) (ν : Nat → Num M) (μ : Nat → Real M) (X : Nat) (h : X < W + 1) :
    (setT V W X).eval (quoteEnv V (W + 1) ν μ) = μ X := by
  unfold setT
  rw [dif_pos h]
  show (quoteEnv V (W + 1) ν μ).freeVal _ = _
  unfold quoteEnv
  rw [envR_skip]
  exact envR_pos S (W + 1) μ _ X h

/-- The terms with number variable `0` as the new first free variable. -/
def openN (V W : Nat) : Nat → NT [] (N :: ctx V (W + 1))
  | 0 => .fvar .here
  | j + 1 => (numT V (W + 1) j).weakenFree N

/-- The formula with number variable `0` as the new first free variable. -/
def openF (p : Fm) : OpenFormula sig (N :: ctx p.nv (p.sv + 1)) :=
  p.write (openN p.nv p.sv) (fun X => (setT p.nv p.sv X).weakenFree N)

theorem openF_read (p : Fm) (ν : Nat → Num M) (μ : Nat → Real M) (x : Num M) :
    (openF p).satisfies ((quoteEnv p.nv (p.sv + 1) ν μ).pushFree x) ↔
      p.holds (push x ν) μ := by
  unfold openF
  rw [Fm.read]
  apply p.holds_congr
  · intro j hj
    cases j with
    | zero => rfl
    | succ j =>
      show ((numT _ _ j).weakenFree N).eval _ = ν j
      rw [Term.eval_weakenFree]; exact numT_eval _ _ ν μ j (by omega)
  · intro X hX
    rw [Term.eval_weakenFree]; exact setT_eval _ _ ν μ X (Nat.lt_succ_of_lt hX)

end Quote

/-! ## Comprehension, induction and least numbers in models of `Z2` -/

section Models

variable {M : Structure.{0,0,0,0} sig} (hM : Theory.Models M Z2)
include hM

/-- Every formula defines a set of values of its number variable `0`. -/
theorem comprehension (p : Fm) (ν : Nat → Num M) (μ : Nat → Real M) :
    ∃ X : Real M, ∀ x, member x X ↔ p.holds (push x ν) μ := by
  obtain ⟨X, hX⟩ := Z2BM4.DiagramColumns.comprehension_read (openF p)
    (hM _ (.comprehension _)) (quoteEnv p.nv (p.sv + 1) ν μ)
  exact ⟨X, fun x => (hX x).trans (openF_read p ν μ x)⟩

/-- Comprehension for a predicate given by a formula. -/
theorem setOf (p : Fm) (ν : Nat → Num M) (μ : Nat → Real M) (Q : Num M → Prop)
    (spec : ∀ x, p.holds (push x ν) μ ↔ Q x) : ∃ X : Real M, ∀ x, member x X ↔ Q x := by
  obtain ⟨X, hX⟩ := comprehension hM p ν μ
  exact ⟨X, fun x => (hX x).trans (spec x)⟩

/-- Induction for a predicate given by a formula. -/
theorem induction (p : Fm) (ν : Nat → Num M) (μ : Nat → Real M) (Q : Num M → Prop)
    (spec : ∀ x, p.holds (push x ν) μ ↔ Q x) (base : Q (Z2BM4.DiagramColumns.zero M))
    (step : ∀ x, Q x → Q (Z2BM4.DiagramColumns.succ x)) : ∀ x, Q x := by
  obtain ⟨X, hX⟩ := setOf hM p ν μ Q spec
  have ind : ∀ Y : Real M, (member (Z2BM4.DiagramColumns.zero M) Y ∧
      ∀ j, member j Y → member (Z2BM4.DiagramColumns.succ j) Y) → ∀ j, member j Y :=
    hM _ .induction
  exact fun x =>
    (hX x).mp (ind X ⟨(hX _).mpr base, fun j hj => (hX _).mpr (step j ((hX _).mp hj))⟩ x)

/-- The least number principle for a predicate given by a formula. -/
theorem least (p : Fm) (ν : Nat → Num M) (μ : Nat → Real M) (Q : Num M → Prop)
    (spec : ∀ x, p.holds (push x ν) μ ↔ Q x) (inh : ∃ x, Q x) :
    ∃ x, Q x ∧ ∀ y, below y x → ¬ Q y := by
  obtain ⟨X, hX⟩ := setOf hM p ν μ Q spec
  obtain ⟨x, hx, hl⟩ := Z2BM4.FirstGap.leastNumber hM X
    (let ⟨x, hx⟩ := inh; ⟨x, (hX x).mpr hx⟩)
  exact ⟨x, (hX x).mp hx, fun y hy hQ => hl y hy ((hX y).mpr hQ)⟩

end Models

end OneYBounds.Arith
