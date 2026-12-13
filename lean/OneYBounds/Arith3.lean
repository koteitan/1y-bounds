import OneYBounds.Arith
import OneYBounds.Reduct

/-!
# A small internal language for third-order arithmetic

The language of `Arith` with classes added:

* `Fm3.base p` is a formula `p` of `Arith.Fm`, read in the reduct with the
  current number and set variables;
* `Fm3.memC X K` says that set variable `X` belongs to class variable `K`;
* the connectives, and quantifiers over numbers, sets and classes. A quantifier
  binds variable `0` of its sort and shifts the other variables of that sort up
  by one.

`Fm3.holds ν μ ρ` is the meaning in a structure of `sig₃` under the values `ν`,
`μ`, `ρ` of the number, set and class variables. `Fm3.write` turns a formula
into one of `sig₃`, and `Fm3.read` says that the written formula holds exactly
when the formula holds. A formula without class quantifiers (`Fm3.CF`) is
written as a class-free formula, and one of the form `∀K₁ … ∀Kₙ p` with `p`
class-free (`Fm3.Pi1`) as a Π²₁ formula. In a model of `theory₃ 1` such formulas
therefore give sets (`setOf`) and classes (`classOf`) by comprehension.
-/

namespace OneYBounds.Arith3

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open Item1SchemaChallenge (sig Z2)
open L3
open Arith (Tm Fm push push_zero push_succ lt_maxL lt_maxR push_congr)

/-! ## Formulas -/

/-- Formulas of third-order arithmetic. -/
inductive Fm3 where
  | base (p : Fm)
  | memC (X K : Nat)
  | not (p : Fm3)
  | and (p q : Fm3)
  | or (p q : Fm3)
  | imp (p q : Fm3)
  | iff (p q : Fm3)
  | all (p : Fm3)
  | ex (p : Fm3)
  | allS (p : Fm3)
  | exS (p : Fm3)
  | allC (p : Fm3)
  | exC (p : Fm3)

/-- No class quantifier occurs. -/
def Fm3.CF : Fm3 → Prop
  | .base _ | .memC _ _ => True
  | .not p => p.CF
  | .and p q | .or p q | .imp p q | .iff p q => p.CF ∧ q.CF
  | .all p | .ex p | .allS p | .exS p => p.CF
  | .allC _ | .exC _ => False

/-- Universal class quantifiers in front of a class-free formula. -/
inductive Fm3.Pi1 : Fm3 → Prop where
  | matrix {p : Fm3} : p.CF → Fm3.Pi1 p
  | allC {p : Fm3} : Fm3.Pi1 p → Fm3.Pi1 (.allC p)

/-! ## Meaning in a structure -/

section Semantics

variable {M : Structure.{0,0,0,0} sig₃}

/-- Numbers and sets are those of the reduct, so that lemmas about models of `Z2`
match them without unfolding the reduct. -/
abbrev Num (M : Structure.{0,0,0,0} sig₃) := Z2BM4.DiagramColumns.Num (Reduct.reduct M)
abbrev Real (M : Structure.{0,0,0,0} sig₃) := Z2BM4.DiagramColumns.Real (Reduct.reduct M)
abbrev Cls (M : Structure.{0,0,0,0} sig₃) := M.Carrier Sort3.cls

/-- Membership of a set in a class. -/
def inCls (X : Real M) (K : Cls M) : Prop := M.relInterp Rel3.memSC (.cons X (.cons K .nil))

/-- The meaning of a formula. -/
def Fm3.holds (ν : Nat → Num M) (μ : Nat → Real M) (ρ : Nat → Cls M) : Fm3 → Prop
  | .base p => p.holds (M := Reduct.reduct M) ν μ
  | .memC X K => inCls (μ X) (ρ K)
  | .not p => ¬ p.holds ν μ ρ
  | .and p q => p.holds ν μ ρ ∧ q.holds ν μ ρ
  | .or p q => p.holds ν μ ρ ∨ q.holds ν μ ρ
  | .imp p q => p.holds ν μ ρ → q.holds ν μ ρ
  | .iff p q => (p.holds ν μ ρ ↔ q.holds ν μ ρ)
  | .all p => ∀ x, p.holds (push x ν) μ ρ
  | .ex p => ∃ x, p.holds (push x ν) μ ρ
  | .allS p => ∀ A, p.holds ν (push A μ) ρ
  | .exS p => ∃ A, p.holds ν (push A μ) ρ
  | .allC p => ∀ K, p.holds ν μ (push K ρ)
  | .exC p => ∃ K, p.holds ν μ (push K ρ)

/-- A bound on the free number variables. -/
def Fm3.nv : Fm3 → Nat
  | .base p => p.nv
  | .memC _ _ => 0
  | .not p => p.nv
  | .and p q | .or p q | .imp p q | .iff p q => max p.nv q.nv
  | .all p | .ex p => p.nv - 1
  | .allS p | .exS p | .allC p | .exC p => p.nv

/-- A bound on the free set variables. -/
def Fm3.sv : Fm3 → Nat
  | .base p => p.sv
  | .memC X _ => X + 1
  | .not p => p.sv
  | .and p q | .or p q | .imp p q | .iff p q => max p.sv q.sv
  | .allS p | .exS p => p.sv - 1
  | .all p | .ex p | .allC p | .exC p => p.sv

/-- A bound on the free class variables. -/
def Fm3.cv : Fm3 → Nat
  | .base _ => 0
  | .memC _ K => K + 1
  | .not p => p.cv
  | .and p q | .or p q | .imp p q | .iff p q => max p.cv q.cv
  | .allC p | .exC p => p.cv - 1
  | .all p | .ex p | .allS p | .exS p => p.cv

/-- The meaning depends only on the free variables. -/
theorem Fm3.holds_congr :
    (p : Fm3) → {ν ν' : Nat → Num M} → {μ μ' : Nat → Real M} → {ρ ρ' : Nat → Cls M} →
    (∀ j, j < p.nv → ν j = ν' j) → (∀ X, X < p.sv → μ X = μ' X) →
    (∀ K, K < p.cv → ρ K = ρ' K) → (p.holds ν μ ρ ↔ p.holds ν' μ' ρ')
  | .base p, _, _, _, _, _, _, h, h', _ => p.holds_congr (M := Reduct.reduct M) h h'
  | .memC X K, _, _, _, _, _, _, _, h', h'' => by
      simp only [Fm3.holds, h' X (Nat.lt_succ_self X), h'' K (Nat.lt_succ_self K)]
  | .not p, _, _, _, _, _, _, h, h', h'' => not_congr (p.holds_congr h h' h'')
  | .and p q, _, _, _, _, _, _, h, h', h'' =>
      and_congr (p.holds_congr (fun j hj => h j (lt_maxL hj)) (fun X hX => h' X (lt_maxL hX))
          (fun K hK => h'' K (lt_maxL hK)))
        (q.holds_congr (fun j hj => h j (lt_maxR hj)) (fun X hX => h' X (lt_maxR hX))
          (fun K hK => h'' K (lt_maxR hK)))
  | .or p q, _, _, _, _, _, _, h, h', h'' =>
      or_congr (p.holds_congr (fun j hj => h j (lt_maxL hj)) (fun X hX => h' X (lt_maxL hX))
          (fun K hK => h'' K (lt_maxL hK)))
        (q.holds_congr (fun j hj => h j (lt_maxR hj)) (fun X hX => h' X (lt_maxR hX))
          (fun K hK => h'' K (lt_maxR hK)))
  | .imp p q, _, _, _, _, _, _, h, h', h'' =>
      imp_congr (p.holds_congr (fun j hj => h j (lt_maxL hj)) (fun X hX => h' X (lt_maxL hX))
          (fun K hK => h'' K (lt_maxL hK)))
        (q.holds_congr (fun j hj => h j (lt_maxR hj)) (fun X hX => h' X (lt_maxR hX))
          (fun K hK => h'' K (lt_maxR hK)))
  | .iff p q, _, _, _, _, _, _, h, h', h'' =>
      iff_congr (p.holds_congr (fun j hj => h j (lt_maxL hj)) (fun X hX => h' X (lt_maxL hX))
          (fun K hK => h'' K (lt_maxL hK)))
        (q.holds_congr (fun j hj => h j (lt_maxR hj)) (fun X hX => h' X (lt_maxR hX))
          (fun K hK => h'' K (lt_maxR hK)))
  | .all p, _, _, _, _, _, _, h, h', h'' =>
      forall_congr' fun x => p.holds_congr (push_congr h x) h' h''
  | .ex p, _, _, _, _, _, _, h, h', h'' =>
      exists_congr fun x => p.holds_congr (push_congr h x) h' h''
  | .allS p, _, _, _, _, _, _, h, h', h'' =>
      forall_congr' fun A => p.holds_congr h (push_congr h' A) h''
  | .exS p, _, _, _, _, _, _, h, h', h'' =>
      exists_congr fun A => p.holds_congr h (push_congr h' A) h''
  | .allC p, _, _, _, _, _, _, h, h', h'' =>
      forall_congr' fun K => p.holds_congr h h' (push_congr h'' K)
  | .exC p, _, _, _, _, _, _, h, h', h'' =>
      exists_congr fun K => p.holds_congr h h' (push_congr h'' K)

end Semantics

/-! ## Renaming variables -/

section Rename

/-- A renaming under a binder: variable `0` stays, the others move with `f`. -/
def up (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => f j + 1

theorem push_up {α : Type} (x : α) (ν : Nat → α) (f : Nat → Nat) :
    (fun j => push x ν (up f j)) = push x (fun j => ν (f j)) := by
  funext j; cases j <;> rfl

/-- Rename the number variables of a term. -/
def rnT (f : Nat → Nat) : Tm → Tm
  | .var i => .var (f i)
  | .zero => .zero
  | .succ a => .succ (rnT f a)
  | .add a b => .add (rnT f a) (rnT f b)
  | .mul a b => .mul (rnT f a) (rnT f b)
  | .pair a b => .pair (rnT f a) (rnT f b)

/-- Rename the number and set variables of a formula of `Arith`. -/
def rnF (fn fs : Nat → Nat) : Fm → Fm
  | .tt => .tt
  | .ff => .ff
  | .eq a b => .eq (rnT fn a) (rnT fn b)
  | .lt a b => .lt (rnT fn a) (rnT fn b)
  | .beta c i v => .beta (rnT fn c) (rnT fn i) (rnT fn v)
  | .mem a X => .mem (rnT fn a) (fs X)
  | .not p => .not (rnF fn fs p)
  | .and p q => .and (rnF fn fs p) (rnF fn fs q)
  | .or p q => .or (rnF fn fs p) (rnF fn fs q)
  | .imp p q => .imp (rnF fn fs p) (rnF fn fs q)
  | .iff p q => .iff (rnF fn fs p) (rnF fn fs q)
  | .all p => .all (rnF (up fn) fs p)
  | .ex p => .ex (rnF (up fn) fs p)
  | .allS p => .allS (rnF fn (up fs) p)
  | .exS p => .exS (rnF fn (up fs) p)
  | .ball t p => .ball (rnT fn t) (rnF (up fn) fs p)
  | .bex t p => .bex (rnT fn t) (rnF (up fn) fs p)

/-- Rename the number, set and class variables of a formula. -/
def Fm3.rn (fn fs fc : Nat → Nat) : Fm3 → Fm3
  | .base p => .base (rnF fn fs p)
  | .memC X K => .memC (fs X) (fc K)
  | .not p => .not (p.rn fn fs fc)
  | .and p q => .and (p.rn fn fs fc) (q.rn fn fs fc)
  | .or p q => .or (p.rn fn fs fc) (q.rn fn fs fc)
  | .imp p q => .imp (p.rn fn fs fc) (q.rn fn fs fc)
  | .iff p q => .iff (p.rn fn fs fc) (q.rn fn fs fc)
  | .all p => .all (p.rn (up fn) fs fc)
  | .ex p => .ex (p.rn (up fn) fs fc)
  | .allS p => .allS (p.rn fn (up fs) fc)
  | .exS p => .exS (p.rn fn (up fs) fc)
  | .allC p => .allC (p.rn fn fs (up fc))
  | .exC p => .exC (p.rn fn fs (up fc))

theorem Fm3.rn_CF (fn fs fc : Nat → Nat) : (p : Fm3) → p.CF → (p.rn fn fs fc).CF
  | .base _, _ | .memC _ _, _ => trivial
  | .not p, h => Fm3.rn_CF fn fs fc p h
  | .and p q, h | .or p q, h | .imp p q, h | .iff p q, h =>
      ⟨Fm3.rn_CF fn fs fc p h.1, Fm3.rn_CF fn fs fc q h.2⟩
  | .all p, h | .ex p, h => Fm3.rn_CF (up fn) fs fc p h
  | .allS p, h | .exS p, h => Fm3.rn_CF fn (up fs) fc p h

theorem val_rnT {M : Structure.{0,0,0,0} sig} (f : Nat → Nat) (ν : Nat → Z2BM4.DiagramColumns.Num M) :
    (t : Tm) → (rnT f t).val ν = t.val (fun j => ν (f j))
  | .var _ => rfl
  | .zero => rfl
  | .succ a => by simp only [rnT, Arith.Tm.val, val_rnT f ν a]
  | .add a b => by simp only [rnT, Arith.Tm.val, val_rnT f ν a, val_rnT f ν b]
  | .mul a b => by simp only [rnT, Arith.Tm.val, val_rnT f ν a, val_rnT f ν b]
  | .pair a b => by simp only [rnT, Arith.Tm.val, val_rnT f ν a, val_rnT f ν b]

theorem holds_rnF {M : Structure.{0,0,0,0} sig} : (p : Fm) → (fn fs : Nat → Nat) →
    (ν : Nat → Z2BM4.DiagramColumns.Num M) → (μ : Nat → Z2BM4.DiagramColumns.Real M) →
    ((rnF fn fs p).holds ν μ ↔ p.holds (fun j => ν (fn j)) (fun X => μ (fs X)))
  | .tt, _, _, _, _ | .ff, _, _, _, _ => Iff.rfl
  | .eq a b, fn, _, ν, _ => by simp only [rnF, Fm.holds, val_rnT]
  | .lt a b, fn, _, ν, _ => by simp only [rnF, Fm.holds, val_rnT]
  | .beta c i v, fn, _, ν, _ => by simp only [rnF, Fm.holds, val_rnT]
  | .mem a X, fn, _, ν, _ => by simp only [rnF, Fm.holds, val_rnT]
  | .not p, fn, fs, ν, μ => not_congr (holds_rnF p fn fs ν μ)
  | .and p q, fn, fs, ν, μ => and_congr (holds_rnF p fn fs ν μ) (holds_rnF q fn fs ν μ)
  | .or p q, fn, fs, ν, μ => or_congr (holds_rnF p fn fs ν μ) (holds_rnF q fn fs ν μ)
  | .imp p q, fn, fs, ν, μ => imp_congr (holds_rnF p fn fs ν μ) (holds_rnF q fn fs ν μ)
  | .iff p q, fn, fs, ν, μ => iff_congr (holds_rnF p fn fs ν μ) (holds_rnF q fn fs ν μ)
  | .all p, fn, fs, ν, μ => forall_congr' fun x => by
      rw [holds_rnF p, push_up]
  | .ex p, fn, fs, ν, μ => exists_congr fun x => by
      rw [holds_rnF p, push_up]
  | .allS p, fn, fs, ν, μ => forall_congr' fun A => by
      rw [holds_rnF p, push_up]
  | .exS p, fn, fs, ν, μ => exists_congr fun A => by
      rw [holds_rnF p, push_up]
  | .ball t p, fn, fs, ν, μ => by
      simp only [rnF, Fm.holds, val_rnT]
      exact forall_congr' fun x => imp_congr Iff.rfl (by rw [holds_rnF p, push_up])
  | .bex t p, fn, fs, ν, μ => by
      simp only [rnF, Fm.holds, val_rnT]
      exact exists_congr fun x => and_congr Iff.rfl (by rw [holds_rnF p, push_up])

theorem Fm3.holds_rn {M : Structure.{0,0,0,0} sig₃} : (p : Fm3) → (fn fs fc : Nat → Nat) → (ν : Nat → Num M) →
    (μ : Nat → Real M) → (ρ : Nat → Cls M) →
    ((p.rn fn fs fc).holds ν μ ρ ↔
      p.holds (fun j => ν (fn j)) (fun X => μ (fs X)) (fun K => ρ (fc K)))
  | .base p, fn, fs, _, ν, μ, _ => holds_rnF (M := Reduct.reduct M) p fn fs ν μ
  | .memC _ _, _, _, _, _, _, _ => Iff.rfl
  | .not p, fn, fs, fc, ν, μ, ρ => not_congr (p.holds_rn fn fs fc ν μ ρ)
  | .and p q, fn, fs, fc, ν, μ, ρ => and_congr (p.holds_rn fn fs fc ν μ ρ) (q.holds_rn fn fs fc ν μ ρ)
  | .or p q, fn, fs, fc, ν, μ, ρ => or_congr (p.holds_rn fn fs fc ν μ ρ) (q.holds_rn fn fs fc ν μ ρ)
  | .imp p q, fn, fs, fc, ν, μ, ρ => imp_congr (p.holds_rn fn fs fc ν μ ρ) (q.holds_rn fn fs fc ν μ ρ)
  | .iff p q, fn, fs, fc, ν, μ, ρ => iff_congr (p.holds_rn fn fs fc ν μ ρ) (q.holds_rn fn fs fc ν μ ρ)
  | .all p, fn, fs, fc, ν, μ, ρ => forall_congr' fun x => by
      rw [Fm3.holds_rn p, push_up]
  | .ex p, fn, fs, fc, ν, μ, ρ => exists_congr fun x => by
      rw [Fm3.holds_rn p, push_up]
  | .allS p, fn, fs, fc, ν, μ, ρ => forall_congr' fun A => by
      rw [Fm3.holds_rn p, push_up]
  | .exS p, fn, fs, fc, ν, μ, ρ => exists_congr fun A => by
      rw [Fm3.holds_rn p, push_up]
  | .allC p, fn, fs, fc, ν, μ, ρ => forall_congr' fun K => by
      rw [Fm3.holds_rn p, push_up]
  | .exC p, fn, fs, fc, ν, μ, ρ => exists_congr fun K => by
      rw [Fm3.holds_rn p, push_up]

end Rename

/-! ## Writing as formulas of `sig₃` -/

section Syntax

abbrev ST (B F : SortContext sig₃) := Term sig₃ B F S
abbrev CT (B F : SortContext sig₃) := Term sig₃ B F C

/-- The term of `sig₃` of a term. -/
def writeT {B F : SortContext sig₃} (ν : Nat → NT B F) : Tm → NT B F
  | .var i => ν i
  | .zero => L3.zero
  | .succ a => L3.succ (writeT ν a)
  | .add a b => L3.add (writeT ν a) (writeT ν b)
  | .mul a b => L3.mul (writeT ν a) (writeT ν b)
  | .pair a b =>
      L3.add (L3.mul (L3.add (writeT ν a) (writeT ν b)) (L3.add (writeT ν a) (writeT ν b))) (writeT ν a)

/-- `x < y`. -/
def belowAt {B F : SortContext sig₃} (x y : NT B F) : Formula sig₃ B F :=
  .existsE N (.equal (L3.add (x.weakenBound N) (L3.succ (.bvar .here))) (y.weakenBound N))

private def shift2 {B F : SortContext sig₃} (x : NT B F) : NT (N::N::B) F :=
  (x.weakenBound N).weakenBound N

private def pairIs {B F : SortContext sig₃} (x y code : NT B F) : Formula sig₃ B F :=
  .disj (.conj (belowAt x y) (.equal (L3.add (L3.mul y y) x) code))
    (.conj (.neg (belowAt x y)) (.equal (L3.add (L3.add (L3.mul x x) x) y) code))

private def betaAt {B F : SortContext sig₃} (b c i v : NT B F) : Formula sig₃ B F :=
  let m := L3.succ (L3.mul (L3.succ (shift2 i)) (shift2 c))
  .existsE N (.existsE N (.conj
    (.equal (shift2 b) (L3.add (L3.mul (.bvar (.there .here)) m) (shift2 v)))
    (.equal (L3.add (shift2 v) (L3.succ (.bvar .here))) m)))

/-- The entry relation of Gödel's beta function, as in `Z2BM4.DiagramFormula.entry`. -/
def entryAt {B F : SortContext sig₃} (code i v : NT B F) : Formula sig₃ B F :=
  let b : NT (N::N::B) F := .bvar (.there .here)
  let c : NT (N::N::B) F := .bvar .here
  .existsE N (.existsE N (.conj (pairIs b c (shift2 code)) (betaAt b c (shift2 i) (shift2 v))))

/-- Bind number variable `0` to the new bound variable. -/
def bindN {B F : SortContext sig₃} (ν : Nat → NT B F) : Nat → NT (N :: B) F
  | 0 => .bvar .here
  | j + 1 => (ν j).weakenBound N

/-- Bind set variable `0` to the new bound variable. -/
def bindS {B F : SortContext sig₃} (μ : Nat → ST B F) : Nat → ST (S :: B) F
  | 0 => .bvar .here
  | X + 1 => (μ X).weakenBound S

/-- Bind class variable `0` to the new bound variable. -/
def bindC {B F : SortContext sig₃} (ρ : Nat → CT B F) : Nat → CT (C :: B) F
  | 0 => .bvar .here
  | K + 1 => (ρ K).weakenBound C

/-- The formula of `sig₃` of a formula of `Arith`. -/
def writeF : {B F : SortContext sig₃} → (Nat → NT B F) → (Nat → ST B F) → Fm →
    Formula sig₃ B F
  | _, _, _, _, .tt => .truth
  | _, _, _, _, .ff => .falsum
  | _, _, ν, _, .eq a b => .equal (writeT ν a) (writeT ν b)
  | _, _, ν, _, .lt a b => belowAt (writeT ν a) (writeT ν b)
  | _, _, ν, _, .beta c i v => entryAt (writeT ν c) (writeT ν i) (writeT ν v)
  | _, _, ν, μ, .mem a X => .rel (σ := sig₃) Rel3.memNS (.cons (writeT ν a) (.cons (μ X) .nil))
  | _, _, ν, μ, .not p => .neg (writeF ν μ p)
  | _, _, ν, μ, .and p q => .conj (writeF ν μ p) (writeF ν μ q)
  | _, _, ν, μ, .or p q => .disj (writeF ν μ p) (writeF ν μ q)
  | _, _, ν, μ, .imp p q => .imp (writeF ν μ p) (writeF ν μ q)
  | _, _, ν, μ, .iff p q => .iff (writeF ν μ p) (writeF ν μ q)
  | _, _, ν, μ, .all p => .forallE N (writeF (bindN ν) (fun X => (μ X).weakenBound N) p)
  | _, _, ν, μ, .ex p => .existsE N (writeF (bindN ν) (fun X => (μ X).weakenBound N) p)
  | _, _, ν, μ, .allS p => .forallE S (writeF (fun j => (ν j).weakenBound S) (bindS μ) p)
  | _, _, ν, μ, .exS p => .existsE S (writeF (fun j => (ν j).weakenBound S) (bindS μ) p)
  | _, _, ν, μ, .ball t p => .forallE N (.imp
      (belowAt (.bvar .here) ((writeT ν t).weakenBound N))
      (writeF (bindN ν) (fun X => (μ X).weakenBound N) p))
  | _, _, ν, μ, .bex t p => .existsE N (.conj
      (belowAt (.bvar .here) ((writeT ν t).weakenBound N))
      (writeF (bindN ν) (fun X => (μ X).weakenBound N) p))

/-- The formula of `sig₃` of a formula. -/
def Fm3.write : {B F : SortContext sig₃} → (Nat → NT B F) → (Nat → ST B F) →
    (Nat → CT B F) → Fm3 → Formula sig₃ B F
  | _, _, ν, μ, _, .base p => writeF ν μ p
  | _, _, _, μ, ρ, .memC X K => .rel (σ := sig₃) Rel3.memSC (.cons (μ X) (.cons (ρ K) .nil))
  | _, _, ν, μ, ρ, .not p => .neg (p.write ν μ ρ)
  | _, _, ν, μ, ρ, .and p q => .conj (p.write ν μ ρ) (q.write ν μ ρ)
  | _, _, ν, μ, ρ, .or p q => .disj (p.write ν μ ρ) (q.write ν μ ρ)
  | _, _, ν, μ, ρ, .imp p q => .imp (p.write ν μ ρ) (q.write ν μ ρ)
  | _, _, ν, μ, ρ, .iff p q => .iff (p.write ν μ ρ) (q.write ν μ ρ)
  | _, _, ν, μ, ρ, .all p => .forallE N (p.write (bindN ν) (fun X => (μ X).weakenBound N)
      (fun K => (ρ K).weakenBound N))
  | _, _, ν, μ, ρ, .ex p => .existsE N (p.write (bindN ν) (fun X => (μ X).weakenBound N)
      (fun K => (ρ K).weakenBound N))
  | _, _, ν, μ, ρ, .allS p => .forallE S (p.write (fun j => (ν j).weakenBound S) (bindS μ)
      (fun K => (ρ K).weakenBound S))
  | _, _, ν, μ, ρ, .exS p => .existsE S (p.write (fun j => (ν j).weakenBound S) (bindS μ)
      (fun K => (ρ K).weakenBound S))
  | _, _, ν, μ, ρ, .allC p => .forallE C (p.write (fun j => (ν j).weakenBound C)
      (fun X => (μ X).weakenBound C) (bindC ρ))
  | _, _, ν, μ, ρ, .exC p => .existsE C (p.write (fun j => (ν j).weakenBound C)
      (fun X => (μ X).weakenBound C) (bindC ρ))

/-! ### Reading -/

variable {M : Structure.{0,0,0,0} sig₃}

theorem readT {B F : SortContext sig₃} (η : Env M B F) (ν : Nat → NT B F) :
    (a : Tm) → (writeT ν a).eval η = a.val (M := Reduct.reduct M) (fun i => (ν i).eval η)
  | .var _ => rfl
  | .zero => rfl
  | .succ a => by
      show M.funcInterp Func3.succ (.cons ((writeT ν a).eval η) .nil) = _
      rw [readT η ν a]; rfl
  | .add a b => by
      show M.funcInterp Func3.add (.cons ((writeT ν a).eval η) (.cons ((writeT ν b).eval η) .nil)) = _
      rw [readT η ν a, readT η ν b]; rfl
  | .mul a b => by
      show M.funcInterp Func3.mul (.cons ((writeT ν a).eval η) (.cons ((writeT ν b).eval η) .nil)) = _
      rw [readT η ν a, readT η ν b]; rfl
  | .pair a b => by
      show M.funcInterp Func3.add (.cons (M.funcInterp Func3.mul (.cons
        (M.funcInterp Func3.add (.cons ((writeT ν a).eval η) (.cons ((writeT ν b).eval η) .nil)))
        (.cons (M.funcInterp Func3.add (.cons ((writeT ν a).eval η) (.cons ((writeT ν b).eval η) .nil)))
          .nil))) (.cons ((writeT ν a).eval η) .nil)) = _
      rw [readT η ν a, readT η ν b]; rfl

theorem below_read {B F : SortContext sig₃} (η : Env M B F) (x y : NT B F) :
    (belowAt x y).satisfies η ↔
      Z2BM4.DiagramColumns.below (M := Reduct.reduct M) (x.eval η) (y.eval η) := by
  simp only [belowAt, Formula.satisfies, L3.add, L3.succ, Term.eval, Arguments.eval,
    Term.eval_weakenBound]
  rfl

theorem entry_read {B F : SortContext sig₃} (η : Env M B F) (code i v : NT B F) :
    (entryAt code i v).satisfies η ↔
      Z2BM4.DiagramFormula.EntryValue (M := Reduct.reduct M) (code.eval η) (i.eval η) (v.eval η) := by
  simp only [entryAt, Formula.satisfies, pairIs, betaAt, below_read, shift2, L3.add, L3.mul,
    L3.succ, Term.eval, Arguments.eval, Term.eval_weakenBound]
  rfl

theorem bindN_eval {B F : SortContext sig₃} (η : Env M B F) (ν : Nat → NT B F) (x : M.Carrier N) :
    (fun j => (bindN ν j).eval (η.pushBound x)) = push x (fun j => (ν j).eval η) := by
  funext j
  cases j with
  | zero => rfl
  | succ j => exact Term.eval_weakenBound η x (ν j)

theorem bindS_eval {B F : SortContext sig₃} (η : Env M B F) (μ : Nat → ST B F) (A : M.Carrier S) :
    (fun X => (bindS μ X).eval (η.pushBound A)) = push A (fun X => (μ X).eval η) := by
  funext X
  cases X with
  | zero => rfl
  | succ X => exact Term.eval_weakenBound η A (μ X)

theorem bindC_eval {B F : SortContext sig₃} (η : Env M B F) (ρ : Nat → CT B F) (K : Cls M) :
    (fun X => (bindC ρ X).eval (η.pushBound K)) = push K (fun X => (ρ X).eval η) := by
  funext X
  cases X with
  | zero => rfl
  | succ X => exact Term.eval_weakenBound η K (ρ X)

theorem weaken_eval {B F : SortContext sig₃} {s : Sort3} (η : Env M B F)
    {t : Sort3} (ν : Nat → Term sig₃ B F t) (x : M.Carrier s) :
    (fun j => ((ν j).weakenBound s).eval (η.pushBound x)) = fun j => (ν j).eval η :=
  funext fun j => Term.eval_weakenBound η x (ν j)

theorem bound_read {B F : SortContext sig₃} (η : Env M B F) (ν : Nat → NT B F) (t : Tm)
    (x : M.Carrier N) :
    (belowAt (.bvar .here) ((writeT ν t).weakenBound N)).satisfies (η.pushBound x) ↔
      Z2BM4.DiagramColumns.below (M := Reduct.reduct M) x
        (t.val (M := Reduct.reduct M) fun i => (ν i).eval η) := by
  rw [below_read, Term.eval_weakenBound, readT η ν t]; rfl

/-- A written formula of `Arith` holds exactly when it holds in the reduct. -/
theorem readF : (p : Fm) → {B F : SortContext sig₃} → (η : Env M B F) →
    (ν : Nat → NT B F) → (μ : Nat → ST B F) →
    ((writeF ν μ p).satisfies η ↔
      p.holds (M := Reduct.reduct M) (fun i => (ν i).eval η) (fun X => (μ X).eval η))
  | .tt, _, _, _, _, _ => Iff.rfl
  | .ff, _, _, _, _, _ => Iff.rfl
  | .eq a b, _, _, η, ν, _ => by
      show (writeT ν a).eval η = (writeT ν b).eval η ↔ _
      rw [readT η ν a, readT η ν b]; rfl
  | .lt a b, _, _, η, ν, _ => by
      rw [writeF, below_read, readT η ν a, readT η ν b]; rfl
  | .beta c i v, _, _, η, ν, _ => by
      rw [writeF, entry_read, readT η ν c, readT η ν i, readT η ν v]; rfl
  | .mem a X, _, _, η, ν, μ => by
      show M.relInterp Rel3.memNS (.cons ((writeT ν a).eval η) (.cons ((μ X).eval η) .nil)) ↔ _
      rw [readT η ν a]; rfl
  | .not p, _, _, η, ν, μ => not_congr (readF p η ν μ)
  | .and p q, _, _, η, ν, μ => and_congr (readF p η ν μ) (readF q η ν μ)
  | .or p q, _, _, η, ν, μ => or_congr (readF p η ν μ) (readF q η ν μ)
  | .imp p q, _, _, η, ν, μ => imp_congr (readF p η ν μ) (readF q η ν μ)
  | .iff p q, _, _, η, ν, μ => iff_congr (readF p η ν μ) (readF q η ν μ)
  | .all p, _, _, η, ν, μ => forall_congr' fun x => by
      rw [readF p, bindN_eval, weaken_eval]; try exact Iff.rfl
  | .ex p, _, _, η, ν, μ => exists_congr fun x => by
      rw [readF p, bindN_eval, weaken_eval]; try exact Iff.rfl
  | .allS p, _, _, η, ν, μ => forall_congr' fun A => by
      rw [readF p, bindS_eval, weaken_eval]; try exact Iff.rfl
  | .exS p, _, _, η, ν, μ => exists_congr fun A => by
      rw [readF p, bindS_eval, weaken_eval]; try exact Iff.rfl
  | .ball t p, _, _, η, ν, μ => forall_congr' fun x =>
      imp_congr (bound_read η ν t x) (by rw [readF p, bindN_eval, weaken_eval]; try exact Iff.rfl)
  | .bex t p, _, _, η, ν, μ => exists_congr fun x =>
      and_congr (bound_read η ν t x) (by rw [readF p, bindN_eval, weaken_eval]; try exact Iff.rfl)

/-- A written formula holds exactly when the formula holds. -/
theorem Fm3.read : (p : Fm3) → {B F : SortContext sig₃} → (η : Env M B F) →
    (ν : Nat → NT B F) → (μ : Nat → ST B F) → (ρ : Nat → CT B F) →
    ((p.write ν μ ρ).satisfies η ↔
      p.holds (fun i => (ν i).eval η) (fun X => (μ X).eval η) (fun K => (ρ K).eval η))
  | .base p, _, _, η, ν, μ, _ => readF p η ν μ
  | .memC _ _, _, _, _, _, _, _ => Iff.rfl
  | .not p, _, _, η, ν, μ, ρ => not_congr (p.read η ν μ ρ)
  | .and p q, _, _, η, ν, μ, ρ => and_congr (p.read η ν μ ρ) (q.read η ν μ ρ)
  | .or p q, _, _, η, ν, μ, ρ => or_congr (p.read η ν μ ρ) (q.read η ν μ ρ)
  | .imp p q, _, _, η, ν, μ, ρ => imp_congr (p.read η ν μ ρ) (q.read η ν μ ρ)
  | .iff p q, _, _, η, ν, μ, ρ => iff_congr (p.read η ν μ ρ) (q.read η ν μ ρ)
  | .all p, _, _, η, ν, μ, ρ => forall_congr' fun x => by
      rw [p.read, bindN_eval, weaken_eval, weaken_eval]; try exact Iff.rfl
  | .ex p, _, _, η, ν, μ, ρ => exists_congr fun x => by
      rw [p.read, bindN_eval, weaken_eval, weaken_eval]; try exact Iff.rfl
  | .allS p, _, _, η, ν, μ, ρ => forall_congr' fun A => by
      rw [p.read, bindS_eval, weaken_eval, weaken_eval]; try exact Iff.rfl
  | .exS p, _, _, η, ν, μ, ρ => exists_congr fun A => by
      rw [p.read, bindS_eval, weaken_eval, weaken_eval]; try exact Iff.rfl
  | .allC p, _, _, η, ν, μ, ρ => forall_congr' fun K => by
      rw [p.read, bindC_eval, weaken_eval, weaken_eval]; try exact Iff.rfl
  | .exC p, _, _, η, ν, μ, ρ => exists_congr fun K => by
      rw [p.read, bindC_eval, weaken_eval, weaken_eval]; try exact Iff.rfl

/-! ### Classification -/

theorem belowAt_classFree {B F : SortContext sig₃} (x y : NT B F) : ClassFree (belowAt x y) :=
  ⟨fun h => Sort3.noConfusion h, fun h => Sort3.noConfusion h⟩

theorem entryAt_classFree {B F : SortContext sig₃} (code i v : NT B F) :
    ClassFree (entryAt code i v) := by
  refine ⟨fun h => Sort3.noConfusion h, fun h => Sort3.noConfusion h,
    ⟨⟨belowAt_classFree _ _, fun h => Sort3.noConfusion h⟩,
      ⟨belowAt_classFree _ _, fun h => Sort3.noConfusion h⟩⟩,
    fun h => Sort3.noConfusion h, fun h => Sort3.noConfusion h,
      fun h => Sort3.noConfusion h, fun h => Sort3.noConfusion h⟩

/-- A written formula of `Arith` has no class quantifier. -/
theorem writeF_classFree : (p : Fm) → {B F : SortContext sig₃} → (ν : Nat → NT B F) →
    (μ : Nat → ST B F) → ClassFree (writeF ν μ p)
  | .tt, _, _, _, _ | .ff, _, _, _, _ => trivial
  | .eq _ _, _, _, _, _ => fun h => Sort3.noConfusion h
  | .lt _ _, _, _, _, _ => belowAt_classFree _ _
  | .beta _ _ _, _, _, _, _ => entryAt_classFree _ _ _
  | .mem _ _, _, _, _, _ => trivial
  | .not p, _, _, ν, μ => writeF_classFree p ν μ
  | .and p q, _, _, ν, μ | .or p q, _, _, ν, μ | .imp p q, _, _, ν, μ
  | .iff p q, _, _, ν, μ => ⟨writeF_classFree p ν μ, writeF_classFree q ν μ⟩
  | .all p, _, _, _, _ | .ex p, _, _, _, _ =>
      ⟨fun h => Sort3.noConfusion h, writeF_classFree p _ _⟩
  | .allS p, _, _, _, _ | .exS p, _, _, _, _ =>
      ⟨fun h => Sort3.noConfusion h, writeF_classFree p _ _⟩
  | .ball _ p, _, _, _, _ | .bex _ p, _, _, _, _ =>
      ⟨fun h => Sort3.noConfusion h, belowAt_classFree _ _, writeF_classFree p _ _⟩

/-- A written formula without class quantifiers is class-free. -/
theorem Fm3.write_classFree : (p : Fm3) → p.CF → {B F : SortContext sig₃} →
    (ν : Nat → NT B F) → (μ : Nat → ST B F) → (ρ : Nat → CT B F) → ClassFree (p.write ν μ ρ)
  | .base p, _, _, _, ν, μ, _ => writeF_classFree p ν μ
  | .memC _ _, _, _, _, _, _, _ => trivial
  | .not p, h, _, _, _, _, _ => Fm3.write_classFree p h _ _ _
  | .and p q, h, _, _, _, _, _ | .or p q, h, _, _, _, _, _ | .imp p q, h, _, _, _, _, _
  | .iff p q, h, _, _, _, _, _ =>
      ⟨Fm3.write_classFree p h.1 _ _ _, Fm3.write_classFree q h.2 _ _ _⟩
  | .all p, h, _, _, _, _, _ | .ex p, h, _, _, _, _, _ =>
      ⟨fun e => Sort3.noConfusion e, Fm3.write_classFree p h _ _ _⟩
  | .allS p, h, _, _, _, _, _ | .exS p, h, _, _, _, _, _ =>
      ⟨fun e => Sort3.noConfusion e, Fm3.write_classFree p h _ _ _⟩

/-- A written `Pi1` formula is a Π²₁ formula. -/
theorem Fm3.write_pi1 {p : Fm3} (hp : p.Pi1) : {B F : SortContext sig₃} →
    (ν : Nat → NT B F) → (μ : Nat → ST B F) → (ρ : Nat → CT B F) →
    Pi2 true 1 (p.write ν μ ρ) := by
  induction hp with
  | matrix h => exact fun ν μ ρ => .matrix (Fm3.write_classFree _ h ν μ ρ)
  | allC _ ih => exact fun ν μ ρ => .all (ih _ _ _)

end Syntax

/-! ## Quoting an environment as free variables -/

section Quote

variable {M : Structure.{0,0,0,0} sig₃}

/-- The `j`-th of `V` leading variables of sort `s`. -/
def pos (s : Sort3) : (V : Nat) → (L : SortContext sig₃) → (j : Nat) → j < V →
    Variable (List.replicate V s ++ L) s
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, 0, _ => .here
  | V + 1, L, j + 1, h => .there (pos s V L j (Nat.lt_of_succ_lt_succ h))

/-- A variable of `L` after `V` leading variables of sort `s`. -/
def skip (s : Sort3) : (V : Nat) → {L : SortContext sig₃} → {t : Sort3} →
    Variable L t → Variable (List.replicate V s ++ L) t
  | 0, _, _, v => v
  | V + 1, _, _, v => .there (skip s V v)

/-- Push the values `vals 0, …, vals (V-1)` as leading free variables. -/
def envR (s : Sort3) : (V : Nat) → {L : SortContext sig₃} → (Nat → M.Carrier s) →
    Env M [] L → Env M [] (List.replicate V s ++ L)
  | 0, _, _, η => η
  | V + 1, _, vals, η => (envR s V (fun j => vals (j + 1)) η).pushFree (vals 0)

theorem envR_pos (s : Sort3) : (V : Nat) → {L : SortContext sig₃} →
    (vals : Nat → M.Carrier s) → (η : Env M [] L) → (j : Nat) → (h : j < V) →
    (envR s V vals η).freeVal (pos s V L j h) = vals j
  | 0, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, _, _, 0, _ => rfl
  | V + 1, _, vals, η, j + 1, _ => envR_pos s V (fun j => vals (j + 1)) η j _

theorem envR_skip (s : Sort3) : (V : Nat) → {L : SortContext sig₃} →
    (vals : Nat → M.Carrier s) → (η : Env M [] L) → {t : Sort3} → (v : Variable L t) →
    (envR s V vals η).freeVal (skip s V v) = η.freeVal v
  | 0, _, _, _, _, _ => rfl
  | V + 1, _, vals, η, _, v => envR_skip s V (fun j => vals (j + 1)) η v

/-- The context of `V` number, `W + 1` set and `Z + 1` class variables. -/
abbrev ctx (V W Z : Nat) : SortContext sig₃ :=
  List.replicate V N ++ (List.replicate (W + 1) S ++ (List.replicate (Z + 1) C ++ []))

/-- The environment of given values. -/
def quoteEnv (V W Z : Nat) (ν : Nat → M.Carrier N) (μ : Nat → M.Carrier S) (ρ : Nat → Cls M) :
    Env M [] (ctx V W Z) :=
  envR N V ν (envR S (W + 1) μ (envR C (Z + 1) ρ Env.empty))

/-- The terms of the number variables; variables from `V` on are read as zero. -/
def numT (V W Z : Nat) (j : Nat) : NT [] (ctx V W Z) :=
  if h : j < V then .fvar (pos N V _ j h) else L3.zero

/-- The terms of the set variables; variables from `W + 1` on are read as the first. -/
def setT (V W Z : Nat) (X : Nat) : ST [] (ctx V W Z) :=
  if h : X < W + 1 then .fvar (skip N V (pos S (W + 1) _ X h))
  else .fvar (skip N V (pos S (W + 1) _ 0 (Nat.succ_pos W)))

/-- The terms of the class variables; variables from `Z + 1` on are read as the first. -/
def clsT (V W Z : Nat) (K : Nat) : CT [] (ctx V W Z) :=
  if h : K < Z + 1 then .fvar (skip N V (skip S (W + 1) (pos C (Z + 1) [] K h)))
  else .fvar (skip N V (skip S (W + 1) (pos C (Z + 1) [] 0 (Nat.succ_pos Z))))

theorem numT_eval (V W Z : Nat) (ν : Nat → M.Carrier N) (μ : Nat → M.Carrier S) (ρ : Nat → Cls M)
    (j : Nat) (h : j < V) : (numT V W Z j).eval (quoteEnv V W Z ν μ ρ) = ν j := by
  unfold numT
  rw [dif_pos h]
  exact envR_pos N V ν _ j h

theorem setT_eval (V W Z : Nat) (ν : Nat → M.Carrier N) (μ : Nat → M.Carrier S) (ρ : Nat → Cls M)
    (X : Nat) (h : X < W + 1) : (setT V W Z X).eval (quoteEnv V W Z ν μ ρ) = μ X := by
  unfold setT
  rw [dif_pos h]
  show (quoteEnv V W Z ν μ ρ).freeVal _ = _
  unfold quoteEnv
  rw [envR_skip]
  exact envR_pos S (W + 1) μ _ X h

theorem clsT_eval (V W Z : Nat) (ν : Nat → M.Carrier N) (μ : Nat → M.Carrier S) (ρ : Nat → Cls M)
    (K : Nat) (h : K < Z + 1) : (clsT V W Z K).eval (quoteEnv V W Z ν μ ρ) = ρ K := by
  unfold clsT
  rw [dif_pos h]
  show (quoteEnv V W Z ν μ ρ).freeVal _ = _
  unfold quoteEnv
  rw [envR_skip, envR_skip]
  exact envR_pos C (Z + 1) ρ _ K h

/-- Number variable `0` as the new first free variable. -/
def openNN (V W Z : Nat) : Nat → NT [] (N :: ctx V W Z)
  | 0 => .fvar .here
  | j + 1 => (numT V W Z j).weakenFree N

/-- The formula with number variable `0` as the new first free variable. -/
def openN (p : Fm3) : OpenFormula sig₃ (N :: ctx p.nv p.sv p.cv) :=
  p.write (openNN p.nv p.sv p.cv) (fun X => (setT p.nv p.sv p.cv X).weakenFree N)
    (fun K => (clsT p.nv p.sv p.cv K).weakenFree N)

theorem openN_read (p : Fm3) (ν : Nat → M.Carrier N) (μ : Nat → M.Carrier S) (ρ : Nat → Cls M)
    (x : M.Carrier N) :
    (openN p).satisfies ((quoteEnv p.nv p.sv p.cv ν μ ρ).pushFree x) ↔ p.holds (push x ν) μ ρ := by
  unfold openN
  refine (Fm3.read p _ _ _ _).trans ?_
  apply p.holds_congr
  · intro j hj
    cases j with
    | zero => rfl
    | succ j =>
      show ((numT _ _ _ j).weakenFree N).eval _ = ν j
      rw [Term.eval_weakenFree]; exact numT_eval _ _ _ ν μ ρ j (by omega)
  · intro X hX
    rw [Term.eval_weakenFree]; exact setT_eval _ _ _ ν μ ρ X (Nat.lt_succ_of_lt hX)
  · intro K hK
    rw [Term.eval_weakenFree]; exact clsT_eval _ _ _ ν μ ρ K (Nat.lt_succ_of_lt hK)

/-- Set variable `0` as the new first free variable. -/
def openSS (V W Z : Nat) : Nat → ST [] (S :: ctx V W Z)
  | 0 => .fvar .here
  | X + 1 => (setT V W Z X).weakenFree S

/-- The formula with set variable `0` as the new first free variable. -/
def openS (p : Fm3) : OpenFormula sig₃ (S :: ctx p.nv p.sv p.cv) :=
  p.write (fun j => (numT p.nv p.sv p.cv j).weakenFree S) (openSS p.nv p.sv p.cv)
    (fun K => (clsT p.nv p.sv p.cv K).weakenFree S)

theorem openS_read (p : Fm3) (ν : Nat → M.Carrier N) (μ : Nat → M.Carrier S) (ρ : Nat → Cls M)
    (A : M.Carrier S) :
    (openS p).satisfies ((quoteEnv p.nv p.sv p.cv ν μ ρ).pushFree A) ↔ p.holds ν (push A μ) ρ := by
  unfold openS
  refine (Fm3.read p _ _ _ _).trans ?_
  apply p.holds_congr
  · intro j hj
    rw [Term.eval_weakenFree]; exact numT_eval _ _ _ ν μ ρ j hj
  · intro X hX
    cases X with
    | zero => rfl
    | succ X =>
      show ((setT _ _ _ X).weakenFree S).eval _ = μ X
      rw [Term.eval_weakenFree]; exact setT_eval _ _ _ ν μ ρ X (by omega)
  · intro K hK
    rw [Term.eval_weakenFree]; exact clsT_eval _ _ _ ν μ ρ K (Nat.lt_succ_of_lt hK)

end Quote

/-! ## Comprehension in models of `theory₃ 1` -/

section Models

variable {M : Structure.{0,0,0,0} sig₃} (hM : Theory.Models M (theory₃ 1))
include hM

/-- Every `Pi1` formula defines a set of values of its number variable `0`. -/
theorem comprehension (p : Fm3) (hp : p.Pi1) (ν : Nat → Num M) (μ : Nat → Real M)
    (ρ : Nat → Cls M) :
    ∃ X : Real M, ∀ x, M.relInterp Rel3.memNS (.cons x (.cons X .nil)) ↔
      p.holds (push x ν) μ ρ := by
  have h := hM _ (theory₃.setComprehension (openN p) (Fm3.write_pi1 hp _ _ _))
  obtain ⟨X, hX⟩ := Reduct.of_forall_close _ h (quoteEnv p.nv p.sv p.cv ν μ ρ)
  refine ⟨X, fun x => ?_⟩
  have hx := hX x
  simp only [Formula.satisfies] at hx
  rw [Formula.satisfies_substitute] at hx
  refine hx.trans (Iff.trans ?_ (openN_read p ν μ ρ x))
  apply Iff.of_eq
  apply congrArg (fun e : Env M [] (N :: ctx p.nv p.sv p.cv) => (openN p).satisfies e)
  apply Env.ext
  · intro _ v; cases v
  · intro _ v; cases v <;> rfl

/-- Every `Pi1` formula defines a class of values of its set variable `0`. -/
theorem classComprehension (p : Fm3) (hp : p.Pi1) (ν : Nat → Num M) (μ : Nat → Real M)
    (ρ : Nat → Cls M) : ∃ K : Cls M, ∀ A, inCls A K ↔ p.holds ν (push A μ) ρ := by
  have h := hM _ (theory₃.classComprehension (openS p) (Fm3.write_pi1 hp _ _ _))
  obtain ⟨K, hK⟩ := Reduct.of_forall_close _ h (quoteEnv p.nv p.sv p.cv ν μ ρ)
  refine ⟨K, fun A => ?_⟩
  have hA := hK A
  simp only [Formula.satisfies] at hA
  rw [Formula.satisfies_substitute] at hA
  refine hA.trans (Iff.trans ?_ (openS_read p ν μ ρ A))
  apply Iff.of_eq
  apply congrArg (fun e : Env M [] (S :: ctx p.nv p.sv p.cv) => (openS p).satisfies e)
  apply Env.ext
  · intro _ v; cases v
  · intro _ v; cases v <;> rfl

/-- Comprehension for a predicate given by a formula. -/
theorem setOf (p : Fm3) (hp : p.Pi1) (ν : Nat → Num M) (μ : Nat → Real M) (ρ : Nat → Cls M)
    (Q : Num M → Prop) (spec : ∀ x, p.holds (push x ν) μ ρ ↔ Q x) :
    ∃ X : Real M, ∀ x, Z2BM4.DiagramColumns.member (M := Reduct.reduct M) x X ↔ Q x := by
  obtain ⟨X, hX⟩ := comprehension hM p hp ν μ ρ
  exact ⟨X, fun x => (hX x).trans (spec x)⟩

/-- Class comprehension for a predicate given by a formula. -/
theorem classOf (p : Fm3) (hp : p.Pi1) (ν : Nat → Num M) (μ : Nat → Real M) (ρ : Nat → Cls M)
    (Q : Real M → Prop) (spec : ∀ A, p.holds ν (push A μ) ρ ↔ Q A) :
    ∃ K : Cls M, ∀ A, inCls A K ↔ Q A := by
  obtain ⟨K, hK⟩ := classComprehension hM p hp ν μ ρ
  exact ⟨K, fun A => (hK A).trans (spec A)⟩

end Models

/-! ## Comprehension for class-free formulas in models of `theory₃ k`

These need only the comprehension of Π²₀-CA₀, so they hold in models of
`theory₃ 0` and of the theories of `Weak` that extend it. -/

section ModelsCF

variable {M : Structure.{0,0,0,0} sig₃} {k : Nat} (hM : Theory.Models M (theory₃ k))
include hM

/-- Every class-free formula defines a set of values of its number variable `0`. -/
theorem comprehensionCF (p : Fm3) (hp : p.CF) (ν : Nat → Num M) (μ : Nat → Real M)
    (ρ : Nat → Cls M) :
    ∃ X : Real M, ∀ x, M.relInterp Rel3.memNS (.cons x (.cons X .nil)) ↔
      p.holds (push x ν) μ ρ := by
  have h := hM _ (theory₃.setComprehension (openN p) (.matrix (Fm3.write_classFree p hp _ _ _)))
  obtain ⟨X, hX⟩ := Reduct.of_forall_close _ h (quoteEnv p.nv p.sv p.cv ν μ ρ)
  refine ⟨X, fun x => ?_⟩
  have hx := hX x
  simp only [Formula.satisfies] at hx
  rw [Formula.satisfies_substitute] at hx
  refine hx.trans (Iff.trans ?_ (openN_read p ν μ ρ x))
  apply Iff.of_eq
  apply congrArg (fun e : Env M [] (N :: ctx p.nv p.sv p.cv) => (openN p).satisfies e)
  apply Env.ext
  · intro _ v; cases v
  · intro _ v; cases v <;> rfl

/-- Comprehension for a predicate given by a class-free formula. -/
theorem setOfCF (p : Fm3) (hp : p.CF) (ν : Nat → Num M) (μ : Nat → Real M) (ρ : Nat → Cls M)
    (Q : Num M → Prop) (spec : ∀ x, p.holds (push x ν) μ ρ ↔ Q x) :
    ∃ X : Real M, ∀ x, Z2BM4.DiagramColumns.member (M := Reduct.reduct M) x X ↔ Q x := by
  obtain ⟨X, hX⟩ := comprehensionCF hM p hp ν μ ρ
  exact ⟨X, fun x => (hX x).trans (spec x)⟩

end ModelsCF

end OneYBounds.Arith3
