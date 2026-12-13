import OneYBounds.Arith
import OneYBounds.ModelArith
import Z2BM4.Converse.DiagramPairing

/-!
# Parts of formulas for reading codes

Formulas of `Arith.Fm` for reading the codes of `Code`: decoding nested pairs,
reading entries of lists, and bounded existential quantifiers. Every
quantifier is bounded, so that the standard meaning is computable, and the
bounds are the codes being read. In a model of `Z2` the bounds can be dropped:
a component of a pair is at most the pair (`Model.le_pair_left`,
`Model.le_pair_right`), and a value of the beta relation is at most the table
(`Model.beta_le`).

A part that binds variables takes its body as a formula written under its
binders: the body of `dec2 t p` sees the two components as variables `1` and
`0`, and the variables outside shifted by two.

`Ent c i v` reads entry `i` of the beta table `c` as the least value of the
beta relation, so it is functional in every model of `Z2` without arithmetic
about division.
-/

namespace OneYBounds.Form

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Z2BM4.DiagramColumns (Num Real below member pair)
open Z2BM4.DiagramFormula (EntryValue)
open Arith (Tm Fm push)
open Model (le)

/-! ## Terms -/

/-- Shift the number variables of a term up by `k`. -/
def Tm.liftN : Nat → Tm → Tm
  | 0, t => t
  | k + 1, t => (Tm.liftN k t).lift

@[simp] theorem Tm.liftN_zero (t : Tm) : Tm.liftN 0 t = t := rfl

@[simp] theorem Tm.val_liftN_succ {M : Structure.{0,0,0,0} sig} (k : Nat) (t : Tm) (x : Num M)
    (ν : Nat → Num M) : (Tm.liftN (k + 1) t).val (push x ν) = (Tm.liftN k t).val ν :=
  Arith.Tm.val_lift x ν _

/-- The term `pair a b`. -/
abbrev pr (a b : Tm) : Tm := .pair a b

/-- The numeral `n`. -/
abbrev nm (n : Nat) : Tm := Tm.num n

/-! ## Bounded existential quantifiers and decoding of pairs -/

/-- `∃ x ≤ t, p`. -/
def exLe (t : Tm) (p : Fm) : Fm := .bex (.succ t) p

/-- `∃ a b, t = (a, b) ∧ p`; in `p`, `a` is variable `1` and `b` is variable `0`. -/
def dec2 (t : Tm) (p : Fm) : Fm :=
  exLe t (exLe (Tm.liftN 1 t) (.and (.eq (Tm.liftN 2 t) (pr (.var 1) (.var 0))) p))

/-- `∃ a b c, t = (a, (b, c)) ∧ p`. -/
def dec3 (t : Tm) (p : Fm) : Fm :=
  exLe t (exLe (Tm.liftN 1 t) (exLe (Tm.liftN 2 t)
    (.and (.eq (Tm.liftN 3 t) (pr (.var 2) (pr (.var 1) (.var 0)))) p)))

/-- `∃ a b c d, t = (a, (b, (c, d))) ∧ p`. -/
def dec4 (t : Tm) (p : Fm) : Fm :=
  exLe t (exLe (Tm.liftN 1 t) (exLe (Tm.liftN 2 t) (exLe (Tm.liftN 3 t)
    (.and (.eq (Tm.liftN 4 t) (pr (.var 3) (pr (.var 2) (pr (.var 1) (.var 0))))) p))))

/-- `∃ a b c d e, t = (a, (b, (c, (d, e)))) ∧ p`. -/
def dec5 (t : Tm) (p : Fm) : Fm :=
  exLe t (exLe (Tm.liftN 1 t) (exLe (Tm.liftN 2 t) (exLe (Tm.liftN 3 t) (exLe (Tm.liftN 4 t)
    (.and (.eq (Tm.liftN 5 t)
      (pr (.var 4) (pr (.var 3) (pr (.var 2) (pr (.var 1) (.var 0)))))) p)))))

/-- Eight components. -/
def dec8 (t : Tm) (p : Fm) : Fm :=
  exLe t (exLe (Tm.liftN 1 t) (exLe (Tm.liftN 2 t) (exLe (Tm.liftN 3 t) (exLe (Tm.liftN 4 t)
    (exLe (Tm.liftN 5 t) (exLe (Tm.liftN 6 t) (exLe (Tm.liftN 7 t)
      (.and (.eq (Tm.liftN 8 t) (pr (.var 7) (pr (.var 6) (pr (.var 5) (pr (.var 4)
        (pr (.var 3) (pr (.var 2) (pr (.var 1) (.var 0)))))))))
      p))))))))

/-- `∃ a, t = (n, a) ∧ p`. -/
def tag1 (n : Nat) (t : Tm) (p : Fm) : Fm :=
  exLe t (.and (.eq (Tm.liftN 1 t) (pr (nm n) (.var 0))) p)

/-- `∃ a b, t = (n, (a, b)) ∧ p`. -/
def tag2 (n : Nat) (t : Tm) (p : Fm) : Fm :=
  exLe t (exLe (Tm.liftN 1 t)
    (.and (.eq (Tm.liftN 2 t) (pr (nm n) (pr (.var 1) (.var 0)))) p))

/-- `∃ a b c, t = (n, (a, (b, c))) ∧ p`. -/
def tag3 (n : Nat) (t : Tm) (p : Fm) : Fm :=
  exLe t (exLe (Tm.liftN 1 t) (exLe (Tm.liftN 2 t)
    (.and (.eq (Tm.liftN 3 t) (pr (nm n) (pr (.var 2) (pr (.var 1) (.var 0))))) p)))

/-- `∃ a b c d, t = (n, (a, (b, (c, d)))) ∧ p`. -/
def tag4 (n : Nat) (t : Tm) (p : Fm) : Fm :=
  exLe t (exLe (Tm.liftN 1 t) (exLe (Tm.liftN 2 t) (exLe (Tm.liftN 3 t)
    (.and (.eq (Tm.liftN 4 t) (pr (nm n) (pr (.var 3) (pr (.var 2) (pr (.var 1) (.var 0))))))
      p))))

/-- `∃ a b c d e, t = (n, (a, (b, (c, (d, e))))) ∧ p`. -/
def tag5 (n : Nat) (t : Tm) (p : Fm) : Fm :=
  exLe t (exLe (Tm.liftN 1 t) (exLe (Tm.liftN 2 t) (exLe (Tm.liftN 3 t) (exLe (Tm.liftN 4 t)
    (.and (.eq (Tm.liftN 5 t)
      (pr (nm n) (pr (.var 4) (pr (.var 3) (pr (.var 2) (pr (.var 1) (.var 0))))))) p)))))

/-! ## Entries of lists -/

/-- `Ent c i v`: `v` is the least value of the beta relation at `(c, i)`. -/
def ent (c i v : Tm) : Fm :=
  .and (.beta c i v) (.ball v (.not (.beta (Tm.liftN 1 c) (Tm.liftN 1 i) (.var 0))))

/-- `At x i v`: `x = (n, b)` and `Ent b i v`. -/
def at_ (x i v : Tm) : Fm :=
  dec2 x (ent (.var 0) (Tm.liftN 2 i) (Tm.liftN 2 v))

/-- `Len x n`: `x = (n, b)` for some `b`. -/
def len (x n : Tm) : Fm :=
  exLe x (.eq (Tm.liftN 1 x) (pr (Tm.liftN 1 n) (.var 0)))

/-- `∃ v, At x i v ∧ p`; in `p`, `v` is variable `0`. -/
def exAt (x i : Tm) (p : Fm) : Fm :=
  exLe x (.and (at_ (Tm.liftN 1 x) (Tm.liftN 1 i) (.var 0)) p)

/-- `∃ n, Len x n ∧ ∀ i < n, ∃ v, At x i v ∧ p`; in `p`, `v` is variable `0`,
`i` is variable `1` and `n` is variable `2`. -/
def allAt (x : Tm) (p : Fm) : Fm :=
  exLe x (.and (len (Tm.liftN 1 x) (.var 0)) (.ball (.var 0) (exAt (Tm.liftN 2 x) (.var 0) p)))

/-- `∃ n i, Len x n ∧ i < n ∧ ∃ v, At x i v ∧ p`; in `p`, `v` is variable `0`,
`i` is variable `1` and `n` is variable `2`. -/
def someAt (x : Tm) (p : Fm) : Fm :=
  exLe x (.and (len (Tm.liftN 1 x) (.var 0)) (.bex (.var 0) (exAt (Tm.liftN 2 x) (.var 0) p)))

/-! ## Meaning -/

section Meaning

variable {M : Structure.{0,0,0,0} sig}

/-- The least value of the beta relation. -/
def Ent (c i v : Num M) : Prop := EntryValue c i v ∧ ∀ w, below w v → ¬ EntryValue c i w

/-- Entry `i` of the list `x`. -/
def At (x i v : Num M) : Prop := ∃ n b, x = pair n b ∧ Ent b i v

/-- The length of the list `x`. -/
def Len (x n : Num M) : Prop := ∃ b, x = pair n b

/-- The value of a numeral. -/
def numV : Nat → Num M
  | 0 => Z2BM4.DiagramColumns.zero M
  | n + 1 => Z2BM4.DiagramColumns.succ (numV n)

@[simp] theorem val_nm (n : Nat) (ν : Nat → Num M) : (nm n).val ν = numV n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Z2BM4.DiagramColumns.succ ih

@[simp] theorem holds_ent (c i v : Tm) (ν : Nat → Num M) (μ : Nat → Real M) :
    (ent c i v).holds ν μ ↔ Ent (c.val ν) (i.val ν) (v.val ν) := by
  simp [ent, Fm.holds, Ent, Tm.liftN, Arith.Tm.val]

theorem holds_exLe (t : Tm) (p : Fm) (ν : Nat → Num M) (μ : Nat → Real M) :
    (exLe t p).holds ν μ ↔
      ∃ x, below x (Z2BM4.DiagramColumns.succ (t.val ν)) ∧ p.holds (push x ν) μ := Iff.rfl

variable (hM : Theory.Models M Z2)
include hM

theorem bnd {x t : Num M} (h : le x t) : below x (Z2BM4.DiagramColumns.succ t) :=
  (Model.le_iff_below_succ hM).mp h

theorem lp {a b : Num M} : le a (pair a b) := Model.le_pair_left hM a b

theorem rp {x a b : Num M} (h : le x b) : le x (pair a b) :=
  Model.le_trans hM h (Model.le_pair_right hM a b)

theorem rr {a b : Num M} : le b (pair a b) := Model.le_pair_right hM a b

theorem holds_dec2 (t : Tm) (p : Fm) (ν : Nat → Num M) (μ : Nat → Real M) :
    (dec2 t p).holds ν μ ↔ ∃ a b, t.val ν = pair a b ∧ p.holds (push b (push a ν)) μ := by
  simp only [dec2, holds_exLe, Fm.holds, Tm.val_liftN_succ, Tm.liftN_zero, Arith.Tm.val,
    Arith.push_zero, Arith.push_succ]
  constructor
  · rintro ⟨a, -, b, -, h, hp⟩; exact ⟨a, b, h, hp⟩
  · rintro ⟨a, b, h, hp⟩
    rw [h]; exact ⟨a, bnd hM (lp hM), b, bnd hM (rr hM), rfl, hp⟩

theorem holds_dec3 (t : Tm) (p : Fm) (ν : Nat → Num M) (μ : Nat → Real M) :
    (dec3 t p).holds ν μ ↔ ∃ a b c, t.val ν = pair a (pair b c) ∧
      p.holds (push c (push b (push a ν))) μ := by
  simp only [dec3, holds_exLe, Fm.holds, Tm.val_liftN_succ, Tm.liftN_zero, Arith.Tm.val,
    Arith.push_zero, Arith.push_succ]
  constructor
  · rintro ⟨a, -, b, -, c, -, h, hp⟩; exact ⟨a, b, c, h, hp⟩
  · rintro ⟨a, b, c, h, hp⟩
    rw [h]
    exact ⟨a, bnd hM (lp hM), b, bnd hM (rp hM (lp hM)), c, bnd hM (rp hM (rr hM)), rfl, hp⟩

theorem holds_dec4 (t : Tm) (p : Fm) (ν : Nat → Num M) (μ : Nat → Real M) :
    (dec4 t p).holds ν μ ↔ ∃ a b c d, t.val ν = pair a (pair b (pair c d)) ∧
      p.holds (push d (push c (push b (push a ν)))) μ := by
  simp only [dec4, holds_exLe, Fm.holds, Tm.val_liftN_succ, Tm.liftN_zero, Arith.Tm.val,
    Arith.push_zero, Arith.push_succ]
  constructor
  · rintro ⟨a, -, b, -, c, -, d, -, h, hp⟩; exact ⟨a, b, c, d, h, hp⟩
  · rintro ⟨a, b, c, d, h, hp⟩
    rw [h]
    exact ⟨a, bnd hM (lp hM), b, bnd hM (rp hM (lp hM)), c, bnd hM (rp hM (rp hM (lp hM))),
      d, bnd hM (rp hM (rp hM (rr hM))), rfl, hp⟩

theorem holds_dec5 (t : Tm) (p : Fm) (ν : Nat → Num M) (μ : Nat → Real M) :
    (dec5 t p).holds ν μ ↔ ∃ a b c d e, t.val ν = pair a (pair b (pair c (pair d e))) ∧
      p.holds (push e (push d (push c (push b (push a ν))))) μ := by
  simp only [dec5, holds_exLe, Fm.holds, Tm.val_liftN_succ, Tm.liftN_zero, Arith.Tm.val,
    Arith.push_zero, Arith.push_succ]
  constructor
  · rintro ⟨a, -, b, -, c, -, d, -, e, -, h, hp⟩; exact ⟨a, b, c, d, e, h, hp⟩
  · rintro ⟨a, b, c, d, e, h, hp⟩
    rw [h]
    exact ⟨a, bnd hM (lp hM), b, bnd hM (rp hM (lp hM)), c, bnd hM (rp hM (rp hM (lp hM))),
      d, bnd hM (rp hM (rp hM (rp hM (lp hM)))), e, bnd hM (rp hM (rp hM (rp hM (rr hM)))),
      rfl, hp⟩

theorem holds_dec8 (t : Tm) (p : Fm) (ν : Nat → Num M) (μ : Nat → Real M) :
    (dec8 t p).holds ν μ ↔ ∃ a b c d e f g h, t.val ν =
      pair a (pair b (pair c (pair d (pair e (pair f (pair g h)))))) ∧
      p.holds (push h (push g (push f (push e (push d (push c (push b (push a ν)))))))) μ := by
  simp only [dec8, holds_exLe, Fm.holds, Tm.val_liftN_succ, Tm.liftN_zero, Arith.Tm.val,
    Arith.push_zero, Arith.push_succ]
  constructor
  · rintro ⟨a, -, b, -, c, -, d, -, e, -, f, -, g, -, h, -, ht, hp⟩
    exact ⟨a, b, c, d, e, f, g, h, ht, hp⟩
  · rintro ⟨a, b, c, d, e, f, g, h, ht, hp⟩
    rw [ht]
    exact ⟨a, bnd hM (lp hM), b, bnd hM (rp hM (lp hM)), c, bnd hM (rp hM (rp hM (lp hM))),
      d, bnd hM (rp hM (rp hM (rp hM (lp hM)))), e, bnd hM (rp hM (rp hM (rp hM (rp hM (lp hM))))),
      f, bnd hM (rp hM (rp hM (rp hM (rp hM (rp hM (lp hM)))))),
      g, bnd hM (rp hM (rp hM (rp hM (rp hM (rp hM (rp hM (lp hM))))))),
      h, bnd hM (rp hM (rp hM (rp hM (rp hM (rp hM (rp hM (rr hM))))))), rfl, hp⟩

theorem holds_tag1 (n : Nat) (t : Tm) (p : Fm) (ν : Nat → Num M) (μ : Nat → Real M) :
    (tag1 n t p).holds ν μ ↔ ∃ a, t.val ν = pair (numV n) a ∧ p.holds (push a ν) μ := by
  simp only [tag1, holds_exLe, Fm.holds, Tm.val_liftN_succ, Tm.liftN_zero, Arith.Tm.val,
    Arith.push_zero, val_nm]
  constructor
  · rintro ⟨a, -, h, hp⟩; exact ⟨a, h, hp⟩
  · rintro ⟨a, h, hp⟩
    rw [h]; exact ⟨a, bnd hM (rr hM), rfl, hp⟩

theorem holds_tag2 (n : Nat) (t : Tm) (p : Fm) (ν : Nat → Num M) (μ : Nat → Real M) :
    (tag2 n t p).holds ν μ ↔ ∃ a b, t.val ν = pair (numV n) (pair a b) ∧
      p.holds (push b (push a ν)) μ := by
  simp only [tag2, holds_exLe, Fm.holds, Tm.val_liftN_succ, Tm.liftN_zero, Arith.Tm.val,
    Arith.push_zero, Arith.push_succ, val_nm]
  constructor
  · rintro ⟨a, -, b, -, h, hp⟩; exact ⟨a, b, h, hp⟩
  · rintro ⟨a, b, h, hp⟩
    rw [h]; exact ⟨a, bnd hM (rp hM (lp hM)), b, bnd hM (rp hM (rr hM)), rfl, hp⟩

theorem holds_tag3 (n : Nat) (t : Tm) (p : Fm) (ν : Nat → Num M) (μ : Nat → Real M) :
    (tag3 n t p).holds ν μ ↔ ∃ a b c, t.val ν = pair (numV n) (pair a (pair b c)) ∧
      p.holds (push c (push b (push a ν))) μ := by
  simp only [tag3, holds_exLe, Fm.holds, Tm.val_liftN_succ, Tm.liftN_zero, Arith.Tm.val,
    Arith.push_zero, Arith.push_succ, val_nm]
  constructor
  · rintro ⟨a, -, b, -, c, -, h, hp⟩; exact ⟨a, b, c, h, hp⟩
  · rintro ⟨a, b, c, h, hp⟩
    rw [h]
    exact ⟨a, bnd hM (rp hM (lp hM)), b, bnd hM (rp hM (rp hM (lp hM))),
      c, bnd hM (rp hM (rp hM (rr hM))), rfl, hp⟩

theorem holds_tag4 (n : Nat) (t : Tm) (p : Fm) (ν : Nat → Num M) (μ : Nat → Real M) :
    (tag4 n t p).holds ν μ ↔ ∃ a b c d, t.val ν = pair (numV n) (pair a (pair b (pair c d))) ∧
      p.holds (push d (push c (push b (push a ν)))) μ := by
  simp only [tag4, holds_exLe, Fm.holds, Tm.val_liftN_succ, Tm.liftN_zero, Arith.Tm.val,
    Arith.push_zero, Arith.push_succ, val_nm]
  constructor
  · rintro ⟨a, -, b, -, c, -, d, -, h, hp⟩; exact ⟨a, b, c, d, h, hp⟩
  · rintro ⟨a, b, c, d, h, hp⟩
    rw [h]
    exact ⟨a, bnd hM (rp hM (lp hM)), b, bnd hM (rp hM (rp hM (lp hM))),
      c, bnd hM (rp hM (rp hM (rp hM (lp hM)))), d, bnd hM (rp hM (rp hM (rp hM (rr hM)))),
      rfl, hp⟩

theorem holds_tag5 (n : Nat) (t : Tm) (p : Fm) (ν : Nat → Num M) (μ : Nat → Real M) :
    (tag5 n t p).holds ν μ ↔ ∃ a b c d e,
      t.val ν = pair (numV n) (pair a (pair b (pair c (pair d e)))) ∧
      p.holds (push e (push d (push c (push b (push a ν))))) μ := by
  simp only [tag5, holds_exLe, Fm.holds, Tm.val_liftN_succ, Tm.liftN_zero, Arith.Tm.val,
    Arith.push_zero, Arith.push_succ, val_nm]
  constructor
  · rintro ⟨a, -, b, -, c, -, d, -, e, -, h, hp⟩; exact ⟨a, b, c, d, e, h, hp⟩
  · rintro ⟨a, b, c, d, e, h, hp⟩
    rw [h]
    exact ⟨a, bnd hM (rp hM (lp hM)), b, bnd hM (rp hM (rp hM (lp hM))),
      c, bnd hM (rp hM (rp hM (rp hM (lp hM)))), d, bnd hM (rp hM (rp hM (rp hM (rp hM (lp hM))))),
      e, bnd hM (rp hM (rp hM (rp hM (rp hM (rr hM))))), rfl, hp⟩

theorem holds_at (x i v : Tm) (ν : Nat → Num M) (μ : Nat → Real M) :
    (at_ x i v).holds ν μ ↔ At (x.val ν) (i.val ν) (v.val ν) := by
  simp only [at_, holds_dec2 hM, holds_ent, Arith.Tm.val, Arith.push_zero, Tm.val_liftN_succ,
    Tm.liftN_zero, At]

theorem holds_len (x n : Tm) (ν : Nat → Num M) (μ : Nat → Real M) :
    (len x n).holds ν μ ↔ Len (x.val ν) (n.val ν) := by
  simp only [len, holds_exLe, Fm.holds, Tm.val_liftN_succ, Tm.liftN_zero, Arith.Tm.val,
    Arith.push_zero, Len]
  constructor
  · rintro ⟨b, -, h⟩; exact ⟨b, h⟩
  · rintro ⟨b, h⟩; rw [h]; exact ⟨b, bnd hM (rr hM), rfl⟩

theorem le_of_at {x i v : Num M} (h : At x i v) : le v x := by
  obtain ⟨n, b, rfl, he, -⟩ := h
  exact rp hM (Model.beta_le hM he)

theorem le_of_len {x n : Num M} (h : Len x n) : le n x := by
  obtain ⟨b, rfl⟩ := h
  exact lp hM

theorem holds_exAt (x i : Tm) (p : Fm) (ν : Nat → Num M) (μ : Nat → Real M) :
    (exAt x i p).holds ν μ ↔ ∃ v, At (x.val ν) (i.val ν) v ∧ p.holds (push v ν) μ := by
  simp only [exAt, holds_exLe, Fm.holds, holds_at hM, Tm.val_liftN_succ, Tm.liftN_zero,
    Arith.Tm.val, Arith.push_zero]
  constructor
  · rintro ⟨v, -, h, hp⟩; exact ⟨v, h, hp⟩
  · rintro ⟨v, h, hp⟩; exact ⟨v, bnd hM (le_of_at hM h), h, hp⟩

theorem holds_allAt (x : Tm) (p : Fm) (ν : Nat → Num M) (μ : Nat → Real M) :
    (allAt x p).holds ν μ ↔ ∃ n, Len (x.val ν) n ∧
      ∀ i, below i n → ∃ v, At (x.val ν) i v ∧ p.holds (push v (push i (push n ν))) μ := by
  simp only [allAt, holds_exLe, Fm.holds, holds_len hM, holds_exAt hM, Tm.val_liftN_succ,
    Tm.liftN_zero, Arith.Tm.val, Arith.push_zero]
  constructor
  · rintro ⟨n, -, h, hp⟩; exact ⟨n, h, hp⟩
  · rintro ⟨n, h, hp⟩; exact ⟨n, bnd hM (le_of_len hM h), h, hp⟩

theorem holds_someAt (x : Tm) (p : Fm) (ν : Nat → Num M) (μ : Nat → Real M) :
    (someAt x p).holds ν μ ↔ ∃ n, Len (x.val ν) n ∧
      ∃ i, below i n ∧ ∃ v, At (x.val ν) i v ∧ p.holds (push v (push i (push n ν))) μ := by
  simp only [someAt, holds_exLe, Fm.holds, holds_len hM, holds_exAt hM, Tm.val_liftN_succ,
    Tm.liftN_zero, Arith.Tm.val, Arith.push_zero]
  constructor
  · rintro ⟨n, -, h, hp⟩; exact ⟨n, h, hp⟩
  · rintro ⟨n, h, hp⟩; exact ⟨n, bnd hM (le_of_len hM h), h, hp⟩

theorem ent_unique {c i v w : Num M} (hv : Ent c i v) (hw : Ent c i w) : v = w := by
  rcases Z2BM4.DiagramPairing.below_trichotomy hM v w with h | h | h
  · exact absurd hv.1 (hw.2 v h)
  · exact h
  · exact absurd hw.1 (hv.2 w h)

theorem at_unique {x i v w : Num M} (hv : At x i v) (hw : At x i w) : v = w := by
  obtain ⟨n, b, rfl, hv⟩ := hv
  obtain ⟨n', b', h, hw⟩ := hw
  obtain ⟨-, rfl⟩ := Z2BM4.DiagramPairing.injective hM h
  exact ent_unique hM hv hw

theorem len_unique {x n m : Num M} (hn : Len x n) (hm : Len x m) : n = m := by
  obtain ⟨b, rfl⟩ := hn
  obtain ⟨b', h⟩ := hm
  exact (Z2BM4.DiagramPairing.injective hM h).1

end Meaning

end OneYBounds.Form
