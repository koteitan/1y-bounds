import OneYBounds.Supply

/-!
# Formulas for the soundness of the checker

The soundness of the checker inside a model (docs/task.md 1-3-4-3-1) is an
induction on the lines of a certificate. Its invariant says that there is a
labelling `E` of term codes, a set of pairs `(t, v)`, such that

* `E` is a function with labels as values (`Func`, `Dom`);
* `E` maps each generator `gen i` to the given label `G i` (`Base`);
* whenever `E` labels a witness term of an instance `I`, all conclusions of
  `I` are true under `E` (`Fresh`);
* the facts of the lines below `m` are true under `E` (`Lines`).

This file gives the formulas of the invariant (`qF`) and of the sets that the
proof builds by comprehension, with their meaning in a model of `Z2`.
-/

namespace OneYBounds.SoundForm

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Arith (Tm Fm push)
open Form Check Supply
open Z2BM4.DiagramColumns (Num Real below member pair succ)

/-! ## Formulas; set variables are given by their indices -/

/-- `F` maps `i` to `v`. -/
def valF (F : Nat) (i v : Tm) : Fm := .mem (pr i v) F

/-- `F` is a function. -/
def funcF (F : Nat) : Fm :=
  .all (.all (.all (.imp (valF F (.var 2) (.var 1))
    (.imp (valF F (.var 2) (.var 0)) (.eq (.var 1) (.var 0))))))

/-- The values of `E` lie in `A`. -/
def domF (E A : Nat) : Fm := .all (.all (.imp (valF E (.var 1) (.var 0)) (.mem (.var 0) A)))

/-- `E` maps `gen i` to `G i` for `i < size`. -/
def baseF (E G : Nat) (size : Tm) : Fm :=
  .ball size (.ex (.and (valF G (.var 1) (.var 0)) (valF E (genT (.var 1)) (.var 0))))

/-- The fact `ψ` is true under `E`, with the order `P` and the relation `R`. -/
def trueF (E P R : Nat) (ψ : Tm) : Fm :=
  .or (tag2 1 ψ (.ex (.ex (.and (valF E (.var 3) (.var 1)) (.and (valF E (.var 2) (.var 0))
      (.mem (pr (.var 1) (.var 0)) P))))))
    (tag4 2 ψ (.ex (.ex (.ex (.and (valF E (.var 5) (.var 2)) (.and (valF E (.var 4) (.var 1))
      (.and (valF E (.var 3) (.var 0))
        (.mem (pr (.var 6) (pr (.var 2) (pr (.var 1) (.var 0)))) R))))))))

/-- All conclusions of the instance `I` are true under `E`. -/
def conclHoldF (E P R : Nat) (I : Tm) : Fm :=
  dec8 I (.all (.imp (concl (Tm.liftN 9 I) (.var 0) (.var 8) (.var 7) (.var 6) (.var 2) (.var 1))
    (trueF E P R (.var 0))))

/-- Every instance whose witness terms `E` labels has its conclusions true. -/
def freshF (E P R : Nat) : Fm :=
  .all (.all (.all (.imp (valF E (witT (.var 2) (.var 1)) (.var 0)) (conclHoldF E P R (.var 2)))))

/-- The facts of the lines `j < m` of `L` with `j < n` are true under `E`. -/
def linesF (E P R : Nat) (L m n : Tm) : Fm :=
  .ball m (.imp (.lt (.var 0) (Tm.liftN 1 n)) (exAt (Tm.liftN 1 L) (.var 0)
    (.all (.imp (factOf (.var 1) (.var 0)) (trueF E P R (.var 0))))))

/-- The invariant at `m`, with sets `G = 0`, `A = 1`, `P = 2`, `R = 3`. -/
def qF (L m n size : Tm) : Fm :=
  .exS (.and (funcF 0) (.and (domF 0 2) (.and (baseF 0 1 size) (.and (freshF 0 3 4)
    (linesF 0 3 4 L m n)))))

/-- The pairs `(gen i, v)` with `i < size` and `G i = v`; the element is variable `0`. -/
def baseSetF (G : Nat) (size : Tm) : Fm :=
  .ex (.ex (.and (.eq (.var 2) (pr (genT (.var 1)) (.var 0)))
    (.and (.lt (.var 1) (Tm.liftN 2 size)) (valF G (.var 1) (.var 0)))))

/-- The pairs `(i, v)` with `E (fl i) = v`; the element is variable `0`. -/
def compSetF (E : Nat) (fl : Tm) : Fm :=
  .ex (.ex (.and (.eq (.var 2) (pr (.var 1) (.var 0)))
    (exAt (Tm.liftN 2 fl) (.var 1) (valF E (.var 0) (.var 1)))))

/-- `E` together with the pairs `(wit I i, W i)` for `cut ≤ i < size`; the
element is variable `0`. -/
def extSetF (E W : Nat) (I cut size : Tm) : Fm :=
  .or (.mem (.var 0) E) (.ex (.ex (.and (.eq (.var 2) (pr (witT (Tm.liftN 2 I) (.var 1)) (.var 0)))
    (.and (.not (.lt (.var 1) (Tm.liftN 2 cut)))
      (.and (.lt (.var 1) (Tm.liftN 2 size)) (valF W (.var 1) (.var 0)))))))

/-! ## Meaning -/

section Meaning

variable {M : Structure.{0,0,0,0} sig}

/-- The values of `E` are labels. -/
def Dom (S : Data M) (E : Real M) : Prop := ∀ t v, Val E t v → S.InA v

/-- `E` maps `gen i` to `G i` for `i < size`. -/
def Base (G : Real M) (size : Num M) (E : Real M) : Prop :=
  ∀ i, below i size → ∃ v, Val G i v ∧ Val E (genV i) v

/-- The fact `ψ` is true under `E`. -/
def TrueE (S : Data M) (E : Real M) (ψ : Num M) : Prop :=
  (∃ a b, ψ = pair (numV 1) (pair a b) ∧ ∃ va vb, Val E a va ∧ Val E b vb ∧ S.Lt va vb) ∨
  (∃ k a b c, ψ = pair (numV 2) (pair k (pair a (pair b c))) ∧
    ∃ va vb vc, Val E a va ∧ Val E b vb ∧ Val E c vc ∧ S.R k va vb vc)

/-- All conclusions of the instance `I` are true under `E`. -/
def ConclHold (S : Data M) (E : Real M) (I : Num M) : Prop :=
  ∃ size al cut K θ β fl nl,
    I = pair size (pair al (pair cut (pair K (pair θ (pair β (pair fl nl)))))) ∧
    ∀ φ, Concl I φ size al cut fl nl → TrueE S E φ

/-- Every instance whose witness terms `E` labels has its conclusions true. -/
def Fresh (S : Data M) (E : Real M) : Prop :=
  ∀ I i v, Val E (witV I i) v → ConclHold S E I

/-- The facts of the lines `j < m` of `L` with `j < n` are true under `E`. -/
def Lines (S : Data M) (E : Real M) (L m n : Num M) : Prop :=
  ∀ j, below j m → below j n → ∃ y, At L j y ∧ ∀ ψ, FactOf y ψ → TrueE S E ψ

/-- The invariant at `m`. -/
def Q (S : Data M) (G : Real M) (L m n size : Num M) : Prop :=
  ∃ E, Supply.Func E ∧ Dom S E ∧ Base G size E ∧ Fresh S E ∧ Lines S E L m n

variable (hM : Theory.Models M Z2)
include hM

variable {S : Data M} {ν : Nat → Num M} {μ : Nat → Real M}

omit hM in
theorem holds_valF (F : Nat) (i v : Tm) :
    (valF F i v).holds ν μ ↔ Val (μ F) (i.val ν) (v.val ν) := Iff.rfl

omit hM in
theorem holds_funcF (F : Nat) : (funcF F).holds ν μ ↔ Supply.Func (μ F) := by
  simp only [funcF, Fm.holds, holds_valF, Arith.Tm.val, Arith.push_zero, Arith.push_succ,
    Supply.Func]

omit hM in
theorem holds_domF (E A : Nat) (hA : μ A = S.al) : (domF E A).holds ν μ ↔ Dom S (μ E) := by
  simp only [domF, Fm.holds, holds_valF, Arith.Tm.val, Arith.push_zero, Arith.push_succ, Dom,
    Data.InA, hA]

omit hM in
theorem holds_baseF (E G : Nat) (size : Tm) :
    (baseF E G size).holds ν μ ↔ Base (μ G) (size.val ν) (μ E) := by
  simp only [baseF, Fm.holds, holds_valF, Arith.Tm.val, val_genT, Arith.push_zero,
    Arith.push_succ, Base]

theorem holds_trueF (E P R : Nat) (ψ : Tm) (hP : μ P = S.pr) (hR : μ R = S.rr) :
    (trueF E P R ψ).holds ν μ ↔ TrueE S (μ E) (ψ.val ν) := by
  simp only [trueF, Fm.holds, holds_tag2 hM, holds_tag4 hM, holds_valF, Arith.Tm.val,
    Arith.push_zero, Arith.push_succ, TrueE, Data.Lt, Data.R, Val, hP, hR]

theorem holds_conclHoldF (E P R : Nat) (I : Tm) (hP : μ P = S.pr) (hR : μ R = S.rr) :
    (conclHoldF E P R I).holds ν μ ↔ ConclHold S (μ E) (I.val ν) := by
  simp only [conclHoldF, Fm.holds, holds_dec8 hM, holds_concl hM, holds_trueF hM E P R _ hP hR,
    Arith.Tm.val, Tm.val_liftN_succ, Tm.liftN_zero, Arith.push_zero, Arith.push_succ, ConclHold]

theorem holds_freshF (E P R : Nat) (hP : μ P = S.pr) (hR : μ R = S.rr) :
    (freshF E P R).holds ν μ ↔ Fresh S (μ E) := by
  simp only [freshF, Fm.holds, holds_valF, holds_conclHoldF hM E P R _ hP hR, Arith.Tm.val,
    val_witT, Arith.push_zero, Arith.push_succ, Fresh]

theorem holds_linesF (E P R : Nat) (L m n : Tm) (hP : μ P = S.pr) (hR : μ R = S.rr) :
    (linesF E P R L m n).holds ν μ ↔ Lines S (μ E) (L.val ν) (m.val ν) (n.val ν) := by
  simp only [linesF, Fm.holds, holds_exAt hM, holds_factOf hM, holds_trueF hM E P R _ hP hR,
    Arith.Tm.val, Tm.val_liftN_succ, Tm.liftN_zero, Arith.push_zero, Arith.push_succ, Lines]

theorem holds_qF (L m n size : Tm) (hA : μ 1 = S.al) (hP : μ 2 = S.pr) (hR : μ 3 = S.rr) :
    (qF L m n size).holds ν μ ↔ Q S (μ 0) (L.val ν) (m.val ν) (n.val ν) (size.val ν) := by
  simp only [qF, Fm.holds]
  refine exists_congr fun E => ?_
  rw [holds_funcF, holds_domF 0 2 (S := S) (by simpa using hA), holds_baseF,
    holds_freshF hM 0 3 4 (S := S) (by simpa using hP) (by simpa using hR),
    holds_linesF hM 0 3 4 L m n (S := S) (by simpa using hP) (by simpa using hR)]
  rfl

omit hM in
theorem holds_baseSetF (G : Nat) (size : Tm) :
    (baseSetF G size).holds ν μ ↔
      ∃ i v, ν 0 = pair (genV i) v ∧ below i (size.val ν) ∧ Val (μ G) i v := by
  simp only [baseSetF, Fm.holds, holds_valF, Arith.Tm.val, val_genT, Tm.val_liftN_succ,
    Tm.liftN_zero, Arith.push_zero, Arith.push_succ]

theorem holds_compSetF (E : Nat) (fl : Tm) :
    (compSetF E fl).holds ν μ ↔
      ∃ i v, ν 0 = pair i v ∧ ∃ t, At (fl.val ν) i t ∧ Val (μ E) t v := by
  simp only [compSetF, Fm.holds, holds_exAt hM, holds_valF, Arith.Tm.val, Tm.val_liftN_succ,
    Tm.liftN_zero, Arith.push_zero, Arith.push_succ]

omit hM in
theorem holds_extSetF (E W : Nat) (I cut size : Tm) :
    (extSetF E W I cut size).holds ν μ ↔
      member (ν 0) (μ E) ∨ ∃ i w, ν 0 = pair (witV (I.val ν) i) w ∧ ¬ below i (cut.val ν) ∧
        below i (size.val ν) ∧ Val (μ W) i w := by
  simp only [extSetF, Fm.holds, holds_valF, Arith.Tm.val, val_witT, Tm.val_liftN_succ,
    Tm.liftN_zero, Arith.push_zero, Arith.push_succ]

end Meaning

end OneYBounds.SoundForm
