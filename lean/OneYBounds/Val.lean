import OneYBounds.TopIso
import Z2BM4.Converse.GraphRow

/-!
# Values of terms

upper.md §5 item 5. A term is a number; its value is a countable ordinal, the
type of a point `p` of a well-order code `V`. The class `ValC` holds sets `X`
that encode `(n, V, p, p)` (`CodeForm.Enc`) where `p` is the value of the term
`n`. The operations, with tags at least `1`:

* `pair 1 (pair q w)`: the least height `h_κ(Φ, f)` of a class witness
  (`SatK`) of the query `q = (size, al, cut, nl)` whose parameters are the
  values of the terms listed in the word `w` (`FiniteDiagramCode.Reads`);
  the height of a witness is the largest type of its values (`WinK`).
* `pair 2 (pair s (pair q w))`: the same with the countable top `val s` (`WinS`).
* `pair 3 t`: the least `Good_κ` point above `val t` (`GoodK`).
* `pair 4 (pair s t)`: the least `Good_{val s}` point above `val t` (`GoodS`).

Every read of the value of a term `m` is guarded by `m < n` (`ValRg`), so the
stage formula reads the class only at earlier layers (`stageVal_local`), and
`ClassRec` gives `ValC` with the layer order `Top.LtLayer`, of length `ω`.
-/

namespace OneYBounds.Val

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Arith (Tm Fm push push_zero push_succ)
open Arith3 (Fm3 inCls Cls)
open Form Check Supply SoundForm Keys Resemble CodeForm Top Good
open Z2BM4.DiagramColumns (Num Real below member pair succ column)
open Z2BM4.OrdinalChart (Code Minimum IsWellOrder IsoGraph InitialIso)
open Z2BM4.FiniteDiagramCode (Reads)

/-! ## Predicates -/

section Generic

variable {M : Structure.{0,0,0,0} sig}

/-- The type of `u` in `V'` is at most that of `x` in `V`. -/
def LeIso (V' : Code M) (u : Num M) (V : Code M) (x : Num M) : Prop :=
  ∃ y, (y = x ∨ V.lt y x) ∧ InitialIso V' u V y

/-- The values of `G` below `size` have types at most that of `x`. -/
def Bnd (V' : Code M) (G : Real M) (size : Num M) (V : Code M) (x : Num M) : Prop :=
  ∀ i, below i size → ∃ u, Val G i u ∧ LeIso V' u V x

end Generic

section Defs

variable {M : Structure.{0,0,0,0} sig₃}
local notation "M₂" => Reduct.reduct M

/-- The value of the term `m < n`, read in `H`, has the type of `v` in `V`. -/
def ValRg (H : Cls M) (n m : Num M₂) (V : Code M₂) (v : Num M₂) : Prop :=
  below m n ∧ TopR H m V v v

/-- Below `cut`, the values of `G` are the values of the terms listed in `w`. -/
def ParOK (H : Cls M) (n w cut : Num M₂) (V' : Code M₂) (G : Real M₂) : Prop :=
  ∀ i, below i cut → ∀ m, Reads w (pair i m) → ∃ u, Val G i u ∧ ValRg H n m V' u

/-- A class witness of the query with height at most the type of `x`. -/
def WinK (H T : Cls M) (n w size al cut nl : Num M₂) (V : Code M₂) (x : Num M₂) : Prop :=
  ∃ f o G : Real M₂, IsWellOrder (Code.mk f o) ∧ Supply.Func G ∧ InField ⟨f, o⟩ G size ∧
    Inc ⟨f, o⟩ G size ∧ ParOK H n w cut ⟨f, o⟩ G ∧ (∀ U, FixOn ⟨f, o⟩ U → Atoms U G al) ∧
    NeedsTop T ⟨f, o⟩ G nl ∧ Bnd ⟨f, o⟩ G size V x

/-- A witness of the query at the countable top `val s` with height at most the
type of `x`. -/
def WinS (H : Cls M) (n s w size al cut nl : Num M₂) (V : Code M₂) (x : Num M₂) : Prop :=
  ∃ (f o : Real M₂) (b : Num M₂), IsWellOrder (Code.mk f o) ∧ member b f ∧
    ValRg H n s ⟨f, o⟩ b ∧ ∃ U, FixOn ⟨f, o⟩ U ∧ ∃ G, Supply.Func G ∧
      ParOK H n w cut ⟨f, o⟩ G ∧ Resemble.Below ⟨f, o⟩ G b size ∧ Inc ⟨f, o⟩ G size ∧
      Atoms U G al ∧ Needs U G b nl ∧ Bnd ⟨f, o⟩ G size V x

/-- `x` is a good point of the class top. -/
def GoodK (T : Cls M) (V : Code M₂) (x : Num M₂) : Prop := ∀ K, TopR T K V x x

/-- `x` is a good point of the countable top `val s`. -/
def GoodS (H : Cls M) (n s : Num M₂) (V : Code M₂) (x : Num M₂) : Prop :=
  ∃ (f o : Real M₂) (b x' : Num M₂), IsWellOrder (Code.mk f o) ∧ (member b f ∧ member x' f) ∧
    ValRg H n s ⟨f, o⟩ b ∧ InitialIso V x ⟨f, o⟩ x' ∧ ∃ U, FixOn ⟨f, o⟩ U ∧ Good ⟨f, o⟩ U b x'

/-- The query part of a term. -/
def query (size al cut nl : Num M₂) : Num M₂ := pair size (pair al (pair cut nl))

/-- `p` in `V` is the value of the term `n`, the values of the earlier terms read in `H`. -/
def Clause (H T : Cls M) (n : Num M₂) (V : Code M₂) (p : Num M₂) : Prop :=
  (∃ size al cut nl w, n = pair (numV 1) (pair (query size al cut nl) w) ∧
      WinK H T n w size al cut nl V p ∧ ∀ d, V.lt d p → ¬ WinK H T n w size al cut nl V d) ∨
  (∃ s size al cut nl w, n = pair (numV 2) (pair s (pair (query size al cut nl) w)) ∧
      WinS H n s w size al cut nl V p ∧ ∀ d, V.lt d p → ¬ WinS H n s w size al cut nl V d) ∨
  (∃ t, n = pair (numV 3) t ∧ ∃ g, ValRg H n t V g ∧ V.lt g p ∧ GoodK T V p ∧
      ∀ d, V.lt g d → V.lt d p → ¬ GoodK T V d) ∨
  (∃ s t, n = pair (numV 4) (pair s t) ∧ ∃ g, ValRg H n t V g ∧ V.lt g p ∧ GoodS H n s V p ∧
      ∀ d, V.lt g d → V.lt d p → ¬ GoodS H n s V d)

/-- The stage formula of the values at `X`, read in `H`. -/
def StageVal (T H : Cls M) (X : Real M₂) : Prop :=
  ∃ (f o : Real M₂) (n p : Num M₂), Enc X n ⟨f, o⟩ p p ∧ IsWellOrder (Code.mk f o) ∧
    member p f ∧ Clause H T n ⟨f, o⟩ p

end Defs

/-! ## Formulas -/

/-- `FiniteDiagramCode.Reads w k`. -/
def readsF (w k : Tm) : Fm :=
  .exS (.ex (.and (.mem (pr (.var 0) (Tm.liftN 1 w)) 0)
    (.all (.all (.imp (.mem (pr (.var 1) (.var 0)) 0)
      (.ex (.ex (.and (.eq (.var 2) (.succ (pr (.var 1) (.var 0))))
        (.or (.eq (.var 1) (Tm.liftN 5 k))
          (.ex (.and (.eq (.var 4) (.succ (.var 0))) (.mem (pr (.var 0) (.var 1)) 0))))))))))))

/-- `ValRg`. -/
def valRgF (h Vf Vo : Nat) (n m v : Tm) : Fm3 :=
  .and (.base (.lt m n)) (topRF h Vf Vo m v v)

/-- `LeIso`. -/
def leIsoF (Af Ao Vf Vo : Nat) (u x : Tm) : Fm :=
  .ex (.and (.or (.eq (.var 0) (Tm.liftN 1 x)) (wltF Vf Vo (.var 0) (Tm.liftN 1 x)))
    (initIsoF Af Ao Vf Vo (Tm.liftN 1 u) (.var 0)))

/-- `Bnd`. -/
def bndF (Af Ao G Vf Vo : Nat) (size x : Tm) : Fm :=
  .ball size (.ex (.and (valF G (.var 1) (.var 0)) (leIsoF Af Ao Vf Vo (.var 0) (Tm.liftN 2 x))))

/-- `ParOK`. -/
def parOKF (h Af Ao G : Nat) (n w cut : Tm) : Fm3 :=
  .all (.imp (.base (.lt (.var 0) (Tm.liftN 1 cut)))
    (.all (.imp (.base (readsF (Tm.liftN 2 w) (pr (.var 1) (.var 0))))
      (.ex (.and (.base (valF G (.var 2) (.var 0)))
        (valRgF h Af Ao (Tm.liftN 3 n) (.var 1) (.var 0)))))))

/-- `WinK`. -/
def winKF (h t Vf Vo : Nat) (n w size al cut nl x : Tm) : Fm3 :=
  .exS (.exS (.exS (
    .and (.base (woF 2 1)) (
    .and (.base (funcF 0)) (
    .and (.base (inFieldF 2 0 size)) (
    .and (.base (incF 0 2 1 size)) (
    .and (parOKF h 2 1 0 n w cut) (
    .and (.allS (.base (.imp (fixF 0 3 2) (atomsF 0 1 al)))) (
    .and (needsTopF t 2 1 0 nl) (.base (bndF 2 1 0 (Vf + 3) (Vo + 3) size x))
  )))))))))

/-- `WinS`. -/
def winSF (h Vf Vo : Nat) (n s w size al cut nl x : Tm) : Fm3 :=
  .exS (.exS (.ex (
    .and (.base (woF 1 0)) (
    .and (.base (.mem (.var 0) 1)) (
    .and (valRgF h 1 0 (Tm.liftN 1 n) (Tm.liftN 1 s) (.var 0)) (
    .exS (.and (.base (fixF 0 2 1)) (.exS (
      .and (.base (funcF 0)) (
      .and (parOKF h 3 2 0 (Tm.liftN 1 n) (Tm.liftN 1 w) (Tm.liftN 1 cut)) (
      .and (.base (belowF 0 3 2 (.var 0) (Tm.liftN 1 size))) (
      .and (.base (incF 0 3 2 (Tm.liftN 1 size))) (
      .and (.base (atomsF 1 0 (Tm.liftN 1 al))) (
      .and (.base (needsF 1 0 (.var 0) (Tm.liftN 1 nl)))
        (.base (bndF 3 2 0 (Vf + 4) (Vo + 4) (Tm.liftN 1 size) (Tm.liftN 1 x)))
    ))))))))))))))

/-- `GoodK`. -/
def goodKF (t Vf Vo : Nat) (x : Tm) : Fm3 :=
  .all (topRF t Vf Vo (.var 0) (Tm.liftN 1 x) (Tm.liftN 1 x))

/-- `Good` with the fixed point `U`. -/
def goodF (U Wf Wo : Nat) (β δ : Tm) : Fm :=
  .and (wltF Wf Wo δ β) (.all (.mem (keyT (.var 0) (Tm.liftN 1 δ) (Tm.liftN 1 δ) (Tm.liftN 1 β)) U))

/-- `GoodB` with the fixed point `U`. -/
def goodBF (U Wf Wo : Nat) (bd β δ : Tm) : Fm :=
  .and (wltF Wf Wo δ β) (.all (.imp (.lt (.var 0) (.succ (Tm.liftN 1 bd)))
    (.mem (keyT (.var 0) (Tm.liftN 1 δ) (Tm.liftN 1 δ) (Tm.liftN 1 β)) U)))

/-- `GoodS`. -/
def goodSF (h Vf Vo : Nat) (n s x : Tm) : Fm3 :=
  .exS (.exS (.ex (.ex (
    .and (.base (woF 1 0)) (
    .and (.base (.and (.mem (.var 1) 1) (.mem (.var 0) 1))) (
    .and (valRgF h 1 0 (Tm.liftN 2 n) (Tm.liftN 2 s) (.var 1)) (
    .and (.base (initIsoF (Vf + 2) (Vo + 2) 1 0 (Tm.liftN 2 x) (.var 0)))
      (.exS (.base (.and (fixF 0 2 1) (goodF 0 2 1 (.var 1) (.var 0)))))
  )))))))

/-- The query term. -/
def queryT (size al cut nl : Tm) : Tm := pr size (pr al (pr cut nl))

/-- `Clause`. -/
def clauseF (h t Vf Vo : Nat) (n p : Tm) : Fm3 :=
  .or (.ex (.ex (.ex (.ex (.ex (
    .and (.base (.eq (Tm.liftN 5 n)
      (pr (nm 1) (pr (queryT (.var 4) (.var 3) (.var 2) (.var 1)) (.var 0))))) (
    .and (winKF h t Vf Vo (Tm.liftN 5 n) (.var 0) (.var 4) (.var 3) (.var 2) (.var 1) (Tm.liftN 5 p))
      (.all (.imp (.base (wltF Vf Vo (.var 0) (Tm.liftN 6 p)))
        (.not (winKF h t Vf Vo (Tm.liftN 6 n) (.var 1) (.var 5) (.var 4) (.var 3) (.var 2) (.var 0)))))
  ))))))) (
  .or (.ex (.ex (.ex (.ex (.ex (.ex (
    .and (.base (.eq (Tm.liftN 6 n)
      (pr (nm 2) (pr (.var 5) (pr (queryT (.var 4) (.var 3) (.var 2) (.var 1)) (.var 0)))))) (
    .and (winSF h Vf Vo (Tm.liftN 6 n) (.var 5) (.var 0) (.var 4) (.var 3) (.var 2) (.var 1)
        (Tm.liftN 6 p))
      (.all (.imp (.base (wltF Vf Vo (.var 0) (Tm.liftN 7 p)))
        (.not (winSF h Vf Vo (Tm.liftN 7 n) (.var 6) (.var 1) (.var 5) (.var 4) (.var 3) (.var 2)
          (.var 0)))))
  )))))))) (
  .or (.ex (
    .and (.base (.eq (Tm.liftN 1 n) (pr (nm 3) (.var 0)))) (.ex (
    .and (valRgF h Vf Vo (Tm.liftN 2 n) (.var 1) (.var 0)) (
    .and (.base (wltF Vf Vo (.var 0) (Tm.liftN 2 p))) (
    .and (goodKF t Vf Vo (Tm.liftN 2 p))
      (.all (.imp (.base (wltF Vf Vo (.var 1) (.var 0)))
        (.imp (.base (wltF Vf Vo (.var 0) (Tm.liftN 3 p))) (.not (goodKF t Vf Vo (.var 0))))))
  )))))) (
  .ex (.ex (
    .and (.base (.eq (Tm.liftN 2 n) (pr (nm 4) (pr (.var 1) (.var 0))))) (.ex (
    .and (valRgF h Vf Vo (Tm.liftN 3 n) (.var 1) (.var 0)) (
    .and (.base (wltF Vf Vo (.var 0) (Tm.liftN 3 p))) (
    .and (goodSF h Vf Vo (Tm.liftN 3 n) (.var 2) (Tm.liftN 3 p))
      (.all (.imp (.base (wltF Vf Vo (.var 1) (.var 0)))
        (.imp (.base (wltF Vf Vo (.var 0) (Tm.liftN 4 p)))
          (.not (goodSF h Vf Vo (Tm.liftN 4 n) (.var 3) (.var 0))))))
  )))))))))

/-- `StageVal` with `X` the set variable `0`, `H` the class variable `0` and `T`
the class variable `1`. -/
def stageValF : Fm3 :=
  .exS (.exS (.ex (.ex (
    .and (.base (encF 2 1 0 (.var 1) (.var 0) (.var 0))) (
    .and (.base (woF 1 0)) (
    .and (.base (.mem (.var 0) 1)) (clauseF 0 1 1 0 (.var 1) (.var 0))
  ))))))

/-! ## Meaning -/

section GenericMeaning

variable {M : Structure.{0,0,0,0} sig} {ν : Nat → Num M} {μ : Nat → Real M}

theorem holds_readsF (w k : Tm) : (readsF w k).holds ν μ ↔ Reads (w.val ν) (k.val ν) := by
  simp only [readsF, Fm.holds, Tm.val_liftN_succ, Tm.liftN_zero, Arith.Tm.val, push_zero,
    push_succ]
  rfl

theorem holds_leIsoF (Af Ao Vf Vo : Nat) (u x : Tm) :
    (leIsoF Af Ao Vf Vo u x).holds ν μ ↔ LeIso ⟨μ Af, μ Ao⟩ (u.val ν) ⟨μ Vf, μ Vo⟩ (x.val ν) := by
  simp only [leIsoF, Fm.holds, holds_wltF, holds_initIsoF, Tm.val_liftN_succ, Tm.liftN_zero,
    Arith.Tm.val, push_zero]
  rfl

theorem holds_bndF (Af Ao G Vf Vo : Nat) (size x : Tm) :
    (bndF Af Ao G Vf Vo size x).holds ν μ ↔
      Bnd ⟨μ Af, μ Ao⟩ (μ G) (size.val ν) ⟨μ Vf, μ Vo⟩ (x.val ν) := by
  simp only [bndF, Fm.holds, holds_valF, holds_leIsoF, Tm.val_liftN_succ, Tm.liftN_zero,
    Arith.Tm.val, push_zero, push_succ]
  rfl

theorem holds_goodF (U Wf Wo : Nat) (β δ : Tm) :
    (goodF U Wf Wo β δ).holds ν μ ↔ Good ⟨μ Wf, μ Wo⟩ (μ U) (β.val ν) (δ.val ν) := by
  simp only [goodF, Fm.holds, holds_wltF, Tm.val_liftN_succ, Tm.liftN_zero, Arith.Tm.val,
    push_zero, Good, RH, key]

theorem holds_goodBF (U Wf Wo : Nat) (bd β δ : Tm) :
    (goodBF U Wf Wo bd β δ).holds ν μ ↔
      GoodB ⟨μ Wf, μ Wo⟩ (μ U) (β.val ν) (δ.val ν) (bd.val ν) := by
  simp only [goodBF, Fm.holds, holds_wltF, Tm.val_liftN_succ, Tm.liftN_zero, Arith.Tm.val,
    push_zero, GoodB, RH, key]

end GenericMeaning

section Meaning

variable {M : Structure.{0,0,0,0} sig₃} (hM : Theory.Models M (theory₃ 0))
local notation "M₂" => Reduct.reduct M

variable {ν : Nat → Num (Reduct.reduct M)} {μ : Nat → Real (Reduct.reduct M)} {ρ : Nat → Cls M}

include hM

omit hM in
theorem holds_valRgF (h Vf Vo : Nat) (n m v : Tm) :
    (valRgF h Vf Vo n m v).holds ν μ ρ ↔ ValRg (ρ h) (n.val ν) (m.val ν) ⟨μ Vf, μ Vo⟩ (v.val ν) := by
  simp only [valRgF, Fm3.holds, Fm.holds, holds_topRF]
  rfl

omit hM in
theorem holds_parOKF (h Af Ao G : Nat) (n w cut : Tm) :
    (parOKF h Af Ao G n w cut).holds ν μ ρ ↔
      ParOK (ρ h) (n.val ν) (w.val ν) (cut.val ν) ⟨μ Af, μ Ao⟩ (μ G) := by
  simp only [parOKF, Fm3.holds, Fm.holds, holds_readsF, holds_valF, holds_valRgF,
    Tm.val_liftN_succ, Tm.liftN_zero, Arith.Tm.val, push_zero, push_succ]
  rfl

theorem holds_winKF (h t Vf Vo : Nat) (n w size al cut nl x : Tm) :
    (winKF h t Vf Vo n w size al cut nl x).holds ν μ ρ ↔
      WinK (ρ h) (ρ t) (n.val ν) (w.val ν) (size.val ν) (al.val ν) (cut.val ν) (nl.val ν)
        ⟨μ Vf, μ Vo⟩ (x.val ν) := by
  have hM₂ := Reduct.reduct_models _ hM
  simp only [winKF, Fm3.holds, Fm.holds, holds_woF, holds_funcF, holds_inFieldF, holds_incF,
    holds_parOKF, holds_fixF hM₂, holds_atomsF hM₂, holds_needsTopF hM, holds_bndF, push_zero,
    push_succ]
  rfl

theorem holds_winSF (h Vf Vo : Nat) (n s w size al cut nl x : Tm) :
    (winSF h Vf Vo n s w size al cut nl x).holds ν μ ρ ↔
      WinS (ρ h) (n.val ν) (s.val ν) (w.val ν) (size.val ν) (al.val ν) (cut.val ν) (nl.val ν)
        ⟨μ Vf, μ Vo⟩ (x.val ν) := by
  have hM₂ := Reduct.reduct_models _ hM
  simp only [winSF, Fm3.holds, Fm.holds, holds_woF, holds_valRgF, holds_fixF hM₂, holds_funcF,
    holds_parOKF, holds_belowF, holds_incF, holds_atomsF hM₂, holds_needsF hM₂, holds_bndF,
    Tm.val_liftN_succ, Tm.liftN_zero, Arith.Tm.val, push_zero, push_succ]
  rfl

omit hM in
theorem holds_goodKF (t Vf Vo : Nat) (x : Tm) :
    (goodKF t Vf Vo x).holds ν μ ρ ↔ GoodK (ρ t) ⟨μ Vf, μ Vo⟩ (x.val ν) := by
  simp only [goodKF, Fm3.holds, holds_topRF, Tm.val_liftN_succ, Tm.liftN_zero, Arith.Tm.val,
    push_zero]
  rfl

theorem holds_goodSF (h Vf Vo : Nat) (n s x : Tm) :
    (goodSF h Vf Vo n s x).holds ν μ ρ ↔ GoodS (ρ h) (n.val ν) (s.val ν) ⟨μ Vf, μ Vo⟩ (x.val ν) := by
  have hM₂ := Reduct.reduct_models _ hM
  simp only [goodSF, Fm3.holds, Fm.holds, holds_woF, holds_valRgF, holds_initIsoF,
    holds_fixF hM₂, holds_goodF, Tm.val_liftN_succ, Tm.liftN_zero, Arith.Tm.val, push_zero,
    push_succ]
  rfl

theorem holds_clauseF (h t Vf Vo : Nat) (n p : Tm) :
    (clauseF h t Vf Vo n p).holds ν μ ρ ↔ Clause (ρ h) (ρ t) (n.val ν) ⟨μ Vf, μ Vo⟩ (p.val ν) := by
  simp only [clauseF, queryT, Fm3.holds, Fm.holds, holds_winKF hM, holds_winSF hM, holds_valRgF,
    holds_wltF, holds_goodKF, holds_goodSF hM, val_nm, Tm.val_liftN_succ, Tm.liftN_zero,
    Arith.Tm.val, push_zero, push_succ]
  rfl

theorem holds_stageValF (X : Real M₂) (H T : Cls M) :
    stageValF.holds ν (push X μ) (push H (push T ρ)) ↔ StageVal T H X := by
  simp only [stageValF, Fm3.holds, Fm.holds, holds_encF, holds_woF, holds_clauseF hM,
    Arith.Tm.val, push_zero, push_succ]
  rfl

end Meaning

/-! ## The class of values -/

section Class

variable {M : Structure.{0,0,0,0} sig₃} (hM : Theory.Models M (theory₃ 0))
local notation "M₂" => Reduct.reduct M

theorem stageValF_CF : stageValF.CF := by
  simp only [stageValF, clauseF, winKF, winSF, goodKF, goodSF, parOKF, valRgF, needsTopF, topRF,
    Fm3.CF, and_self]

/-- Reads below the number of a valid tuple only see earlier layers. -/
theorem valRg_congr {H H' : Cls M} {X : Real M₂} {n p : Num M₂} {f o : Real M₂}
    (hHH : ∀ Y, LtLayer Y X → (inCls Y H ↔ inCls Y H')) (ex : Enc X n ⟨f, o⟩ p p)
    (wx : IsWellOrder (Code.mk f o)) (fp : member p f) :
    ∀ m V v, ValRg H n m V v ↔ ValRg H' n m V v := by
  have key : ∀ {H H' : Cls M}, (∀ Y, LtLayer Y X → (inCls Y H ↔ inCls Y H')) →
      ∀ m V v, ValRg H n m V v → ValRg H' n m V v := by
    rintro H H' hHH m V v ⟨hm, X'', f'', o'', x', y', e'', hX'', w'', fx', fy', i1, i2⟩
    exact ⟨hm, X'', f'', o'', x', y', e'',
      (hHH X'' ⟨f'', o'', m, x', y', e'', w'', fx', f, o, n, p, p, ex, wx, fp, hm⟩).mp hX'',
      w'', fx', fy', i1, i2⟩
  intro m V v
  exact ⟨key hHH m V v, key (fun Y hY => (hHH Y hY).symm) m V v⟩

theorem clause_congr {H H' T : Cls M} {n : Num M₂}
    (h : ∀ m V v, ValRg H n m V v ↔ ValRg H' n m V v) (V : Code M₂) (p : Num M₂) :
    Clause H T n V p ↔ Clause H' T n V p := by
  simp only [Clause, WinK, WinS, ParOK, GoodS, h]

/-- The stage formula of the values reads the class only at earlier layers: the
value of a term reads only the values of terms with smaller numbers. -/
theorem stageVal_local (T H H' : Cls M) (X : Real M₂)
    (hHH : ∀ Y, LtLayer Y X → (inCls Y H ↔ inCls Y H')) : StageVal T H X ↔ StageVal T H' X := by
  constructor
  · rintro ⟨f, o, n, p, ex, wx, fp, hc⟩
    exact ⟨f, o, n, p, ex, wx, fp, (clause_congr (valRg_congr hHH ex wx fp) _ _).mp hc⟩
  · rintro ⟨f, o, n, p, ex, wx, fp, hc⟩
    exact ⟨f, o, n, p, ex, wx, fp, (clause_congr (valRg_congr hHH ex wx fp) _ _).mpr hc⟩

include hM in
/-- The class of values exists. -/
theorem exists_val (fix : ClassRec.RecFix M (.base ltLayerFm) stageValF) (T : Cls M) :
    ∃ VC : Cls M, ∀ X, inCls X VC ↔ StageVal T VC X := by
  let ν : Nat → Num M₂ := fun _ => Z2BM4.DiagramColumns.zero M₂
  let μ : Nat → Real M₂ := fun _ => Classical.choice (M.nonempty _)
  let ρ : Nat → Cls M := push T (fun _ => T)
  have hlt : ∀ Y X, ClassRec.Lt (.base ltLayerFm) ν μ ρ Y X ↔ LtLayer Y X := by
    intro Y X
    unfold ClassRec.Lt
    exact holds_ltLayerFm Y X
  have hst : ∀ H Y, ClassRec.Stage stageValF ν μ ρ H Y ↔ StageVal T H Y := by
    intro H Y
    unfold ClassRec.Stage
    exact holds_stageValF hM Y H T
  have trans : ∀ X Y Z, ClassRec.Lt (.base ltLayerFm) ν μ ρ Z Y → ClassRec.Lt (.base ltLayerFm) ν μ ρ Y X →
      ClassRec.Lt (.base ltLayerFm) ν μ ρ Z X := fun X Y Z h1 h2 =>
    (hlt Z X).mpr (Top.layer_trans hM ((hlt Z Y).mp h1) ((hlt Y X).mp h2))
  have wf : ∀ D : Cls M, (∃ Y, inCls Y D) →
      ∃ Y, inCls Y D ∧ ∀ Z, ClassRec.Lt (.base ltLayerFm) ν μ ρ Z Y → ¬ inCls Z D := by
    intro D hD
    obtain ⟨Y, hY, hmin⟩ := Top.layer_wf hM D hD
    exact ⟨Y, hY, fun Z hZ => hmin Z ((hlt Z Y).mp hZ)⟩
  have loc : ∀ H H' X, (∀ Y, ClassRec.Lt (.base ltLayerFm) ν μ ρ Y X → (inCls Y H ↔ inCls Y H')) →
      (ClassRec.Stage stageValF ν μ ρ H X ↔ ClassRec.Stage stageValF ν μ ρ H' X) := by
    intro H H' X hHH
    rw [hst, hst]
    exact stageVal_local T H H' X fun Y hY => hHH Y ((hlt Y X).mpr hY)
  obtain ⟨VC, hVC⟩ := fix trans wf loc
  exact ⟨VC, fun X => (hVC X).trans (hst VC X)⟩

end Class

/-! ## Moving along an isomorphism -/

section Transfer

variable {M : Structure.{0,0,0,0} sig} (hM : Theory.Models M Z2)
include hM

theorem leIso_transfer {A V V' : Code M} {u x x' : Num M} (wV : IsWellOrder V)
    (wV' : IsWellOrder V') (h : LeIso A u V' x') (i : InitialIso V' x' V x) : LeIso A u V x := by
  obtain ⟨y', hy', iy⟩ := h
  rcases hy' with rfl | hlt
  · exact ⟨x, .inl rfl, iy.trans hM i⟩
  · obtain ⟨q, hq, iq⟩ := i.restrict hM wV'.trans wV.trans hlt
    exact ⟨q, .inr hq, iy.trans hM iq⟩

theorem bnd_transfer {A V V' : Code M} {G : Real M} {size x x' : Num M} (wV : IsWellOrder V)
    (wV' : IsWellOrder V') (h : Bnd A G size V' x') (i : InitialIso V' x' V x) :
    Bnd A G size V x := fun j hj =>
  let ⟨u, hu, hle⟩ := h j hj
  ⟨u, hu, leIso_transfer hM wV wV' hle i⟩

end Transfer

section Transfer3

variable {M : Structure.{0,0,0,0} sig₃} (hM : Theory.Models M (theory₃ 0))
local notation "M₂" => Reduct.reduct M
include hM

theorem topR_transfer {H : Cls M} {l : Num M₂} {V V' : Code M₂} {x y x' y' : Num M₂}
    (h : TopR H l V' x' y') (ix : InitialIso V' x' V x) (iy : InitialIso V' y' V y) :
    TopR H l V x y := by
  have hM₂ := Reduct.reduct_models _ hM
  obtain ⟨X, f, o, x'', y'', e, hX, w, fx, fy, i1, i2⟩ := h
  exact ⟨X, f, o, x'', y'', e, hX, w, fx, fy, (ix.symm hM₂).trans hM₂ i1,
    (iy.symm hM₂).trans hM₂ i2⟩

theorem valRg_transfer {H : Cls M} {n m : Num M₂} {V V' : Code M₂} {v v' : Num M₂}
    (h : ValRg H n m V' v') (i : InitialIso V' v' V v) : ValRg H n m V v :=
  ⟨h.1, topR_transfer hM h.2 i i⟩

theorem goodK_transfer {T : Cls M} {V V' : Code M₂} {x x' : Num M₂}
    (h : GoodK T V' x') (i : InitialIso V' x' V x) : GoodK T V x := fun K =>
  topR_transfer hM (h K) i i

theorem goodS_transfer {H : Cls M} {n s : Num M₂} {V V' : Code M₂} {x x' : Num M₂}
    (h : GoodS H n s V' x') (i : InitialIso V' x' V x) : GoodS H n s V x := by
  have hM₂ := Reduct.reduct_models _ hM
  obtain ⟨f, o, b, y, w, fs, hs, iy, rest⟩ := h
  exact ⟨f, o, b, y, w, fs, hs, (i.symm hM₂).trans hM₂ iy, rest⟩

theorem winK_transfer {H T : Cls M} {n w size al cut nl : Num M₂} {V V' : Code M₂} {x x' : Num M₂}
    (wV : IsWellOrder V) (wV' : IsWellOrder V') (h : WinK H T n w size al cut nl V' x')
    (i : InitialIso V' x' V x) : WinK H T n w size al cut nl V x := by
  have hM₂ := Reduct.reduct_models _ hM
  obtain ⟨f, o, G, wo, hG, hf, hinc, hpar, hat, hnd, hb⟩ := h
  exact ⟨f, o, G, wo, hG, hf, hinc, hpar, hat, hnd, bnd_transfer hM₂ wV wV' hb i⟩

theorem winS_transfer {H : Cls M} {n s w size al cut nl : Num M₂} {V V' : Code M₂}
    {x x' : Num M₂} (wV : IsWellOrder V) (wV' : IsWellOrder V')
    (h : WinS H n s w size al cut nl V' x') (i : InitialIso V' x' V x) :
    WinS H n s w size al cut nl V x := by
  have hM₂ := Reduct.reduct_models _ hM
  obtain ⟨f, o, b, wo, fb, hs, U, hU, G, hG, hpar, hbl, hinc, hat, hnd, hb⟩ := h
  exact ⟨f, o, b, wo, fb, hs, U, hU, G, hG, hpar, hbl, hinc, hat, hnd,
    bnd_transfer hM₂ wV wV' hb i⟩

end Transfer3

/-! ## Uniqueness of values -/

section Unique

variable {M : Structure.{0,0,0,0} sig₃} (hM : Theory.Models M (theory₃ 0))
local notation "M₂" => Reduct.reduct M
variable {T VC : Cls M} (hV : ∀ X, inCls X VC ↔ StageVal T VC X)
include hM hV

/-- Values of the terms below `n` are unique up to isomorphism. -/
def UniqueBelow (VC : Cls M) (n : Num M₂) : Prop :=
  ∀ m, below m n → ∀ (X X' f o f' o' : Real M₂) (p p' : Num M₂), inCls X VC →
    Enc X m ⟨f, o⟩ p p → inCls X' VC → Enc X' m ⟨f', o'⟩ p' p' → InitialIso ⟨f, o⟩ p ⟨f', o'⟩ p'

omit hV in
/-- A member of the class of values encodes a valid tuple and satisfies its clause. -/
theorem mem_clause {X : Real M₂} {n p : Num M₂} {f o : Real M₂} (hX : StageVal T VC X)
    (ex : Enc X n ⟨f, o⟩ p p) :
    IsWellOrder (Code.mk f o) ∧ member p f ∧ Clause VC T n ⟨f, o⟩ p := by
  obtain ⟨f₁, o₁, n₁, p₁, e₁, w₁, fp₁, c₁⟩ := hX
  obtain ⟨rfl, rfl, -, rfl, rfl⟩ := enc_eq hM e₁ ex
  exact ⟨w₁, fp₁, c₁⟩

/-- Two reads of the same earlier term have the same type. -/
theorem valRg_unique {n : Num M₂} (hU : UniqueBelow VC n) {m : Num M₂} {V V' : Code M₂}
    {v v' : Num M₂} (h : ValRg VC n m V v) (h' : ValRg VC n m V' v') : InitialIso V v V' v' := by
  have hM₂ := Reduct.reduct_models _ hM
  obtain ⟨hm, X, f, o, x, y, e, hX, -, -, -, i1, -⟩ := h
  obtain ⟨-, X', f', o', x', y', e', hX', -, -, -, i1', -⟩ := h'
  obtain ⟨f₁, o₁, m₁, q, e₁, -, -, -⟩ := (hV X).mp hX
  obtain ⟨f₂, o₂, m₂, q', e₂, -, -, -⟩ := (hV X').mp hX'
  obtain ⟨rfl, rfl, -, rfl, rfl⟩ := enc_eq hM e₁ e
  obtain ⟨rfl, rfl, -, rfl, rfl⟩ := enc_eq hM e₂ e'
  exact (i1.trans hM₂ (hU _ hm X X' _ _ _ _ _ _ hX e₁ hX' e₂)).trans hM₂ (i1'.symm hM₂)

omit hV in
theorem tag_ne {i j : Nat} {x y : Num M₂} (h : pair (numV i) x = pair (numV j) y) (hij : i ≠ j) :
    False :=
  numV_ne (Reduct.reduct_models _ hM) hij (Z2BM4.DiagramPairing.injective (Reduct.reduct_models _ hM) h).1

/-- A value that is the least with its property has no smaller re-coding. -/
theorem clause_below {n : Num M₂} (hU : UniqueBelow VC n) {V V' : Code M₂} {p p' d : Num M₂}
    (w : IsWellOrder V) (w' : IsWellOrder V') (c : Clause VC T n V p) (c' : Clause VC T n V' p')
    (hd : V.lt d p) (i : InitialIso V' p' V d) : False := by
  have hM₂ := Reduct.reduct_models _ hM
  have inj := fun {a b c d : Num M₂} (h : pair a b = pair c d) => Z2BM4.DiagramPairing.injective hM₂ h
  -- the earlier value below `p'` moves below `d`
  have low : ∀ {t g g'}, ValRg VC n t V g → V.lt g p → ValRg VC n t V' g' → V'.lt g' p' →
      V.lt g d := by
    intro t g g' hg hgp hg' hgp'
    obtain ⟨q, hq, iq⟩ := i.restrict hM₂ w'.trans w.trans hgp'
    have hq' := valRg_transfer hM hg' iq
    obtain rfl := Z2BM4.OrdinalChart.point_unique hM₂ w hgp.1 hq.1
      (Z2BM4.OrdinalChart.InitialIso.refl hM₂ V g) (valRg_unique hM hV hU hg hq')
    exact hq
  rcases c with ⟨size, al, cut, nl, wd, hn, -, hmin⟩ | ⟨s, size, al, cut, nl, wd, hn, -, hmin⟩ |
      ⟨t, hn, g, hg, hgp, -, hmin⟩ | ⟨s, t, hn, g, hg, hgp, -, hmin⟩ <;>
    rcases c' with ⟨size', al', cut', nl', wd', hn', hwin', -⟩ |
      ⟨s', size', al', cut', nl', wd', hn', hwin', -⟩ | ⟨t', hn', g', hg', hgp', hgood', -⟩ |
      ⟨s', t', hn', g', hg', hgp', hgood', -⟩ <;> rw [hn] at hn' <;>
    first
    | exact tag_ne hM hn' (by decide)
    | skip
  · obtain ⟨-, h1⟩ := inj hn'
    obtain ⟨h2, rfl⟩ := inj h1
    obtain ⟨rfl, h3⟩ := inj h2
    obtain ⟨rfl, h4⟩ := inj h3
    obtain ⟨rfl, rfl⟩ := inj h4
    exact hmin d hd (winK_transfer hM w w' hwin' i)
  · obtain ⟨-, h0⟩ := inj hn'
    obtain ⟨rfl, h1⟩ := inj h0
    obtain ⟨h2, rfl⟩ := inj h1
    obtain ⟨rfl, h3⟩ := inj h2
    obtain ⟨rfl, h4⟩ := inj h3
    obtain ⟨rfl, rfl⟩ := inj h4
    exact hmin d hd (winS_transfer hM w w' hwin' i)
  · obtain ⟨-, rfl⟩ := inj hn'
    exact hmin d (low hg hgp hg' hgp') hd (goodK_transfer hM hgood' i)
  · obtain ⟨-, h0⟩ := inj hn'
    obtain ⟨rfl, rfl⟩ := inj h0
    exact hmin d (low hg hgp hg' hgp') hd (goodS_transfer hM hgood' i)

/-- The values of a term are unique up to isomorphism. -/
theorem val_unique : ∀ (n : Num M₂) (X X' f o f' o' : Real M₂) (p p' : Num M₂), inCls X VC →
    Enc X n ⟨f, o⟩ p p → inCls X' VC → Enc X' n ⟨f', o'⟩ p' p' →
      InitialIso ⟨f, o⟩ p ⟨f', o'⟩ p' := by
  have hM₂ := Reduct.reduct_models _ hM
  let Q : Num M₂ → Prop := fun n => ∃ (X f o X' f' o' : Real M₂) (p p' : Num M₂), inCls X VC ∧
    Enc X n ⟨f, o⟩ p p ∧ inCls X' VC ∧ Enc X' n ⟨f', o'⟩ p' p' ∧ ¬ InitialIso ⟨f, o⟩ p ⟨f', o'⟩ p'
  let qF : Fm3 :=
    .exS (.exS (.exS (.exS (.exS (.exS (.ex (.ex (
      .and (.memC 5 0) (
      .and (.base (encF 5 4 3 (.var 2) (.var 1) (.var 1))) (
      .and (.memC 2 0) (
      .and (.base (encF 2 1 0 (.var 2) (.var 0) (.var 0)))
        (.base (.not (initIsoF 4 3 1 0 (.var 1) (.var 0))))
    )))))))))))
  obtain ⟨D, hD⟩ := Arith3.setOfCF hM qF ((by simp only [qF, Fm3.CF, and_self]))
    (fun _ => Z2BM4.DiagramColumns.zero M₂) (fun _ => Classical.choice (M.nonempty _))
    (fun _ => VC) Q
    (fun n => by
      simp only [qF, Fm3.holds, Fm.holds, holds_encF, holds_initIsoF, Arith.Tm.val, push_zero,
        push_succ]
      rfl)
  have none : ∀ n, ¬ Q n := by
    intro n hn
    obtain ⟨n₀, hn₀, hleast⟩ := Z2BM4.FirstGap.leastNumber hM₂ D ⟨n, (hD n).mpr hn⟩
    obtain ⟨X, f, o, X', f', o', p, p', hX, ex, hX', ex', hni⟩ := (hD n₀).mp hn₀
    have hU : UniqueBelow VC n₀ := by
      intro m hm X X' f o f' o' p p' hX ex hX' ex'
      exact Classical.byContradiction fun h =>
        hleast m hm ((hD m).mpr ⟨X, f, o, X', f', o', p, p', hX, ex, hX', ex', h⟩)
    obtain ⟨w, -, c⟩ := mem_clause hM ((hV X).mp hX) ex
    obtain ⟨w', -, c'⟩ := mem_clause hM ((hV X').mp hX') ex'
    rcases Z2BM4.OrdinalChart.comparable hM₂ w w' p p' with iso | ⟨r, hr, ir⟩ | ⟨r, hr, ir⟩
    · exact hni iso
    · exact clause_below hM hV hU w' w c' c hr ir
    · exact clause_below hM hV hU w w' c c' hr ir
  intro n X X' f o f' o' p p' hX ex hX' ex'
  exact Classical.byContradiction fun h => none n ⟨X, f, o, X', f', o', p, p', hX, ex, hX', ex', h⟩

end Unique

end OneYBounds.Val
