import OneYBounds.Tree
import OneYBounds.SoundForm

/-!
# Formulas for the minimum argument

The minimum argument (docs/task.md 1-3-4-3-2) builds three sets by
comprehension in a model of `Z2`:

* the least number of a set `X` that is not a node of the tree (`nnF`);
* the least entry at position `m` of the elements of `X` that properly extend a
  node `σ` (`entF`);
* the set `Y` of the last labels of the representations of the last diagrams of
  the nodes on the leftmost path of `X` (`yF`). A node `σ` is on that path when
  an element of `X` extends it and no element of `X` lies to its left
  (`PathNode`). `Y` is defined by a formula with a set quantifier: some set
  represents the last diagram.
-/

namespace OneYBounds.MinForm

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Arith (Tm Fm push)
open Form Check Supply SoundForm Tree
open Z2BM4.DiagramColumns (Num Real below member pair succ)

/-! ## Formulas -/

/-- `F` represents the diagram `d`, with the labels `A`, the order `P` and the
relation `R`. -/
def repF (A P R F : Nat) (d : Tm) : Fm :=
  dec2 d (.and (funcF F) (.and (.ball (.var 1) (.ex (.and (valF F (.var 1) (.var 0)) (.mem (.var 0) A))))
    (.and (.ball (.var 1) (.ball (.var 0) (.ex (.ex (.and (valF F (.var 2) (.var 1))
      (.and (valF F (.var 3) (.var 0)) (.mem (pr (.var 1) (.var 0)) P)))))))
    (allAt (.var 0) (dec4 (.var 0) (.ex (.ex (.ex (.and (valF F (.var 5) (.var 2))
      (.and (valF F (.var 4) (.var 1)) (.and (valF F (.var 3) (.var 0))
        (.mem (pr (.var 6) (pr (.var 2) (pr (.var 1) (.var 0)))) R))))))))))))

/-- `a` is the value of `F` at the last column of `d`. -/
def lastF (F : Nat) (d a : Tm) : Fm :=
  dec2 d (.ex (.and (.eq (.succ (.var 0)) (.var 2)) (valF F (.var 0) (Tm.liftN 3 a))))

/-- `σ` is a node, an element of `X` extends it, and no element of `X` lies to
its left. -/
def pathF (X : Nat) (σ : Tm) : Fm :=
  .and (node σ) (.and (.ex (.and (.mem (.var 0) X)
      (.or (same (.var 0) (Tm.liftN 1 σ)) (pext (.var 0) (Tm.liftN 1 σ)))))
    (.all (.imp (.mem (.var 0) X) (.not (left (.var 0) (Tm.liftN 1 σ))))))

/-- The element (variable `0`) is the last label of a representation of the last
diagram of a node on the leftmost path of `X`. -/
def yF (X A P R : Nat) : Fm :=
  .ex (.and (pathF X (.var 0)) (.ex (.and (len (.var 1) (.succ (.var 0)))
    (exAt (.var 1) (.var 0) (dec2 (.var 0) (.exS (.and (repF (A + 1) (P + 1) (R + 1) 0 (.var 1))
      (lastF 0 (.var 1) (.var 5)))))))))

/-- The element (variable `0`) is in `X` and is not a node. -/
def nnF (X : Nat) : Fm := .and (.mem (.var 0) X) (.not (node (.var 0)))

/-- The element (variable `0`) is the entry at `m` of an element of `X` that
properly extends `σ`. -/
def entF (X : Nat) (σ m : Tm) : Fm :=
  .ex (.and (.mem (.var 0) X) (.and (pext (.var 0) (Tm.liftN 1 σ))
    (at_ (.var 0) (Tm.liftN 1 m) (.var 1))))

/-! ## Meaning -/

section Meaning

variable {M : Structure.{0,0,0,0} sig}

/-- `x` extends `σ`. -/
def Ext (x σ : Num M) : Prop := Same x σ ∨ PExt x σ

/-- `σ` is on the leftmost path of `X`. -/
def PathNode (X : Real M) (σ : Num M) : Prop :=
  Node σ ∧ (∃ x, member x X ∧ Ext x σ) ∧ ∀ x, member x X → ¬ Left x σ

/-- The set `Y` of the minimum argument. -/
def YSet (S : Data M) (X : Real M) (a : Num M) : Prop :=
  ∃ σ, PathNode X σ ∧ ∃ m, Len σ (succ m) ∧ ∃ e, At σ m e ∧ ∃ d c, e = pair d c ∧
    ∃ G, Rep S d G ∧ Last d G a

variable (hM : Theory.Models M Z2)
include hM

variable {S : Data M} {ν : Nat → Num M} {μ : Nat → Real M}

theorem holds_repF (A P R F : Nat) (d : Tm) (hA : μ A = S.al) (hP : μ P = S.pr)
    (hR : μ R = S.rr) : (repF A P R F d).holds ν μ ↔ Rep S (d.val ν) (μ F) := by
  simp only [repF, Fm.holds, holds_dec2 hM, holds_dec4 hM, holds_allAt hM, holds_funcF,
    holds_valF, Arith.Tm.val, Arith.push_zero, Arith.push_succ, Rep, Data.InA, Data.Lt, Data.R,
    Val, hA, hP, hR]

theorem holds_repF_push (A P R : Nat) (hA : μ A = S.al) (hP : μ P = S.pr) (hR : μ R = S.rr)
    (d : Tm) (ν : Nat → Num M) (G : Real M) :
    (repF (A + 1) (P + 1) (R + 1) 0 d).holds ν (push G μ) ↔ Rep S (d.val ν) G :=
  holds_repF hM (μ := push G μ) _ _ _ 0 d hA hP hR

theorem holds_lastF (F : Nat) (d a : Tm) :
    (lastF F d a).holds ν μ ↔ Last (d.val ν) (μ F) (a.val ν) := by
  simp only [lastF, Fm.holds, holds_dec2 hM, holds_valF, Arith.Tm.val, Tm.val_liftN_succ,
    Tm.liftN_zero, Arith.push_zero, Arith.push_succ, Last]

theorem holds_pathF (X : Nat) (σ : Tm) :
    (pathF X σ).holds ν μ ↔ PathNode (μ X) (σ.val ν) := by
  simp only [pathF, Fm.holds, holds_node hM, holds_same hM, holds_pext hM, holds_left hM,
    Arith.Tm.val, Tm.val_liftN_succ, Tm.liftN_zero, Arith.push_zero, PathNode, Ext]

theorem holds_yF (X A P R : Nat) (hA : μ A = S.al) (hP : μ P = S.pr) (hR : μ R = S.rr) :
    (yF X A P R).holds ν μ ↔ YSet S (μ X) (ν 0) := by
  simp only [yF, Fm.holds, holds_pathF hM, holds_len hM, holds_exAt hM, holds_dec2 hM,
    holds_repF_push hM A P R hA hP hR, holds_lastF hM, Arith.Tm.val,
    Arith.push_zero, Arith.push_succ, YSet]

theorem holds_nnF (X : Nat) : (nnF X).holds ν μ ↔ member (ν 0) (μ X) ∧ ¬ Node (ν 0) := by
  simp only [nnF, Fm.holds, holds_node hM, Arith.Tm.val]

theorem holds_entF (X : Nat) (σ m : Tm) :
    (entF X σ m).holds ν μ ↔ ∃ x, member x (μ X) ∧ PExt x (σ.val ν) ∧ At x (m.val ν) (ν 0) := by
  simp only [entF, Fm.holds, holds_pext hM, holds_at hM, Arith.Tm.val, Tm.val_liftN_succ,
    Tm.liftN_zero, Arith.push_zero, Arith.push_succ]

end Meaning

end OneYBounds.MinForm
