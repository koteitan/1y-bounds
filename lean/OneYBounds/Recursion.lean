import OneYBounds.Arith
import Z2BM4.Converse.DiagramRecursion

/-!
# Transfinite recursion in models of `Z2` for formulas of `Arith.Fm`

`recursion` is `Z2BM4.DiagramRecursion.history` for an operation given by a
formula `p` of `Arith.Fm`: number variable `0` is the index and set variable `0`
is the history. Along a coded relation that is transitive, irreflexive and
internally well-founded, a local operation has a fixed point `U`.
-/

namespace OneYBounds.Arith

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Item1StructuralExample (SortName)
open Z2BM4.DiagramFormula (N S NT ST)
open Z2BM4.DiagramColumns (Num Real member)
open Z2BM4.OrdinalChart (Code Minimum)

section Rec

variable {M : Structure.{0,0,0,0} sig}

/-- The terms of the number variables: variable `0` is the first free variable. -/
def recN (V W : Nat) : Nat → NT [] (N :: S :: ctx V (W + 1))
  | 0 => .fvar .here
  | j + 1 => ((numT V (W + 1) j).weakenFree S).weakenFree N

/-- The terms of the set variables: variable `0` is the second free variable. -/
def recS (V W : Nat) : Nat → ST [] (N :: S :: ctx V (W + 1))
  | 0 => .fvar (.there .here)
  | X + 1 => ((setT V W X).weakenFree S).weakenFree N

/-- The formula with number variable `0` and set variable `0` as the first two
free variables. -/
def recF (p : Fm) : OpenFormula sig (N :: S :: ctx p.nv (p.sv + 1)) :=
  p.write (recN p.nv p.sv) (recS p.nv p.sv)

theorem recF_read (p : Fm) (ν : Nat → Num M) (μ : Nat → Real M) (H : Real M) (x : Num M) :
    (recF p).satisfies (((quoteEnv p.nv (p.sv + 1) ν μ).pushFree H).pushFree x) ↔
      p.holds (push x ν) (push H μ) := by
  unfold recF
  rw [Fm.read]
  apply p.holds_congr
  · intro j hj
    cases j with
    | zero => rfl
    | succ j =>
      show (((numT _ _ j).weakenFree S).weakenFree N).eval _ = ν j
      rw [Term.eval_weakenFree, Term.eval_weakenFree]
      exact numT_eval _ _ ν μ j (by omega)
  · intro X hX
    cases X with
    | zero => rfl
    | succ X =>
      show (((setT _ _ X).weakenFree S).weakenFree N).eval _ = μ X
      rw [Term.eval_weakenFree, Term.eval_weakenFree]
      exact setT_eval _ _ ν μ X (by omega)

variable (hM : Theory.Models M Z2)
include hM

/-- A local operation given by a formula has a fixed point on the field of a
transitive, irreflexive, internally well-founded coded relation. -/
theorem recursion (p : Fm) (ν : Nat → Num M) (μ : Nat → Real M) (A : Code M)
    (minA : Minimum A) (transA : ∀ {x y z}, A.lt x y → A.lt y z → A.lt x z)
    (irrefl : ∀ t, ¬ A.lt t t) (Q : Num M → Real M → Prop)
    (spec : ∀ x H, p.holds (push x ν) (push H μ) ↔ Q x H)
    (same : Z2BM4.DiagramRecursion.Local A Q) :
    ∃ U : Real M, ∀ t, member t A.field → (member t U ↔ Q t U) := by
  have e : ∀ x H, Z2BM4.DiagramRecursion.evalRule (recF p) (quoteEnv p.nv (p.sv + 1) ν μ) x H ↔
      Q x H := fun x H => (recF_read p ν μ H x).trans (spec x H)
  obtain ⟨U, hU⟩ := Z2BM4.DiagramRecursion.history hM A minA transA irrefl (recF p)
    (quoteEnv p.nv (p.sv + 1) ν μ) (fun t ht H K hHK => by rw [e, e]; exact same t ht H K hHK)
  exact ⟨U, fun t ht => (hU t ht).trans (e t U)⟩

end Rec

end OneYBounds.Arith
