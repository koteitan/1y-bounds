import OneYBounds.Arith
import Z2BM4.Source.ComparisonEvidence
import Z2BM4.Source.ArithmeticRoot

/-!
# Formulas without set variables as arithmetic formulas

A formula of `Fm` that uses no set variable (`Fm.setFree`) is written by
`Fm.writeA` as a formula of `sig` whose quantifiers are all number quantifiers
and which has no membership atom (`Fm.supported_writeA`). It holds exactly when
the formula holds, under any values of the set variables (`Fm.readA`).

`Fm.twoF p` is such a formula with number variables `0` and `1` as its two free
variables, in the order of `Item1ArithmeticRoot.Order.endpoints`: this is the
shape of the comparison formula of a presented order.
-/

namespace OneYBounds.Arith

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Item1StructuralExample (SortName)
open Z2BM4.DiagramFormula (N S NT ST)
open Z2BM4.DiagramColumns (Num Real below)

/-- The formula has no membership atom and no set quantifier. -/
def Fm.setFree : Fm → Bool
  | .tt | .ff | .eq _ _ | .lt _ _ | .beta _ _ _ => true
  | .mem _ _ | .allS _ | .exS _ => false
  | .not p => p.setFree
  | .and p q | .or p q | .imp p q | .iff p q => p.setFree && q.setFree
  | .all p | .ex p | .ball _ p | .bex _ p => p.setFree

/-- The formula of `sig` of a formula, with no set variable: membership atoms
and set quantifiers are written as falsity. -/
def Fm.writeA : {B F : SortContext sig} → (Nat → NT B F) → Fm → Formula sig B F
  | _, _, _, .tt => .truth
  | _, _, _, .ff => .falsum
  | _, _, ν, .eq a b => .equal (a.write ν) (b.write ν)
  | _, _, ν, .lt a b => Z2BM4.DiagramColumns.belowAt (a.write ν) (b.write ν)
  | _, _, ν, .beta c i v => Z2BM4.DiagramFormula.entry (c.write ν) (i.write ν) (v.write ν)
  | _, _, _, .mem _ _ => .falsum
  | _, _, ν, .not p => .neg (p.writeA ν)
  | _, _, ν, .and p q => .conj (p.writeA ν) (q.writeA ν)
  | _, _, ν, .or p q => .disj (p.writeA ν) (q.writeA ν)
  | _, _, ν, .imp p q => .imp (p.writeA ν) (q.writeA ν)
  | _, _, ν, .iff p q => .iff (p.writeA ν) (q.writeA ν)
  | _, _, ν, .all p => .forallE N (p.writeA (bindN ν))
  | _, _, ν, .ex p => .existsE N (p.writeA (bindN ν))
  | _, _, _, .allS _ => .falsum
  | _, _, _, .exS _ => .falsum
  | _, _, ν, .ball t p => .forallE N (.imp
      (Z2BM4.DiagramColumns.belowAt (.bvar .here) ((t.write ν).weakenBound N))
      (p.writeA (bindN ν)))
  | _, _, ν, .bex t p => .existsE N (.conj
      (Z2BM4.DiagramColumns.belowAt (.bvar .here) ((t.write ν).weakenBound N))
      (p.writeA (bindN ν)))

theorem supported_belowAt {B F : SortContext sig} (a b : NT B F) :
    Item1ComparisonEvidence.Supported (· = SortName.num) (fun _ => False)
      (Z2BM4.DiagramColumns.belowAt a b) :=
  And.intro rfl rfl

theorem supported_entry {B F : SortContext sig} (c i v : NT B F) :
    Item1ComparisonEvidence.Supported (· = SortName.num) (fun _ => False)
      (Z2BM4.DiagramFormula.entry c i v) :=
  And.intro rfl (And.intro rfl (And.intro
    (And.intro (And.intro (And.intro rfl rfl) rfl) (And.intro (And.intro rfl rfl) rfl))
    (And.intro rfl (And.intro rfl (And.intro rfl rfl)))))

/-- A written formula is arithmetic: it quantifies only over numbers and has no
membership atom. -/
theorem Fm.supported_writeA : (p : Fm) → {B F : SortContext sig} → (ν : Nat → NT B F) →
    Item1ComparisonEvidence.Supported (· = SortName.num) (fun _ => False) (p.writeA ν)
  | .tt, _, _, _ | .ff, _, _, _ | .mem _ _, _, _, _ | .allS _, _, _, _ | .exS _, _, _, _ =>
      trivial
  | .eq _ _, _, _, _ => rfl
  | .lt _ _, _, _, _ => supported_belowAt _ _
  | .beta _ _ _, _, _, _ => supported_entry _ _ _
  | .not p, _, _, ν => p.supported_writeA ν
  | .and p q, _, _, ν | .or p q, _, _, ν | .imp p q, _, _, ν | .iff p q, _, _, ν =>
      ⟨p.supported_writeA ν, q.supported_writeA ν⟩
  | .all p, _, _, ν | .ex p, _, _, ν => ⟨rfl, p.supported_writeA (bindN ν)⟩
  | .ball _ p, _, _, ν | .bex _ p, _, _, ν =>
      ⟨rfl, supported_belowAt _ _, p.supported_writeA (bindN ν)⟩

variable {M : Structure.{0,0,0,0} sig}

/-- A written formula without set variables holds exactly when the formula
holds, whatever the values of the set variables. -/
theorem Fm.readA : (p : Fm) → p.setFree = true → {B F : SortContext sig} → (η : Env M B F) →
    (ν : Nat → NT B F) → (μ : Nat → Real M) →
    ((p.writeA ν).satisfies η ↔ p.holds (fun i => (ν i).eval η) μ)
  | .tt, _, _, _, _, _, _ => Iff.rfl
  | .ff, _, _, _, _, _, _ => Iff.rfl
  | .eq a b, _, _, _, η, ν, _ => by
      show (a.write ν).eval η = (b.write ν).eval η ↔ _
      rw [a.read η ν, b.read η ν]; rfl
  | .lt a b, _, _, _, η, ν, _ => by
      rw [Fm.writeA, Z2BM4.DiagramColumns.below_read, a.read η ν, b.read η ν]; rfl
  | .beta c i v, _, _, _, η, ν, _ => by
      rw [Fm.writeA, Z2BM4.DiagramFormula.entry_read, c.read η ν, i.read η ν, v.read η ν]; rfl
  | .not p, h, _, _, η, ν, μ => not_congr (p.readA h η ν μ)
  | .and p q, h, _, _, η, ν, μ => by
      simp only [Fm.setFree, Bool.and_eq_true] at h
      exact and_congr (p.readA h.1 η ν μ) (q.readA h.2 η ν μ)
  | .or p q, h, _, _, η, ν, μ => by
      simp only [Fm.setFree, Bool.and_eq_true] at h
      exact or_congr (p.readA h.1 η ν μ) (q.readA h.2 η ν μ)
  | .imp p q, h, _, _, η, ν, μ => by
      simp only [Fm.setFree, Bool.and_eq_true] at h
      exact imp_congr (p.readA h.1 η ν μ) (q.readA h.2 η ν μ)
  | .iff p q, h, _, _, η, ν, μ => by
      simp only [Fm.setFree, Bool.and_eq_true] at h
      exact iff_congr (p.readA h.1 η ν μ) (q.readA h.2 η ν μ)
  | .all p, h, _, _, η, ν, μ => forall_congr' fun x => by
      rw [p.readA h, bindN_eval]
  | .ex p, h, _, _, η, ν, μ => exists_congr fun x => by
      rw [p.readA h, bindN_eval]
  | .ball t p, h, _, _, η, ν, μ => forall_congr' fun x =>
      imp_congr (bound_read η ν t x) (by rw [p.readA h, bindN_eval])
  | .bex t p, h, _, _, η, ν, μ => exists_congr fun x =>
      and_congr (bound_read η ν t x) (by rw [p.readA h, bindN_eval])

/-- The terms of number variables `0` and `1` as the two free variables. -/
def twoN : Nat → NT [] [N, N]
  | 0 => .fvar .here
  | 1 => .fvar (.there .here)
  | _ + 2 => Term.app (σ := sig) Func.zero .nil

/-- The formula with number variables `0` and `1` as its two free variables. -/
def Fm.twoF (p : Fm) : OpenFormula sig [N, N] := p.writeA twoN

theorem Fm.twoF_read (p : Fm) (h : p.setFree = true) (x y : Num M) (μ : Nat → Real M) :
    (p.twoF).satisfies (Item1ArithmeticRoot.Order.endpoints (N := N) M x y) ↔
      p.holds (push x (push y fun _ => Z2BM4.DiagramColumns.zero M)) μ := by
  unfold Fm.twoF
  rw [p.readA h _ _ μ]
  apply p.holds_congr
  · intro j _
    match j with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl
  · intro _ _; rfl

end OneYBounds.Arith
