import Z2BM4.NativeCompleteness
import Z2BM4.Source.CounterexampleSource
import Z2BM4.Source.ComparisonEvidence

/-!
# Third-order arithmetic: the language and the theories Π²ₖ-CA₀

The language has three sorts: numbers, sets (type 1) and classes (type 2).
The axioms of `theory₃ k` are those of PROOF.md §1.4:

* basic arithmetic,
* extensionality for sets and for classes,
* the set form of induction,
* comprehension for sets and for classes, with a parameterized Π²ₖ body.

The syntax, Hilbert calculus, semantics and completeness theorem are the
many-sorted ones of Goucher's `z2_eq_bm4`, used here for a new signature.
-/

namespace OneYBounds

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder

/-- The sorts: numbers, sets and classes. -/
inductive Sort3 | num | set | cls
  deriving DecidableEq

/-- The function symbols `0`, `S`, `+`, `·`. -/
inductive Func3 | zero | succ | add | mul
  deriving DecidableEq

/-- `memNS` is membership of a number in a set, `memSC` of a set in a class. -/
inductive Rel3 | memNS | memSC
  deriving DecidableEq

/-- The three-sorted signature of third-order arithmetic. -/
abbrev sig₃ : Signature.{0,0,0} where
  SortSymbol := Sort3
  FuncSymbol := Func3
  RelSymbol := Rel3
  funcDomain
    | .zero => []
    | .succ => [.num]
    | .add | .mul => [.num, .num]
  funcCodomain _ := .num
  relDomain
    | .memNS => [.num, .set]
    | .memSC => [.set, .cls]

instance : DecidableEq sig₃.SortSymbol := inferInstanceAs (DecidableEq Sort3)

namespace L3

abbrev N : sig₃.SortSymbol := Sort3.num
abbrev S : sig₃.SortSymbol := Sort3.set
abbrev C : sig₃.SortSymbol := Sort3.cls

/-- Membership of a number in a set. -/
def memNS : Item1Comprehension.Membership sig₃ N S := ⟨Rel3.memNS, rfl⟩

/-- Membership of a set in a class. -/
def memSC : Item1Comprehension.Membership sig₃ S C := ⟨Rel3.memSC, rfl⟩

abbrev NT (B F : SortContext sig₃) := Term sig₃ B F N

def zero {B F : SortContext sig₃} : NT B F := Term.app (σ := sig₃) Func3.zero .nil

def succ {B F : SortContext sig₃} (x : NT B F) : NT B F :=
  Term.app (σ := sig₃) Func3.succ (.cons x .nil)

def add {B F : SortContext sig₃} (x y : NT B F) : NT B F :=
  Term.app (σ := sig₃) Func3.add (.cons x (.cons y .nil))

def mul {B F : SortContext sig₃} (x y : NT B F) : NT B F :=
  Term.app (σ := sig₃) Func3.mul (.cons x (.cons y .nil))

/-! ## Axioms -/

/-- `∀x. S x ≠ 0` -/
def axSuccNeZero : Sentence sig₃ :=
  .forallE N (.neg (.equal (succ (.bvar .here)) zero))

/-- `∀x ∀y. S x = S y → x = y` -/
def axSuccInj : Sentence sig₃ :=
  .forallE N (.forallE N (.imp
    (.equal (succ (.bvar (.there .here))) (succ (.bvar .here)))
    (.equal (.bvar (.there .here)) (.bvar .here))))

/-- `∀x. x = 0 ∨ ∃y. x = S y` -/
def axZeroOrSucc : Sentence sig₃ :=
  .forallE N (.disj (.equal (.bvar .here) zero)
    (.existsE N (.equal (.bvar (.there .here)) (succ (.bvar .here)))))

/-- `∀x. x + 0 = x` -/
def axAddZero : Sentence sig₃ :=
  .forallE N (.equal (add (.bvar .here) zero) (.bvar .here))

/-- `∀x ∀y. x + S y = S (x + y)` -/
def axAddSucc : Sentence sig₃ :=
  .forallE N (.forallE N (.equal
    (add (.bvar (.there .here)) (succ (.bvar .here)))
    (succ (add (.bvar (.there .here)) (.bvar .here)))))

/-- `∀x. x · 0 = 0` -/
def axMulZero : Sentence sig₃ :=
  .forallE N (.equal (mul (.bvar .here) zero) zero)

/-- `∀x ∀y. x · S y = x · y + x` -/
def axMulSucc : Sentence sig₃ :=
  .forallE N (.forallE N (.equal
    (mul (.bvar (.there .here)) (succ (.bvar .here)))
    (add (mul (.bvar (.there .here)) (.bvar .here)) (.bvar (.there .here)))))

/-- Extensionality of sets: `∀X ∀Y. (∀n. n ∈ X ↔ n ∈ Y) → X = Y`. -/
def axExtSet : Sentence sig₃ :=
  .forallE S (.forallE S (.imp
    (.forallE N (.iff
      (memNS.atom (.bvar .here) (.bvar (.there (.there .here))))
      (memNS.atom (.bvar .here) (.bvar (.there .here)))))
    (.equal (.bvar (.there .here)) (.bvar .here))))

/-- Extensionality of classes: `∀𝒳 ∀𝒴. (∀Z. Z ∈ 𝒳 ↔ Z ∈ 𝒴) → 𝒳 = 𝒴`. -/
def axExtCls : Sentence sig₃ :=
  .forallE C (.forallE C (.imp
    (.forallE S (.iff
      (memSC.atom (.bvar .here) (.bvar (.there (.there .here))))
      (memSC.atom (.bvar .here) (.bvar (.there .here)))))
    (.equal (.bvar (.there .here)) (.bvar .here))))

/-- The set form of induction: `∀X. 0 ∈ X ∧ (∀n. n ∈ X → S n ∈ X) → ∀n. n ∈ X`. -/
def axInduction : Sentence sig₃ :=
  Item1TokenSource.Source.inductionSentence memNS zero (succ (.bvar .here))

/-! ## The Π²ₖ formulas -/

/-- A formula without class quantifiers. Equality is used only between numbers
and between sets; class parameters may occur in membership atoms. -/
abbrev ClassFree {B F : SortContext sig₃} (φ : Formula sig₃ B F) : Prop :=
  Item1ComparisonEvidence.Supported (· ≠ C) (fun _ => True) φ

/-- `Pi2 true k φ`: `φ` is a prenex Π²ₖ formula, that is, at most `k`
alternating blocks of class quantifiers, the first universal, followed by a
class-quantifier-free matrix. `Pi2 false k φ` is the Σ²ₖ form. Number and set
quantifiers are free in the matrix. -/
inductive Pi2 : Bool → Nat → {B F : SortContext sig₃} → Formula sig₃ B F → Prop where
  | matrix {u k B F} {φ : Formula sig₃ B F} : ClassFree φ → Pi2 u k φ
  | all {k B F} {φ : Formula sig₃ (C :: B) F} :
      Pi2 true (k+1) φ → Pi2 true (k+1) (.forallE C φ)
  | ex {k B F} {φ : Formula sig₃ (C :: B) F} :
      Pi2 false (k+1) φ → Pi2 false (k+1) (.existsE C φ)
  | next {u k B F} {φ : Formula sig₃ B F} : Pi2 (!u) k φ → Pi2 u (k+1) φ
  | weaken {u k B F} {φ : Formula sig₃ B F} : Pi2 u k φ → Pi2 u (k+1) φ

end L3

open L3

/-- The axioms of Π²ₖ-CA₀ (PROOF.md §1.4). Comprehension bodies are
parameterized Π²ₖ formulas; the axiom is the universal closure over the
parameters. -/
inductive theory₃ (k : Nat) : Theory sig₃ where
  | succNeZero : theory₃ k axSuccNeZero
  | succInj : theory₃ k axSuccInj
  | zeroOrSucc : theory₃ k axZeroOrSucc
  | addZero : theory₃ k axAddZero
  | addSucc : theory₃ k axAddSucc
  | mulZero : theory₃ k axMulZero
  | mulSucc : theory₃ k axMulSucc
  | extSet : theory₃ k axExtSet
  | extCls : theory₃ k axExtCls
  | induction : theory₃ k axInduction
  | setComprehension {F : SortContext sig₃} (φ : OpenFormula sig₃ (N :: F))
      (ok : Pi2 true k φ) :
      theory₃ k (Metatheory.Formula.forall_close (Item1Comprehension.comprehension memNS φ))
  | classComprehension {F : SortContext sig₃} (φ : OpenFormula sig₃ (S :: F))
      (ok : Pi2 true k φ) :
      theory₃ k (Metatheory.Formula.forall_close (Item1Comprehension.comprehension memSC φ))

theorem theory₃_step {k : Nat} {s : Sentence sig₃} (h : theory₃ k s) : theory₃ (k+1) s := by
  cases h with
  | setComprehension φ ok => exact .setComprehension φ (.weaken ok)
  | classComprehension φ ok => exact .classComprehension φ (.weaken ok)
  | succNeZero => exact .succNeZero
  | succInj => exact .succInj
  | zeroOrSucc => exact .zeroOrSucc
  | addZero => exact .addZero
  | addSucc => exact .addSucc
  | mulZero => exact .mulZero
  | mulSucc => exact .mulSucc
  | extSet => exact .extSet
  | extCls => exact .extCls
  | induction => exact .induction

/-- Relabel the theory axioms of a derivation along an inclusion of theories. -/
def mapDerivation {A B : Theory sig₃} (incl : ∀ {s}, A s → B s)
    {F : SortContext sig₃} {φ : OpenFormula sig₃ F} :
    HilbertDerivation A F φ → HilbertDerivation B F φ
  | .logical_axiom h => .logical_axiom h
  | .theory_axiom h => .theory_axiom (incl h)
  | .modus_ponens d e => .modus_ponens (mapDerivation incl d) (mapDerivation incl e)
  | .forall_generalization d => .forall_generalization (mapDerivation incl d)
  | .free_strengthening d => .free_strengthening (mapDerivation incl d)
  | .free_substitution s d => .free_substitution s (mapDerivation incl d)

/-! ## The full model `(ℕ, 𝒫(ℕ), 𝒫(𝒫(ℕ)))` -/

/-- The standard domains: numbers, all predicates on numbers, all predicates on those. -/
abbrev StdCarrier : Sort3 → Type
  | .num => Nat
  | .set => Nat → Prop
  | .cls => (Nat → Prop) → Prop

/-- The full model of third-order arithmetic. -/
abbrev fullModel₃ : Structure.{0,0,0,0} sig₃ where
  Carrier := StdCarrier
  nonempty
    | .num => ⟨0⟩
    | .set => ⟨fun _ => False⟩
    | .cls => ⟨fun _ => False⟩
  funcInterp
    | .zero, .nil => 0
    | .succ, .cons n .nil => n + 1
    | .add, .cons n (.cons m .nil) => n + m
    | .mul, .cons n (.cons m .nil) => n * m
  relInterp
    | .memNS, .cons n (.cons P .nil) => P n
    | .memSC, .cons P (.cons X .nil) => X P

/-- A universal closure is true when its body holds under every assignment
of the parameters. -/
theorem forall_close_true {F : SortContext sig₃} (a : OpenFormula sig₃ F)
    (all : ∀ η : Env fullModel₃ [] F, a.satisfies η) :
    (Metatheory.Formula.forall_close a).TrueIn fullModel₃ := by
  induction F with
  | nil => exact all Env.empty
  | cons s F ih =>
    rw [Metatheory.Formula.forall_close_cons]
    apply ih
    intro η
    exact (Formula.satisfies_forallFreeTop η a).mpr (fun x => all (η.pushFree x))

/-- Every axiom of Π²ₖ-CA₀ holds in the full model; comprehension holds for
every body, with any class quantifiers. -/
theorem fullModel₃_models (k : Nat) : Theory.Models fullModel₃ (theory₃ k) := by
  intro ax law
  cases law with
  | succNeZero => exact fun n => Nat.succ_ne_zero n
  | succInj => exact fun _ _ eq => Nat.succ.inj eq
  | zeroOrSucc =>
    rintro (_ | n)
    · exact .inl rfl
    · exact .inr ⟨n, rfl⟩
  | addZero => exact Nat.add_zero
  | addSucc => exact Nat.add_succ
  | mulZero => exact Nat.mul_zero
  | mulSucc => exact Nat.mul_succ
  | extSet => exact fun P Q same => funext fun x => propext (same x)
  | extCls => exact fun X Y same => funext fun P => propext (same P)
  | induction =>
    intro P premise n
    exact Nat.rec premise.1 premise.2 n
  | setComprehension φ _ =>
    apply forall_close_true
    intro η
    refine ⟨fun n => φ.satisfies (η.pushFree (sort := N) n), ?_⟩
    intro n
    simp only [Formula.satisfies]
    rw [Formula.satisfies_substitute]
    change φ.satisfies (η.pushFree n) ↔ φ.satisfies (Env.pullback _ _)
    apply Iff.of_eq
    congr 1
    apply Env.ext
    · intro _ v; cases v
    · intro _ v; cases v <;> rfl
  | classComprehension φ _ =>
    apply forall_close_true
    intro η
    refine ⟨fun P => φ.satisfies (η.pushFree (sort := S) P), ?_⟩
    intro P
    simp only [Formula.satisfies]
    rw [Formula.satisfies_substitute]
    change φ.satisfies (η.pushFree P) ↔ φ.satisfies (Env.pullback _ _)
    apply Iff.of_eq
    congr 1
    apply Env.ext
    · intro _ v; cases v
    · intro _ v; cases v <;> rfl

/-! ## Completeness -/

open YesMetaZFC.Automation.SyntaxNatCoding in
/-- The symbols of `sig₃` are coded by natural numbers. -/
def symbols₃ : SymbolCoding sig₃ where
  sort := ⟨fun s => match s with | .num => 0 | .set => 1 | .cls => 2,
    by intro a b h; cases a <;> cases b <;> simp_all⟩
  function := ⟨fun f => match f with | .zero => 0 | .succ => 1 | .add => 2 | .mul => 3,
    by intro a b h; cases a <;> cases b <;> simp_all⟩
  relation := ⟨fun r => match r with | .memNS => 0 | .memSC => 1,
    by intro a b h; cases a <;> cases b <;> simp_all⟩

open YesMetaZFC.Automation.SyntaxNatCoding in
/-- Henkin completeness for `sig₃`: a sentence true in every model of `T`
has a Hilbert derivation from `T`. -/
noncomputable def derive₃ {T : Theory sig₃} {s : Sentence sig₃}
    (entails : ∀ M : Structure.{0,0,0,0} sig₃, Theory.Models M T → s.TrueIn M) :
    HilbertDerivation T [] s :=
  Classical.choice (Completeness.strong_completeness (schedule symbols₃) entails)

end OneYBounds
