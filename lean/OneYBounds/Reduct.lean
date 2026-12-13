import OneYBounds.Ordinal3
import Z2BM4.Source.SchemaChallenge

/-!
# From third-order to second-order arithmetic

Goucher's second-order language `sig` has the sorts of numbers and sets. This
file embeds it into `sig₃`:

* `formula` translates a formula of `sig` into one of `sig₃`, sort by sort;
* `reduct M` is the `sig`-structure of the numbers and sets of a
  `sig₃`-structure `M`, forgetting the classes;
* `satisfies_formula`: a translated formula holds in `M` exactly when the
  original holds in `reduct M`;
* `reduct_models`: the reduct of a model of Π²ₖ-CA₀ is a model of Goucher's
  `Z2`. Its comprehension instances are translated class-free formulas, which
  are comprehension instances of Π²ₖ-CA₀ for every `k`.

With these, the internal argument of docs/plan.md §2.3 can be carried out in
models of `Z2`, using Goucher's second-order tools, and moved to `sig₃` at the end.
-/

namespace OneYBounds.Reduct

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open Item1SchemaChallenge (sig Z2 Func)
open Item1StructuralExample (SortName)
open L3

/-- The sorts of second-order arithmetic as sorts of `sig₃`. -/
def sortMap : SortName → Sort3
  | .num => .num
  | .set => .set

/-- A context of `sig` as a context of `sig₃`. -/
abbrev ctx (B : SortContext sig) : SortContext sig₃ := B.map sortMap

/-- Variables are translated position by position. -/
def var : {B : SortContext sig} → {s : SortName} → Variable B s → Variable (ctx B) (sortMap s)
  | _ :: _, _, .here => .here
  | _ :: _, _, .there v => .there (var v)

/-- Terms: only the four arithmetic functions build terms, all of number sort. -/
def term {B F : SortContext sig} : {s : SortName} → Term sig B F s →
    Term sig₃ (ctx B) (ctx F) (sortMap s)
  | _, .bvar v => .bvar (var v)
  | _, .fvar v => .fvar (var v)
  | _, .app Func.zero .nil => Term.app (σ := sig₃) Func3.zero .nil
  | _, .app Func.succ (.cons x .nil) => Term.app (σ := sig₃) Func3.succ (.cons (term x) .nil)
  | _, .app Func.add (.cons x (.cons y .nil)) =>
      Term.app (σ := sig₃) Func3.add (.cons (term x) (.cons (term y) .nil))
  | _, .app Func.mul (.cons x (.cons y .nil)) =>
      Term.app (σ := sig₃) Func3.mul (.cons (term x) (.cons (term y) .nil))

/-- Formulas: membership becomes number-in-set membership. -/
def formula : {B F : SortContext sig} → Formula sig B F → Formula sig₃ (ctx B) (ctx F)
  | _, _, .falsum => .falsum
  | _, _, .truth => .truth
  | _, _, .rel () (.cons x (.cons X .nil)) =>
      .rel (σ := sig₃) Rel3.memNS (.cons (term x) (.cons (term X) .nil))
  | _, _, .equal a b => .equal (term a) (term b)
  | _, _, .neg a => .neg (formula a)
  | _, _, .conj a b => .conj (formula a) (formula b)
  | _, _, .disj a b => .disj (formula a) (formula b)
  | _, _, .imp a b => .imp (formula a) (formula b)
  | _, _, .iff a b => .iff (formula a) (formula b)
  | _, _, .forallE s a => .forallE (sortMap s) (formula a)
  | _, _, .existsE s a => .existsE (sortMap s) (formula a)

/-- A translated formula has no class quantifier. -/
theorem formula_classFree : {B F : SortContext sig} → (φ : Formula sig B F) →
    ClassFree (formula φ)
  | _, _, .falsum | _, _, .truth => trivial
  | _, _, .rel () (.cons _ (.cons _ .nil)) => trivial
  | _, _, .equal (sort := s) _ _ => by cases s <;> exact fun h => Sort3.noConfusion h
  | _, _, .neg a => formula_classFree a
  | _, _, .conj a b | _, _, .disj a b | _, _, .imp a b | _, _, .iff a b =>
      ⟨formula_classFree a, formula_classFree b⟩
  | _, _, .forallE s a | _, _, .existsE s a =>
      ⟨by cases s <;> exact fun h => Sort3.noConfusion h, formula_classFree a⟩

variable (M : Structure.{0,0,0,0} sig₃)

/-- The numbers and sets of `M`, as a structure for second-order arithmetic. -/
abbrev reduct : Structure.{0,0,0,0} sig where
  Carrier s := M.Carrier (sortMap s)
  nonempty s := M.nonempty (sortMap s)
  funcInterp
    | .zero, .nil => M.funcInterp Func3.zero .nil
    | .succ, .cons x .nil => M.funcInterp Func3.succ (.cons x .nil)
    | .add, .cons x (.cons y .nil) => M.funcInterp Func3.add (.cons x (.cons y .nil))
    | .mul, .cons x (.cons y .nil) => M.funcInterp Func3.mul (.cons x (.cons y .nil))
  relInterp
    | (), .cons x (.cons X .nil) => M.relInterp Rel3.memNS (.cons x (.cons X .nil))

/-- Read an environment of `M` as one of the reduct. -/
def pull {B F : SortContext sig} (η : Env M (ctx B) (ctx F)) : Env (reduct M) B F where
  boundVal v := η.boundVal (var v)
  freeVal v := η.freeVal (var v)

/-- An assignment of the reduct as one of `M`. -/
def liftAssign : {Γ : SortContext sig} → Assignment (reduct M) Γ → Assignment M (ctx Γ)
  | [], _ => fun v => nomatch v
  | _ :: _, a => fun v => match v with
    | .here => a .here
    | .there w => liftAssign (fun u => a (.there u)) w

theorem liftAssign_var : {Γ : SortContext sig} → (a : Assignment (reduct M) Γ) →
    {s : SortName} → (v : Variable Γ s) → liftAssign M a (var v) = a v
  | _ :: _, _, _, .here => rfl
  | _ :: _, a, _, .there v => liftAssign_var (fun u => a (.there u)) v

/-- A free environment of the reduct as one of `M`. -/
def lift {F : SortContext sig} (η : Env (reduct M) [] F) : Env M [] (ctx F) where
  boundVal v := nomatch v
  freeVal := liftAssign M η.freeVal

theorem pull_lift {F : SortContext sig} (η : Env (reduct M) [] F) :
    pull M (B := []) (lift M η) = η := by
  apply Env.ext
  · intro _ v; cases v
  · intro _ v; exact liftAssign_var M η.freeVal v

theorem pull_pushBound {B F : SortContext sig} {s : SortName} (η : Env M (ctx B) (ctx F))
    (x : M.Carrier (sortMap s)) :
    pull M (B := s :: B) (F := F) (η.pushBound x) =
      (pull M (B := B) (F := F) η).pushBound (sort := s) x := by
  apply Env.ext
  · intro _ v; cases v <;> rfl
  · intro _ v; rfl

theorem pull_pushFree {F : SortContext sig} {s : SortName} (η : Env M [] (ctx F))
    (x : M.Carrier (sortMap s)) :
    pull M (B := []) (F := s :: F) (η.pushFree x) =
      (pull M (B := []) (F := F) η).pushFree (sort := s) x := by
  apply Env.ext
  · intro _ v; cases v
  · intro _ v; cases v <;> rfl

theorem term_eval {B F : SortContext sig} : {s : SortName} → (t : Term sig B F s) →
    (η : Env M (ctx B) (ctx F)) → (term t).eval η = t.eval (pull M η)
  | _, .bvar _, _ => by rw [term]; rfl
  | _, .fvar _, _ => by rw [term]; rfl
  | _, .app Func.zero .nil, _ => by rw [term]; rfl
  | _, .app Func.succ (.cons x .nil), η => by
      rw [term]
      show M.funcInterp Func3.succ (.cons ((term x).eval η) .nil) =
        M.funcInterp Func3.succ (.cons (x.eval (pull M η)) .nil)
      rw [term_eval x η]
  | _, .app Func.add (.cons x (.cons y .nil)), η => by
      rw [term]
      show M.funcInterp Func3.add (.cons ((term x).eval η) (.cons ((term y).eval η) .nil)) =
        M.funcInterp Func3.add (.cons (x.eval (pull M η)) (.cons (y.eval (pull M η)) .nil))
      rw [term_eval x η, term_eval y η]
  | _, .app Func.mul (.cons x (.cons y .nil)), η => by
      rw [term]
      show M.funcInterp Func3.mul (.cons ((term x).eval η) (.cons ((term y).eval η) .nil)) =
        M.funcInterp Func3.mul (.cons (x.eval (pull M η)) (.cons (y.eval (pull M η)) .nil))
      rw [term_eval x η, term_eval y η]

/-- A translated formula holds in `M` exactly when the original holds in the reduct. -/
theorem satisfies_formula : {B F : SortContext sig} → (φ : Formula sig B F) →
    (η : Env M (ctx B) (ctx F)) → ((formula φ).satisfies η ↔ φ.satisfies (pull M η))
  | _, _, .falsum, _ => Iff.rfl
  | _, _, .truth, _ => Iff.rfl
  | _, _, .rel () (.cons x (.cons X .nil)), η => by
      show M.relInterp Rel3.memNS (.cons ((term x).eval η) (.cons ((term X).eval η) .nil)) ↔
        M.relInterp Rel3.memNS (.cons (x.eval (pull M η)) (.cons (X.eval (pull M η)) .nil))
      rw [term_eval M x η, term_eval M X η]
  | _, _, .equal a b, η => by
      show (term a).eval η = (term b).eval η ↔ a.eval (pull M η) = b.eval (pull M η)
      rw [term_eval M a η, term_eval M b η]
  | _, _, .neg a, η => not_congr (satisfies_formula a η)
  | _, _, .conj a b, η => and_congr (satisfies_formula a η) (satisfies_formula b η)
  | _, _, .disj a b, η => or_congr (satisfies_formula a η) (satisfies_formula b η)
  | _, _, .imp a b, η => imp_congr (satisfies_formula a η) (satisfies_formula b η)
  | _, _, .iff a b, η => iff_congr (satisfies_formula a η) (satisfies_formula b η)
  | _, _, .forallE s a, η => by
      show (∀ x, (formula a).satisfies (η.pushBound x)) ↔
        ∀ x, a.satisfies ((pull M (B := _) (F := _) η).pushBound (sort := s) x)
      exact forall_congr' fun x => by rw [← pull_pushBound]; exact satisfies_formula a _
  | _, _, .existsE s a, η => by
      show (∃ x, (formula a).satisfies (η.pushBound x)) ↔
        ∃ x, a.satisfies ((pull M (B := _) (F := _) η).pushBound (sort := s) x)
      exact exists_congr fun x => by rw [← pull_pushBound]; exact satisfies_formula a _

/-- A translated sentence is true in `M` exactly when the original is true in the reduct. -/
theorem trueIn_formula (φ : Sentence sig) :
    (formula φ).TrueIn M ↔ φ.TrueIn (reduct M) := by
  have e : pull M (B := []) (F := []) Env.empty = Env.empty := by
    apply Env.ext <;> (intro _ v; cases v)
  unfold Formula.TrueIn
  rw [satisfies_formula M φ Env.empty, e]

section Closure

variable {σ : Signature.{0,0,0}} {N : Structure.{0,0,0,0} σ}

/-- Every free environment is the previous one with its first value pushed. -/
theorem env_eq_pushFree {F : SortContext σ} {s : σ.SortSymbol} (η : Env N [] (s :: F)) :
    η = (⟨η.boundVal, fun v => η.freeVal (.there v)⟩ : Env N [] F).pushFree
      (η.freeVal .here) := by
  apply Env.ext
  · intro _ v; cases v
  · intro _ v; cases v <;> rfl

theorem forall_close_of {F : SortContext σ} (a : OpenFormula σ F)
    (all : ∀ η : Env N [] F, a.satisfies η) :
    (Metatheory.Formula.forall_close a).TrueIn N := by
  induction F with
  | nil => exact all Env.empty
  | cons s F ih =>
    rw [Metatheory.Formula.forall_close_cons]
    exact ih _ fun η => (Formula.satisfies_forallFreeTop η a).mpr fun x => all (η.pushFree x)

theorem of_forall_close {F : SortContext σ} (a : OpenFormula σ F)
    (h : (Metatheory.Formula.forall_close a).TrueIn N) : ∀ η : Env N [] F, a.satisfies η := by
  induction F with
  | nil =>
    intro η
    have e : η = Env.empty := by apply Env.ext <;> (intro _ v; cases v)
    rw [e]; exact h
  | cons s F ih =>
    rw [Metatheory.Formula.forall_close_cons] at h
    intro η
    rw [env_eq_pushFree η]
    exact (Formula.satisfies_forallFreeTop _ a).mp (ih _ h _) _

end Closure

/-- The comprehension instance of a body, read in any structure. -/
theorem comprehension_iff {σ : Signature.{0,0,0}} {N : Structure.{0,0,0,0} σ}
    {n s : σ.SortSymbol} (mem : Item1Comprehension.Membership σ n s) {F : SortContext σ}
    (a : OpenFormula σ (n :: F)) (η : Env N [] F) :
    (Item1Comprehension.comprehension mem a).satisfies η ↔
      ∃ X, ∀ x, (mem.atom (.bvar .here) (.bvar (.there .here))).satisfies
        ((η.pushBound (sort := s) X).pushBound (sort := n) x) ↔ a.satisfies (η.pushFree x) := by
  unfold Item1Comprehension.comprehension
  simp only [Formula.satisfies]
  refine exists_congr fun X => forall_congr' fun x => iff_congr Iff.rfl ?_
  rw [Formula.satisfies_substitute]
  apply Iff.of_eq
  apply congrArg (fun e : Env N [] (n :: F) => a.satisfies e)
  apply Env.ext
  · intro _ v; cases v
  · intro _ v; cases v <;> rfl

/-- The reduct of a model of Π²ₖ-CA₀ is a model of Goucher's `Z2`. -/
theorem reduct_models {k : Nat} (h : Theory.Models M (theory₃ k)) :
    Theory.Models (reduct M) Z2 := by
  intro ax law
  cases law with
  | nonzero => exact h _ .succNeZero
  | injective => exact h _ .succInj
  | predecessor => exact h _ .zeroOrSucc
  | addZero => exact h _ .addZero
  | addSucc => exact h _ .addSucc
  | mulZero => exact h _ .mulZero
  | mulSucc => exact h _ .mulSucc
  | extensionality => exact h _ .extSet
  | induction => exact h _ .induction
  | @comprehension F a =>
    apply forall_close_of
    intro η
    have big := of_forall_close _ (h _ (.setComprehension (formula a)
      (.matrix (formula_classFree a)))) (lift M η)
    obtain ⟨X, hX⟩ := (comprehension_iff memNS (formula a) (lift M η)).mp big
    refine (comprehension_iff _ a η).mpr ⟨X, fun x => ?_⟩
    have e : pull M (B := []) (F := SortName.num :: F) ((lift M η).pushFree x) =
        η.pushFree (sort := SortName.num) x := by
      apply Env.ext
      · intro _ v; cases v
      · intro _ v
        cases v
        · rfl
        · exact liftAssign_var M η.freeVal _
    exact (hX x).trans ((satisfies_formula M a _).trans
      (Iff.of_eq (congrArg (fun ν => Formula.satisfies ν a) e)))

/-! ## Orders and their minimum principle -/

/-- The membership relation of `sig`. -/
abbrev mem2 : Item1Comprehension.Membership sig SortName.num SortName.set := ⟨(), rfl⟩

/-- An arithmetic formula of `sig` translates to an arithmetic formula of `sig₃`. -/
theorem formula_supported : {B F : SortContext sig} → (φ : Formula sig B F) →
    Item1ComparisonEvidence.Supported (· = SortName.num) (fun _ => False) φ →
    Item1ComparisonEvidence.Supported (· = N) (fun _ => False) (formula φ)
  | _, _, .falsum, _ | _, _, .truth, _ => trivial
  | _, _, .rel () (.cons _ (.cons _ .nil)), h => h
  | _, _, .equal (sort := .num) _ _, _ => rfl
  | _, _, .equal (sort := .set) _ _, h =>
      absurd (show SortName.set = SortName.num from h) (by decide)
  | _, _, .neg a, h => formula_supported a h
  | _, _, .conj a b, h | _, _, .disj a b, h | _, _, .imp a b, h | _, _, .iff a b, h =>
      ⟨formula_supported a h.1, formula_supported b h.2⟩
  | _, _, .forallE .num a, h | _, _, .existsE .num a, h => ⟨rfl, formula_supported a h.2⟩
  | _, _, .forallE .set _, h | _, _, .existsE .set _, h => absurd h.1 (by decide)

theorem pull_endpoints (y x : M.Carrier N) :
    pull M (B := []) (F := [SortName.num, SortName.num])
      (Item1ArithmeticRoot.Order.endpoints (N := N) M y x) =
    Item1ArithmeticRoot.Order.endpoints (N := SortName.num) (reduct M) y x := by
  apply Env.ext
  · intro _ v; cases v
  · intro _ v
    cases v with
    | here => rfl
    | there v => cases v with
      | here => rfl
      | there v => cases v

/-- A translated comparison formula reads in `M` as the original reads in the reduct. -/
theorem satisfies_endpoints (φ : OpenFormula sig [SortName.num, SortName.num])
    (y x : M.Carrier N) :
    (formula φ).satisfies (Item1ArithmeticRoot.Order.endpoints (N := N) M y x) ↔
      φ.satisfies (Item1ArithmeticRoot.Order.endpoints (N := SortName.num) (reduct M) y x) := by
  exact (satisfies_formula M φ _).trans
    (Iff.of_eq (congrArg (fun e => Formula.satisfies e φ) (pull_endpoints M y x)))

/-- The minimum principle of a translated order holds in `M` exactly when the
minimum principle of the original holds in the reduct. -/
theorem trueIn_minimumPrinciple (φ : OpenFormula sig [SortName.num, SortName.num]) :
    (minimumPrinciple (formula φ)).TrueIn M ↔
      (Item1CounterexampleSource.minimumSentence mem2 φ).TrueIn (reduct M) := by
  have l := (Item1CounterexampleSource.satisfies_iff_minimumSentence memNS (formula φ) M).symm.trans
    (Item1CounterexampleSource.satisfies_iff_minimal memNS (formula φ) M)
  have r := (Item1CounterexampleSource.satisfies_iff_minimumSentence mem2 φ (reduct M)).symm.trans
    (Item1CounterexampleSource.satisfies_iff_minimal mem2 φ (reduct M))
  refine l.trans (Iff.trans ?_ r.symm)
  exact forall_congr' fun p => imp_congr Iff.rfl (exists_congr fun x => and_congr Iff.rfl
    (forall_congr' fun y => imp_congr (satisfies_endpoints M φ y x) Iff.rfl))

end OneYBounds.Reduct
