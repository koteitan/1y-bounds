import OneYBounds.Cert
import OneYBounds.Reduct
import Z2BM4.Converse.StandardCertificateTrace
import Z2BM4.Converse.DiagramPairing

/-!
# Codes of diagrams, terms, facts, lines and certificates

Every object of the certificate language gets a natural number:

* fixed-arity data (terms, facts, lines, instances, atoms, diagrams, steps)
  are nested pairs `pr a (pr b (… c))`, with a tag in front where there are
  several kinds;
* lists of varying length are `pr n b` with `n` the length and `b` a code of
  Gödel's beta function (`Nat.unbeta`).

`pr a b = (a + b)² + a` is the pairing of z2_eq_bm4. The facts and terms are
built from pairs only, so that the checker formula can write them as terms.

`Std` is the standard model of `Z2`: the structure without classes of the full
three-sorted model. Its numbers are the natural numbers, its pairing is `pr`,
its order is `<`, and its beta relation is `Nat.beta`.
-/

namespace OneYBounds.Code

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open OneY.RootIndexed
open Free (Term Fact)

/-- The pairing of z2_eq_bm4 on the natural numbers. -/
def pr (a b : Nat) : Nat := (a + b) * (a + b) + a

theorem le_pr_left (a b : Nat) : a ≤ pr a b := Nat.le_add_left a _

theorem le_pr_right (a b : Nat) : b ≤ pr a b := by
  unfold pr
  have : b ≤ (a + b) * (a + b) := by
    rcases Nat.eq_zero_or_pos (a + b) with h | h
    · omega
    · exact Nat.le_trans (Nat.le_add_left b a) (Nat.le_mul_of_pos_left _ h)
  omega

/-- A list: its length and a beta code. -/
noncomputable def lst (l : List Nat) : Nat := pr l.length (Nat.unbeta l)

theorem beta_unbeta (l : List Nat) {i : Nat} (h : i < l.length) :
    Nat.beta (Nat.unbeta l) i = l[i] :=
  Nat.beta_unbeta_coe l ⟨i, h⟩

/-- An atom `(layer, root, parent, child)`. -/
def atom (e : Atom) : Nat := pr e.layer (pr e.root (pr e.parent e.child))

/-- A top atom `(layer, root, parent)`. -/
def topAtom (d : TopAtom) : Nat := pr d.layer (pr d.root d.parent)

/-- A diagram: its size and the list of its atoms. -/
noncomputable def diagram (D : Diagram) : Nat := pr D.size (lst (D.atoms.map atom))

/-- An instance of finite reflection, from the codes of its terms. -/
noncomputable def inst (size : Nat) (atoms : List Atom) (cut K theta beta : Nat) (f : List Nat)
    (needs : List TopAtom) : Nat :=
  pr size (pr (lst (atoms.map atom)) (pr cut (pr K (pr theta (pr beta
    (pr (lst f) (lst (needs.map topAtom))))))))

mutual
/-- A term: `gen i ↦ (1, i)`, `wit … i ↦ (2, (instance, i))`. -/
noncomputable def term : Term → Nat
  | .gen i => pr 1 i
  | .wit size atoms cut K theta beta f needs i =>
      pr 2 (pr (inst size atoms cut K (term theta) (term beta) (terms f) needs) i)

/-- The codes of a list of terms. -/
noncomputable def terms : List Term → List Nat
  | [] => []
  | t :: ts => term t :: terms ts
end

theorem terms_eq : (l : List Term) → terms l = l.map term
  | [] => by simp [terms]
  | t :: ts => by simp [terms, terms_eq ts]

/-- A fact: `lt a b ↦ (1, (a, b))`, `rel k r p c ↦ (2, (k, (r, (p, c))))`. -/
noncomputable def fact : Fact → Nat
  | .lt a b => pr 1 (pr (term a) (term b))
  | .rel k r p c => pr 2 (pr k (pr (term r) (pr (term p) (term c))))

/-- An instance. -/
noncomputable def instance_ (I : Cert.Instance) : Nat :=
  inst I.size I.atoms I.cut I.K (term I.theta) (term I.beta) (I.f.map term) I.needs

theorem term_witness (I : Cert.Instance) {i : Nat} (h : ¬ i < I.cut) :
    term (I.witness i) = pr 2 (pr (instance_ I) i) := by
  simp [Cert.Instance.witness, h, term, instance_, terms_eq]

/-- A line, tagged `1, …, 5` by its rule. -/
noncomputable def line : Cert.Line → Nat
  | .hyp φ => pr 1 (fact φ)
  | .trans a b c => pr 2 (pr (term a) (pr (term b) (term c)))
  | .strict k i a b => pr 3 (pr k (pr (term i) (pr (term a) (term b))))
  | .weak k small large p c =>
      pr 4 (pr k (pr (term small) (pr (term large) (pr (term p) (term c)))))
  | .reflect I φ => pr 5 (pr (instance_ I) (fact φ))

/-- A step certificate: the list of its lines and the list of its labels. -/
noncomputable def step (c : Cert.Step) : Nat :=
  pr (lst (c.lines.map line)) (lst (c.labels.map term))

/-! ## The standard model -/

/-- The standard model of `Z2`. -/
abbrev Std : Structure.{0,0,0,0} sig := Reduct.reduct fullModel₃

theorem std_models : Theory.Models Std Z2 := Reduct.reduct_models fullModel₃ (fullModel₃_models 1)

theorem std_below (x y : Nat) : Z2BM4.DiagramColumns.below (M := Std) x y ↔ x < y :=
  Z2BM4.StandardCertificateTrace.below_iff x y

theorem std_entry (c i v : Nat) :
    Z2BM4.DiagramFormula.EntryValue (M := Std) c i v ↔ Nat.beta c i = v :=
  Z2BM4.StandardCertificateTrace.betaEntry c i v

theorem std_pair (a b : Nat) : Z2BM4.DiagramColumns.pair (M := Std) a b = pr a b := rfl

theorem std_zero : Z2BM4.DiagramColumns.zero Std = (0 : Nat) := rfl

theorem std_succ (x : Nat) : Z2BM4.DiagramColumns.succ (M := Std) x = x + 1 := rfl

theorem pr_inj {a b c d : Nat} (h : pr a b = pr c d) : a = c ∧ b = d :=
  Z2BM4.DiagramPairing.injective (M := Std) std_models h

end OneYBounds.Code
