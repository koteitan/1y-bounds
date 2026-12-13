import OneYBounds.Check

/-!
# The supply sentence in a structure

`Supply.Data M` are the four sets of the supply sentence S of docs/plan.md §2.2
in a structure `M`: the labels `al`, the order `pr` (the pairs `(a, b)` with
`a ≺ b`), the relation `rr` (the codes `(k, (η, (a, b)))` with `R(k, η, a, b)`),
and the chain `ch` (the pairs `(n, c_n)`). A function on numbers is a set of
pairs `(i, v)` (`Val`).

`Supply.Holds S b` says (S1)–(S4) with the chain restricted to the layers
below `b`: `≺` is transitive and well-founded on the labels (S1), `R` implies
`≺` and is weakened by `≺` (S2), finite reflection holds for every diagram of
`M` (S3, `Reflection`), and the chain is increasing and satisfies
`R(k, c_r, c_p, c_q)` for `k < b` and `r ≤ p < q` (S4, `Chain`). The chain
represents the diagrams whose atoms have layers below `b`; Lemma A' needs it
only for one diagram (`Minimum.minimum`).

Only the semantic form is needed: Lemma C' gives these sets in every model of
Π²₁-CA₀, and Lemma A' uses them in the reduct.
-/

namespace OneYBounds.Supply

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Form Check
open Z2BM4.DiagramColumns (Num Real below member pair succ)

variable {M : Structure.{0,0,0,0} sig}

/-- The set `F` maps `i` to `v`. -/
def Val (F : Real M) (i v : Num M) : Prop := member (pair i v) F

/-- The set `F` is a function. -/
def Func (F : Real M) : Prop := ∀ i v w, Val F i v → Val F i w → v = w

/-- The sets of the supply sentence. -/
structure Data (M : Structure.{0,0,0,0} sig) where
  al : Real M
  pr : Real M
  rr : Real M
  ch : Real M

namespace Data

variable (S : Data M)

/-- `a` is a label. -/
def InA (a : Num M) : Prop := member a S.al

/-- `a ≺ b`. -/
def Lt (a b : Num M) : Prop := member (pair a b) S.pr

/-- `R(k, η, a, b)`. -/
def R (k η a b : Num M) : Prop := member (pair k (pair η (pair a b))) S.rr

end Data

/-- The function `F` represents the diagram `d = (size, al)`: its values below
`size` are labels, increasing, and satisfy the relations of the atoms. -/
def Rep (S : Data M) (d : Num M) (F : Real M) : Prop :=
  ∃ size al, d = pair size al ∧ Func F ∧
    (∀ i, below i size → ∃ v, Val F i v ∧ S.InA v) ∧
    (∀ j, below j size → ∀ i, below i j → ∃ a b, Val F i a ∧ Val F j b ∧ S.Lt a b) ∧
    (∃ n, Len al n ∧ ∀ idx, below idx n → ∃ e, At al idx e ∧ ∃ l r p c,
      e = pair l (pair r (pair p c)) ∧
      ∃ a b cc, Val F r a ∧ Val F p b ∧ Val F c cc ∧ S.R l a b cc)

/-- `a` is the value of `F` at the last column of `d`. -/
def Last (d : Num M) (F : Real M) (a : Num M) : Prop :=
  ∃ size al, d = pair size al ∧ ∃ s, succ s = size ∧ Val F s a

/-- The diagram data of one use of finite reflection are well formed. -/
def DiagOK (size al cut K nl : Num M) : Prop :=
  below cut size ∧
    (∃ n, Len al n ∧ ∀ i, below i n → ∃ e, At al i e ∧ AtomValid e size) ∧
    (∃ n, Len nl n ∧ ∀ i, below i n → ∃ d, At nl i d ∧ NeedValid d size cut K)

/-- (S3) Finite reflection for every diagram `(size, al)` of `M`, cut `cut`, layer
`K`, needs `nl`, labels `θ`, `β`, and function `F`: the hypotheses of
`OneY.RootIndexed.FiniteReflection`, read in `M`, give a function `W`. -/
def Reflection (S : Data M) : Prop :=
  ∀ (size al cut K nl θ β : Num M) (F : Real M),
    DiagOK size al cut K nl → Rep S (pair size al) F → S.InA β →
    (∀ i, below i size → ∃ v, Val F i v ∧ S.Lt v β) →
    (∃ a, Val F cut a ∧ S.R K θ a β) →
    (∃ n, Len nl n ∧ ∀ idx, below idx n → ∃ d, At nl idx d ∧ ∃ l r p, d = pair l (pair r p) ∧
      (l = K → ∃ a, Val F r a ∧ S.Lt a θ) ∧ ∃ fr fp, Val F r fr ∧ Val F p fp ∧ S.R l fr fp β) →
    ∃ W : Real M, Rep S (pair size al) W ∧ (∀ i, below i cut → ∀ v, Val F i v → Val W i v) ∧
      ∃ t, Val F cut t ∧ (∀ i, below i size → ∃ w, Val W i w ∧ S.Lt w t) ∧
        (∃ n, Len nl n ∧ ∀ idx, below idx n → ∃ d, At nl idx d ∧ ∃ l r p,
          d = pair l (pair r p) ∧ ∃ wr wp, Val W r wr ∧ Val W p wp ∧ S.R l wr wp t)

/-- (S4) The chain `c` is an increasing sequence of labels with `R(k, c_r, c_p, c_q)`
for all `k` and `r ≤ p < q`. -/
def Chain (S : Data M) (bd : Num M) : Prop :=
  Func S.ch ∧ (∀ n, ∃ a, Val S.ch n a ∧ S.InA a) ∧
    (∀ j i a b, below i j → Val S.ch i a → Val S.ch j b → S.Lt a b) ∧
    (∀ k r p q a b c, below k bd → below r (succ p) → below p q → Val S.ch r a →
      Val S.ch p b → Val S.ch q c → S.R k a b c)

/-- (S1)–(S4), with the chain for the layers below `bd`. -/
structure Holds (S : Data M) (bd : Num M) : Prop where
  trans : ∀ a b c, S.Lt a b → S.Lt b c → S.Lt a c
  wf : ∀ X : Real M, (∃ a, S.InA a ∧ member a X) →
    ∃ a, S.InA a ∧ member a X ∧ ∀ b, S.InA b → member b X → ¬ S.Lt b a
  strict : ∀ k η a b, S.R k η a b → S.Lt a b
  weak : ∀ k η' η p q, S.Lt η' η → S.R k η p q → S.R k η' p q
  reflect : Reflection S
  chain : Chain S bd

end OneYBounds.Supply
