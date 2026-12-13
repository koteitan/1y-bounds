[← Back](../README.md) | [Chinese (Simplified)](plan-zh-hans.md) | [Chinese (Traditional)](plan-zh-hant.md) | [English](plan.md) | [Japanese](plan-ja.md) | [Korean](plan-ko.md)

# Plan for formalizing upper.md

**Status.** M0 (definitions of the language, the theories and the ordinals, and the statement of the target theorem), M1 (the outer facts (E1)–(E4) and the internal language), M2 (Lemma A'), M3 ($`R`$ on WO codes and (S1)–(S3)), M4 (independence of the code, Lemma D, Lemma E), M5 (the third-order internal language, Lemma B, the top predicate $`\mathrm{Top}`$) and M6 (names, the first gap, the chain, Lemma C') are done. M7 (the combination) is also done. Lemma C' is proved (`Supplied.lemmaC`), and the target theorem `UpperBound` is proved without assumptions (`OneYBounds.upperBound`). Progress is tracked in [task.md](task.md). The Lean code is in [lean/](../lean/). The rest of this document is the plan. It describes the plan for proving the upper bound $`|\text{1-Y}| \lt |\Pi^2_1\text{-}\mathsf{CA}_0|`$ of [upper.md](../upper.md) in Lean. For proof-theoretic ordinals we use the same definition as Goucher and hzyhhzy.

## 0. Summary

- The goal is to prove the proposition `UpperBound` of section 1. $`|\Pi^2_k\text{-}\mathsf{CA}_0|`$ is defined by extending Goucher's definition of $`|Z_2|`$ to the third-order language.
- As in Goucher's work, the proof goes through the completeness theorem. We show that the least element principle for a certain recursive order $`P`$ holds in every model of $`\Pi^2_1\text{-}\mathsf{CA}_0`$. $`P`$ is chosen with order type at least $`|\text{1-Y}|+1`$.
- The sketch in the old version of upper.md was restructured in three places into a form that is easier to formalize. upper.md has been rewritten in the restructured form.

| Part | Old upper.md | This plan |
|---|---|---|
| semantic layer | tower of truth over $`L_{\omega_1}`$, Skolem closure, Mostowski collapse | the relation $`R`$ on ordinals (the semantic layer of [1y-wo-por](https://github.com/koteitan/1y-wo-por), based on patterns of resemblance) |
| Lemma A | reprove the combinatorial layer inside the model | certificates (Goucher's method); inside the model only the soundness of the checker is shown |
| supply sentence | the sequence $`(\alpha_n)`$ and codes of the tower | a sentence that states only the existence of a label structure $`(\alpha, \prec, R, c)`$ |

- The estimated size is 60,000–120,000 lines (section 3). For comparison, Goucher's z2_eq_bm4 has 46,027 lines.

## 1. The target theorem

Goucher's logic library ([z2_eq_bm4](https://github.com/apgoucher/z2_eq_bm4)) is many-sorted first-order logic. The strong completeness theorem is proved in a general form that takes an encoding of the symbols of the signature (`SymbolCoding`) ([NativeCompleteness.lean](https://github.com/apgoucher/z2_eq_bm4/blob/master/Z2BM4/NativeCompleteness.lean)). Next to the signature `sig` of second-order arithmetic (whose sorts are numbers and sets), we add a third-order signature.

| Name | Content |
|---|---|
| `sig₃` | three sorts: numbers, sets and classes. The functions are $`0, S, +, \cdot`$. Two relations: "number $`\in`$ set" and "set $`\in`$ class" |
| `theory₃ k` | the axioms of $`\Pi^2_k\text{-}\mathsf{CA}_0`$ in [section 1.4 of lower.md](../lower.md#14-theories-and-proof-theoretic-ordinals) |
| `Presentation₃ k` | the fields of Goucher's `Presentation` (arithmetical comparison formula, recursiveness, transitivity, comparability) and a Hilbert derivation of the least element principle in `theory₃ k` |
| `pto₃ k` | the supremum of the order types over all `Presentation₃ k`. This is $`|\Pi^2_k\text{-}\mathsf{CA}_0|`$ |
| `oneYType wo` | the order type of the lexicographic order `GeneratedLt` on the set `GeneratedExpr` of all generated 1-Y sequences. Defined in [OneY/Dynamics.lean](https://github.com/koteitan/1y-wo-por/blob/main/OneY/Dynamics.lean) of 1y-wo-por (Phyrion's definition) |

`Presentation₃` has the same form as hzyhhzy's `FragmentPresentation` ([Fragment.lean](https://github.com/hzyhhzy/proof-theoretic-ordinal-results/blob/main/bms-bounds/Fragment.lean)), except that it has no field for a derivation in $`Z_2`$. The comparison formula is written in `sig` and translated into `sig₃` by `Reduct.formula` (section 2.3). For the least element principle sentence we use `minimumSentence` of z2_eq_bm4 for the relation "number $`\in`$ set".

```lean
def UpperBound : Prop :=
  ∀ wo : Por.StrictWellOrder GeneratedExpr GeneratedLt, oneYType wo < pto₃ 1
```

`wo` is given by `generated_strictWellOrder expansion_wellFounded` of 1y-wo-por. This has the same form as Goucher's `bm4Type wo`.

The Lean files are as follows (12,000 lines in total). None of them contains `sorry`, and the only axioms are `propext`, `Classical.choice` and `Quot.sound`.

| File | Content |
|---|---|
| [Theory3.lean](../lean/OneYBounds/Theory3.lean) | `sig₃`, $`\Pi^2_k`$ formulas `Pi2`, `theory₃ k`, validity of the axioms in the standard model `fullModel₃` (`fullModel₃_models`), application of the completeness theorem `derive₃` |
| [Ordinal3.lean](../lean/OneYBounds/Ordinal3.lean) | `Presentation₃ k`, well-foundedness by soundness, `pto₃ k`, monotonicity of `pto₃` |
| [Statement.lean](../lean/OneYBounds/Statement.lean) | `oneYType`, `UpperBound`, the lemma for the last step `oneYType_lt_pto₃_of_lt_type` |
| [Rank.lean](../lean/OneYBounds/Rank.lean) | (E2) `Gen.exists_le_expand`, comparison of order types `oneYType_lt_type` |
| [Free.lean](../lean/OneYBounds/Free.lean) | the free frame (`Term`, `Fact`, `Derives`), its finite reflection `finiteReflection`, (E1) in the free frame `step` |
| [Cert.lean](../lean/OneYBounds/Cert.lean) | certificate lines `Line`, the checker `Valid` and `Accept`, writing derivations in the free frame as certificates `certified`, existence of an accepted certificate for every step `exists_accept` |
| [Reduct.lean](../lean/OneYBounds/Reduct.lean) | the translation `formula` from `sig` to `sig₃` and agreement of truth values `satisfies_formula`, the structure without classes `reduct`, the fact that it is a model of Goucher's `Z2` `reduct_models`, transfer of the least element principle sentence `trueIn_minimumPrinciple` |
| [Arith.lean](../lean/OneYBounds/Arith.lean) | the internal language with variables written as de Bruijn indices (`Tm`, `Fm`), semantics `Fm.holds`, conversion into `sig` formulas and reading back `Fm.read`, comprehension, induction and the least number principle in models of $`Z_2`$ |
| [ModelArith.lean](../lean/OneYBounds/ModelArith.lean) | properties of addition and order in models of $`Z_2`$, upper bounds on the values of pairing and of the β function |
| [Code.lean](../lean/OneYBounds/Code.lean) | encoding of diagrams, terms, facts, lines and certificates as numbers, the standard model `Std` |
| [Form.lean](../lean/OneYBounds/Form.lean) | formulas for decomposing pairs and reading sequences (all quantifiers bounded), and semantic lemmas that hold in every model |
| [Check.lean](../lean/OneYBounds/Check.lean) | the checker formula `accept` and its meaning `Accept` (`holds_accept`) |
| [CheckStd.lean](../lean/OneYBounds/CheckStd.lean) | the code of an accepted certificate satisfies the checker formula in the standard model `accept_code` |
| [Tree.lean](../lean/OneYBounds/Tree.lean) | the formula `node` for nodes of the tree $`T`$, the Kleene–Brouwer order `kb`, the formula `ord` for the order $`P`$, and their meaning |
| [TreeStd.lean](../lean/OneYBounds/TreeStd.lean) | $`P`$ is a strict linear order in the standard model (`ord_irrefl`, `ord_trans`, `ord_total`), existence of child nodes `exists_child` |
| [ArithFree.lean](../lean/OneYBounds/ArithFree.lean) | writing formulas without set variables as arithmetical formulas `Fm.writeA`, the form with two free variables `Fm.twoF` |
| [Decide.lean](../lean/OneYBounds/Decide.lean) | the evaluation `Fm.evalL` of bounded formulas is primitive recursive and agrees with truth in the standard model |
| [Order.lean](../lean/OneYBounds/Order.lean) | the comparison formula `formula` of $`P`$ is arithmetical (`arithmetic`), recursive (`recursive`) and a linear order (`transitive`, `comparable`) |
| [Child.lean](../lean/OneYBounds/Child.lean) | the correspondence `SeqNode` between nodes and sequences, the seed nodes below the root `start`, child nodes `child`, the order type of a presentation with comparison formula `formula` is larger than $`|\text{1-Y}|`$ `lt_type` |
| [Supply.lean](../lean/OneYBounds/Supply.lean) | the sets of the supply sentence `Data` (labels, $`\prec`$, $`R`$, chain) and (S1)–(S4) `Holds` |
| [SoundForm.lean](../lean/OneYBounds/SoundForm.lean) | the invariant `qF` of the soundness induction, the formulas of the sets built by comprehension, and their meaning |
| [Sound.lean](../lean/OneYBounds/Sound.lean) | soundness of the checker `sound`: an accepted certificate takes a representation to a representation with a smaller last label |
| [MinForm.lean](../lean/OneYBounds/MinForm.lean) | the formulas for representations `repF`, nodes of the leftmost path `pathF` and the set of last labels `yF`, and their meaning |
| [Minimum.lean](../lean/OneYBounds/Minimum.lean) | the least element argument: children on the leftmost path `path_child`, $`Y`$ is nonempty `y_nonempty`, $`Y`$ extends downward `y_step`, existence of a least element `minimum` |
| [LemmaA.lean](../lean/OneYBounds/LemmaA.lean) | Lemma A': the least element principle for $`P`$ in models of $`Z_2`$ `minimumSentence_true` and in reducts of models of `theory₃ k` `minimumPrinciple_true` |
| [Final.lean](../lean/OneYBounds/Final.lean) | the statement of Lemma C' `LemmaC`, the presentation of $`P`$ assuming it `presentation`, the target theorem assuming Lemma C' and the well-foundedness of expansion `upperBound` |
| [Recursion.lean](../lean/OneYBounds/Recursion.lean) | transfinite recursion `recursion` along well-founded codes for local operators given by formulas of the internal language (uses `DiagramRecursion.history` of z2_eq_bm4) |
| [Keys.lean](../lean/OneYBounds/Keys.lean) | the keys $`(k, \eta, a, b)`$ of the recursion for $`R`$, the code `keyCode` of the lexicographic order on $`(b, k, \eta)`$, and its well-foundedness `minimum` |
| [Resemble.lean](../lean/OneYBounds/Resemble.lean) | satisfaction of queries `Sat`, one step of the recursion `Rule` ($`R^-`$ of section 2.4), the fact that it reads only below the key `keyRule_local` |
| [Construct.lean](../lean/OneYBounds/Construct.lean) | the sets of the supply sentence for each WO code `exists_data`, and the fact that they satisfy (S1)–(S3) `holds_of_data` |
| [Good.lean](../lean/OneYBounds/Good.lean) | good points `Good`, Lemma D `chain_rule`, the supply sentence holds for an increasing sequence of good points `holds_of_good`, Lemma E `replace`, the case of a countable top `good_top` |
| [Transport.lean](../lean/OneYBounds/Transport.lean) | transport of the satisfaction of queries and of parameters along isomorphisms `PIso` of initial segments (`sat_along`, `params_along`), $`R^-`$ is carried over by these isomorphisms `transport` |
| [Arith3.lean](../lean/OneYBounds/Arith3.lean) | the third-order internal language (`Fm3`, with class quantifiers and "set $`\in`$ class"), semantics `Fm3.holds`, conversion into and reading from `sig₃`, set and class comprehension by $`\Pi^2_1`$ comprehension (`setOf`, `classOf`) |
| [ClassRec.lean](../lean/OneYBounds/ClassRec.lean) | Lemma B: recursion `exists_fix` of $`\Pi^2_0`$ operators with class parameters along a well-founded order on a class |
| [CodeForm.lean](../lean/OneYBounds/CodeForm.lean) | formulas about WO codes (well-order `woF`, isomorphism of initial segments `initIsoF`, `Below`, fixed point of the recursion `fixF`), and the code `Enc` that represents tuples $`(l, V, a, b)`$ by sets |
| [Top.lean](../lean/OneYBounds/Top.lean) | the top predicate: satisfaction at the class top `SatK`, the stage formula `StageTop`, transitivity and well-foundedness of the stage order `LtTop`, each stage reads only earlier stages `stage_local`, existence of $`\mathrm{Top}`$ `exists_top` |
| [TopIso.lean](../lean/OneYBounds/TopIso.lean) | $`\mathrm{Top}`$ does not depend on the code: codes with isomorphic initial segments belong to $`\mathrm{Top}`$ together `mem_of_topR` |
| [Val.lean](../lean/OneYBounds/Val.lean) | values of terms: the stage formula `StageVal` for the 4 kinds of terms (witness heights $`h_\kappa`$ and $`h_s`$, next good points $`\mathrm{next}_\kappa`$ and $`\mathrm{next}_s`$), the class of values by Lemma B `exists_val`, uniqueness of values up to isomorphism of initial segments `val_unique` |
| [Names.lean](../lean/OneYBounds/Names.lean) | names `Raw`, the least type $`\nu_0`$ without a name and the cases (a), (b) `gap`, existence of the values of each operation (`val_winK`, `val_winS`, `val_goodK`, `val_goodS`) |
| [Assemble.lean](../lean/OneYBounds/Assemble.lean) | transfer of witnesses along isomorphisms of initial segments `transfer`, changing the code of $`R^-`$ (`fix_agree`, `sat_fix`), the increasing sequence of good points `chain` |
| [LemmaC.lean](../lean/OneYBounds/LemmaC.lean) | Lemma C' `lemmaC`: case (a) `caseA` (Lemma E), case (b) `caseB` (`good_top`). The target theorem `upperBound` assuming only the well-foundedness of expansion |
| [Main.lean](../lean/OneYBounds/Main.lean) | the target theorem `upperBound` without assumptions, using `Por.expansion_wellFounded` of 1y-wo-por, and its order-type form `generated_lt_pto₃` |
| [Weak.lean](../lean/OneYBounds/Weak.lean) | the recursion axiom `recSentence`, the theories `theoryATR` ($`\mathsf{ATR}^3_0`$), `theory1Y` ($`T_{\mathrm{1Y}}`$) and `theoryOmega` ($`T_{\lt\omega}`$), their ordinals `ptoIn`, and the bounds `oneY_lt_pto1Y`, `pto1Y_le_ptoATR`, `ptoATR_le_pto₃`, `oneY_le_ptoOmega`, `ptoOmega_le_pto1Y` |
| [Layer.lean](../lean/OneYBounds/Layer.lean) | the order $`P_L`$ with the layers bounded by $`L`$ (`ordLFm`) and its presentation, Lemma A' for $`P_L`$ `minimumPrincipleL_true`, the rank of a seed is less than $`\mathrm{otp}(P_{L(m)})`$ `typein_seed_lt_type` |
| [Plus.lean](../lean/OneYBounds/Plus.lean) | the block order $`\lhd^c_{\omega_1}`$ `LtBlock`, one layer of $`\mathrm{Top}`$ by a recursion of length $`\omega_1`$ `step`, $`\mathrm{Top}`$ up to the layer $`L`$ `exists_topL`, the theory `theoryPlus` ($`\Pi^2_0\text{-}\mathsf{CA}_0^+`$) and the bounds `ptoOmega_le_ptoPlus`, `ptoPlus_le_ptoATR`, `oneY_le_ptoPlus` |

## 2. Structure of the proof

```math
|\text{1-Y}| \lt \mathrm{otp}(P) \le |\Pi^2_1\text{-}\mathsf{CA}_0| .
```

### 2.1 The order P

Let $`T`$ be the tree of all finite sequences $`\sigma`$ of the following form.

```math
\sigma = \bigl(D_0, (D_1, c_1), \ldots, (D_j, c_j)\bigr)
```

Here $`D_i`$ is a nonempty diagram (`Diagram` of 1y-wo-por), and $`c_i`$ is accepted by the checker `Cert.Accept` as a certificate for the step $`(D_{i-1}, D_i)`$ (section 2.3). In the encoding as numbers, the entries of the sequence are the pairs $`(D_i, c_i)`$ (with $`c_0 = 0`$), and the code of the sequence is the least of the pairs of its length and a β-function code (`Tree.node`). 1-Y expansion does not appear in the definition of the tree. $`P`$ is the Kleene–Brouwer order of $`T`$ transferred to all of $`\mathbb N`$. All numbers that are not codes in $`T`$ are placed below the codes in $`T`$, and among themselves they are ordered as numbers. The root (the empty sequence) is the greatest element.

A node $`\sigma \in T`$ carries a sequence $`s`$ if the last diagram of $`\sigma`$ is the diagram `exprDiagram s` of $`s`$. The empty sequence is carried by every number that is not a code in $`T`$.

Outside (in Lean's type theory) we show the following.

- (E1) For a nonempty sequence $`s`$ and $`N`$, if $`s[N]`$ is nonempty, there is an accepted certificate for the step $`(\texttt{exprDiagram}\ s, \texttt{exprDiagram}\ s[N])`$ (`Cert.exists_accept`, proved). The assumption that the starting sequence is generated is not needed. Hence, for a node carrying $`s`$ there is a child node carrying $`s[N]`$, or a number that is not a code in $`T`$.
- (E2) In $`G`$, if $`t \lt_{\mathrm{lex}} s`$, then $`t \le_{\mathrm{lex}} s[N]`$ for some $`N`$. This follows from `generated_exprLt_iff` of 1y-wo-por (on $`G`$, $`\lt_{\mathrm{lex}}`$ coincides with reachability by expansion). Hence the rank of the root of $`T`$ is at least $`|\text{1-Y}|`$. This is proved in Lean (`Gen.exists_le_expand`).
- (E3) In $`P`$, child nodes are smaller than their parent nodes, and the numbers that are not codes in $`T`$ are smaller than every node. A well-order in which every node has a child node below it for each expansion has order type larger than $`|\text{1-Y}|`$ (`oneYType_lt_type`, proved). Hence $`\mathrm{otp}(P) \gt |\text{1-Y}|`$ (`Child.lt_type`, proved). No general comparison between the rank of a tree and the order type of its Kleene–Brouwer order is needed.
- (E4) $`P`$ is expressed by an arithmetical formula, is recursive, and is a linear order on $`\mathbb N`$ (`Order.arithmetic`, `Order.recursive`, `Order.transitive`, `Order.comparable`, proved). All quantifiers of the formula are bounded, so its truth in the standard model is determined by a primitive recursive evaluation function (`Decide.Fm.holds_std`).

### 2.2 The supply sentence S

$`\mathsf S`$ is the following statement.

> There exist a set $`\alpha \subseteq \mathbb N`$, a relation $`{\prec} \subseteq \alpha^2`$, $`R \subseteq \mathbb N \times \alpha^3`$ and a sequence $`c : \mathbb N \to \alpha`$ that satisfy the following.
>
> - (S1) $`\prec`$ is a well-order on $`\alpha`$.
> - (S2) If $`R(k,\eta,a,b)`$, then $`a \prec b`$. If $`\eta' \prec \eta`$ and $`R(k,\eta,p,q)`$, then $`R(k,\eta',p,q)`$.
> - (S3) Finite reflection `FiniteReflection` holds for every finite diagram in the model.
> - (S4) $`c_0 \prec c_1 \prec \cdots`$, and $`R(k, c_r, c_p, c_q)`$ for all $`k`$ and $`r \le p \lt q`$.

(S1) is $`\Pi^1_1`$ and the rest is arithmetical, so $`\mathsf S`$ is a $`\Sigma^1_2`$ sentence. In Lean, $`\mathsf S`$ is not made into a sentence; it is stated by four sets in a model of $`Z_2`$, `Supply.Data`, and the conditions `Supply.Holds` that they satisfy. (S1) consists of transitivity and the existence of a $`\prec`$-minimal element in every set that meets $`\alpha`$ (well-foundedness). (S3) states that for a diagram in the model (its length may be nonstandard) and a label function (a set), the hypotheses of `FiniteReflection` of 1y-wo-por yield a witness function (`Supply.Reflection`). (S1)–(S4) state, for countable structures, the six assumptions required by the entry theorem of the combinatorial layer (section 2.3 of [notes/01-design.md](https://github.com/koteitan/1y-wo-por/blob/main/notes/01-design.md) of 1y-wo-por). In ZFC, the $`R`$ and the chain $`c`$ of 1y-wo-por, restricted to below $`\rho = \sup_t c_t`$, satisfy $`\mathsf S`$.

### 2.3 Lemma A' (certificates): $`\mathrm{WO}(P)`$ holds in every model of $`Z_2 + \mathsf S`$

**Language.** Lemma A' is stated in the second-order language `sig`. The structure obtained from a model of $`\Pi^2_1\text{-}\mathsf{CA}_0`$ by removing the classes is a model of Goucher's `Z2` (`Reduct.reduct_models`, proved). Hence the internal tools of Goucher's z2_eq_bm4 can be imported and used. The formulas of the checker and of the order are written in a small language with number variables and set variables. For atomic formulas we use the pairing, the order and Gödel's β function of z2_eq_bm4 (`DiagramColumns`, `DiagramFormula`), and we provide conversion into `sig` formulas and lemmas for reading them in any model (1-3-2-1). $`\mathsf S`$ is not made into a sentence. Lemma C' shows that the structure obtained from a model of $`\Pi^2_1\text{-}\mathsf{CA}_0`$ by removing the classes contains sets that satisfy `Supply.Holds`.

**Certificates.** The one-step lemma `expand_lastRepresentation_lower` ([OneY/RootIndexed/ExpansionWellFounded.lean](https://github.com/koteitan/1y-wo-por/blob/main/OneY/RootIndexed/ExpansionWellFounded.lean) of 1y-wo-por) is general in the type $`\alpha`$ of labels. It uses only four assumptions, transitivity, $`R \Rightarrow \prec`$, weakening and finite reflection, and does not use well-foundedness. The rules of certificates are the following five.

1. transitivity
2. $`a \prec b`$ from $`R(k,\eta,a,b)`$
3. weakening
4. one application of finite reflection (introduces new label symbols)
5. assumption (an edge of the starting diagram)

The symbolic structure generated by these rules (the free frame) satisfies the four assumptions. Applying the one-step lemma to it gives, for each standard $`s`$ and $`N`$, a representation of the diagram of $`s[N]`$ and a derivation showing that the last label becomes smaller. A certificate is that derivation written out. Goucher built certificates by applying the expansion theorem of BM4 to a free frame. This is the same method.

A certificate is a sequence of lines (`Cert.Line`). Each line states one fact of the free frame, and its premises are searched for among the facts of earlier lines; they are not referred to by line numbers. Hence the concatenation of two accepted sequences is also accepted, and every derivation in the free frame can be written as a certificate (`Cert.certified`). A certificate for a step (`Cert.Step`) consists of a sequence of lines and a sequence of terms that serve as the labels of the new diagram. The checker `Cert.Accept` checks that the sequence of lines is accepted and that its facts include the facts that the sequence of terms represents the new diagram and that the last label is smaller than the last generator of the starting diagram. In the encoding as numbers, terms are represented by pairs and sequences by the β function.

**Inside.** In a model $`M`$ of $`Z_2 + \mathsf S`$ we show the following.

1. Soundness of the checker (1-3-4-3-1). If there are a representation $`g`$ of $`D`$ and an accepted certificate for the step $`(D, D')`$, then there is a representation $`g'`$ of $`D'`$ whose last label is $`\prec`$-smaller than the last label of $`g`$. The proof is by induction on lines. We keep a function from codes of terms to labels as a set, and when a new term appears in a finite-reflection line, we choose a witness by (S3) and extend the function. The length of the certificate may be nonstandard (`Sound.sound`, proved).
2. Least element (1-3-4-3-2). Suppose a set $`X`$ is nonempty and has no $`P`$-least element. $`X`$ contains no number that is not a code in $`T`$ (if it did, the smallest such number would be a $`P`$-least element). Let $`L`$ be the set of nodes whose subtree meets $`X`$ and to the left of which there is no element of $`X`$. The root belongs to $`L`$. Every node in $`L`$ has a child in $`L`$ (otherwise that node would be the least element of $`X`$). Let $`Y`$ be the set of all last labels of representations of the last diagrams of the non-root nodes of $`L`$. The diagrams of the children of the root can be represented by the chain of (S4), so $`Y`$ is nonempty. By 1, for every element of $`Y`$ there is an element of $`Y`$ that is $`\prec`$-smaller. This contradicts (S1) (`Minimum.minimum`, proved). The version in the form of the least element principle sentence is `LemmaA.minimumSentence_true`, and its transfer to models of `theory₃ k` is `LemmaA.minimumPrinciple_true`.

Neither the construction of an infinite path nor general theorems about Kleene–Brouwer orders are needed. The definition of $`Y`$ involves quantification over the sets that serve as representations, but comprehension in $`Z_2`$ holds for all formulas.

There is no need to reprove the combinatorial layer of 1-Y (about 29,000 lines) inside the model. Inside the model, only the codes of diagrams and certificates are used.

### 2.4 Lemma C': $`\mathsf S`$ holds in every model of $`\Pi^2_1\text{-}\mathsf{CA}_0`$

A proof sketch is in [section 5 of upper.md](../upper.md#5-lemma-c). Here it is split into units of formalization.

1. **R (done).** The $`R`$ in Lean is the downward half $`R^-`$ of the $`R`$ of 1y-wo-por. A query of layer $`k`$ is a tuple of a diagram, a cut and requirements on the top (`Supply.DiagOK`). A query holds at height $`\gamma`$ (`Resemble.Sat`) if there is an increasing function with values below $`\gamma`$ that satisfies the atoms by $`R^-`$ and the requirements by $`R^-`$ with top $`\gamma`$. $`R^-(k,\theta,a,b)`$ means that $`\theta \le a \lt b`$ and that every query whose parameters are below $`a`$ and whose named roots of layer $`k`$ are below $`\theta`$ holds at height $`a`$ if it holds at height $`b`$ (`Resemble.Rule`). The $`R`$ of 1y-wo-por requires agreement of $`\Sigma_1`$ truth in both directions, but (S2)–(S4) use only the direction from $`b`$ to $`a`$. On a WO code $`W`$, the keys $`(k,\theta,a,b)`$ are ordered by the lexicographic order of $`(b,k,\theta)`$ (`Keys`), and the recursion uses `DiagramRecursion.history` of z2_eq_bm4 (`Arith.recursion`). Each stage is arithmetical, so this can be done inside a model of $`Z_2`$, and neither the general theory of $`\mathsf{ATR}_0`$ nor satisfaction relations for countable structures are needed. (S1)–(S3) are proved for every WO code in every model of $`Z_2`$ (`Construct.exists_data`, `Construct.holds_of_data`).
2. **Independence of the code.** The relations $`R^-`$ on two WO codes with isomorphic initial segments are carried to each other by the isomorphism. This allows us to treat $`R^-`$ as a relation on countable ordinals (`OrdinalTypes` of z2_eq_bm4).
3. **Lemma D (chain).** Define the good points for the top $`T`$ by $`\mathrm{Good}_T(\delta) :\iff \forall k\ R^-(k,\delta,\delta,T)`$. If $`\delta \lt \delta' \lt T`$ are both good points, then $`R^-(k,\theta,\delta,\delta')`$ for all $`k`$ and $`\theta \le \delta`$. Hence an increasing sequence of good points is a chain as in (S4). This is a second-order argument.
4. **Lemma E (replacing the top).** Let $`a \lt \tau`$, and assume that whenever a query with parameters below $`a`$ holds at height $`\tau`$, a witness with values below $`a`$ can be found. Then $`R^-(k,\theta,x,a) \iff R^-(k,\theta,x,\tau)`$ for $`\theta \le x \lt a`$, and $`a`$ is a good point for the top $`\tau`$. The proof is by induction on $`(k,\theta)`$. The case where $`\tau`$ is a countable ordinal and the case of $`\kappa`$ in 5 below are handled by one abstract lemma.
5. **Top predicate.** Let $`\kappa`$ be the collection of all countable ordinals ($`\omega_1`$, a class), and build $`\mathrm{Top}_k(\theta,x) :\iff R^-(k,\theta,x,\kappa)`$ by recursion on $`(k,\theta) \in \omega \times \kappa`$. Each stage is a $`\Pi^2_0`$ operator with class parameters. Lemma B (third-order transfinite recursion) is used. This is the only place where $`\Pi^2_1`$ comprehension is used.
6. **Names (done).** Terms are built by four operations: the least witness heights $`h_\kappa`$ and $`h_s`$ (the top is $`\kappa`$ or the value of a term $`s`$), and the next good points $`\mathrm{next}_\kappa`$ and $`\mathrm{next}_s`$ (`Val`). $`h`$ is "the least $`x`$ such that all values of the witness are at most $`x`$". The values of terms are called names. The order of the names forms a set by $`\Pi^2_0`$ comprehension with $`\mathrm{Top}`$ as a parameter. By `FirstGap.firstGap` and `FirstGap.nextNamed` of Goucher's z2_eq_bm4 (used there to construct the seeds of BM4 without the axiom of choice), there is a least countable ordinal $`a`$ without a name, and either all names are below $`a`$, or there is a least name $`b`$ above $`a`$ and the only names below $`b`$ are those below $`a`$.
7. **Chain (done).** If all names are below $`a`$, let $`\tau = \kappa`$, $`T = a`$; if $`b`$ exists, let $`\tau = T = b`$. Least witness heights have names, so the assumption of Lemma E holds. The next good point after a $`\gamma`$ below $`a`$ also has a name and is at most $`a`$, so it is below $`a`$. Hence $`\mathrm{Good}_T`$ is unbounded below $`a`$. Let $`c`$ be its first $`\omega`$ elements and use Lemma D. $`\alpha`$ and $`\prec`$ are taken from a WO code of $`T+1`$.

### 2.5 Combination

Let $`M`$ be a model of `theory₃ 1`.

1. The structure $`M_2`$ obtained from $`M`$ by removing the classes is a model of $`Z_2`$ (`Reduct.reduct_models`).
2. By section 2.4, $`M_2`$ contains sets that satisfy `Supply.Holds`.
3. By section 2.3, $`\mathrm{WO}(P)`$ holds in $`M_2`$.
4. The least element principle is the statement "every set that has an element has a minimal element", and the sets are the same in $`M`$ and $`M_2`$, so the translated least element principle for $`P`$ holds in $`M`$ (`Reduct.trueIn_minimumPrinciple`). 3 and 4 are proved in `LemmaA.minimumPrinciple_true`.
5. The completeness theorem (`derive₃`) gives a derivation in `theory₃ 1`, which yields an element of `Presentation₃ 1`.
6. By (E3), its order type is larger than $`|\text{1-Y}|`$. The target proposition follows by `oneYType_lt_pto₃_of_lt_type`.

1–6 are proved in a form that assumes Lemma C' (`Final.LemmaC`) and the well-foundedness of expansion (`WellFounded Step`) (`Final.upperBound`). Since Lemma C' is proved (`Supplied.lemmaC`), the target theorem is proved in a form that assumes only the well-foundedness of expansion (`Supplied.upperBound`). The well-foundedness of expansion is given by `Por.expansion_wellFounded` of 1y-wo-por, so the target theorem is proved without assumptions (`OneYBounds.upperBound`).

## 3. Milestones

| Milestone | Content | Estimate (lines) | Available assets |
|---|---|---|---|
| M0 (done) | `sig₃`, `theory₃`, `Presentation₃`, `pto₃`, soundness in the standard model $`(\mathbb N, \mathcal P(\mathbb N), \mathcal P(\mathcal P(\mathbb N)))`$, application of the completeness theorem, statement of the target proposition | 464 (actual) | Goucher's logic library |
| M1 (done) | outside: the free frame and the existence of certificates (E1), (E2), (E3), arithmetization and recursiveness of $`P`$ (E4), the internal language | 3,571 (actual) | the combinatorial layer of 1y-wo-por, the arithmetization tools of Goucher and hzyhhzy |
| M2 (done) | inside of Lemma A': reduct to the second-order language, soundness of the checker, the least element argument | 1,742 (actual) | Goucher's proof of the soundness of his checker (same form) |
| M3 (done) | transfinite recursion of $`R^-`$ on WO codes and (S1)–(S3) (item 1 of section 2.4) | 797 (actual) | `DiagramRecursion` of z2_eq_bm4 |
| M4 (done) | independence of the code, Lemma D, Lemma E (items 2–4 of section 2.4) | 689 (actual) | `OrdinalChart`, `OrdinalTypes` of z2_eq_bm4 |
| M5 (done) | the third-order internal language, Lemma B, the top predicate (item 5 of section 2.4) | 1,624 (actual) | the translation of `Reduct`, the form of the recursion of M3 |
| M6 (done) | independence of $`\mathrm{Top}`$ from the code, names, the first gap, the chain, Lemma C' (items 6, 7 of section 2.4) | 1,960 (actual) | `FirstGap`, `OrdinalTypes` of z2_eq_bm4 |
| M7 (done) | combination and the target theorem | 65 (actual) | `Por.expansion_wellFounded` of 1y-wo-por |

The completed part has 11,000 lines. The earlier plan had a milestone that builds $`L`$ inside the model (15,000–30,000 lines), but the method of names in section 2.4 made it unnecessary.

## 4. Dependencies and licenses

- z2_eq_bm4 and hzyhhzy's proof-theoretic-ordinal-results carry no license notice. As hzyhhzy does, we only fetch pinned versions as lake dependencies and do not copy code.
- 1y-wo-por (Apache-2.0; it contains modified code by Phyrion) is also a lake dependency. If code is copied or modified, its source and copyright notice are written in THIRDPARTY.md.
- The toolchain is Lean v4.33.0-rc1, to match z2_eq_bm4. 1y-wo-por is for v4.33.1 and Mathlib v4.33.1, but ZeroY/, OneY/ and Por/BMS/ import only the Lean core, and the rest of Por/ imports only three Mathlib modules (`Mathlib.Algebra.Order.BigOperators.Group.List`, `Mathlib.Data.List.GetD`, `Mathlib.SetTheory.Cardinal.Regular`), so it builds as is with v4.33.0-rc1 and the Mathlib of z2_eq_bm4 (`eba3d88`) (verified). The versions of the dependencies are pinned in [lakefile.toml](../lean/lakefile.toml) (z2_eq_bm4 at `fd800ec`, 1y-wo-por at `bc30234`).

## 5. Open points

| Point | Content |
|---|---|
| nontriviality of `pto₃` | By soundness in the standard model, `pto₃ k` is at least the order type of every presentation, but no example of a presentation (for example $`\omega`$) has been built yet. One can be built with the tools of M2 and M3 |

## 6. Next work

M0–M7 are done, and the formalization of the upper bound is complete. What remains is the point in section 5.

Converse/ of Goucher's z2_eq_bm4 (about 12,000 lines) formalizes an argument of the same form for BM4 (a freely generated frame, finite certificates, soundness of the checker inside the model). Since it carries no license notice, we do not copy its code; we use the parts that can be imported (for example the arithmetization of primitive recursive relations in `Source/Constructible/`).

To build, run `leanman build` (or `lake build`) in `lean/`. How to get the Mathlib cache for z2_eq_bm4 is described in the README of z2_eq_bm4.
