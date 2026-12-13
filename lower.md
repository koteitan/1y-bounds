[← Back](README.md) | [Chinese (Simplified)](lower-zh-hans.md) | [Chinese (Traditional)](lower-zh-hant.md) | [English](lower.md) | [Japanese](lower-ja.md) | [Korean](lower-ko.md)

# The ordinal of the 1-Y sequence and $`\Pi^2_k\text{-}\mathsf{CA}_0`$ — proofs

This document proves the claims of the [README](README.md).
[hzyhhzy's result](https://github.com/hzyhhzy/proof-theoretic-ordinal-results) expressed
the proof-theoretic ordinals of $`\Pi^1_n\text{-}\mathsf{CA}_0`$ in terms of the number of rows of BMS (Bashicu matrix system, BM4).
This work embeds BMS into 1-Y sequences and transfers that result, together with Goucher's result that $`|Z_2|`$ equals the ordinal of BMS, to 1-Y sequences.

## 0. Conclusion

We write $`q_m = (1,2,4,\ldots,2^m)`$. $`o(s)`$ is the ordinal of a 1-Y sequence $`s`$ (section 1.2).

- **Theorem A.** For each $`h \ge 1`$, $`\mathrm{rowLimit}(h) \le o(q_{h+1})`$.
- **Corollary.** For each $`n`$, $`|\Pi^1_n\text{-}\mathsf{CA}_0| \le o(q_{n+2}) \lt  o((1,3))`$. Also $`|Z_2| \le o((1,3)) \lt  |\text{1-Y}|`$.
- According to the user, the equality $`o((1,3)) = |Z_2|`$ has also been proved. This work does not use this equality.
- **Theorem B.** $`|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2|`$.
- **Answer.** For $`k = 0`$, $`|\Pi^2_k\text{-}\mathsf{CA}_0| \le |\text{1-Y}|`$ holds. In fact $`|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2| \lt  |\text{1-Y}|`$.
- **Upper bound (sketch).** $`|\text{1-Y}| \lt |\Pi^2_1\text{-}\mathsf{CA}_0|`$. A proof sketch is in [upper.md](upper.md). If it is correct, only $`k = 0`$ satisfies $`|\Pi^2_k\text{-}\mathsf{CA}_0| \le |\text{1-Y}|`$ (section 5).

The basis of each claim is as follows.

| Claim | Basis |
|---|---|
| $`\lvert\Pi^1_n\text{-}\mathsf{CA}_0\rvert = \mathrm{rowLimit}(n+1)`$ | Lean proof by hzyhhzy, `BMSBounds.pto_eq_rowLimit` |
| $`\sup_n \lvert\Pi^1_n\text{-}\mathsf{CA}_0\rvert = \lvert Z_2\rvert`$ (the ordinal of BMS) | hzyhhzy's `iSup_pto_eq_bms`, Goucher's `Z2BM4.z2_eq_bm4` (Lean) |
| well-foundedness of 1-Y expansion, $`(G, \lt _{\mathrm{lex}})`$ is a well-order, Lemmas 2.2, 9.1, Proposition 9.3 | Lean proofs by Phyrion |
| $`F(D(s)) = s`$, $`D(E^0_N(s)) = D(s)[N]`$ | Lean proofs by Phyrion, `decode_encode`, `encode_expandY` |
| Lemma 3.1 (1-Y = 0-Y on one-layer sequences) | paper proof in this work + computer checks |
| Lemmas 3.2–3.4, Proposition 3.5 (staircase map) | paper proofs in this work + computer checks |
| Lemma 3.6 (seed identities), Lemma 3.7 (transport) | paper proofs in this work + computer checks |
| assembly of Theorem A and the corollary | paper proof in this work |
| Theorem B | paper proof in this work (a standard model-theoretic argument) |
| upper bound $`\lvert\text{1-Y}\rvert \lt \lvert\Pi^2_1\text{-}\mathsf{CA}_0\rvert`$ | sketch in this work ([upper.md](upper.md)); checked in Lean |

The parts from this work are not formalized in Lean. The ranges of the computer checks are in section 6.

## 1. Definitions and known results

### 1.1 BMS

We follow Goucher's reference definition (`YesMetaZFC.BMS.expand`, `Z2BM4/Source/Foundation/BMS/Reference.lean` in [z2_eq_bm4](https://github.com/apgoucher/z2_eq_bm4/tree/fd800eccc0d345f9d23dddbe86781d92c0de86b0)).

A matrix $`M`$ is a finite sequence of columns $`(M_0, \ldots, M_x)`$. Each column is an element of $`\mathbb N^h`$, and $`M_i[r]`$ is its entry in row $`r`$ ($`0 \le r \lt  h`$). All-zero rows at the bottom are ignored. Padding a matrix with zero rows changes neither parents nor expansions (an all-zero row has no parents, and $`m_0`$ never reaches that row or beyond).

**Parents.** $`p_0(M; i)`$ is the largest $`i'`$ with $`i' \lt  i`$ and $`M_{i'}[0] \lt  M_i[0]`$. $`\mathrm{Anc}_r(M; i)`$ is the set of proper $`r`$-ancestors of $`i`$, obtained by iterating $`p_r(M; \cdot)`$. $`p_{r+1}(M; i)`$ is the largest $`i'`$ with $`i' \in \mathrm{Anc}_r(M; i)`$ and $`M_{i'}[r+1] \lt  M_i[r+1]`$. If there is none, it is undefined. We have $`\mathrm{Anc}_{r+1}(M;i) \subseteq \mathrm{Anc}_r(M;i)`$, and if $`p_r(M;i)`$ is undefined, then $`p_{r+1}(M;i)`$ is also undefined.

**Expansion.** Let $`x`$ be the index of the last column. $`m_0(M)`$ is the largest $`r`$ for which $`p_r(M; x)`$ is defined. If $`m_0(M)`$ is undefined, let $`M[N] = (M_0, \ldots, M_{x-1})`$. If it is defined, $`b = b(M) = p_{m_0}(M; x)`$ is called the bad root. For $`r \lt  m_0`$ let $`\Delta[r] = M_x[r] - M_b[r]`$, and for $`r \ge m_0`$ let $`\Delta[r] = 0`$. For $`0 \le \eta \lt  x - b`$ and $`r`$, let $`a_\eta[r] = 1`$ if both of the following hold, and $`a_\eta[r] = 0`$ otherwise.

- $`r \lt  m_0`$
- $`\eta = 0`$ or $`b \in \mathrm{Anc}_r(M; b+\eta)`$

Let $`B_\nu = (M_{b+\eta} + \nu\,(a_\eta \cdot \Delta))_{0 \le \eta \lt  x-b}`$ (where $`a_\eta \cdot \Delta`$ is the componentwise product), and let

```math
M[N] = (M_0, \ldots, M_{b-1})\, B_0\, B_1 \cdots B_N
```

(with the zero rows at the bottom removed). In both cases $`M[0] = (M_0, \ldots, M_{x-1})`$.

**Generated matrices and the order.** Let $`\mathrm{seed}(h) = (0^h)(1^h)`$. A generated matrix is a matrix obtained from a seed by expansions. $`A' \prec^+ A`$ means that $`A'`$ is obtained from $`A`$ by one or more nontrivial expansions (Goucher's `GeneratedStrictDescent`). By Goucher's Lean proof, $`\prec^+`$ is a strict well-order on the generated matrices (`bm4WellOrdered`). $`\mathrm{rank}(A)`$ is the position of $`A`$ in this order type (`Ordinal.typein`, hzyhhzy's `matrixRank`).

**Results of hzyhhzy and Goucher (Lean).**

- $`\mathrm{rowLimit}(h)`$ is the order type of the generated matrices of height at most $`h`$. We have $`\mathrm{rowLimit}(h) = \mathrm{rank}(\mathrm{seed}(h+1)) = \sup_m (\mathrm{rank}(\mathrm{seed}(h+1)[m]) + 1)`$ (`rowLimit_eq_seedRank`, `rowLimit_eq_iSup_diagonal`).
- Proper descendants of $`\mathrm{seed}(h+1)`$ have height at most $`h`$ (`below_seed_iff_diagonal`, `diagonal_height`, `height_le_of_descent`).
- $`|\Pi^1_n\text{-}\mathsf{CA}_0| = \mathrm{rowLimit}(n+1)`$ (`pto_eq_rowLimit`).
- $`\sup_n |\Pi^1_n\text{-}\mathsf{CA}_0| = \mathrm{bm4Ordinal} = |Z_2|`$ (`iSup_pto_eq_bms`, `z2_eq_bm4`).

**Fact 1.1.** For a nonempty generated matrix $`A`$, $`\mathrm{rank}(A) = \sup_N (\mathrm{rank}(A[N]) + 1)`$.
Since $`\prec^+`$ is a well-order, $`\mathrm{rank}(A)`$ is the supremum of $`\mathrm{rank}(B)+1`$ over the $`B`$ with $`B \prec^+ A`$. Every such $`B`$ satisfies $`B = A[N]`$ or $`B \prec^+ A[N]`$ for some $`N`$ (take the first step of a path from $`A`$ to $`B`$). Hence the equality holds.

### 1.2 1-Y sequences

We follow the definitions in section 2 of Phyrion's paper *Well-Founded Expansion and Lexicographic Well-Ordering for 1-Y* ([PDF](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/blob/main/Well-Ordering%20of%20the%201-Y%20Sequence%20System.pdf)). The numerical function is `OneY.Numeric.expand` in Lean. A branch-by-branch description is in [study/05-1y-mountain.md](https://github.com/koteitan/1y-wo-por/blob/main/study/05-1y-mountain.md). The notation follows Phyrion's paper.

$`\mathcal E`$ is the set consisting of the empty sequence and the finite sequences $`s = (s_0, \ldots, s_x)`$ of positive integers with $`s_0 = 1`$.

**Mountain.** We write $`v^{(\lambda)}_r(c)`$ for the value and $`P^{(\lambda)}_r(c)`$ for the parent of column $`c`$ in row $`r`$ of layer $`\lambda`$. When the layer is omitted, it is layer 0.

- The values of row 0 of layer 0 are $`s`$. $`P_0(c)`$ is the largest $`c' \lt  c`$ with $`s_{c'} \lt  s_c`$.
- Column $`c`$ has a node in row $`r+1`$ if and only if $`P_r(c)`$ is defined. Its value is $`v_{r+1}(c) = v_r(c) - v_r(P_r(c))`$.
- $`P_{r+1}(c)`$ is the largest proper $`r`$-ancestor $`c'`$ of $`c`$ that has a node in row $`r+1`$ and satisfies $`v_{r+1}(c') \lt  v_{r+1}(c)`$.
- $`H(c)`$ is the row of the highest node of column $`c`$, and $`U(c) = v_{H(c)}(c)`$ is its top value. The values of the next layer are $`U`$, and its parent forest is built from $`Q`$ in section 2.1 of Phyrion's paper.

**Bad root.** If the last column $`x`$ has no parent in row 0 of layer 0, the expansion deletes $`x`$. Otherwise there is exactly one configuration $`(K, d, y)`$ such that in row $`d`$ of layer $`K`$ the parent of $`x`$ is $`y`$ and the difference is 1. Let $`\ell = x - y`$.

**Expansion $`E_N(s)`$.** The width of the output is $`x + N\ell`$. Write a column $`c \ge x`$ as $`c = y + \nu\ell + \eta`$ ($`\nu \ge 1`$, $`0 \le \eta \lt  \ell`$), and
let $`\mathrm{sh}_\nu(c') = c'`$ ($`c' \lt  y`$) and $`\mathrm{sh}_\nu(c') = c' + \nu\ell`$ ($`c' \ge y`$). Columns $`c \lt  x`$ keep their heights and parents in every layer. The height $`H'`$ and the parents $`P'`$ of a column $`c \ge x`$ are determined by the following rules.

1. Layer $`\lambda \gt  K`$: column $`c`$ is a copy of $`y + \eta`$. $`H'(c) = H^{(\lambda)}(y+\eta)`$, $`P'_r(c) = \mathrm{sh}_\nu(P^{(\lambda)}_r(y+\eta))`$.
2. Layer $`K`$: if $`\eta \ge 1`$, the same as (1). If $`\eta = 0`$, let $`H'(c) = H^{(K)}(y)`$, let $`P'_r(c) = \mathrm{sh}_{\nu-1}(P^{(K)}_r(x))`$ for $`r \lt  d`$, and let $`P'_r(c) = P^{(K)}_r(y)`$ for $`r \ge d`$.
3. Layer $`\lambda \lt  K`$ (contour lifting): let $`f = H^{(\lambda)}(y)`$ and $`e = H^{(\lambda)}(x) - f`$. If $`\eta \ge 1`$, let $`\sigma = y + \eta`$, $`\nu' = \nu`$; if $`\eta = 0`$, let $`\sigma = x`$, $`\nu' = \nu - 1`$. If $`H^{(\lambda)}(\sigma) \ge f`$ and the root of the tree of $`\sigma`$ in row $`f`$ is $`y`$, let $`H'(c) = H^{(\lambda)}(\sigma) + \nu'e`$. The parents are $`\mathrm{sh}_{\nu'}(P_r(\sigma))`$ for $`r \lt  f`$, $`P_f(\sigma) + \nu'\ell`$ for $`f \le r \lt  f + \nu'e`$, and $`P_{r - \nu'e}(\sigma) + \nu'\ell`$ for $`r \ge f + \nu'e`$. Otherwise let $`H'(c) = H^{(\lambda)}(\sigma)`$ and $`P'_r(c) = \mathrm{sh}_{\nu'}(P_r(\sigma))`$.

The values are reconstructed downward from the top layer (all 1). The top values of layer $`\lambda`$ are the values of layer $`\lambda+1`$, and $`v'_r(c) = v'_{r+1}(c) + v'_r(P'_r(c))`$ ($`r \lt  H'(c)`$). The output is row 0 of layer 0.

**Results of Phyrion (Lean).**

- Theorem 1.2: $`\prec`$ (nontrivial expansion) is well-founded on $`\mathcal E`$. The lexicographic order on $`G`$ (the set of all descendants of the seeds $`(1,m)`$) is a strict well-order.
- Lemma 2.2 (canonical reconstruction): rebuilding the mountain from $`E_N(s)`$ reproduces the layers, heights and parents specified by the rules above.
- Lemma 9.1: (i) If $`s \ne \emptyset`$, then $`E_N(s) \lt _{\mathrm{lex}} s`$. (iii) The prefixes of a sequence are obtained by iterating $`E_0`$.
- Proposition 9.3 and the proof of Theorem 1.2(iv) in section 9: on $`G`$, $`\lt _{\mathrm{lex}}`$ coincides with $`\prec^+`$. Also $`E_1((1, m+1)) = (1, m)`$.

**Definition.** Let $`|\text{1-Y}| := \mathrm{type}(G, \lt _{\mathrm{lex}})`$. For $`s \in G`$, let $`o(s)`$ be the position of $`s`$, $`\mathrm{type}(\lbrace u \in G : u \lt _{\mathrm{lex}} s \rbrace)`$.
By Proposition 9.3, if $`u \in G`$ satisfies $`u \prec^+ s`$, then $`o(u) \lt  o(s)`$. Moreover $`o(s) = \sup_N (o(E_N(s)) + 1)`$ holds.

### 1.3 0-Y sequences and $`D`$, $`F`$

We follow Phyrion's [0Y-BMS-equivalence-proof.md](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/blob/main/0Y-BMS-equivalence-proof.md) and the Lean namespace `ZeroY`.

**0-Y mountain.** The values $`v^0_r(c)`$ and the parents $`P^0_r(c)`$ are defined as follows.

- Row 0 is the same as in 1-Y.
- If $`P^0_r(c)`$ is defined, $`v^0_{r+1}(c) = v^0_r(c) - v^0_r(P^0_r(c))`$; otherwise $`v^0_{r+1}(c) = 1`$.
- $`P^0_{r+1}(c)`$ is the largest element $`c'`$ of $`\mathrm{Anc}^0_r(c)`$, the set of proper ancestors of $`c`$ obtained by iterating $`P^0_r`$, that satisfies $`v^0_{r+1}(c') \lt  v^0_{r+1}(c)`$.

The difference from 1-Y is that in 0-Y every column has a value in every row. All values are at least 1.

**$`D`$ and $`F`$.** Column $`c`$ of $`D(s)`$ is $`(\mathrm{depth}^0_0(c), \mathrm{depth}^0_1(c), \ldots)`$, where $`\mathrm{depth}^0_r(c)`$ is the depth of $`c`$ in the forest of $`P^0_r`$. $`F(M)`$ is defined as follows.

```math
w_h(i) = 1,\qquad w_r(i) = w_{r+1}(i) + w_r(p_r(M; i))\ \ (p_r(M;i)\text{ undefined: } w_r(i) = w_{r+1}(i)),\qquad F(M) = w_0 .
```

**0-Y expansion $`E^0_N(s)`$** (`ZeroY.expandY` in Lean): if $`x`$ has no parent in row 0, delete $`x`$. Otherwise proceed as follows.

- Let $`d^0`$ be the largest $`r`$ for which $`P^0_r(x)`$ is defined, $`y^0 = P^0_{d^0}(x)`$, and $`\ell = x - y^0`$.
- Row $`d^0`$ of the output consists of the row-$`d^0`$ values of columns $`0, \ldots, x-1`$ followed by $`N`$ copies of the row-$`d^0`$ values of columns $`y^0, \ldots, x-1`$.
- Rows $`r \lt  d^0`$ are computed downward by $`v'_r(c) = v'_{r+1}(c) + v'_r(P'_r(c))`$ ($`v'_r(c) = v'_{r+1}(c)`$ if there is no parent). $`P'_r`$ is given by the same formula as the part of rule 2 of 1-Y below row $`d^0`$.

**Results of Phyrion (Lean).** For every legal $`s`$, the following hold.

- $`F(D(s)) = s`$ (`decode_encode`)
- $`D(E^0_N(s)) = D(s)[N]`$ (`encode_expandY`; standard generation is not assumed)

### 1.4 Theories and proof-theoretic ordinals

$`\mathcal L_3`$ is the three-sorted language of numbers, sets (type 1) and sets of sets (type 2, called classes). A $`\Pi^2_k`$ formula consists of type-2 quantifiers in prenex form $`\forall\exists\cdots`$ ($`k`$ alternating blocks), followed by a formula without type-2 quantifiers. Number and set quantifiers may be used freely.

The axioms of $`\Pi^2_k\text{-}\mathsf{CA}_0`$ are the following.

- basic arithmetic
- extensionality
- the induction axiom in set form $`\forall V\,(0 \in V \land \forall \xi\,(\xi \in V \to \xi+1 \in V) \to \forall \xi\, \xi \in V)`$
- comprehension for type 1 and type 2: $`\exists V\, \forall \xi\, (\xi \in V \leftrightarrow \varphi)`$ and $`\exists \mathcal X\, \forall Y\, (Y \in \mathcal X \leftrightarrow \varphi)`$, where $`\varphi`$ is a $`\Pi^2_k`$ formula with parameters.

$`|T|`$ is defined as by Goucher and hzyhhzy: the supremum of the order types of the recursive linear orders $`\prec`$ on $`\mathbb N`$, given by arithmetical comparison formulas, for which $`T`$ derives the least element principle $`\mathrm{WO}(\prec)`$. $`\mathrm{WO}(\prec)`$ is an $`\mathcal L_2`$ sentence.

## 2. Main results

**Theorem A.** For each $`h \ge 1`$, $`\mathrm{rowLimit}(h) \le o(q_{h+1})`$.

**Corollary.** For each $`n \ge 0`$ the following holds.

```math
|\Pi^1_n\text{-}\mathsf{CA}_0| = \mathrm{rowLimit}(n+1) \le o(q_{n+2}) < o((1,3)),\qquad |Z_2| = \sup_n |\Pi^1_n\text{-}\mathsf{CA}_0| \le o((1,3)) < o((1,4)) < |\text{1-Y}| .
```

*Proof.* The equalities are results of hzyhhzy and Goucher. Since $`q_{n+2} = E_{n+2}((1,3))`$ (Lemma 3.6), $`q_{n+2} \prec^+ (1,3)`$. Also $`(1,3) = E_1((1,4)) \prec^+ (1,4)`$. $`\square`$

**Theorem B.** $`|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2|`$.

**Answer.** By Theorem B and the corollary, $`|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2| \lt  |\text{1-Y}|`$. So $`k = 0`$ works.

## 3. Proof of Theorem A

### 3.1 One-layer 1-Y sequences

**Definition.** $`s \in \mathcal E`$ is one-layer if $`U(c) = 1`$ for every column $`c`$ of layer 0. Then all values of layer 1 are 1, and there are no parent edges in layers 1 and above.

**Lemma 3.1.** Let $`s`$ be a nonempty one-layer sequence.

- (a) If $`r \le H(c)`$, then $`v^0_r(c) = v_r(c)`$, and if $`r \lt  H(c)`$, then $`P^0_r(c) = P_r(c)`$. If $`r \ge H(c)`$, then $`v^0_r(c) = 1`$ and $`P^0_r(c)`$ is undefined.
- (b) If $`x`$ has a parent in row 0, the bad root of 1-Y is $`(K, d, y) = (0, H(x) - 1, P_{H(x)-1}(x))`$. The expansion position of 0-Y is also $`(d^0, y^0) = (d, y)`$.
- (c) $`E_N(s) = E^0_N(s)`$.
- (d) $`E_N(s)`$ is one-layer.

*Proof.* (a) By induction on $`r`$. Row 0 is the same in both. Assume the claim for row $`r`$ and consider a column $`c`$.

- If $`r \lt  H(c)`$, then $`c' = P_r(c) = P^0_r(c)`$, and $`v^0_{r+1}(c) = v^0_r(c) - v^0_r(c') = v_{r+1}(c)`$.
- If $`r \ge H(c)`$, then $`P^0_r(c)`$ is undefined, so $`v^0_{r+1}(c) = 1`$. In the case $`r + 1 \gt  H(c)`$, no value is smaller than the value 1, so $`P^0_{r+1}(c)`$ is also undefined.

It remains to treat the parent in row $`r+1`$ of a column with $`r + 1 \le H(c)`$. By the induction hypothesis, the chain $`g_1 \gt  g_2 \gt  \cdots \gt  g_\mu`$ of ancestors of $`c`$ in row $`r`$ is the same in both. $`g_1, \ldots, g_{\mu-1}`$ have parents in row $`r`$, so they have nodes in row $`r+1`$, and their values there are equal in both. The root $`g_\mu`$ has no node in row $`r+1`$ in 1-Y, and $`v^0_{r+1}(g_\mu) = 1`$ in 0-Y.

The two parents differ only if none of $`g_1, \ldots, g_{\mu-1}`$ satisfies the condition and $`v_{r+1}(c) \gt  1`$. In that case $`c`$ has no parent in row $`r+1`$ in 1-Y, so $`H(c) = r+1`$, hence $`v_{r+1}(c) = U(c) = 1`$, a contradiction.

(b) If $`r + 1 \lt  H(x)`$, then $`x`$ has a parent in row $`r+1`$, so the difference $`v_{r+1}(x)`$ is larger than $`v_{r+1}(P_{r+1}(x)) \ge 1`$. For $`r = H(x) - 1`$ the difference is $`U(x) = 1`$. In layers 1 and above $`x`$ has no parent, so this is the only configuration. In 0-Y, by (a), the largest $`r`$ for which $`P^0_r(x)`$ is defined is $`H(x) - 1`$.

(c) By rule 1, all heights of the output in layers 1 and above are 0. Hence all top values of layer 0 of the output are 1. Columns $`c \lt  x`$ give $`s_c`$ in both. For $`c \ge x`$ the following three points hold.

- Below row $`d`$, the formulas for the parents are the same in both (rule 2 and section 1.3).
- By (a), the rows in which parents are defined coincide in both.
- The value in row $`d`$ is $`v^0_d(\text{source of the copy})`$ in 0-Y. In 1-Y, the parents in row $`d`$ and above are the parents of the original column shifted by $`\mathrm{sh}_\nu`$ (for $`\eta = 0`$, $`P_r(y)`$ itself), so tracing down from the top value 1 gives the same value $`v_d(\text{source of the copy})`$. This can be shown by induction on columns.

Therefore the values below row $`d`$ also coincide.

(d) By Phyrion's Lemma 2.2, the mountain of $`E_N(s)`$ has the specified heights and parents. Hence the top values of layer 0 are the value 1 used in the reconstruction. $`\square`$

### 3.2 The staircase map

Let $`h \ge 2`$. Define $`\pi_j \in \mathbb N^h`$ by $`\pi_j[r] = \max(j - r, 0)`$. For a column $`\gamma \in \mathbb N^h`$, let $`\hat\gamma[r] = \gamma[r] + (h - 1 - r)`$. For a matrix $`X = (X_0, \ldots, X_x)`$ of height at most $`h`$, let

```math
\mathrm{St}_h(X) = (\pi_0, \pi_1, \ldots, \pi_{h-2},\ \hat X_0, \ldots, \hat X_x)
```

Column index $`i`$ of $`X`$ goes to column index $`\hat\imath = i + h - 1`$ of $`\mathrm{St}_h(X)`$. The columns with indices $`0, \ldots, h-2`$ are called prefix columns. Let $`\mathrm{St}_1(X) = X`$.

$`R_m`$ is the matrix $`(\pi_0, \pi_1, \ldots, \pi_m)`$ with $`m`$ rows (here $`\pi_j \in \mathbb N^m`$).

**Lemma 3.2 (chains of prefix columns).** Consider a matrix $`M`$ of height $`h`$ whose first $`h - 1`$ columns are $`\pi_0, \ldots, \pi_{h-2}`$, and let $`0 \le r \le h-2`$, $`1 \le j \le h-2`$. If $`j \ge r+1`$, then $`p_r(M; j) = j - 1`$; if $`j \le r`$, then $`p_r(M; j)`$ is undefined. Hence, for $`j \gt  r`$, $`\mathrm{Anc}_r(M; j) = \lbrace r, r+1, \ldots, j-1 \rbrace`$.

*Proof.* Parents are determined by the columns to the left only. We use induction on $`r`$. $`\pi_j[r] = j - r`$ ($`j \ge r`$), and $`\pi_{j-1}[r] = j-1-r \lt  j - r`$. By the induction hypothesis, $`j - 1 \in \mathrm{Anc}_{r-1}(M;j)`$. For $`j \le r`$, $`\pi_j[r] = 0`$. $`\square`$

**Lemma 3.3 (chains under the staircase map).** Let $`X`$ be any matrix of height at most $`h`$, let $`S = \mathrm{St}_h(X)`$, and let $`J_r = \lbrace r, r+1, \ldots, h-2 \rbrace`$. For each column $`i`$ of $`X`$ the following hold.

- (i) For $`0 \le r \le h - 2`$: if $`p_r(X; i)`$ is defined, then $`p_r(S; \hat\imath) = \widehat{p_r(X; i)}`$, and if it is undefined, then $`p_r(S; \hat\imath) = h - 2`$. Moreover $`\mathrm{Anc}_r(S; \hat\imath) = \widehat{\mathrm{Anc}_r(X; i)} \cup J_r`$.
- (ii) If $`p_{h-1}(X; i)`$ is defined, then $`p_{h-1}(S; \hat\imath) = \widehat{p_{h-1}(X; i)}`$.

*Proof.* We prove (i) by induction on $`r`$. The candidates for the parent are examined along the chain in decreasing order of index (nearest first). The columns of $`\hat X`$ lie to the right of all prefix columns. Comparing two columns of $`\hat X`$ in row $`r`$ gives the same result as the comparison in $`X`$, because the common added amount $`h-1-r`$ cancels.

- $`r = 0`$: if there is a parent in $`X`$, its image is the nearest candidate. If not, all row-0 values of the columns of $`\hat X`$ to the left are at least $`\hat X_i[0]`$. On the other hand, $`\pi_{h-2}[0] = h-2 \lt  h-1 \le \hat X_i[0]`$, so the parent is $`h - 2`$.
- $`1 \le r \le h-2`$: by the induction hypothesis, the chain consists of $`\widehat{\mathrm{Anc}_{r-1}(X;i)}`$ followed by $`J_{r-1} \ni h-2`$. If there is a parent in $`X`$, its image is the parent. If not, the first prefix column $`h-2`$ satisfies $`\pi_{h-2}[r] = h-2-r \lt  h-1-r \le \hat X_i[r]`$, so $`h-2`$ is the parent.

By Lemma 3.2, the latter part of the chain is $`J_r`$.

(ii) By (i), in the chain of row $`h-2`$ the part in $`\hat X`$ comes first. The comparisons are the same as in $`X`$, so the image of the parent in $`X`$ is the parent. $`\square`$

**Lemma 3.4 (descent paths).** Let $`h \ge 2`$. Let $`X`$ be a nonempty matrix of height at most $`h`$, $`x`$ its last column, and $`S = \mathrm{St}_h(X)`$. Assume that $`t := m_0(X)`$ is defined, and put $`b = b(X)`$. For $`z \in \mathbb N^h`$, write $`S\langle z \rangle`$ for the matrix obtained from $`S`$ by replacing its last column with $`z`$. Consider the following set.

```math
\mathcal Z = \lbrace z : z[r] = \hat X_x[r]\ (r \le t),\ z[r] \le \hat X_x[r]\ (r > t) \rbrace
```

For $`z \in \mathcal Z`$ the following hold.

- (i) If $`r \le t`$, then $`p_r(S\langle z \rangle; \hat x) = \widehat{p_r(X; x)}`$.
- (ii) If $`r \gt  t`$, then $`p_r(S\langle z \rangle; \hat x)`$ is undefined or a prefix column.
- (iii) If $`m_0(S\langle z \rangle) = t`$, then $`S\langle z \rangle[N] = \mathrm{St}_h(X[N])`$ for all $`N`$.
- (iv) Suppose $`\rho := m_0(S\langle z \rangle) \gt  t`$, and put $`j := b(S\langle z \rangle)`$. Then deleting the rightmost columns of $`S\langle z \rangle[1]`$ by $`[0]`$ until the original number of columns is reached gives $`S\langle z' \rangle`$, where $`z'[r] = z[r]`$ ($`r \lt  \rho`$) and $`z'[r] = \pi_j[r]`$ ($`r \ge \rho`$). Moreover $`z' \in \mathcal Z`$ and $`z' \lt _{\mathrm{lex}} z`$.

*Proof.*
(i) The parent in row $`r`$ is determined by rows $`0, \ldots, r`$ alone, and $`z`$ equals $`\hat X_x`$ there. So this follows from Lemma 3.3 (if $`r = t = h-1`$, use 3.3(ii)).

(ii) When $`r = t + 1`$ ($`\le h-1`$, so $`t \le h-2`$), by (i) and Lemma 3.3 the chain is $`\widehat{\mathrm{Anc}_t(X; x)} \cup J_t`$. If some $`\hat c`$ satisfied the condition, then $`\hat X_c[t+1] \lt  z[t+1] \le \hat X_x[t+1]`$ would give $`X_c[t+1] \lt  X_x[t+1]`$. This means that $`x`$ has a parent in row $`t+1`$ in $`X`$, contradicting the maximality of $`t`$. For $`r \ge t + 2`$ we use induction on $`r`$. If the parent in row $`r-1`$ is a prefix column $`j'`$, the chain is $`\lbrace j' \rbrace \cup \mathrm{Anc}_{r-1}(j')`$, and by Lemma 3.2 all of its elements are prefix columns.

(iii) By (i), the bad root is $`\hat b`$. The good part consists of the prefix columns and $`\hat X_0, \ldots, \hat X_{b-1}`$. The rows that increase are $`r \lt  t \le h - 1`$, and by Lemma 3.3(i), $`\hat b \in \mathrm{Anc}_r(S\langle z\rangle; \widehat{b+\eta})`$ is equivalent to $`b \in \mathrm{Anc}_r(X; b+\eta)`$. Also $`\Delta[r] = z[r] - \hat X_b[r] = X_x[r] - X_b[r]`$ is the same as in $`X`$. Since $`\hat\gamma + \nu\,(a_\eta \cdot \Delta) = \widehat{\gamma + \nu\,(a_\eta \cdot \Delta)}`$, the result of the expansion is the prefix columns followed by the image of $`X[N]`$.

(iv) By the rule, the first column of block $`B_1`$ is $`\pi_j + \Delta`$, where $`\Delta[r] = z[r] - \pi_j[r]`$ ($`r \lt  \rho`$). Cutting at the original number of columns leaves the good part, $`B_0`$ and $`\pi_j + \Delta`$. So $`z'`$ is as claimed.

- Since $`\rho \gt  t`$, the rows up to row $`t`$ do not change.
- For $`r \gt  t`$, $`z'[r] \le \max(h-2-r, 0) \le h - 1 - r \le \hat X_x[r]`$. Hence $`z' \in \mathcal Z`$.
- Since $`\pi_j`$ is the parent in row $`\rho`$, $`z'[\rho] = \pi_j[\rho] \lt  z[\rho]`$, and the rows above it are equal. Hence $`z' \lt _{\mathrm{lex}} z`$.

Each step is a repetition of the expansions $`[1]`$ and $`[0]`$, so it is a BMS descent. $`\square`$

**Proposition 3.5 (simulation).** Let $`h \ge 1`$, let $`X`$ be a nonempty matrix of height at most $`h`$, and let $`N \in \mathbb N`$. Then $`\mathrm{St}_h(X[N])`$ is obtained from $`\mathrm{St}_h(X)`$ by one or more BMS expansions.

*Proof.* If $`h = 1`$, this is trivial. Let $`h \ge 2`$.

- If $`m_0(X)`$ is undefined, $`X[N]`$ is $`X`$ with its last column deleted, so $`\mathrm{St}_h(X)[0] = \mathrm{St}_h(X[N])`$.
- Otherwise, starting from $`z_0 = \hat X_x \in \mathcal Z`$, apply Lemma 3.4(iv) repeatedly. $`z`$ strictly decreases in the lexicographic order of $`\mathbb N^h`$, so this stops after finitely many steps. When it stops, $`m_0 = t`$, and we use Lemma 3.4(iii). $`\square`$

This lemma does not use that $`X`$ is a generated matrix. `check-stair-any.js` in section 6 checks it on arbitrary matrices.

### 3.3 Seed identities

**Lemma 3.6.**

- (i) $`E_m((1,3)) = q_m`$.
- (ii) $`q_m`$ is one-layer.
- (iii) $`D(q_m) = R_m`$.
- (iv) $`R_{h+1}[m] = \mathrm{St}_h(\mathrm{seed}(h+1)[m+1])`$. Also, $`\mathrm{St}_h(\mathrm{seed}(h+1)[0])`$ is $`R_{h+1}[0]`$ with its last column deleted.

*Proof.*
(i) In layer 0 of $`(1,3)`$ we have $`P_0(1) = 0`$ and $`v_1(1) = 2`$, and $`H = (0, 1)`$, $`U = (1, 2)`$. In layer 1, $`Q(1) = 0`$ and the difference is 1, so $`(K, d, y) = (1, 0, 0)`$ and $`\ell = 1`$. All heights of the output in layers 1 and above are 0, so all top values of layer 0 are 1.

In layer 0 (rule 3), $`f = 0`$ and $`e = 1`$. A column $`i \ge 1`$ has $`\nu = i`$, $`\eta = 0`$, $`\sigma = x`$, $`\nu' = i - 1`$ and lies above the contour, so $`H'(i) = i`$ and $`P'_r(i) = i - 1`$ for all $`r \lt  i`$. The values are determined by $`v'_r(i) = v'_{r+1}(i) + v'_r(i-1)`$ and $`v'_i(i) = 1`$. Induction on $`i`$ gives $`v'_r(i) = 2^{i-r}`$, and hence $`v'_0(i) = 2^i`$.

(ii) In layer 0 of $`q_m`$, for $`r \lt  i`$ we have $`P_r(i) = i - 1`$ and $`v_r(i) = 2^{i-r}`$. Column $`r+1`$ has no parent in row $`r+1`$ (the candidate $`r`$ has no node in row $`r+1`$). Hence $`H(i) = i`$ and $`U(i) = 1`$.

(iii) By (ii) and Lemma 3.1(a), the depth of column $`i`$ in the forest of $`P^0_r`$ is $`\max(i - r, 0) = \pi_i[r]`$, and all depths in row $`m`$ and above are 0.

(iv) The last column $`\pi_{h+1}`$ of $`R_{h+1}`$ has $`m_0 = h`$, the bad root is $`\pi_h`$, and $`\Delta = (1, \ldots, 1, 0)`$. Hence $`R_{h+1}[m]`$ is $`\pi_0, \ldots, \pi_{h-1}`$ followed by the columns $`(h+\nu, h-1+\nu, \ldots, 1+\nu)`$ ($`0 \le \nu \le m`$) (row $`h`$ is zero and is removed).

On the other hand, $`\mathrm{seed}(h+1)[m+1] = (0^h)(1^h)\cdots((m+1)^h)`$. Its image under $`\mathrm{St}_h`$ is $`\pi_0, \ldots, \pi_{h-2}`$ followed by $`(\nu + h - 1, \ldots, \nu)`$ ($`0 \le \nu \le m+1`$). The column with $`\nu = 0`$ is $`\pi_{h-1}`$, and a column with $`\nu \ge 1`$ equals the column given by the formula above at $`\nu - 1`$. The second claim follows by the same computation. $`\square`$

### 3.4 Transport and comparison of ranks

**Lemma 3.7.** Let $`h \ge 1`$, and suppose that $`M`$ is obtained from $`R_{h+1}`$ by finitely many BMS expansions. Then the following hold.

- $`u = F(M)`$ is one-layer, $`D(u) = M`$, and it is a 1-Y descendant of $`q_{h+1}`$.
- For all $`N`$, $`E_N(u) = F(M[N])`$.

*Proof.* By induction on the length of the path. At the starting point, by Lemma 3.6, $`D(q_{h+1}) = R_{h+1}`$ and $`q_{h+1}`$ is one-layer. If $`M = D(u)`$ and $`u`$ is one-layer, the following hold.

- By `encode_expandY`, $`M[N] = D(u)[N] = D(E^0_N(u))`$.
- By Lemma 3.1(c), $`E^0_N(u) = E_N(u)`$, and by Lemma 3.1(d) it is one-layer.
- By `decode_encode`, $`F(M[N]) = E_N(u)`$. $`\square`$

**Proof of Theorem A.** Fix $`h \ge 1`$. Let $`\mathcal D_h`$ be the set of generated matrices that are proper descendants of $`\mathrm{seed}(h+1)`$. Their heights are at most $`h`$.

First, for $`X \in \mathcal D_h`$, $`\mathrm{St}_h(X)`$ is obtained from $`R_{h+1}`$ by expansions. The first step of the path from $`\mathrm{seed}(h+1)`$ is handled by Lemma 3.6(iv), and each remaining step by Proposition 3.5. Hence, by Lemma 3.7, $`F(\mathrm{St}_h(X)) \in G`$ ($`q_{h+1} = E_{h+1}((1,3)) \in G`$).

Next, we show $`o(F(\mathrm{St}_h(X))) \ge \mathrm{rank}(X)`$ by well-founded induction on $`\prec^+`$. For each $`N`$, Proposition 3.5 gives a nonempty path from $`\mathrm{St}_h(X)`$ to $`\mathrm{St}_h(X[N])`$. By Lemma 3.7, $`F`$ maps it to a nonempty path of 1-Y. By Lemma 9.1(i) each step is nontrivial, so $`F(\mathrm{St}_h(X[N])) \prec^+ F(\mathrm{St}_h(X))`$. Hence

```math
o(F(\mathrm{St}_h(X))) \ge \sup_N \bigl(o(F(\mathrm{St}_h(X[N]))) + 1\bigr) \ge \sup_N \bigl(\mathrm{rank}(X[N]) + 1\bigr) = \mathrm{rank}(X)
```

(the last equality is Fact 1.1).

Finally, Lemmas 3.6 and 3.7 give the following.

- if $`m \ge 1`$, then $`F(\mathrm{St}_h(\mathrm{seed}(h+1)[m])) = E_{m-1}(q_{h+1})`$
- if $`m = 0`$, then $`F(\mathrm{St}_h(\mathrm{seed}(h+1)[0]))`$ is a prefix of $`q_{h+1}`$

Both are proper descendants of $`q_{h+1}`$. Hence we obtain

```math
\mathrm{rowLimit}(h) = \sup_m \bigl(\mathrm{rank}(\mathrm{seed}(h+1)[m]) + 1\bigr) \le \sup_m \bigl(o(F(\mathrm{St}_h(\mathrm{seed}(h+1)[m]))) + 1\bigr) \le o(q_{h+1})
```

$`\square`$

**Remark.** $`R_{h+1}`$ ($`h \ge 1`$) is not a generated matrix of BMS. On generated matrices $`\prec^+`$ is a total order (Goucher), and an expansion strictly decreases the lexicographic order. Column 1 of $`R_{h+1}`$ is $`(1, 0, \ldots, 0)`$, and row 1 of column 2, $`\pi_2`$, is 1. So $`R_{h+1}`$ is lexicographically smaller than $`\mathrm{seed}(2) = (0,0)(1,1)`$ and has height at least 2. If it were a generated matrix, it would be a proper descendant of $`\mathrm{seed}(2)`$ and would have height at most 1. The argument above uses only paths of BMS expansions and does not use the rank of $`R_{h+1}`$ in BMS. Ranks are measured separately on the 1-Y side ($`o`$) and on the side of generated matrices ($`\mathrm{rank}`$).

## 4. Proof of Theorem B

Since $`Z_2 \subseteq \Pi^2_0\text{-}\mathsf{CA}_0`$ (on the $`\mathcal L_2`$ part), $`|Z_2| \le |\Pi^2_0\text{-}\mathsf{CA}_0|`$.

For the converse, we show that $`\Pi^2_0\text{-}\mathsf{CA}_0`$ is a conservative extension of $`Z_2`$ for $`\mathcal L_2`$ sentences $`\theta`$. Let $`(\mathfrak N, \mathcal S) \models Z_2`$ be any Henkin model. Let $`\mathcal C`$ be the set of all subsets of $`\mathcal S`$ that are definable over $`(\mathfrak N, \mathcal S)`$ by $`\mathcal L_2`$ formulas with parameters from $`\mathfrak N \cup \mathcal S`$.

We check $`(\mathfrak N, \mathcal S, \mathcal C) \models \Pi^2_0\text{-}\mathsf{CA}_0`$. For each class parameter $`\mathcal X_i`$ occurring in a $`\Pi^2_0`$ formula, replace the atomic formula $`Y \in \mathcal X_i`$ by its defining formula. This gives an $`\mathcal L_2`$ formula without type-2 quantifiers.

- Type-1 comprehension follows from comprehension in $`Z_2`$.
- Type-2 comprehension holds because the resulting family of sets is definable and hence belongs to $`\mathcal C`$.
- The induction axiom holds in $`(\mathfrak N, \mathcal S)`$.

If $`Z_2 \nvdash \theta`$, extending a model of $`Z_2 + \lnot\theta`$ in this way gives a model of $`\Pi^2_0\text{-}\mathsf{CA}_0 + \lnot\theta`$. Hence $`\Pi^2_0\text{-}\mathsf{CA}_0 \nvdash \theta`$. Since $`\mathrm{WO}(\prec)`$ is an $`\mathcal L_2`$ sentence, the two theories prove the same sentences $`\mathrm{WO}(\prec)`$, and $`|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2|`$. $`\square`$

**Remarks.**

- If type-1 comprehension is restricted to formulas weaker than $`\Pi^2_0`$, the theory only becomes weaker. So the answer $`k=0`$ does not change.
- If the subscript $`0`$ is dropped and induction is allowed for all $`\mathcal L_3`$ formulas, the argument above does not go through. The theory may become stronger, just as $`\mathsf{ACA}`$ is stronger than $`\mathsf{ACA}_0`$.

## 5. On $`k \ge 1`$

[upper.md](upper.md) gives a proof sketch of the following upper bound.

```math
|\text{1-Y}| < |\Pi^2_1\text{-}\mathsf{CA}_0| .
```

If $`k \ge 1`$, then $`\Pi^2_k\text{-}\mathsf{CA}_0`$ contains $`\Pi^2_1\text{-}\mathsf{CA}_0`$, so $`|\Pi^2_k\text{-}\mathsf{CA}_0| \ge |\Pi^2_1\text{-}\mathsf{CA}_0| \gt |\text{1-Y}|`$. Hence, if this sketch is correct, the only $`k`$ satisfying $`|\Pi^2_k\text{-}\mathsf{CA}_0| \le |\text{1-Y}|`$ is $`0`$.

Of the sketch, Lemma A' (the part that derives well-foundedness from the supply sentence), Lemma C' (the part that constructs sets satisfying the supply sentence in a model of $`\Pi^2_1\text{-}\mathsf{CA}_0`$) and their combination were checked in Lean. For the well-foundedness of 1-Y expansion, the Lean proof in 1y-wo-por is used.

The gap between the lower bound $`|Z_2|`$ and the upper bound $`|\Pi^2_1\text{-}\mathsf{CA}_0|`$ is wide. The following are expectations about the actual strength of 1-Y, not proofs.

1. The lower-bound method of this work goes through BMS, so it gives no lower bound beyond $`|Z_2|`$ (the ordinal of the whole BMS). A route beyond $`|Z_2|`$ goes through TBMS (the transfinite Bashicu matrix system). Phyrion's [WO-PTO-Lean](https://github.com/Phyrion1343/WO-PTO-Lean) checks $`\mathrm{otp}(\mathrm{BMS}) \lt \mathrm{otp}(\mathrm{TBMS}) \lt |\text{1-Y}|`$ in Lean (`TBMS.PTO.bms_tbms_oneY`). There $`\mathrm{otp}(\mathrm{TBMS})`$ is the least ordinal above $`\omega`$ that is closed under an operation $`L \mapsto F(L)`$ on well-orders ($`F(L)`$ builds BMS-like diagrams over $`L`$; `TBMS.PTO.least_closed`). It is also the ordinal of $`\mathsf{ACA}_0 + \lbrace \mathrm{WO}(F^n(\omega)) : n \ge 1 \rbrace`$ (`TBMS.PTO.exact_wo_pto`; the ordinal of a theory is defined in a form close to that of section 1.4). The ordinal of this theory is above $`|Z_2|`$, but its axioms name the orders themselves. For a theory of the usual form, the following is expected. $`F(L)`$ corresponds to $`Z_2 + \mathrm{WO}(L)`$, and $`\mathrm{otp}(\mathrm{TBMS})`$ is the ordinal of $`\Pi^2_0\text{-}\mathsf{CA}_0'`$, which is $`\Pi^2_0\text{-}\mathsf{CA}_0`$ plus "for every $`n`$, the satisfaction class iterated $`n`$ times exists". One type lower, this is $`\mathsf{ACA}_0'`$: for $`\alpha \ge \omega`$ the ordinal of $`\mathsf{ACA}_0 + \mathrm{WO}(\alpha)`$ is the least $`\varepsilon`$-number above $`\alpha`$, and the least ordinal above $`\omega`$ closed under this operation is $`\varepsilon_\omega = |\mathsf{ACA}_0'|`$. If this is correct, then $`|Z_2| \lt |\Pi^2_0\text{-}\mathsf{CA}_0'| \lt |\text{1-Y}|`$. The step missing for the upper bound $`|\Pi^2_0\text{-}\mathsf{CA}_0'| \le \mathrm{otp}(\mathrm{TBMS})`$ is the direction $`|Z_2| \le \mathrm{otp}(\mathrm{BMS})`$ of Goucher's z2_eq_bm4, relativized: a derivation of the least element principle in $`Z_2 + \mathrm{WO}(L)`$ should give an embedding below a point of $`F(L)`$. In Goucher's proof this is the direction that turns derivations into embeddings ([IntrinsicZ2Ranking.lean](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicZ2Ranking.lean)).
2. $`\Pi^2_1\text{-}\mathsf{CA}_0`$ proves the existence of a truth class for $`Z_2`$. This corresponds to the position of $`\Pi^1_1\text{-}\mathsf{CA}_0`$ relative to $`\mathsf{ACA}_0`$ ($`\psi_0(\Omega_\omega)`$ relative to $`\varepsilon_0`$) and is a large jump from $`|Z_2|`$.
3. In Lean the upper bound has been lowered to $`|\text{1-Y}| \le |T_{\lt\omega}| \le |\Pi^2_0\text{-}\mathsf{CA}_0^+|`$ ([upper.md](upper.md) section 7). $`\Pi^2_0\text{-}\mathsf{CA}_0^+`$ is the third-order analogue of $`\mathsf{ACA}_0^+`$. The proof uses only recursions of length $`\omega_1`$ and $`\omega`$. Neither the axiom of choice nor the constructible hierarchy is used. Section 10 of Phyrion's paper also states that the set-theoretic proof of well-foundedness uses only the constructible hierarchy and a tower of truth predicates.
4. The row indices of 1-Y have the form $`\omega\cdot \lambda + r`$ ($`\lambda`$ is the layer), and all of them are less than $`\omega^2`$. In BMS, $`|Z_2|`$ is reached when the number of rows reaches $`\omega`$. It is natural to view the rows below $`\omega^2`$ as corresponding to iterations over $`Z_2`$ (finitely many stacked truth classes, and $`\omega`$ of those stacks combined). One type lower, iterations of this kind stay around $`\mathsf{ACA}_0^+`$ and do not reach $`\Pi^1_1\text{-}\mathsf{CA}_0`$.
5. Items 1, 3 and 4 put 1-Y at $`|\Pi^2_0\text{-}\mathsf{CA}_0'| \lt |\text{1-Y}| \le |\Pi^2_0\text{-}\mathsf{CA}_0^+|`$. The first inequality is expected, and the second is checked in Lean. One type lower, this is the interval from $`|\mathsf{ACA}_0'| = \varepsilon_\omega`$ to $`|\mathsf{ACA}_0^+| = \varphi_2(\varepsilon_0)`$.

If the user meant $`\Pi^1_k`$, then by the corollary $`|\Pi^1_k\text{-}\mathsf{CA}_0| \lt  |\text{1-Y}|`$ holds for every $`k`$.

## 6. Computer checks

All checks are Node.js scripts in `tools/`, and their results are in `results/`.

| Script | Content | Range | Result |
|---|---|---|---|
| `check-engine.js` | agreement between this work's 1-Y implementation `oney.js` and Phyrion's independent implementation `y1/engine.js` | all sequences with length $`\le 7`$, values $`\le 9`$, $`N \le 3`$ | 2,391,484 cases agree, 0 mismatches |
| `check-onelayer.js` | Lemma 3.1(c)(d) | 5,957 one-layer sequences with length $`\le 7`$ and values $`\le 10`$, $`N \le 3`$ | 23,828 cases, 0 failures |
| `check-onelayer-desc.js` | Lemma 3.1; descendants of $`q_m`$ are one-layer | $`m \le 6`$, length $`\le 11`$, $`N \le 3`$ | 208,609 sequences, 834,436 cases, 0 failures |
| `check-seeds.js` | Lemma 3.6 | $`m, h \le 14`$ | 269 cases, 0 failures |
| `check-stair-any.js` | Lemmas 3.3, 3.4 (arbitrary matrices) | $`h=2`$: 4 columns, values $`\le 3`$; $`h=3`$: 4 columns, values $`\le 2`$; $`h=4`$: 3 columns, values $`\le 3`$; $`h=5`$: 3 columns, values $`\le 2`$ | 31,872,991 matrices, 0 failures |
| `check-simulation.js` | Lemma 3.6, Proposition 3.5 and Lemma 3.7, checked end to end on generated matrices | table below | 0 failures |

`check-simulation.js` checks the following for the proper descendants $`X`$ of $`\mathrm{seed}(h+1)`$ (expansion arguments $`\le 3`$) and $`N \le 3`$.

- For each matrix $`M`$ on the path, $`D(F(M)) = M`$ and $`F(M)`$ is one-layer.
- $`E_N(F(M)) = F(M[N])`$.
- The endpoint of the path is $`\mathrm{St}_h(X[N])`$.

| $`h`$ | max. number of columns | number of matrices | cases A / B / C | failures |
|---|---|---|---|---|
| 1 | 10 | 283 | 129 / 154 / 0 | 0 |
| 2 | 10 | 34,348 | 2,456 / 31,892 / 0 | 0 |
| 3 | 10 | 882,253 | 20,689 / 538,949 / 322,615 | 0 |
| 4 | 8 | 234,960 | 4,246 / 106,831 / 123,883 | 0 |
| 5 | 7 | 45,866 | 659 / 14,050 / 31,157 | 0 |

The run with $`h = 4`$ and a column limit of 10 was stopped at the 50-minute time limit. No failure had been output before it was stopped.

Case A: $`m_0(X)`$ is undefined; case B: $`m_0(X) \ge h-2`$; case C: $`m_0(X) \lt  h - 2`$ (the path passes through the step of Lemma 3.4(iv) at least once).

## 7. References

1. hzyhhzy, *proof-theoretic-ordinal-results* (bms-bounds). <https://github.com/hzyhhzy/proof-theoretic-ordinal-results>
2. A. P. Goucher, *z2_eq_bm4*. <https://github.com/apgoucher/z2_eq_bm4> (rev fd800eccc0d345f9d23dddbe86781d92c0de86b0)
3. Phyrion, *1Y-Well-Ordering-Lean* (paper PDF, 0Y-BMS-equivalence-proof.md, `y1/engine.js`). <https://github.com/Phyrion1343/1Y-Well-Ordering-Lean>
   Proof of well-foundedness in ZFC: <https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/blob/main/research/1y-zfc-well-ordering-proof.md>
4. koteitan, *1y-wo-por*, study/05-1y-mountain.md. <https://github.com/koteitan/1y-wo-por>
5. R. Hunter, well-foundedness of BMS. <https://arxiv.org/abs/2307.04606>
6. MathOverflow 518288. <https://mathoverflow.net/q/518288>
7. Phyrion, *WO-PTO-Lean* (TBMS, the ordinals of theories as WO-PTO). <https://github.com/Phyrion1343/WO-PTO-Lean> (rev b13ce446d7a25b6e7fe380502cfd370020b020e1)
