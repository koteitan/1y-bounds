[← Back](README.md) | [Chinese (Simplified)](upper-zh-hans.md) | [Chinese (Traditional)](upper-zh-hant.md) | [English](upper.md) | [Japanese](upper-ja.md) | [Korean](upper-ko.md)

# An upper bound for 1-Y: $`|\text{1-Y}| \lt |\Pi^2_1\text{-}\mathsf{CA}_0|`$ (proof sketch)

Together with the lower bound of [lower.md](lower.md), this gives the following inequalities.

```math
|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2| < |\text{1-Y}| < |\Pi^2_1\text{-}\mathsf{CA}_0| < |Z_3| .
```

As an upper bound of the form $`|\Pi^x_y\text{-}\mathsf{CA}_0|`$, we can take $`x = 2`$, $`y = 1`$. $`y = 0`$ gives a lower bound. Hence the largest $`k`$ with $`|\Pi^2_k\text{-}\mathsf{CA}_0| \le |\text{1-Y}|`$ is $`0`$.

**Status.**

- The proof consists of the construction of the order $`P`$ (section 1), Lemma A' (section 3), Lemma C' (section 5), and their combination (section 6).
- $`|\text{1-Y}| \lt \mathrm{otp}(P)`$ of section 1, Lemma A', Lemma C' and the combination were checked in Lean ([docs/plan.md](docs/plan.md)). The Lean theorem `OneYBounds.upperBound` concludes the target inequality without assumptions.
- The well-foundedness of expansion is proved in Lean in [1y-wo-por](https://github.com/koteitan/1y-wo-por) (`Por.expansion_wellFounded`). Since it is a proof in type theory, it cannot be used for an upper bound on strength, but it is fine to use it as an outer fact in section 1. The Lean project imports and uses this theorem.
- Phyrion regards an upper bound by $`Z_3`$ as not yet settled (at the beginning of [1y-well-ordering-proof.md](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/blob/main/research/1y-well-ordering-proof.md)). If the sketch in this work is correct, it gives a stronger upper bound than that.

For the semantic layer we use the relation $`R`$ of 1y-wo-por. 1y-wo-por proves the well-foundedness of 1-Y in Lean by taking the combinatorial layer of Phyrion's proof ([Phyrion1343/1Y-Well-Ordering-Lean](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean)) unchanged and replacing the semantic layer with a relation based on patterns of resemblance. The definitions of $`\Pi^2_k\text{-}\mathsf{CA}_0`$ and $`|T|`$ are as in [section 1.4 of lower.md](lower.md#14-theories-and-proof-theoretic-ordinals). The definition of $`\Pi^2_0\text{-}\mathsf{CA}_0`$ is in [pi20-ca0-definition.md](pi20-ca0-definition.md).

## 1. Structure of the proof

```math
|\text{1-Y}| \lt \mathrm{otp}(P) \le |\Pi^2_1\text{-}\mathsf{CA}_0| .
```

**Tree and order.** Let $`\mathcal T`$ be the tree of all finite sequences $`\sigma`$ of the following form.

```math
\sigma = \bigl(D_0, (D_1, \pi_1), (D_2, \pi_2), \ldots\bigr) \quad (\text{finite sequence})
```

Each $`D_l`$ is a nonempty diagram (a finite graph that represents the mountain of a 1-Y sequence), and for $`l \ge 1`$, $`\pi_l`$ is accepted by the checker as a certificate for the step $`(D_{l-1}, D_l)`$ (section 3). $`P`$ is the Kleene–Brouwer order of $`\mathcal T`$ transferred to $`\mathbb N`$. The numbers that are not codes of elements of $`\mathcal T`$ are placed below all nodes, in their order as numbers.

**Outer facts.** We proved the following in Lean's type theory.

- $`P`$ is a recursive linear order expressed by an arithmetical formula.
- For a nonempty sequence $`s`$ and $`N`$, if $`s[N]`$ is nonempty, there is an accepted certificate for the step $`(D(s), D(s[N]))`$. Here $`D(s)`$ is the diagram of the mountain of $`s`$.
- In the set $`G`$ of generated sequences, if $`t \lt_{\mathrm{lex}} s`$, then $`t \le_{\mathrm{lex}} s[N]`$ for some $`N`$. This uses the well-foundedness of expansion.
- From the above, $`\mathrm{otp}(P) \gt |\text{1-Y}|`$.

**The rest.** For $`\mathrm{otp}(P) \le |\Pi^2_1\text{-}\mathsf{CA}_0|`$, it suffices that $`\Pi^2_1\text{-}\mathsf{CA}_0`$ proves the well-foundedness $`\mathrm{WO}(P)`$ of $`P`$ (the least element principle for sets). By the completeness theorem, it suffices to show that $`\mathrm{WO}(P)`$ holds in every model $`M`$ of $`\Pi^2_1\text{-}\mathsf{CA}_0`$. The structure $`M_2`$ obtained from $`M`$ by removing the classes is a model of $`Z_2`$, and $`\mathrm{WO}(P)`$ speaks about the same sets in $`M`$ and in $`M_2`$. So we show the following two lemmas.

- Lemma C': $`M_2`$ contains sets that satisfy the supply sentence $`\mathsf S`$ (section 5).
- Lemma A': $`\mathrm{WO}(P)`$ holds in every model of $`Z_2 + \mathsf S`$ (section 3).

## 2. The semantic layer: the relation R of 1y-wo-por

The definitions are as in section 3 of the [design notes](https://github.com/koteitan/1y-wo-por/blob/main/notes/01-design.md) of 1y-wo-por, except that we write $`i`$, $`j`$ for the layer indices.

**Structures.** The structure of height $`\gamma`$ and stage $`(i,\eta) \in \mathbb N \times \mathrm{Ord}`$ is defined as follows.

```math
\mathfrak A^{\gamma}_{i,\eta} = \bigl(\gamma;\ \lt,\ (\mathrm{Rel}_j)_{j \in \mathbb N},\ (\mathrm{Top}_j)_{j \lt i},\ (\mathrm{Top}_{i,\xi})_{\xi \lt \eta}\bigr)
```

```math
\begin{aligned}
\mathrm{Rel}_j(x,y,z) &:\iff R(j,x,y,z),\cr
\mathrm{Top}_j(\xi,x) &:\iff R(j,\xi,x,\gamma) \qquad (j \lt i),\cr
\mathrm{Top}_{i,\xi}(x) &:\iff R(i,\xi,x,\gamma) \qquad (\xi \lt \eta).
\end{aligned}
```

**Relation.**

```math
R(i,\eta,a,b) :\iff \eta \le a \lt b \ \land\ \mathfrak A^{a}_{i,\eta} \preccurlyeq_{\Sigma_1} \mathfrak A^{b}_{i,\eta} .
```

The right-hand side says that for every $`\Sigma_1`$ formula of the language of stage $`(i,\eta)`$ and all parameters below $`a`$, the truth values in the two structures agree. $`R`$ is defined by well-founded recursion on the lexicographic order of (top $`b`$, layer $`i`$, index $`\eta`$). Every value of $`R`$ that the definition reads has a smaller key.

**Properties.** 1y-wo-por proved the following.

- Transitivity, $`R(i,\eta,a,b) \Rightarrow a \lt b`$, and weakening (if $`\eta' \lt \eta`$ and $`R(i,\eta,p,q)`$, then $`R(i,\eta',p,q)`$).
- Finite reflection: if a labelling $`f`$ of a finite diagram satisfies the requirements on some top, then there is a labelling $`f'`$ that represents the diagram, agrees with $`f`$ below $`\mathrm{cut}`$, has all its values below $`f(\mathrm{cut})`$, and satisfies the same requirements on the top $`f(\mathrm{cut})`$.
- Chain: some $`c_0 \lt c_1 \lt \cdots \lt \omega_1`$ satisfy $`R(i, c_r, c_p, c_q)`$ for all $`i`$ and $`r \le p \lt q`$.

**Construction of the chain.** Fix a top $`\kappa`$, and define the ambient structure and the good points as follows. In 1y-wo-por, $`\kappa = \omega_1`$.

```math
\mathfrak B_\kappa = \bigl(\kappa;\ \lt,\ (\mathrm{Rel}_j)_{j \in \mathbb N},\ (\mathrm{Top}^\kappa_j)_{j \in \mathbb N}\bigr), \qquad \mathrm{Top}^\kappa_j(\xi,x) :\iff R(j,\xi,x,\kappa)
```

```math
\mathrm{Good}(\delta) :\iff \mathfrak B_\kappa{\restriction}\delta \preccurlyeq_{\Sigma_1} \mathfrak B_\kappa
```

1. Absoluteness of the top: if $`\mathrm{Good}(\delta)`$ and $`\delta \lt \kappa`$, then $`R(j,\zeta,x,\delta) \iff R(j,\zeta,x,\kappa)`$ for all $`j`$ and $`\zeta, x \lt \delta`$. This is shown by induction on $`(j,\zeta)`$.
2. Hence, if $`\delta \lt \delta'`$ are both $`\mathrm{Good}`$, then $`R(i,\eta,\delta,\delta')`$ for all $`i`$ and $`\eta \le \delta`$.
3. For a $`\Sigma_1`$ formula $`\varphi`$ and parameters $`\vec u`$, let $`h(\varphi,\vec u)`$ be the least height at which a witness can be found if $`\mathfrak B_\kappa \models \varphi(\vec u)`$, and $`0`$ otherwise. Put $`\mathrm{next}(\gamma) = \max\bigl(\gamma, \sup_{\varphi, \vec u \lt \gamma} h(\varphi,\vec u)\bigr) + 1`$, $`\lambda(\gamma) = \sup_m \mathrm{next}^m(\gamma)`$. If $`\lambda(\gamma) \lt \kappa`$, then $`\mathrm{Good}(\lambda(\gamma))`$.
4. Let $`c_0 = \lambda(0)`$, $`c_{n+1} = \lambda(c_n)`$.

For $`\lambda(\gamma) \lt \omega_1`$ in step 3, the regularity of $`\omega_1`$ (the axiom of choice) is used. Lemma C' replaces this part.

## 3. The supply sentence and Lemma A'

**Supply sentence.** $`\mathsf S`$ is the following statement.

> There exist a set $`\alpha \subseteq \mathbb N`$, a relation $`{\prec} \subseteq \alpha^2`$, $`R \subseteq \mathbb N \times \alpha^3`$ and a sequence $`c : \mathbb N \to \alpha`$ that satisfy the following.
>
> - (S1) $`\prec`$ is transitive, and every set that meets $`\alpha`$ has a $`\prec`$-minimal element.
> - (S2) If $`R(i,\eta,a,b)`$, then $`a \prec b`$. If $`\eta' \prec \eta`$ and $`R(i,\eta,p,q)`$, then $`R(i,\eta',p,q)`$.
> - (S3) Finite reflection holds for every diagram in the model (its size may be nonstandard).
> - (S4) $`c_0 \prec c_1 \prec \cdots`$, and $`R(i, c_r, c_p, c_q)`$ for all $`i`$ and $`r \le p \lt q`$.

(S1) is $`\Pi^1_1`$ and the rest is arithmetical, so $`\mathsf S`$ is a $`\Sigma^1_2`$ sentence. In ZFC, the $`R`$ and the chain of section 2, restricted to below $`\rho = \sup_n c_n`$, satisfy $`\mathsf S`$.

**Lemma A'.** $`\mathrm{WO}(P)`$ holds in every model of $`Z_2 + \mathsf S`$. Checked in Lean.

*Proof.*

**Certificates.** The one-step lemma of 1y-wo-por (the expanded diagram also has a representation whose last label is smaller) uses only four properties of the label structure (transitivity, $`\prec`$ from $`R`$, weakening, finite reflection) and does not use well-foundedness. Consider the system whose inference rules are these four and whose assumptions are the edges of the diagram; the structure freely generated from symbolic terms in this system satisfies the four properties. A certificate is the derivation obtained by applying the one-step lemma to this structure, written out. A certificate is a sequence of lines, and each line is either one application of one of the four rules or an assumption. The checker verifies that the premises of each line occur in earlier lines, and checks the form of the final fact. This is an arithmetical predicate. Goucher used the same method for BMS (BM4).

**Soundness.** In a model of $`Z_2 + \mathsf S`$, if there are a representation $`g`$ of a diagram $`D`$ and an accepted certificate for the step $`(D, D')`$, then there is a representation $`g'`$ of $`D'`$ whose last label is $`\prec`$-smaller than the last label of $`g`$. The proof is by induction on lines. The length of the certificate may be nonstandard. The induction hypothesis is that there is a function $`E`$ (a set) from terms to labels such that the facts of the lines so far are true under $`E`$. When a new term appears in a finite-reflection line, take a witness by (S3) and extend $`E`$.

**Least element.** Suppose a set $`X`$ is nonempty and has no $`P`$-least element.

1. $`X`$ contains no number that is not a code of an element of $`\mathcal T`$. If it did, the smallest such number would be a $`P`$-least element.
2. Let $`Q`$ be the set of nodes that are extended by some element of $`X`$ and to the left of which there is no element of $`X`$. $`Q`$ is arithmetically definable. The root belongs to $`Q`$. Every node in $`Q`$ has a child in $`Q`$: take the minimum of the next entries of the elements of $`X`$ that properly extend the node.
3. Let $`Y`$ be the set of all last labels of representations of the last diagrams of the non-root nodes of $`Q`$. The definition of $`Y`$ involves quantification over representations (sets), but comprehension in $`Z_2`$ holds for all formulas.
4. The diagrams of the children of the root can be represented by the chain of (S4), so $`Y`$ is nonempty. By soundness, for every element of $`Y`$ there is an element of $`Y`$ that is $`\prec`$-smaller. This contradicts (S1). $`\square`$

No infinite path is constructed. Nor is it necessary to reprove the combinatorial layer of 1-Y (about 29,000 lines) inside the model.

## 4. Third-order ATR

**Lemma B.** The following holds in $`\Pi^2_1\text{-}\mathsf{CA}_0`$. Let $`\Lambda`$ be a well-order on a class (for example $`\omega \times \omega_1`$, with ordinals represented by WO codes), and let $`\mathcal C`$ be a class structure given by codes of reals. Then there is exactly one hierarchy $`(\mathcal K_\tau)_{\tau \in \Lambda}`$ that at each stage takes the full satisfaction class of the structure extended by the predicates of the preceding stages. One can also take a satisfaction class once more on top of the last stage.

*Sketch.* We carry out the proof of $`\Pi^1_1\text{-}\mathsf{CA}_0 \vdash \mathsf{ATR}_0`$ one type higher.

1. **Satisfaction class for one stage.** Partial satisfaction classes up to complexity $`d`$ exist and are unique, by $`\Pi^2_0`$ comprehension and set induction on $`d`$. The full satisfaction class can be written both as "belongs to some partial satisfaction class" ($`\Sigma^2_1`$) and as "belongs to every partial satisfaction class" ($`\Pi^2_1`$). Hence it exists by $`\Pi^2_1`$ comprehension.
2. **Uniqueness.** The collection of stages at which two hierarchies differ forms a class by $`\Pi^2_0`$ comprehension. Taking its least element gives a contradiction.
3. **Existence.** The collection $`F`$ of stages up to which a hierarchy exists is $`\Sigma^2_1`$. Its complement forms a class by $`\Pi^2_1`$ comprehension. Since every class of WO codes has a least element (form $`\lbrace d : w{\upharpoonright}d \cong \text{some element of the class} \rbrace`$ by comprehension), if the complement is nonempty, we can take its least stage $`\tau`$. By uniqueness, the hierarchies below $`\tau`$ can be glued together by a $`\Sigma^2_1 = \Pi^2_1`$ formula, and by 1 the result can be extended to $`\tau`$. This is a contradiction. $`\square`$

Section 5 uses the case where each stage is a $`\Pi^2_0`$ operator with the previous stages as parameters and no satisfaction class is taken. In that case 1 is not needed.

## 5. Lemma C'

**Lemma C'.** The structure $`M_2`$ obtained from a model $`M`$ of $`\Pi^2_1\text{-}\mathsf{CA}_0`$ by removing the classes contains sets that satisfy $`\mathsf S`$. Checked in Lean.

We work inside $`M`$. Countable ordinals are represented by WO codes (reals). Let $`\kappa`$ be the collection of all countable ordinals (the class of WO codes). Neither the axiom of choice nor $`L`$ is used.

**The downward half of R.** Instead of the $`R`$ of section 2, we use its downward half $`R^-`$.

- A query $`\Phi`$ of layer $`i`$ is a tuple of a diagram (a size and a list of atoms), a cut $`\mathrm{cut}`$, and a list of requirements on the top. An atom $`(l,r,p,c)`$ satisfies $`r \le p \lt c`$. A requirement $`(l,r,p)`$ satisfies $`l \le i`$, $`r \le p`$, and $`r \lt \mathrm{cut}`$ if $`l = i`$.
- A parameter $`f`$ is a function that assigns ordinals to the columns below $`\mathrm{cut}`$.
- $`\Phi`$ holds for $`f`$ at height $`\gamma`$ ($`\mathrm{Sat}_\gamma(\Phi,f)`$) if there is an increasing function $`g`$ that agrees with $`f`$ below $`\mathrm{cut}`$, has all its values below $`\gamma`$, and satisfies $`R^-(l, g(r), g(p), g(c))`$ for each atom and $`R^-(l, g(r), g(p), \gamma)`$ for each requirement. Such a $`g`$ is called a witness.

```math
R^-(i,\eta,x,y) :\iff \eta \le x \lt y \land \forall \Phi\, \forall f\, \bigl(\mathrm{Sat}_y(\Phi,f) \Rightarrow \mathrm{Sat}_x(\Phi,f)\bigr)
```

Here $`\Phi`$ ranges over the queries of layer $`i`$, and $`f`$ ranges over the parameters whose values are below $`x`$ and for which the root $`f(r)`$ of each requirement $`(i,r,p)`$ of layer $`i`$ is below $`\eta`$. $`\mathrm{Sat}_\gamma`$ is a positive existential formula over $`\mathfrak A^\gamma_{i,\eta}`$ (the atoms are $`\mathrm{Rel}_l`$, the requirements are $`\mathrm{Top}`$). $`R^-(i,\eta,x,y)`$ is the direction from $`y`$ to $`x`$ of $`\mathfrak A^x_{i,\eta} \preccurlyeq_{\Sigma_1} \mathfrak A^y_{i,\eta}`$, restricted to formulas of this form. Every value of $`R^-`$ that $`\mathrm{Sat}_y`$ reads is smaller in the key order of section 2.

1. **R at countable heights.** On WO codes, $`R^-`$ is defined by transfinite recursion along the key order. Each stage is arithmetical, so the recursion can be carried out inside a model of $`Z_2`$. (S1)–(S3) hold for every WO code in every model of $`Z_2`$. Everything up to this point was checked in Lean. The relations $`R^-`$ on codes with isomorphic initial segments are carried to each other by the isomorphism, so $`R^-`$ can be regarded as a relation on countable ordinals.

2. **Lemma D (chains of good points).** Define the good points for the top $`\beta`$ by $`\mathrm{Good}_\beta(\delta) :\iff \delta \lt \beta \land \forall i\ R^-(i,\delta,\delta,\beta)`$. If $`\delta \lt \delta'`$ are both $`\mathrm{Good}_\beta`$, then $`R^-(i,\eta,\delta,\delta')`$ for all $`i`$ and $`\eta \le \delta`$.

   *Proof.* Let $`\Phi`$ be a query of layer $`i`$ and $`f`$ a parameter with values below $`\delta`$ and roots below $`\eta`$, and take a witness $`g`$ for $`\mathrm{Sat}_{\delta'}(\Phi,f)`$. For each requirement $`(l,r,p)`$ of $`g`$, $`R^-(l, g(r), g(p), \delta')`$ holds. From this, $`R^-(l, g(r), g(p), \beta)`$ follows. Indeed, if a query of layer $`l`$ holds at height $`\beta`$, then viewing it as a query of layer $`l+1`$ and using $`\mathrm{Good}_\beta(\delta')`$, it holds at height $`\delta'`$, and by $`R^-(l, g(r), g(p), \delta')`$ it holds at height $`g(p)`$. Hence $`g`$ is a witness for $`\mathrm{Sat}_\beta(\Phi,f)`$. By $`\mathrm{Good}_\beta(\delta)`$, $`\mathrm{Sat}_\delta(\Phi,f)`$ holds. $`\square`$

   Hence an increasing sequence of $`\mathrm{Good}_\beta`$ points satisfies (S4).

3. **Top predicate.** Define $`\mathrm{Top}_i(\eta,x)`$ by recursion on the lexicographic order of $`(i,\eta) \in \mathbb N \times \kappa`$.

   $`\mathrm{Top}_i(\eta,x) :\iff \eta \le x \land \forall \Phi\ \forall f\ \bigl(\mathrm{Sat}_\kappa(\Phi,f) \Rightarrow \mathrm{Sat}_x(\Phi,f)\bigr)`$

   $`\mathrm{Sat}_\kappa(\Phi,f)`$ means that there is a witness $`g`$ whose values are countable ordinals and which satisfies the requirements by $`\mathrm{Top}_l(g(r), g(p))`$. Every stage $`(l, g(r))`$ that is read comes before $`(i,\eta)`$. Each stage is a $`\Pi^2_0`$ operator with the previous stages as parameters, so by Lemma B, $`\mathrm{Top}`$ exists as a class. Below, $`R^-(i,\eta,x,\kappa)`$ is read as $`\mathrm{Top}_i(\eta,x)`$, and $`\mathrm{Good}_\kappa(\delta) :\iff \forall i\ \mathrm{Top}_i(\delta,\delta)`$.

4. **Lemma E (replacing the top).** Let $`\tau`$ be a countable ordinal or $`\kappa`$, and let $`\nu \lt \tau`$. Assume that whenever a query whose parameter values are below $`\nu`$ holds at height $`\tau`$, a witness with values below $`\nu`$ can be found. Then $`R^-(i,\eta,x,\nu) \iff R^-(i,\eta,x,\tau)`$ for $`\eta \le x \lt \nu`$, and $`\mathrm{Good}_\tau(\nu)`$ holds.

   *Proof.* The equivalence is shown by induction on $`(i,\eta)`$. For a query of layer $`i`$ with roots below $`\eta`$, $`\mathrm{Sat}_\nu`$ means that there is a witness with values below $`\nu`$ that satisfies the requirements by $`R^-`$ with top $`\nu`$. By the induction hypothesis, this is the same as satisfying the requirements by $`R^-`$ with top $`\tau`$. By the assumption, this is equivalent to $`\mathrm{Sat}_\tau`$. Hence the definitions of $`R^-(i,\eta,x,\nu)`$ and $`R^-(i,\eta,x,\tau)`$ coincide. $`\mathrm{Good}_\tau(\nu)`$ is shown in the same way, using the equivalence for the requirements. $`\square`$

5. **Names.** A value of a term built by the following operations is called a name.
   - Least witness height $`h_\tau(\Phi,f)`$: when $`\mathrm{Sat}_\tau(\Phi,f)`$ holds, the least $`h`$ such that there is a witness (with the requirements on the top $`\tau`$) whose values are all at most $`h`$. $`\tau`$ is $`\kappa`$ or the value of a term, and the values of $`f`$ are values of terms.
   - Next good point: the least $`\mathrm{Good}_\tau`$ point larger than the value $`\gamma`$ of a term. $`\tau`$ is $`\kappa`$ or the value of a term.

   Terms are numbered by natural numbers, and the value of a term is determined by a $`\Pi^2_0`$ formula with $`\mathrm{Top}`$ as a parameter. A least witness height is an ordinal, so it is determined without choice. The order of the names (the comparison of term values) forms a set by comprehension. If the values of $`f`$ have names, a finite sequence of those names (finite in the model) can be obtained by comprehension and induction.

   **First gap.** There is a least countable ordinal $`\nu_0`$ that has no name. Moreover, one of the following holds.
   - (a) All names are below $`\nu_0`$.
   - (b) There is a least name $`\nu_1`$ larger than $`\nu_0`$, and the only names below $`\nu_1`$ are those below $`\nu_0`$.

   There is a countable ordinal without a name, because if all of them had names, the order type of the names (a countable ordinal) would be larger than itself. Goucher used the same method in z2_eq_bm4 to construct the seeds of BM4 without the axiom of choice (`firstGap` and `nextNamed` in [FirstGap.lean](https://github.com/apgoucher/z2_eq_bm4/blob/master/Z2BM4/Converse/FirstGap.lean)).

6. **Chain.** Every ordinal below $`\nu_0`$ has a name.
   - Case (a): let $`\tau = \kappa`$, $`\beta = \nu_0`$. $`h_\kappa(\Phi,f)`$ is a name, so it is below $`\nu_0`$. By Lemma E, $`\mathrm{Good}_\kappa(\nu_0)`$ holds, and $`\mathrm{Good}_\kappa(\delta) \iff \mathrm{Good}_{\nu_0}(\delta)`$ for $`\delta \lt \nu_0`$.
   - Case (b): let $`\tau = \beta = \nu_1`$. $`h = h_{\nu_1}(\Phi,f)`$ is a name, and it is at most the largest value of a witness at height $`\nu_1`$, so it is below $`\nu_1`$. By (b), $`h`$ is below $`\nu_0`$. By Lemma E, $`\mathrm{Good}_{\nu_1}(\nu_0)`$ holds.

   In both cases, the next $`\mathrm{Good}_\tau`$ point after $`\gamma \lt \nu_0`$ has a name and is at most $`\nu_0`$, so it is below $`\nu_0`$, and it is $`\mathrm{Good}_\beta`$. Hence the $`\mathrm{Good}_\beta`$ points are unbounded below $`\nu_0`$. Let $`c_0`$ be the least $`\mathrm{Good}_\beta`$ point and $`c_{n+1}`$ the least $`\mathrm{Good}_\beta`$ point larger than $`c_n`$. This sequence is arithmetically determined by $`R^-`$ on a WO code of $`\beta+1`$, so $`c`$ is a set.

7. **S.** Let $`\alpha`$ be the field of a WO code of $`\beta+1`$, $`\prec`$ its order, $`R`$ the $`R^-`$ on it, and $`c`$ the sequence of 6. (S1)–(S3) follow from 1. (S4) follows from 6 and Lemma D. $`\square`$

**Avoiding the axiom of choice.** 1y-wo-por uses the regularity of $`\omega_1`$ (the axiom of choice) in step 3 of section 2. $`\Pi^2_1\text{-}\mathsf{CA}_0`$ has no choice axiom for classes and does not prove the regularity of $`\omega_1`$: in the Feferman–Lévy model the cofinality of $`\omega_1`$ is $`\omega`$, but its $`(\mathbb N, \mathcal P(\mathbb N), \mathcal P(\mathcal P(\mathbb N)))`$ satisfies all comprehension axioms. Here we use the first gap of the names instead of closure points. Names are numbered by natural numbers, and least witnesses are determined without choice, so neither the axiom of choice nor $`L`$ is needed.

## 6. Conclusion

**Theorem (sketch).** $`\Pi^2_1\text{-}\mathsf{CA}_0`$ proves the well-foundedness of $`P`$. Therefore $`|\text{1-Y}| \lt \mathrm{otp}(P) \le |\Pi^2_1\text{-}\mathsf{CA}_0|`$.

*Proof.* By Lemma C' and Lemma A', $`\mathrm{WO}(P)`$ holds in every model of $`\Pi^2_1\text{-}\mathsf{CA}_0`$. By the completeness theorem there is a derivation. Combine this with the outer facts of section 1. Lemma C' and this combination were checked in Lean (`Supplied.lemmaC`, `OneYBounds.upperBound`). $`\square`$

**Remarks.**

- $`\Pi^2_1`$ comprehension is used only in Lemma B (third-order ATR), and Lemma C' uses Lemma B only for two recursions. So the upper bound also holds for third-order $`\mathsf{ATR}_0`$ and for a weaker theory $`T_{\mathrm{1Y}}`$. See section 7 (checked in Lean).
- $`\Pi^2_0\text{-}\mathsf{CA}_0`$ is not enough, because it is a conservative extension of $`Z_2`$ and $`|Z_2| \lt |\text{1-Y}|`$.

## 7. Between $`Z_2`$ and $`\Pi^2_1\text{-}\mathsf{CA}_0`$

**The boundary for $`k`$.** Combining the lower bound of lower.md with this upper bound gives

```math
|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2| \le o((1,3)) < |\text{1-Y}| < |\Pi^2_1\text{-}\mathsf{CA}_0| .
```

In the sequence of theories $`\Pi^2_k\text{-}\mathsf{CA}_0`$ there is no level between $`k = 0`$ and $`k = 1`$. Hence the following hold.

- The only $`k`$ with $`|\Pi^2_k\text{-}\mathsf{CA}_0| \le |\text{1-Y}|`$ is $`0`$.
- The least $`k`$ with $`|\text{1-Y}| \lt |\Pi^2_k\text{-}\mathsf{CA}_0|`$ is $`1`$.
- There is no $`k`$ with $`|\Pi^2_k\text{-}\mathsf{CA}_0| = |\text{1-Y}|`$.

**Width of the interval.** The interval between $`|Z_2|`$ and $`|\Pi^2_1\text{-}\mathsf{CA}_0|`$ is wide. One type lower, it corresponds to the interval between $`\Pi^1_0\text{-}\mathsf{CA}_0 = \mathsf{ACA}_0`$ and $`\Pi^1_1\text{-}\mathsf{CA}_0`$.

| Theory | Ordinal |
|---|---|
| $`\mathsf{ACA}_0`$ | $`\varepsilon_0`$ |
| $`\mathsf{ACA}_0^+`$ ($`\omega`$ iterations of the Turing jump) | $`\varphi_2(\varepsilon_0)`$ |
| $`\mathsf{ATR}_0`$ | $`\Gamma_0`$ |
| $`\mathsf{KP}\omega`$, $`\mathsf{ID}_1`$ | $`\psi_0(\varepsilon_{\Omega+1})`$ |
| $`\Pi^1_1\text{-}\mathsf{CA}_0`$ | $`\psi_0(\Omega_\omega)`$ |

In BMS, this interval corresponds to all matrices with 2 rows (from $`(0,0)(1,1)`$ to $`(0,0,0)(1,1,1)`$). One type higher, theories of the same form also lie between $`Z_2`$ and $`\Pi^2_1\text{-}\mathsf{CA}_0`$.

- The theory $`\Pi^2_0\text{-}\mathsf{CA}_0`$ plus "a satisfaction class for all the reals exists". It proves $`\mathrm{Con}(Z_2)`$.
- Third-order $`\mathsf{ATR}_0`$ (the transfinite recursion of Lemma B).

**The position of 1-Y.** Lemma C' uses Lemma B for two recursions only. The first builds the top predicate $`\mathrm{Top}`$ along an order of length $`\omega_1 \cdot \omega`$ (the layers, and in each layer the countable ordinals). The second builds the class $`\mathrm{VC}`$ of the values of the names and takes $`\mathrm{Top}`$ as a parameter. The value of a name reads only the values of the names with smaller numbers, so the second recursion runs along the order of the numbers of the names, of length $`\omega`$ (`Val.stageVal_local`). The rest of the proof uses only $`\Pi^2_0`$ comprehension. So we use the following axiom.

**Recursion axiom.** Let $`\lhd`$ and $`\theta`$ be $`\Pi^2_0`$ formulas, which may contain parameters. $`X \lhd Y`$ is a relation on sets, and $`\theta(H, X)`$ has a class variable $`H`$ and a set variable $`X`$. For all values of the parameters, $`\mathrm{Rec}(\lhd, \theta)`$ states the following. Suppose that

1. $`\lhd`$ is transitive,
2. every nonempty class has a $`\lhd`$-minimal element, and
3. whether $`\theta(H, X)`$ holds depends only on which sets $`Y \lhd X`$ belong to $`H`$.

Then there is a class $`H`$ such that $`X \in H \leftrightarrow \theta(H, X)`$ for every set $`X`$.

We define two theories. $`\lhd_{\mathrm{Top}}`$ is the order of the recursion of $`\mathrm{Top}`$, and $`\lhd_{\mathrm{layer}}`$ is the order that compares only the layers (for $`\mathrm{VC}`$, the numbers of the names). $`\theta_{\mathrm{Top}}`$, $`\theta_{\mathrm{VC}}`$ are the stages of $`\mathrm{Top}`$ and $`\mathrm{VC}`$. The stage $`\theta^{\le b}_{\mathrm{Top}}(H, X)`$ has a number parameter $`b`$ and says that the layer of $`X`$ is above $`b`$ or $`\theta_{\mathrm{Top}}(H, X)`$. Its solution agrees with $`\mathrm{Top}`$ on the layers up to $`b`$ and contains every set of a higher layer.

```math
\begin{aligned}
\mathsf{ATR}^3_0 &= \Pi^2_0\text{-}\mathsf{CA}_0 + \lbrace \mathrm{Rec}(\lhd, \theta) : \lhd, \theta \text{ are } \Pi^2_0 \text{ formulas} \rbrace ,\cr
T_{\mathrm{1Y}} &= \Pi^2_0\text{-}\mathsf{CA}_0 + \mathrm{Rec}(\lhd_{\mathrm{Top}}, \theta^{\le b}_{\mathrm{Top}}) + \mathrm{Rec}(\lhd_{\mathrm{layer}}, \theta_{\mathrm{VC}}) .
\end{aligned}
```

$`\mathsf{ATR}^3_0`$ is third-order $`\mathsf{ATR}_0`$ in the form of Lemma B, restricted to $`\Pi^2_0`$ operators that take no satisfaction class. $`T_{\mathrm{1Y}}`$ is the subtheory with only the two recursions that Lemma C' uses.

**Theorem (checked in Lean).**

```math
|\text{1-Y}| < |T_{\mathrm{1Y}}| \le |\mathsf{ATR}^3_0| \le |\Pi^2_1\text{-}\mathsf{CA}_0| .
```

Here $`|T|`$ is defined as in [section 1.4 of lower.md](lower.md#14-theories-and-proof-theoretic-ordinals). The three theories are true in the standard model of third-order arithmetic, so the orders in that definition are well-orders.

*Proof.*

1. Lemma C' holds in every model of $`T_{\mathrm{1Y}}`$ (`Supplied.lemmaC_rec`, `Weak.lemmaC_1Y`). As in section 6, $`T_{\mathrm{1Y}}`$ derives $`\mathrm{WO}(P)`$, and $`|\text{1-Y}| \lt \mathrm{otp}(P) \le |T_{\mathrm{1Y}}|`$ (`Weak.oneY_lt_pto1Y`).
2. The axioms of $`T_{\mathrm{1Y}}`$ are axioms of $`\mathsf{ATR}^3_0`$ (`Weak.pto1Y_le_ptoATR`).
3. By Lemma B, every model of $`\Pi^2_1\text{-}\mathsf{CA}_0`$ is a model of $`\mathsf{ATR}^3_0`$ (`ClassRec.recFix_of_one`, `Weak.models_of_one`). By the completeness theorem, every theorem of $`\mathsf{ATR}^3_0`$ is a theorem of $`\Pi^2_1\text{-}\mathsf{CA}_0`$ (`Weak.ptoATR_le_pto₃`). $`\square`$

Whether the two $`\le`$ are strict is not checked.

**Bounding the layers.** Lemma A' uses (S4) only in step 4 of its proof, to represent the first diagram of a child of the root. There only the layers of the atoms of that diagram matter. Let $`\mathsf S_L`$ be $`\mathsf S`$ with (S4) required only for the layers $`i \lt L`$. Let $`P_L`$ be the order $`P`$ in which a code counts as a node only if the first diagram of its path has all its atoms in layers below $`L`$. The other numbers come first, in the order of $`\mathbb N`$.

- Lemma A' for $`P_L`$: $`\mathrm{WO}(P_L)`$ holds in every model of $`Z_2 + \mathsf S_L`$ (`Minimum.minimumL`). Lemma A' for $`P`$ needs only $`\mathsf S_L`$ for every $`L`$ (`Minimum.minimum_all`).
- Lemma C' for $`\mathsf S_L`$ reads $`\mathrm{Top}`$ only on the layers up to $`L`$. So for $`\mathrm{Top}`$ the recursion $`\mathrm{Rec}(\lhd_{\mathrm{Top}}, \theta^{\le L}_{\mathrm{Top}})`$ suffices. On the layers up to $`L`$, this recursion has length $`\omega_1 \cdot (L+1)`$ (`Supplied.lemmaC_rec`). The recursion of $`\mathrm{VC}`$ is unchanged.
- In $`P`$, the descendants of a node keep the first diagram of the node. Let $`L(m)`$ be a bound of the layers of the atoms of the diagram of the seed $`(1, m+1)`$. Then the rank of $`(1, m+1)`$ in 1-Y is less than $`\mathrm{otp}(P_{L(m)})`$ (`Layer.typein_seed_lt_type`).

We define the following, where $`L`$ is a numeral.

```math
T_{\lt\omega} = \Pi^2_0\text{-}\mathsf{CA}_0 + \lbrace \mathrm{Rec}(\lhd_{\mathrm{Top}}, \theta^{\le L}_{\mathrm{Top}}) : L \in \mathbb N \rbrace + \mathrm{Rec}(\lhd_{\mathrm{layer}}, \theta_{\mathrm{VC}}) .
```

**Theorem (checked in Lean).**

```math
|\text{1-Y}| \le |T_{\lt\omega}| \le |T_{\mathrm{1Y}}| .
```

*Proof.*

1. By the three points above, $`T_{\lt\omega}`$ derives $`\mathrm{WO}(P_L)`$ for every $`L`$. The seeds are cofinal in 1-Y, so $`|\text{1-Y}| = \sup_m (\mathrm{rank}((1,m+1)) + 1) \le \sup_L \mathrm{otp}(P_L) \le |T_{\lt\omega}|`$ (`Weak.oneY_le_ptoOmega`).
2. In a model of $`T_{\mathrm{1Y}}`$, the recursion of $`\theta^{\le b}_{\mathrm{Top}}`$ with $`b = L`$ is the recursion of $`\theta^{\le L}_{\mathrm{Top}}`$. So every model of $`T_{\mathrm{1Y}}`$ is a model of $`T_{\lt\omega}`$ (`Weak.models_omega`, `Weak.ptoOmega_le_pto1Y`). $`\square`$

Step 1 gives only $`\le`$: one $`L`$ does not suffice for $`P`$, and whether $`\mathrm{otp}(P_L)`$ exceeds $`|\text{1-Y}|`$ is not known. The recursion of $`\mathrm{VC}`$ has length $`\omega`$. So every recursion of $`T_{\lt\omega}`$ is shorter than $`\omega_1 \cdot \omega`$.

Moving one type lower, $`\omega_1`$ corresponds to $`\omega`$. Then $`T_{\mathrm{1Y}}`$ corresponds to a theory that iterates the Turing jump along a length of $`\omega \cdot \omega = \omega^2`$ and then along a length of $`\omega`$ (the second iteration takes the first as a parameter). This is above $`\mathsf{ACA}_0^+`$ and below $`\mathsf{ATR}_0`$. From this correspondence, 1-Y is expected to lie in the lower part of the interval $`(|Z_2|, |\Pi^2_1\text{-}\mathsf{CA}_0|)`$. This is an expectation, not a proof.

In the same correspondence, $`T_{\lt\omega}`$ corresponds to a theory that iterates the Turing jump along $`\omega \cdot (L+1)`$ for each $`L`$, and then along $`\omega`$ with the first iteration as a parameter. These iterations are available in $`\mathsf{ACA}_0^+`$. The following makes this precise in third order.

**Recursion of length $`\omega_1`$.** For a number $`c`$, let $`\lhd^c_{\omega_1}`$ be the following order on the encoded tuples: $`Y \lhd^c_{\omega_1} X`$ if the layer of $`Y`$ is below $`c`$ and that of $`X`$ is not, or neither layer is below $`c`$ and the ordinal of $`Y`$ is below that of $`X`$. The tuples of the layers below $`c`$ form one block at the bottom. Above it the order follows the countable ordinals, so its length is $`1 + \omega_1 = \omega_1`$. We define

```math
\Pi^2_0\text{-}\mathsf{CA}_0^+ = \Pi^2_0\text{-}\mathsf{CA}_0 + \lbrace \mathrm{Rec}(\lhd^c_{\omega_1}, \theta), \mathrm{Rec}(\lhd_{\mathrm{layer}}, \theta) : \theta \text{ is a } \Pi^2_0 \text{ formula} \rbrace .
```

Here $`c`$ is a parameter of the recursion. Moving one type lower, $`\Pi^2_0\text{-}\mathsf{CA}_0^+`$ corresponds to $`\mathsf{ACA}_0`$ with the arithmetic recursions of length $`\omega`$, which is equivalent to $`\mathsf{ACA}_0^+`$.

**Theorem (checked in Lean).**

```math
|\text{1-Y}| \le |T_{\lt\omega}| \le |\Pi^2_0\text{-}\mathsf{CA}_0^+| \le |\mathsf{ATR}^3_0| .
```

*Proof.*

1. Let $`T'`$ be a class with $`X \in T' \leftrightarrow \theta_{\mathrm{Top}}(T', X)`$ for every $`X`$ of a layer below $`c`$. Let the stage $`\theta(H, X)`$ be $`X \in T'`$ if the layer of $`X`$ is below $`c`$, and $`\theta^{\le c}_{\mathrm{Top}}(H, X)`$ otherwise. On the layer $`c`$, $`\theta_{\mathrm{Top}}`$ reads only the lower layers and the smaller ordinals of the layer $`c`$, and all of these lie below in $`\lhd^c_{\omega_1}`$. So $`\mathrm{Rec}(\lhd^c_{\omega_1}, \theta)`$ applies, and its solution solves the recursion of $`\theta^{\le c}_{\mathrm{Top}}`$ (`Plus.step`).
2. Start with $`c = 0`$, where no layer is below $`c`$, and apply step 1 $`L+1`$ times. This gives the recursion of $`\theta^{\le L}_{\mathrm{Top}}`$ for each numeral $`L`$ (`Plus.exists_topL`). The recursion of $`\mathrm{VC}`$ is an instance of $`\mathrm{Rec}(\lhd_{\mathrm{layer}}, \theta)`$. So every model of $`\Pi^2_0\text{-}\mathsf{CA}_0^+`$ is a model of $`T_{\lt\omega}`$ (`Plus.models_omega`, `Plus.ptoOmega_le_ptoPlus`).
3. The axioms of $`\Pi^2_0\text{-}\mathsf{CA}_0^+`$ are axioms of $`\mathsf{ATR}^3_0`$ (`Plus.ptoPlus_le_ptoATR`). $`\square`$

So the upper bound reaches the third-order analogue of $`\mathsf{ACA}_0^+`$. Whether the first two $`\le`$ are strict, and the value of $`|\Pi^2_0\text{-}\mathsf{CA}_0^+|`$, are not known.

## 8. Points not checked

| Point | Content |
|---|---|
| general form of Lemma B | The form that takes satisfaction classes is a sketch. The form used in section 5 (the case without satisfaction classes) was checked in Lean (`ClassRec.exists_fix`) |
| section 7 | Whether $`\lvert T_{\mathrm{1Y}}\rvert \lt \lvert\mathsf{ATR}^3_0\rvert`$ and $`\lvert\mathsf{ATR}^3_0\rvert \lt \lvert\Pi^2_1\text{-}\mathsf{CA}_0\rvert`$ hold is not checked. The values of $`\lvert T_{\mathrm{1Y}}\rvert`$ and $`\lvert\mathsf{ATR}^3_0\rvert`$ are not computed. Whether $`\lvert T_{\lt\omega}\rvert \lt \lvert T_{\mathrm{1Y}}\rvert`$ and $`\lvert T_{\lt\omega}\rvert \lt \lvert\Pi^2_0\text{-}\mathsf{CA}_0^+\rvert`$ hold, how $`\lvert\Pi^2_0\text{-}\mathsf{CA}_0^+\rvert`$ compares with $`\lvert T_{\mathrm{1Y}}\rvert`$, and the value of $`\lvert\Pi^2_0\text{-}\mathsf{CA}_0^+\rvert`$ are not checked |
