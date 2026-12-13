[← Back](../README.md) | [Chinese (Simplified)](task-zh-hans.md) | [Chinese (Traditional)](task-zh-hant.md) | [English](task.md) | [Japanese](task-ja.md) | [Korean](task-ko.md)

# Progress

- 🚨 1 $`|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2| \lt |\text{1-Y}| \lt |\Pi^2_1\text{-}\mathsf{CA}_0|`$
  - 🚨 1-1 lower bound $`|Z_2| \lt |\text{1-Y}|`$
    - ✅️ 1-1-1 known theorems used for the lower bound
      <details><summary>8 child rows, all ✅️</summary>

      - ✅️ 1-1-1-1 $`(G, \lt_{\mathrm{lex}})`$ is a well-order
      - ✅️ 1-1-1-2 on $`G`$, $`\lt_{\mathrm{lex}}`$ and $`\prec^+`$ coincide
      - ✅️ 1-1-1-3 if $`s \ne \emptyset`$, then $`E_N(s) \lt_{\mathrm{lex}} s`$
      - ✅️ 1-1-1-4 canonical reconstruction of the mountain of $`E_N(s)`$
      - ✅️ 1-1-1-5 $`F(D(s)) = s`$
      - ✅️ 1-1-1-6 $`D(E^0_N(s)) = D(s)[N]`$
      - ✅️ 1-1-1-7 $`|\Pi^1_n\text{-}\mathsf{CA}_0| = \mathrm{rowLimit}(n+1)`$
      - ✅️ 1-1-1-8 $`\sup_n |\Pi^1_n\text{-}\mathsf{CA}_0| = |Z_2|`$

      </details>
    - 🚨 1-1-2 Theorem A $`\mathrm{rowLimit}(h) \le o(q_{h+1})`$
      - 🚨 1-1-2-1 Lemma 3.1 on one-layer sequences, 1-Y expansion and 0-Y expansion coincide
      - 🚨 1-1-2-2 Lemma 3.2 chains of prefix columns
      - 🚨 1-1-2-3 Lemma 3.3 chains under the staircase map
      - 🚨 1-1-2-4 Lemma 3.4 descent paths
      - 🚨 1-1-2-5 Proposition 3.5 $`\mathrm{St}_h(X[N])`$ is obtained from $`\mathrm{St}_h(X)`$ by one or more expansions
      - 🚨 1-1-2-6 Lemma 3.6 seed identities
      - 🚨 1-1-2-7 Lemma 3.7 $`F`$ maps paths of BMS expansions to paths of 1-Y expansions
    - 🚨 1-1-3 $`o(q_{n+2}) \lt o((1,3)) \lt |\text{1-Y}|`$
  - 🚨 1-2 Theorem B $`|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2|`$
    - 🚨 1-2-1 $`|Z_2| \le |\Pi^2_0\text{-}\mathsf{CA}_0|`$
    - 🚨 1-2-2 $`\Pi^2_0\text{-}\mathsf{CA}_0`$ is a conservative extension of $`Z_2`$ for $`\mathcal L_2`$ sentences
  - ✅️ 1-3 upper bound $`|\text{1-Y}| \lt |\Pi^2_1\text{-}\mathsf{CA}_0|`$
    <details><summary>4 child rows, all ✅️</summary>

    - ✅️ 1-3-1 if the order type of a presentation is larger than $`|\text{1-Y}|`$, then $`|\text{1-Y}| \lt |\Pi^2_k\text{-}\mathsf{CA}_0|`$
      <details><summary>2 child rows, all ✅️</summary>

      - ✅️ 1-3-1-1 the axioms of $`\Pi^2_k\text{-}\mathsf{CA}_0`$ hold in the standard model
      - ✅️ 1-3-1-2 a presented order is well-founded

      </details>
    - ✅️ 1-3-2 $`P`$ is a recursive linear order expressed by an arithmetical formula
      <details><summary>4 child rows, all ✅️</summary>

      - ✅️ 1-3-2-1 formulas written in the internal language are read according to their meaning in every model
      - ✅️ 1-3-2-2 the code of an accepted certificate satisfies the checker formula in the standard model
      - ✅️ 1-3-2-3 $`P`$ is a linear order
      - ✅️ 1-3-2-4 $`P`$ is recursive

      </details>
    - ✅️ 1-3-3 $`\mathrm{otp}(P) \gt |\text{1-Y}|`$
      <details><summary>4 child rows, all ✅️</summary>

      - ✅️ 1-3-3-1 in $`G`$, if $`t \lt_{\mathrm{lex}} s`$, then $`t \le_{\mathrm{lex}} s[N]`$ for some $`N`$
        <details><summary>2 child rows, all ✅️</summary>

        - ✅️ 1-3-3-1-1 the one-step relation of 1-Y expansion is well-founded
        - ✅️ 1-3-3-1-2 on $`G`$, $`\lt_{\mathrm{lex}}`$ and $`\prec^+`$ coincide

        </details>
      - ✅️ 1-3-3-2 a well-order in which every node has a child node below it for each expansion has order type larger than $`|\text{1-Y}|`$
      - ✅️ 1-3-3-3 every step has an accepted certificate
        <details><summary>2 child rows, all ✅️</summary>

        - ✅️ 1-3-3-3-1 in the free frame, the last label decreases under expansion
          <details><summary>1 child row, all ✅️</summary>

          - ✅️ 1-3-3-3-1-1 the last label decreases under expansion, by the four assumptions

          </details>
        - ✅️ 1-3-3-3-2 facts derivable in the free frame can be written as certificates

        </details>
      - ✅️ 1-3-3-4 in $`P`$, child nodes are smaller than their parent nodes

      </details>
    - ✅️ 1-3-4 $`\Pi^2_1\text{-}\mathsf{CA}_0 \vdash \mathrm{WO}(P)`$
      <details><summary>5 child rows, all ✅️</summary>

      - ✅️ 1-3-4-1 the completeness theorem holds for the language of third-order arithmetic
      - ✅️ 1-3-4-2 the structure obtained from a model of $`\Pi^2_1\text{-}\mathsf{CA}_0`$ by removing the classes is a model of $`Z_2`$
        <details><summary>1 child row, all ✅️</summary>

        - ✅️ 1-3-4-2-1 translating a second-order formula into the third-order language does not change its truth value

        </details>
      - ✅️ 1-3-4-3 Lemma A' $`\mathrm{WO}(P)`$ in every model of $`Z_2 + \mathsf S`$
        <details><summary>2 child rows, all ✅️</summary>

        - ✅️ 1-3-4-3-1 inside the model, an accepted certificate takes a representation to a representation with a smaller last label
        - ✅️ 1-3-4-3-2 if $`P`$ has a subset without a least element, there is a set of labels without a $`\prec`$-least element

        </details>
      - ✅️ 1-3-4-4 Lemma C' $`\mathsf S`$ in every model of $`\Pi^2_1\text{-}\mathsf{CA}_0`$
        <details><summary>9 child rows, all ✅️</summary>

        - ✅️ 1-3-4-4-1 $`R`$ is defined on codes of well-orders by transfinite recursion
        - ✅️ 1-3-4-4-2 $`R`$ satisfies $`R \Rightarrow \prec`$ and weakening
        - ✅️ 1-3-4-4-3 $`R`$ satisfies finite reflection
        - ✅️ 1-3-4-4-4 $`R`$ does not depend on the choice of WO code
        - ✅️ 1-3-4-4-5 Lemma D an increasing sequence of good points for the top $`\beta`$ is a chain
        - ✅️ 1-3-4-4-6 Lemma E a top for which witnesses can be found below $`\nu`$ can be replaced by $`\nu`$
        - ✅️ 1-3-4-4-7 the top predicate $`\mathrm{Top}`$ exists
          <details><summary>1 child row, all ✅️</summary>

          - ✅️ 1-3-4-4-7-1 Lemma B third-order transfinite recursion can be carried out in $`\Pi^2_1\text{-}\mathsf{CA}_0`$

          </details>
        - ✅️ 1-3-4-4-8 there is a least countable ordinal $`\nu_0`$ without a name
        - ✅️ 1-3-4-4-9 for some top $`\beta`$, the good points are unbounded below $`\nu_0`$

        </details>
      - ✅️ 1-3-4-5 translation does not change the truth value of the least element principle sentence

      </details>

    </details>
- 🚨 2 verification of the Lean proof of the upper bound
  - ✅️ 2-1 the statement of the main theorem `UpperBound` expresses $`|\text{1-Y}| \lt |\Pi^2_1\text{-}\mathsf{CA}_0|`$
  - ✅️ 2-2 comparator accepts the proof of the main theorem `UpperBound`
  - 🚨 2-3 every reachable branch of script.js has an input on which the expansions of Lean and YNySequence agree
    - ✅️ 2-3-1 on the 26 branches passed by the 549 cases, the expansions of Lean and YNySequence agree
    - ✅️ 2-3-2 the 7 branches marked ⛔️ are executed on no input
    - 🚨 2-3-3 the branch in which, in the ascending test, the corresponding position in the bad root's level is empty is executed on no input
- ✅️ 3 $`|\text{1-Y}| \lt |T_{\mathrm{1Y}}| \le |\mathsf{ATR}^3_0| \le |\Pi^2_1\text{-}\mathsf{CA}_0|`$
  <details><summary>3 child rows, all ✅️</summary>

  - ✅️ 3-1 Lemma C' $`\mathsf S`$ in every model of $`T_{\mathrm{1Y}}`$
  - ✅️ 3-2 the axioms of $`T_{\mathrm{1Y}}`$ are axioms of $`\mathsf{ATR}^3_0`$
  - ✅️ 3-3 every model of $`\Pi^2_1\text{-}\mathsf{CA}_0`$ is a model of $`\mathsf{ATR}^3_0`$

  </details>

- ✅️ 4 $`|\text{1-Y}| \le |T_{\lt\omega}| \le |T_{\mathrm{1Y}}|`$
  <details><summary>4 child rows, all ✅️</summary>

  - ✅️ 4-1 Lemma A' $`\mathrm{WO}(P_L)`$ in every model of $`Z_2 + \mathsf S_L`$
  - ✅️ 4-2 Lemma C' $`\mathsf S_L`$ in every model of $`T_{\lt\omega}`$
  - ✅️ 4-3 the rank of the seed $`(1, m+1)`$ in 1-Y is less than $`\mathrm{otp}(P_{L(m)})`$
  - ✅️ 4-4 every model of $`T_{\mathrm{1Y}}`$ is a model of $`T_{\lt\omega}`$

  </details>

- ✅️ 5 $`|\text{1-Y}| \le |T_{\lt\omega}| \le |\Pi^2_0\text{-}\mathsf{CA}_0^+| \le |\mathsf{ATR}^3_0|`$
  <details><summary>4 child rows, all ✅️</summary>

  - ✅️ 5-1 the recursion of $`\mathrm{VC}`$ runs along the order $`\lhd_{\mathrm{layer}}`$ of length $`\omega`$
  - ✅️ 5-2 the recursion of $`\theta^{\le L}_{\mathrm{Top}}`$ in every model of $`\Pi^2_0\text{-}\mathsf{CA}_0^+`$
  - ✅️ 5-3 every model of $`\Pi^2_0\text{-}\mathsf{CA}_0^+`$ is a model of $`T_{\lt\omega}`$
  - ✅️ 5-4 the axioms of $`\Pi^2_0\text{-}\mathsf{CA}_0^+`$ are axioms of $`\mathsf{ATR}^3_0`$

  </details>

## Rules

- Write one proposition per row.
- Proved: ✅️; unproved: 🚨; in progress: 🚨🤖.
- Proved means proved in Lean without `sorry`. This includes proofs in the repositories this one depends on.
- In the rows of tree 2, ✅️ means that the verification is done. The methods and results of the verification are in the section "Verification of the Lean proof of the upper bound" of the README.
- When all children of a proposition are ✅️, collapse its children. If the parent itself still has work, the parent stays 🚨.
- Annotations or notes in parentheses, other than concise proposition names, are forbidden. Do not use this file as a notepad. The top priority is that the user can check progress at a glance.
