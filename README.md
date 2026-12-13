[Chinese (Simplified)](README-zh-hans.md) | [Chinese (Traditional)](README-zh-hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# Lower and upper bounds on the ordinal of the 1-Y sequence: $`|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2| \lt |\text{1-Y}| \lt |\Pi^2_1\text{-}\mathsf{CA}_0|`$

## Question

For the ordinal $`|\text{1-Y}|`$ of the 1-Y sequence (Y sequence), we determine the $`k`$ with $`|\Pi^2_k\text{-}\mathsf{CA}_0| \le |\text{1-Y}|`$,
by the same method as [hzyhhzy/proof-theoretic-ordinal-results](https://github.com/hzyhhzy/proof-theoretic-ordinal-results)
(measuring proof-theoretic ordinals via the number of rows of BMS).
We also determine an upper bound of the form $`|\text{1-Y}| \lt |\Pi^x_y\text{-}\mathsf{CA}_0|`$.

## Answer

$`k = 0`$.

```math
|\Pi^1_n\text{-}\mathsf{CA}_0| \le o\bigl((1,2,4,\ldots,2^{n+2})\bigr) < o((1,3)),\qquad |\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2| \le o((1,3)) < |\text{1-Y}| .
```

Here $`o(s)`$ is the ordinal of a standard 1-Y sequence $`s`$, and $`|\text{1-Y}|`$ is the order type of the set of all standard sequences under the lexicographic order.

The upper bound is $`x = 2`$, $`y = 1`$ (checked in Lean).

```math
|\text{1-Y}| < |\Pi^2_1\text{-}\mathsf{CA}_0| < |Z_3| .
```

So, if this sketch is correct, only $`k = 0`$ satisfies $`|\Pi^2_k\text{-}\mathsf{CA}_0| \le |\text{1-Y}|`$, and the ordinal of 1-Y lies between the proof-theoretic ordinals of $`\Pi^2_0\text{-}\mathsf{CA}_0`$ and $`\Pi^2_1\text{-}\mathsf{CA}_0`$. This interval is wide (one type lower, it corresponds to the interval between $`\mathsf{ACA}_0`$ and $`\Pi^1_1\text{-}\mathsf{CA}_0`$; in BMS, to all matrices with 2 rows). Details are in section 7 of [upper.md](upper.md).
If the user meant $`\Pi^1_k`$, then $`|\Pi^1_k\text{-}\mathsf{CA}_0| \lt  |\text{1-Y}|`$ holds for every $`k`$.

The upper bound also holds for two weaker theories (checked in Lean; section 7 of [upper.md](upper.md)):

```math
|\text{1-Y}| < |T_{\mathrm{1Y}}| \le |\mathsf{ATR}^3_0| \le |\Pi^2_1\text{-}\mathsf{CA}_0| .
```

Here $`\mathsf{ATR}^3_0`$ is third-order $`\mathsf{ATR}_0`$ ($`\Pi^2_0\text{-}\mathsf{CA}_0`$ plus transfinite recursion of $`\Pi^2_0`$ operators along class-well-founded relations), and $`T_{\mathrm{1Y}}`$ is $`\Pi^2_0\text{-}\mathsf{CA}_0`$ plus only the two recursions that the proof of the upper bound uses.

Bounding the layers of the top predicate by numerals gives a theory $`T_{\lt\omega}`$ with $`|\text{1-Y}| \le |T_{\lt\omega}| \le |T_{\mathrm{1Y}}|`$ (checked in Lean). Whether the first $`\le`$ is strict is not known. $`T_{\lt\omega}`$ is contained in a theory $`\Pi^2_0\text{-}\mathsf{CA}_0^+`$ that adds to $`\Pi^2_0\text{-}\mathsf{CA}_0`$ only recursions of length at most $`\omega_1`$, the third-order analogue of $`\mathsf{ACA}_0^+`$. So $`|\text{1-Y}| \le |\Pi^2_0\text{-}\mathsf{CA}_0^+| \le |\mathsf{ATR}^3_0|`$ (checked in Lean).

## Method

1. hzyhhzy proved in Lean that $`|\Pi^1_n\text{-}\mathsf{CA}_0| = \mathrm{rowLimit}(n+1)`$ (the order type of BMS of height at most $`n+1`$). Goucher proved in Lean that the ordinal of the whole BMS equals $`|Z_2|`$. Combining the two, hzyhhzy shows $`\sup_n |\Pi^1_n\text{-}\mathsf{CA}_0| = |Z_2|`$ in Lean.
2. This work defines the **staircase map** $`\mathrm{St}_h`$. It puts $`h-1`$ columns $`\pi_j = (j, j-1, \ldots, 1, 0, \ldots)`$ in front of a BMS matrix $`X`$ of height $`h`$ and adds $`(h-1, h-2, \ldots, 0)`$ to each column. The expansion $`X[N]`$ of $`X`$ is always reached by a path of BMS expansions from $`\mathrm{St}_h(X)`$.
3. Every matrix on that path is an image of Phyrion's encoding $`D`$ and corresponds to a one-layer 1-Y sequence. On one-layer sequences, 1-Y expansion coincides with 0-Y expansion. Phyrion proved $`D(E^0_N(s)) = D(s)[N]`$ in Lean. Hence BMS descents below $`\mathrm{seed}(h+1)`$ are transferred to 1-Y descents below $`(1,2,4,\ldots,2^{h+1}) = (1,3)[h+1]`$. Induction on the length of descents gives $`\mathrm{rowLimit}(h) \le o((1,2,4,\ldots,2^{h+1}))`$.
4. $`\Pi^2_0\text{-}\mathsf{CA}_0`$ is a conservative extension of $`Z_2`$ for $`\mathcal L_2`$ sentences (extend a model by the definable classes).

The upper bound is obtained by the following steps.

1. Phyrion proved the well-foundedness of 1-Y in ZFC (a paper proof). The strength is used only in the step that builds a sequence of countable ordinals $`\alpha_0 \lt \alpha_1 \lt \cdots`$ from a tower of truth predicates over $`L_{\omega_1}`$ and Skolem closures over it. The second half reads only the codes of that sequence.
2. This work takes a $`\Sigma^1_2`$ sentence $`\mathsf S`$ expressing the existence of this sequence, and sketches a proof that $`\mathsf{ATR}_0 + \mathsf S`$ proves the well-foundedness of 1-Y.
3. $`\Pi^2_1\text{-}\mathsf{CA}_0`$ proves third-order ATR (transfinite recursion over classes). Using the top predicate built with it and the first gap of the names (values of terms), it proves $`\mathsf S`$ without the axiom of choice.

The detailed definitions and proofs for the lower bound are in [lower.md](lower.md), and the sketch of the upper bound is in [upper.md](upper.md). The definition of $`\Pi^2_0\text{-}\mathsf{CA}_0`$ is in [pi20-ca0-definition.md](pi20-ca0-definition.md).

## What is proved

| Part | Status |
|---|---|
| $`\lvert\Pi^1_n\text{-}\mathsf{CA}_0\rvert = \mathrm{rowLimit}(n+1)`$, $`\sup = \lvert Z_2\rvert`$ | Lean proofs by hzyhhzy and Goucher |
| well-ordering of 1-Y, canonical reconstruction, $`F(D(s)) = s`$, $`D(E^0_N(s)) = D(s)[N]`$ | Lean proofs by Phyrion |
| one-layer lemma, staircase-map lemmas, seed identities, assembly, conservativity of $`\Pi^2_0`$ | paper proofs in this work + computer checks (not formalized in Lean) |
| upper bound $`\lvert\text{1-Y}\rvert \lt \lvert\Pi^2_1\text{-}\mathsf{CA}_0\rvert`$ | sketch in this work (upper.md); checked in Lean |
| $`\lvert\text{1-Y}\rvert \lt \lvert T_{\mathrm{1Y}}\rvert \le \lvert\mathsf{ATR}^3_0\rvert \le \lvert\Pi^2_1\text{-}\mathsf{CA}_0\rvert`$ | sketch in this work (upper.md, section 7); checked in Lean |
| $`\lvert\text{1-Y}\rvert \le \lvert T_{\lt\omega}\rvert \le \lvert T_{\mathrm{1Y}}\rvert`$ | sketch in this work (upper.md, section 7); checked in Lean |
| $`\lvert\text{1-Y}\rvert \le \lvert T_{\lt\omega}\rvert \le \lvert\Pi^2_0\text{-}\mathsf{CA}_0^+\rvert \le \lvert\mathsf{ATR}^3_0\rvert`$ | sketch in this work (upper.md, section 7); checked in Lean |

## Verification of the Lean proof of the upper bound

The main theorem in Lean is `OneYBounds.upperBound : UpperBound` ([lean/OneYBounds/Main.lean](lean/OneYBounds/Main.lean)). `UpperBound` is the proposition "for every proof `wo` that the lexicographic order on generated 1-Y sequences is a well-order, `oneYType wo < pto₃ 1`" ([lean/OneYBounds/Statement.lean](lean/OneYBounds/Statement.lean)). We checked it in the following three ways.

1. **Audit of the statement of the main theorem.** An agent other than the one that wrote the proof traced the definitions appearing in the statement down to Goucher's z2_eq_bm4 and Mathlib. The results are as follows.
   - `Presentation₃ k` is a pair of a formula for a computable order that quantifies only over numbers, and a derivation in `theory₃ k` of the least element principle for that order. It has the same form as Goucher's `Presentation`, field by field. `pto₃ k` is the supremum of these order types and has the same form as Goucher's `z2Ordinal`.
   - `UpperBound` is not vacuous. `wo` is a proof of a proposition, so `oneYType wo` does not depend on `wo`, and there is a witness `Por.generated_strictWellOrder`.
   - By soundness in the standard model (`fullModel₃_models`), the order of each presentation is actually well-founded. So `pto₃ 1` never exceeds its intended value.
   - The axioms of `theory₃ 1` agree with the definition in section 1.4 of [lower.md](lower.md). The body of the type-1 comprehension axiom is also allowed to be $`\Pi^2_1`$, but this follows from class comprehension, so restricting the body to $`\Pi^2_0`$ gives the same theory (a paper argument).
   - None of OneYBounds, 1y-wo-por and z2_eq_bm4 contains `sorry`, `axiom`, `opaque`, `native_decide` or the like. `#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound`.
   - The definition of 1-Y in 1y-wo-por agrees with Phyrion's [1Y-Well-Ordering-Lean](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean) (the only differences are renamed namespaces and modified proofs).
2. **comparator.** We checked it with [leanprover/comparator](https://github.com/leanprover/comparator) (for Lean v4.33.0-rc1, with the landrun sandbox).
   - The challenge file imports only `OneYBounds.Statement` and states `OneYBounds.upperBound : UpperBound` and `Por.generated_strictWellOrder` with `sorry`.
   - The solution side is `OneYBounds.Main`. The permitted axioms are `propext`, `Quot.sound` and `Classical.choice`.
   - The result was "Lean default kernel accepts the solution".
   - As controls, we also ran a challenge whose statement was changed to `pto₃ 0` (rejected because the statements did not match) and a configuration that does not permit `Classical.choice` (rejected for an axiom violation).
3. **Numerical comparison of expand.** We compiled `OneY.Numeric.expandValues` of 1y-wo-por into a Lean executable and compared it with `expand` of naruyoko's [YNySequence](https://naruyoko.github.io/YNySequence/) (Version 1 (+0.1.1)-a) (script.js run with Node.js).
   - The inputs were standard sequences obtained by expansion from seeds $`(1,m)`$. First we ran the following two sets with JS alone (171,000 cases in total, including duplicates).
     - the 1,689 standard sequences with values at most 40 and length at most 14 that are obtained by at most 9 expansions from the seeds $`(1,2), \dots, (1,8)`$, paired with $`N = 0,1,2,3`$: 6,756 cases
     - the 27,374 standard sequences with values at most 10 and length at most 12 that are obtained by at most 40 expansions from the seeds $`(1,2), \dots, (1,10)`$, paired with $`N = 0, \dots, 5`$: 164,244 cases
   - Using V8 coverage, we determined the parts of script.js that are executed at least once in these 171,000 cases. The following 549 cases execute all of those parts.
     - 540 cases of sequences with values at most 5
     - 7 cases chosen from sequences with values at most 8
     - $`(1,3,6,8,11)`$ with $`N = 0`$ and $`(1,3,7,15)`$ with $`N = 1`$
   - Result: the outputs of Lean and JS agreed in all 549 cases.
   - Running time (Intel Core i7-14700F, WSL2): for the 549 cases, Lean with the csimp replacement took 14 seconds and JS took 0.02 seconds.
   - Eight branches of `expand` were executed in none of the 171,000 cases. For 7 of them, the code shows that they are executed on no input (the reasons are given after the table below).
   - On the Lean side, the cases covered the successor case and all three ways of building a layer relative to the bad root's layer $`K`$: $`k \lt K`$, $`k = K`$ and $`k \gt K`$.
   - **Speeding up the computation.** `expandValues` represents the layers and the rows of the mountain as functions that do not store their values. Therefore the computation time roughly triples each time the number of layers (the maximum value of the sequence) increases by 1 ($`(1,2,4,8,9)`$ with $`N = 0`$ does not finish in 170 seconds).
     - For the comparison, we replaced `rows` and `layers` with versions `rowsFast` and `layersFast` that compute with a table of the columns $`0, \dots, c`$.
     - The replacement uses `@[csimp]`. This mechanism replaces only the compiled code, and the theorems `rows_eq_rowsFast` and `layers_eq_layersFast`, stating equality with the original definitions, are proved in Lean. No definitions or proofs were changed.
     - The replacement was made only in a working copy for this comparison and was not added to 1y-wo-por.
     - The output of the replaced version was byte-for-byte identical to the 547 cases (values at most 8) computed with the unreplaced version.

### Branches and case counts of the numerical comparison

For each branch of `expand` in script.js, we counted the cases that executed a statement inside that branch.

| Branch of script.js | Line | 549 compared cases |
|---|---:|---:|
| successor (the last entry has no parent) | 181 | 140 |
| limit (the last entry has a parent) | 183 | 409 |
| limit › yamakazi (the last entry of the diagonal is 1) | 193 | 409 |
| limit › funka (expand the diagonal recursively) | 203 | 16 |
| limit › passing on entries with a fixed parent (v notation) | 141 | 1 |
| making copies (N ≥ 1) | 227 | 307 |
| copies › ascending | 257 | 307 |
| ascending › Bb | 260 | 5 |
| ascending › Bb › bad root column | 263 | 5 |
| ascending › Bb › other columns | 265 | 2 |
| ⛔️ ascending › Bb › parent not found | 273 | 0 |
| ascending › Br replace | 281 | 307 |
| ascending › Br replace › bad root column in funka | 284 | 12 |
| ascending › Br replace › other columns | 286 | 307 |
| ascending › Br replace › parent not found | 294 | 158 |
| ascending › Br extend | 302 | 12 |
| ascending › Br extend › bad root column in funka | 305 | 12 |
| ⛔️ ascending › Br extend › other columns | 307 | 0 |
| ascending › Br extend › parent not found | 315 | 12 |
| ascending › Be | 324 | 259 |
| ⛔️ ascending › Be › bad root column in funka | 327 | 0 |
| ascending › Be › other columns | 329 | 259 |
| ascending › Be › parent not found | 337 | 259 |
| copies › not ascending | 348 | 2 |
| ⛔️ not ascending › warning for the bad root column | 347 | 0 |
| ⛔️ not ascending › add a new level | 349 | 0 |
| ⛔️ not ascending › bad root column | 355 | 0 |
| not ascending › other columns | 357 | 2 |
| not ascending › parent not found | 365 | 2 |
| in the ascending test, the corresponding position in the bad root's level is empty | 244 | 0 |
| reconstructing the sequence from the mountain › value already present | 385 | 545 |
| reconstructing the sequence from the mountain › computed from the upper left and the parent | 386 | 271 |
| ⛔️ exception "Mountain not complete" | 388 | 0 |

- A count is the number of cases that executed a statement inside the branch at least once. Executions inside recursive calls are also counted. The counts were measured with V8 coverage.
- A funka case also executes yamakazi while it expands the diagonal recursively. So the yamakazi count equals the limit count. In 393 of the 549 cases, the outermost call is a yamakazi.
- Bb, Br replace, Br extend and Be are names taken from the comments in script.js.
- The 8 branches with count 0 were executed in none of the 171,000 cases. The 7 of them marked ⛔️ are executed on no input, for the following reasons. This is an argument from reading script.js and is not machine-checked.
  - Br extend › other columns (line 307): only the bad root column enters Br extend, and the else inside it is entered only in yamakazi. In yamakazi, `cutHeight` and `badRootHeight` are equal, so the row range of Br extend is empty.
  - Be › bad root column in funka (line 327): in funka, `badRootHeight` is the top level of the bad root column, so for the bad root column the row range of Be is empty.
  - not ascending › warning for the bad root column (line 347), not ascending › bad root column (line 355): the bad root's level contains the bad root column, so for the bad root column the ascending test is true at the first step.
  - not ascending › add a new level (line 349): the row index is less than `seamHeight`, and `seamHeight` is at most the number of levels after the cut, so that level already exists.
  - Bb › parent not found (line 273): the parent of an entry being copied lies in the original column or in a column copied in the same round (in the previous round, for the bad root column). That column already has an entry at the same level.
  - exception "Mountain not complete" (line 388): above each level of a copied column, the next level is created. The top level of the copy of each column is copied from the top level of the original column, so it has no parent.
- The remaining branch, "in the ascending test, the corresponding position in the bad root's level is empty" (line 244), depends on a property of mountains: whether the columns between the bad root column and the cut column are always present in the bad root's level. This is not determined by the code alone, and we have not checked it.

The case split on the Lean side and its counts are as follows. Among all 409 limit cases, the cases whose outermost call is a yamakazi coincided with the cases where the bad root's layer in Lean is $`K = 0`$ (funka corresponds to $`K \ge 1`$).

| Case split in Lean | 549 compared cases |
|---|---:|
| successor (no bad root) | 140 |
| bad root layer $`K = 0`$ | 393 |
| bad root layer $`K \ge 1`$ (there are layers with $`k \lt K`$) | 16 |
| there are layers with $`k \gt K`$ | 409 |
| bad root row $`d = 0`$ | 402 |
| bad root row $`d \ge 1`$ | 7 |

## Computer checks

The checks run with Node.js alone. No external packages are used.

```sh
sh tools/run-all.sh                 # run all checks with the default ranges
node tools/check-simulation.js 1 3 8 3   # h=1..3, at most 8 columns, expansion argument at most 3
node tools/check-engine.js PATH/TO/engine.js 6 7 3   # comparison with Phyrion's y1/engine.js
```

| Script | Claim checked |
|---|---|
| `tools/check-engine.js` | agreement of this work's 1-Y implementation with [Phyrion's y1/engine.js](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/blob/main/y1/engine.js) |
| `tools/check-onelayer.js` | on one-layer sequences, 1-Y expansion = 0-Y expansion; being one-layer is preserved by expansion |
| `tools/check-onelayer-desc.js` | the same claims on descendants of $`(1,2,\ldots,2^m)`$ |
| `tools/check-seeds.js` | $`(1,3)[m] = (1,2,\ldots,2^m)`$, $`D(1,2,\ldots,2^m) = R_m`$, $`R_{h+1}[m] = \mathrm{St}_h(\mathrm{seed}(h+1)[m+1])`$ |
| `tools/check-stair-any.js` | staircase-map lemmas (on arbitrary matrices) |
| `tools/check-simulation.js` | for each generated matrix $`X`$, the path from $`\mathrm{St}_h(X)`$ to $`\mathrm{St}_h(X[N])`$, and the transport of each of its steps to 1-Y |

The results are in `results/`. All of them have 0 failures. The ranges are in [section 6 of lower.md](lower.md#6-computer-checks).

## Files

- `lower.md`: definitions, theorems and proofs for the lower bound, and the ranges of the checks
- `upper.md`: sketch of the proof of the upper bound
- `docs/plan.md`: plan for formalizing the upper bound in Lean
- `docs/task.md`: progress tree
- `map.html`: a diagram of the definition dates and strengths from PrSS to WBM. The published version is at [koteitan.github.io/1y-bounds/map.html?lang=en](https://koteitan.github.io/1y-bounds/map.html?lang=en)
- `tools/bms.js`: BM4 (an implementation following Goucher's reference definition)
- `tools/oney.js`: 1-Y sequences (an independent implementation of Phyrion's definition)
- `tools/zeroy.js`: the 0-Y encoding $`D`$ and decoding $`F`$
- `tools/staircase.js`: the staircase map $`\mathrm{St}_h`$ and $`R_m`$
- `tools/check-*.js`: checks
- `results/`: outputs of the checks

## References

- hzyhhzy, *proof-theoretic-ordinal-results*: <https://github.com/hzyhhzy/proof-theoretic-ordinal-results>
- A. P. Goucher, *z2_eq_bm4*: <https://github.com/apgoucher/z2_eq_bm4>
- Phyrion, *1Y-Well-Ordering-Lean* (definition of 1-Y, Lean proof of the well-ordering, isomorphism between 0-Y and BMS): <https://github.com/Phyrion1343/1Y-Well-Ordering-Lean>
- Phyrion, proof of the well-foundedness of 1-Y in ZFC: <https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/blob/main/research/1y-zfc-well-ordering-proof.md>
- koteitan, *1y-wo-por* (explanation of the definition of 1-Y mountains): <https://github.com/koteitan/1y-wo-por>
- R. Hunter: <https://arxiv.org/abs/2307.04606>
- MathOverflow 518288: <https://mathoverflow.net/q/518288>
