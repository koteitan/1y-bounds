[← Back](README.md) | [Chinese (Simplified)](pi20-ca0-definition-zh-hans.md) | [Chinese (Traditional)](pi20-ca0-definition-zh-hant.md) | [English](pi20-ca0-definition.md) | [Japanese](pi20-ca0-definition-ja.md) | [Korean](pi20-ca0-definition-ko.md)

# The definition of $`\Pi^2_0\text{-}\mathsf{CA}_0`$

This document defines the theory of third-order arithmetic $`\Pi^2_0\text{-}\mathsf{CA}_0`$ used in this repository.
It is the theory $`\Pi^2_k\text{-}\mathsf{CA}_0`$ of [section 1.4 of lower.md](lower.md#14-theories-and-proof-theoretic-ordinals) with $`k = 0`$.
In Lean it is `theory₃ 0` ([lean/OneYBounds/Theory3.lean](lean/OneYBounds/Theory3.lean)).

## 1. Language

$`\mathcal L_3`$ is the language with the following three sorts of variables.

| Sort | Variables |
|---|---|
| numbers | $`\xi, \eta`$ |
| sets (type 1) | $`V, W, Y`$ |
| classes (type 2) | $`\mathcal X, \mathcal Y`$ |

- The function symbols are $`0`$, $`S`$, $`+`$ and $`\cdot`$. All of them are functions from numbers to numbers.
- There are two relation symbols: $`\xi \in V`$ (a number belongs to a set) and $`Y \in \mathcal X`$ (a set belongs to a class).
- There is an equality for each of the three sorts.

## 2. $`\Pi^2_0`$ formulas

A formula $`\varphi`$ of $`\mathcal L_3`$ is $`\Pi^2_0`$ if it satisfies both of the following.

- $`\varphi`$ contains no class quantifier $`\forall \mathcal X`$, $`\exists \mathcal X`$.
- $`\varphi`$ contains no equality between classes $`\mathcal X = \mathcal Y`$.

Number and set quantifiers, equality between numbers and between sets, and both relation symbols may be used freely.
So a class occurs only as a free variable, on the right of $`Y \in \mathcal X`$.

## 3. Axioms

The axioms of $`\Pi^2_0\text{-}\mathsf{CA}_0`$ are (A1)–(A10) below and the comprehension schemes (C1) and (C2).

Basic arithmetic:

```math
\begin{aligned}
&\text{(A1)} && \forall \xi\, (S\xi \ne 0) \cr
&\text{(A2)} && \forall \xi\, \forall \eta\, (S\xi = S\eta \to \xi = \eta) \cr
&\text{(A3)} && \forall \xi\, (\xi = 0 \lor \exists \eta\, (\xi = S\eta)) \cr
&\text{(A4)} && \forall \xi\, (\xi + 0 = \xi) \cr
&\text{(A5)} && \forall \xi\, \forall \eta\, (\xi + S\eta = S(\xi + \eta)) \cr
&\text{(A6)} && \forall \xi\, (\xi \cdot 0 = 0) \cr
&\text{(A7)} && \forall \xi\, \forall \eta\, (\xi \cdot S\eta = \xi \cdot \eta + \xi)
\end{aligned}
```

Extensionality for sets and for classes:

```math
\begin{aligned}
&\text{(A8)} && \forall V\, \forall W\, \bigl(\forall \xi\, (\xi \in V \leftrightarrow \xi \in W) \to V = W\bigr) \cr
&\text{(A9)} && \forall \mathcal X\, \forall \mathcal Y\, \bigl(\forall Y\, (Y \in \mathcal X \leftrightarrow Y \in \mathcal Y) \to \mathcal X = \mathcal Y\bigr)
\end{aligned}
```

Induction in set form:

```math
\text{(A10)} \quad \forall V\, \bigl(0 \in V \land \forall \xi\, (\xi \in V \to S\xi \in V) \to \forall \xi\, (\xi \in V)\bigr)
```

Comprehension: let $`\varphi`$ be a $`\Pi^2_0`$ formula.

```math
\begin{aligned}
&\text{(C1)} && \exists V\, \forall \xi\, (\xi \in V \leftrightarrow \varphi) \cr
&\text{(C2)} && \exists \mathcal X\, \forall Y\, (Y \in \mathcal X \leftrightarrow \varphi)
\end{aligned}
```

- In (C1), $`\varphi`$ does not contain $`V`$. In (C2), $`\varphi`$ does not contain $`\mathcal X`$.
- $`\varphi`$ may contain parameters (free variables of the sorts number, set and class). The axiom is the sentence obtained by quantifying all parameters universally.

## 4. Remarks

- The formula $`\varphi`$ in (C1) may contain set quantifiers freely, so (C1) contains every comprehension axiom of $`Z_2`$. The formula $`\varphi`$ in (C1) may also contain class parameters.
- For general $`k`$, a $`\Pi^2_k`$ formula is a prenex formula: at most $`k`$ alternating blocks of class quantifiers starting with $`\forall`$, followed by a $`\Pi^2_0`$ formula. $`\Pi^2_k\text{-}\mathsf{CA}_0`$ is obtained by allowing $`\Pi^2_k`$ formulas as $`\varphi`$ in (C1) and (C2).
- Section 1.4 of lower.md says only "a formula without type-2 quantifiers" and does not mention equality between classes. This document excludes that equality, as the Lean definition does. By (A9), $`\mathcal X = \mathcal Y`$ is equivalent to $`\forall Y\, (Y \in \mathcal X \leftrightarrow Y \in \mathcal Y)`$, which is a $`\Pi^2_0`$ formula. So allowing the equality does not change the theory.
- The proof-theoretic ordinal $`|T|`$ of a theory $`T`$ is defined as by Goucher and hzyhhzy ([section 1.4 of lower.md](lower.md#14-theories-and-proof-theoretic-ordinals)).
- This repository shows $`|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2|`$ as Theorem B ([section 4 of lower.md](lower.md#4-proof-of-theorem-b)). This is a paper proof. Lean defines `theory₃ 0`, but no theorem uses it. The upper bound proved in Lean is a statement about `theory₃ 1` ($`\Pi^2_1\text{-}\mathsf{CA}_0`$).

## 5. Correspondence with Lean

| This document | Lean ([Theory3.lean](lean/OneYBounds/Theory3.lean)) |
|---|---|
| $`\mathcal L_3`$ | `sig₃` |
| (A1)–(A7) | `axSuccNeZero`, `axSuccInj`, `axZeroOrSucc`, `axAddZero`, `axAddSucc`, `axMulZero`, `axMulSucc` |
| (A8), (A9) | `axExtSet`, `axExtCls` |
| (A10) | `axInduction` |
| (C1), (C2) | `theory₃.setComprehension`, `theory₃.classComprehension` |
| $`\Pi^2_0`$ formulas | `Pi2 true 0`, `ClassFree` |
| $`\Pi^2_0\text{-}\mathsf{CA}_0`$ | `theory₃ 0` |

`Pi2 true 0 φ` is equivalent to `ClassFree φ`, because `matrix` is the only rule of `Pi2` that builds a formula with index 0. This equivalence was checked in Lean (`Pi2 true 0 φ ↔ ClassFree φ`, proved by `cases`).
