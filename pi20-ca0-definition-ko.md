[← Back](README-ko.md) | [Chinese (Simplified)](pi20-ca0-definition-zh-hans.md) | [Chinese (Traditional)](pi20-ca0-definition-zh-hant.md) | [English](pi20-ca0-definition.md) | [Japanese](pi20-ca0-definition-ja.md) | [Korean](pi20-ca0-definition-ko.md)

# $`\Pi^2_0\text{-}\mathsf{CA}_0`$의 정의

이 문서는 본 저장소에서 쓰는 3계 산술의 이론 $`\Pi^2_0\text{-}\mathsf{CA}_0`$의 정의이다.
이것은 [lower.md의 1.4절](lower-ko.md#14-이론과-증명론적-순서수)의 $`\Pi^2_k\text{-}\mathsf{CA}_0`$에서 $`k = 0`$으로 한 것이다.
Lean에서는 `theory₃ 0` ([lean/OneYBounds/Theory3.lean](lean/OneYBounds/Theory3.lean))이다.

## 1. 언어

$`\mathcal L_3`$는 다음 세 종류의 변수를 가지는 언어이다.

| 종류 | 변수 |
|---|---|
| 수 | $`\xi, \eta`$ |
| 집합 (유형 1) | $`V, W, Y`$ |
| 클래스 (유형 2) | $`\mathcal X, \mathcal Y`$ |

- 함수 기호는 $`0`$, $`S`$, $`+`$, $`\cdot`$이다. 모두 수에서 수로의 함수이다.
- 관계 기호는 수가 집합에 속하는 $`\xi \in V`$와 집합이 클래스에 속하는 $`Y \in \mathcal X`$의 두 가지이다.
- 등호는 수·집합·클래스 각각에 있다.

## 2. $`\Pi^2_0`$ 논리식

$`\mathcal L_3`$의 논리식 $`\varphi`$가 $`\Pi^2_0`$라는 것은 다음 두 가지를 만족하는 것이다.

- $`\varphi`$는 클래스의 양화사 $`\forall \mathcal X`$, $`\exists \mathcal X`$를 포함하지 않는다.
- $`\varphi`$는 클래스끼리의 등호 $`\mathcal X = \mathcal Y`$를 포함하지 않는다.

수와 집합의 양화사, 수와 집합의 등호, 두 관계 기호는 자유롭게 쓸 수 있다.
따라서 클래스는 자유 변수로서 $`Y \in \mathcal X`$의 우변에만 나타난다.

## 3. 공리

$`\Pi^2_0\text{-}\mathsf{CA}_0`$의 공리는 다음 (A1)–(A10)과 내포 공리 도식 (C1), (C2)이다.

기본 산술:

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

집합과 클래스의 외연성:

```math
\begin{aligned}
&\text{(A8)} && \forall V\, \forall W\, \bigl(\forall \xi\, (\xi \in V \leftrightarrow \xi \in W) \to V = W\bigr) \cr
&\text{(A9)} && \forall \mathcal X\, \forall \mathcal Y\, \bigl(\forall Y\, (Y \in \mathcal X \leftrightarrow Y \in \mathcal Y) \to \mathcal X = \mathcal Y\bigr)
\end{aligned}
```

집합 형태의 귀납법:

```math
\text{(A10)} \quad \forall V\, \bigl(0 \in V \land \forall \xi\, (\xi \in V \to S\xi \in V) \to \forall \xi\, (\xi \in V)\bigr)
```

내포 공리: $`\varphi`$를 $`\Pi^2_0`$ 논리식으로 한다.

```math
\begin{aligned}
&\text{(C1)} && \exists V\, \forall \xi\, (\xi \in V \leftrightarrow \varphi) \cr
&\text{(C2)} && \exists \mathcal X\, \forall Y\, (Y \in \mathcal X \leftrightarrow \varphi)
\end{aligned}
```

- (C1)에서는 $`\varphi`$가 $`V`$를 포함하지 않는다. (C2)에서는 $`\varphi`$가 $`\mathcal X`$를 포함하지 않는다.
- $`\varphi`$는 매개변수 (수·집합·클래스의 자유 변수)를 포함해도 된다. 공리는 매개변수를 모두 전칭 양화로 닫은 문장이다.

## 4. 주의

- (C1)의 $`\varphi`$는 집합의 양화사를 자유롭게 포함하므로, (C1)은 $`Z_2`$의 내포 공리를 모두 포함한다. 또한 (C1)의 $`\varphi`$는 클래스의 매개변수를 포함해도 된다.
- 일반적인 $`k`$의 $`\Pi^2_k`$ 논리식은 클래스의 양화사 블록을 $`\forall`$부터 시작하여 $`k`$개까지 교대시키며 늘어놓고, 그 뒤에 $`\Pi^2_0`$ 논리식을 이은 관두형이다. $`\Pi^2_k\text{-}\mathsf{CA}_0`$는 (C1), (C2)의 $`\varphi`$를 $`\Pi^2_k`$ 논리식으로 넓힌 것이다.
- lower.md의 1.4절은 “유형 2의 양화사를 포함하지 않는 논리식”이라고만 쓰고, 클래스끼리의 등호는 언급하지 않는다. 본 문서는 Lean의 정의에 맞추어 등호를 제외했다. (A9)에 의해 $`\mathcal X = \mathcal Y`$는 $`\forall Y\, (Y \in \mathcal X \leftrightarrow Y \in \mathcal Y)`$와 동치이며, 이것은 $`\Pi^2_0`$ 논리식이다. 따라서 등호를 허용해도 이론은 변하지 않는다.
- 이론 $`T`$의 증명론적 순서수 $`|T|`$는 Goucher와 hzyhhzy의 정의에 따른다 ([lower.md의 1.4절](lower-ko.md#14-이론과-증명론적-순서수)).
- 본 저장소는 정리 B로서 $`|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2|`$를 보인다 ([lower.md의 4절](lower-ko.md#4-정리-b의-증명)). 이것은 종이 위의 증명이다. Lean에서는 `theory₃ 0`을 정의하고 있지만, 이것을 쓰는 정리는 없다. Lean으로 증명한 상계는 `theory₃ 1` ($`\Pi^2_1\text{-}\mathsf{CA}_0`$)에 대한 주장이다.

## 5. Lean과의 대응

| 본 문서 | Lean ([Theory3.lean](lean/OneYBounds/Theory3.lean)) |
|---|---|
| $`\mathcal L_3`$ | `sig₃` |
| (A1)–(A7) | `axSuccNeZero`, `axSuccInj`, `axZeroOrSucc`, `axAddZero`, `axAddSucc`, `axMulZero`, `axMulSucc` |
| (A8), (A9) | `axExtSet`, `axExtCls` |
| (A10) | `axInduction` |
| (C1), (C2) | `theory₃.setComprehension`, `theory₃.classComprehension` |
| $`\Pi^2_0`$ 논리식 | `Pi2 true 0`, `ClassFree` |
| $`\Pi^2_0\text{-}\mathsf{CA}_0`$ | `theory₃ 0` |

`Pi2 true 0 φ`는 `ClassFree φ`와 동치이다. `Pi2`의 규칙 중 첨자 0의 식을 만드는 것은 `matrix`뿐이기 때문이다. 이 동치는 Lean으로 확인했다 (`Pi2 true 0 φ ↔ ClassFree φ`, `cases`에 의한 증명).
