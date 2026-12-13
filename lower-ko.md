[← Back](README-ko.md) | [Chinese (Simplified)](lower-zh-hans.md) | [Chinese (Traditional)](lower-zh-hant.md) | [English](lower.md) | [Japanese](lower-ja.md) | [Korean](lower-ko.md)

# 1-Y 수열의 순서수와 $`\Pi^2_k\text{-}\mathsf{CA}_0`$ — 증명

이 문서는 [README](README-ko.md)의 주장의 증명이다.
[hzyhhzy의 결과](https://github.com/hzyhhzy/proof-theoretic-ordinal-results)는
$`\Pi^1_n\text{-}\mathsf{CA}_0`$의 증명론적 순서수를 BMS (Bashicu matrix system, BM4)의 행 수로 나타냈다.
본고는 BMS를 1-Y 수열에 매장하여, 그 결과와 $`|Z_2|`$가 BMS의 순서수와 같다는 Goucher의 결과를 1-Y 수열로 옮긴다.

## 0. 결론

$`q_m = (1,2,4,\ldots,2^m)`$으로 쓴다. $`o(s)`$는 1-Y 수열 $`s`$의 순서수 (1.2절)이다.

- **정리 A.** 각 $`h \ge 1`$에 대하여 $`\mathrm{rowLimit}(h) \le o(q_{h+1})`$.
- **따름정리.** 각 $`n`$에 대하여 $`|\Pi^1_n\text{-}\mathsf{CA}_0| \le o(q_{n+2}) \lt  o((1,3))`$. 또한 $`|Z_2| \le o((1,3)) \lt  |\text{1-Y}|`$.
- 사용자로부터의 정보에 따르면 등호 $`o((1,3)) = |Z_2|`$도 증명되어 있다. 본고는 이 등호를 사용하지 않는다.
- **정리 B.** $`|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2|`$.
- **답.** $`k = 0`$에서 $`|\Pi^2_k\text{-}\mathsf{CA}_0| \le |\text{1-Y}|`$가 성립한다. 실제로는 $`|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2| \lt  |\text{1-Y}|`$이다.
- **상계 (개략).** $`|\text{1-Y}| \lt |\Pi^2_1\text{-}\mathsf{CA}_0|`$. 증명의 개략은 [upper.md](upper-ko.md)에 있다. 이것이 옳다면 $`|\Pi^2_k\text{-}\mathsf{CA}_0| \le |\text{1-Y}|`$를 만족하는 것은 $`k = 0`$뿐이다 (5절).

각 주장의 근거는 다음과 같다.

| 주장 | 근거 |
|---|---|
| $`\lvert\Pi^1_n\text{-}\mathsf{CA}_0\rvert = \mathrm{rowLimit}(n+1)`$ | hzyhhzy의 Lean 증명 `BMSBounds.pto_eq_rowLimit` |
| $`\sup_n \lvert\Pi^1_n\text{-}\mathsf{CA}_0\rvert = \lvert Z_2\rvert`$ (BMS의 순서수) | hzyhhzy의 `iSup_pto_eq_bms`, Goucher의 `Z2BM4.z2_eq_bm4` (Lean) |
| 1-Y 전개의 정초성, $`(G, \lt _{\mathrm{lex}})`$가 정렬, 보조정리 2.2, 9.1, 명제 9.3 | Phyrion의 Lean 증명 |
| $`F(D(s)) = s`$, $`D(E^0_N(s)) = D(s)[N]`$ | Phyrion의 Lean 증명 `decode_encode`, `encode_expandY` |
| 보조정리 3.1 (one-layer의 1-Y = 0-Y) | 본고의 종이 위의 증명 + 컴퓨터 검사 |
| 보조정리 3.2–3.4, 명제 3.5 (계단 사상) | 본고의 종이 위의 증명 + 컴퓨터 검사 |
| 보조정리 3.6 (씨앗 등식), 보조정리 3.7 (이송) | 본고의 종이 위의 증명 + 컴퓨터 검사 |
| 정리 A와 따름정리의 조립 | 본고의 종이 위의 증명 |
| 정리 B | 본고의 종이 위의 증명 (표준적인 모델론의 논의) |
| 상계 $`\lvert\text{1-Y}\rvert \lt \lvert\Pi^2_1\text{-}\mathsf{CA}_0\rvert`$ | 본고의 개략 ([upper.md](upper-ko.md)). Lean으로 검사 완료 |

본고의 부분은 Lean으로 형식화하지 않았다. 컴퓨터 검사의 범위는 6절에 있다.

## 1. 정의와 기존 결과

### 1.1 BMS

Goucher의 참조 정의 (`YesMetaZFC.BMS.expand`, [z2_eq_bm4](https://github.com/apgoucher/z2_eq_bm4/tree/fd800eccc0d345f9d23dddbe86781d92c0de86b0)의 `Z2BM4/Source/Foundation/BMS/Reference.lean`)를 따른다.

행렬 $`M`$은 열의 유한열 $`(M_0, \ldots, M_x)`$이다. 각 열은 $`\mathbb N^h`$의 원소이며, $`M_i[r]`$는 그 제 $`r`$ 행 ($`0 \le r \lt  h`$)이다. 아래쪽 끝의 전부 0인 행은 무시한다. 행렬을 영행으로 보충해도 부모·전개는 변하지 않는다 (전부 0인 행에는 부모가 없고, 그 행 이상에 $`m_0`$가 오지 않기 때문이다).

**부모.** $`p_0(M; i)`$는 $`i' \lt  i`$이고 $`M_{i'}[0] \lt  M_i[0]`$를 만족하는 최대의 $`i'`$이다. $`\mathrm{Anc}_r(M; i)`$는 $`p_r(M; \cdot)`$를 반복하여 얻는 $`i`$의 진 $`r`$-조상의 집합이다. $`p_{r+1}(M; i)`$는 $`i' \in \mathrm{Anc}_r(M; i)`$이고 $`M_{i'}[r+1] \lt  M_i[r+1]`$를 만족하는 최대의 $`i'`$이다. 해당하는 것이 없으면 정의되지 않는 것으로 한다. $`\mathrm{Anc}_{r+1}(M;i) \subseteq \mathrm{Anc}_r(M;i)`$이며, $`p_r(M;i)`$가 정의되지 않으면 $`p_{r+1}(M;i)`$도 정의되지 않는다.

**전개.** $`x`$를 마지막 열의 번호로 한다. $`m_0(M)`$은 $`p_r(M; x)`$가 정의되는 최대의 $`r`$이다. $`m_0(M)`$이 정의되지 않으면 $`M[N] = (M_0, \ldots, M_{x-1})`$로 한다. 정의되면 $`b = b(M) = p_{m_0}(M; x)`$를 나쁜 뿌리라고 부른다. $`r \lt  m_0`$에 대하여 $`\Delta[r] = M_x[r] - M_b[r]`$로 하고, $`r \ge m_0`$에서는 $`\Delta[r] = 0`$으로 한다. $`0 \le \eta \lt  x - b`$와 $`r`$에 대하여, 다음 둘이 모두 성립할 때 $`a_\eta[r] = 1`$, 그렇지 않으면 $`a_\eta[r] = 0`$으로 한다.

- $`r \lt  m_0`$
- $`\eta = 0`$ 또는 $`b \in \mathrm{Anc}_r(M; b+\eta)`$

$`B_\nu = (M_{b+\eta} + \nu\,(a_\eta \cdot \Delta))_{0 \le \eta \lt  x-b}`$ ($`a_\eta \cdot \Delta`$는 성분별 곱)로 두고,

```math
M[N] = (M_0, \ldots, M_{b-1})\, B_0\, B_1 \cdots B_N
```

로 한다 (아래쪽 끝의 영행은 제외한다). 어느 경우에도 $`M[0] = (M_0, \ldots, M_{x-1})`$이다.

**생성 행렬과 순서.** $`\mathrm{seed}(h) = (0^h)(1^h)`$로 한다. 생성 행렬은 씨앗으로부터 전개로 얻어지는 행렬이다. $`A' \prec^+ A`$는 $`A`$로부터 자명하지 않은 전개를 1회 이상 하여 $`A'`$가 얻어짐을 나타낸다 (Goucher의 `GeneratedStrictDescent`). Goucher의 Lean 증명에 따르면 $`\prec^+`$는 생성 행렬 위의 엄격 정렬 순서이다 (`bm4WellOrdered`). $`\mathrm{rank}(A)`$는 $`A`$의 순서형 위에서의 위치 (`Ordinal.typein`, hzyhhzy의 `matrixRank`)로 한다.

**hzyhhzy와 Goucher의 결과 (Lean).**

- $`\mathrm{rowLimit}(h)`$는 높이 $`h`$ 이하인 생성 행렬의 순서형이다. $`\mathrm{rowLimit}(h) = \mathrm{rank}(\mathrm{seed}(h+1)) = \sup_m (\mathrm{rank}(\mathrm{seed}(h+1)[m]) + 1)`$가 성립한다 (`rowLimit_eq_seedRank`, `rowLimit_eq_iSup_diagonal`).
- $`\mathrm{seed}(h+1)`$의 진자손의 높이는 $`h`$ 이하이다 (`below_seed_iff_diagonal`, `diagonal_height`, `height_le_of_descent`).
- $`|\Pi^1_n\text{-}\mathsf{CA}_0| = \mathrm{rowLimit}(n+1)`$ (`pto_eq_rowLimit`).
- $`\sup_n |\Pi^1_n\text{-}\mathsf{CA}_0| = \mathrm{bm4Ordinal} = |Z_2|`$ (`iSup_pto_eq_bms`, `z2_eq_bm4`).

**사실 1.1.** 비어 있지 않은 생성 행렬 $`A`$에 대하여 $`\mathrm{rank}(A) = \sup_N (\mathrm{rank}(A[N]) + 1)`$이다.
$`\prec^+`$는 정렬 순서이므로, $`\mathrm{rank}(A)`$는 $`B \prec^+ A`$를 만족하는 $`B`$에 대한 $`\mathrm{rank}(B)+1`$의 상한이다. 그러한 $`B`$는 어떤 $`N`$에 대하여 $`B = A[N]`$ 또는 $`B \prec^+ A[N]`$를 만족한다 ($`A`$에서 $`B`$로의 경로의 첫걸음을 잡으면 된다). 따라서 등식이 성립한다.

### 1.2 1-Y 수열

Phyrion의 논문 *Well-Founded Expansion and Lexicographic Well-Ordering for 1-Y* ([PDF](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/blob/main/Well-Ordering%20of%20the%201-Y%20Sequence%20System.pdf))의 2절의 정의를 따른다. 수치 함수는 Lean의 `OneY.Numeric.expand`이다. 분기별 기술은 [study/05-1y-mountain.md](https://github.com/koteitan/1y-wo-por/blob/main/study/05-1y-mountain.md)에 있다. 기호는 Phyrion의 논문을 따른다.

$`\mathcal E`$는 빈 열과, $`s_0 = 1`$을 만족하는 양의 정수의 유한열 $`s = (s_0, \ldots, s_x)`$로 이루어진 집합이다.

**산.** 제 $`\lambda`$ 층의 제 $`r`$ 행의 열 $`c`$의 값을 $`v^{(\lambda)}_r(c)`$, 부모를 $`P^{(\lambda)}_r(c)`$로 쓴다. 층을 생략했을 때는 제0층이다.

- 제0층의 제0행의 값은 $`s`$이다. $`P_0(c)`$는 $`s_{c'} \lt  s_c`$를 만족하는 최대의 $`c' \lt  c`$이다.
- 제 $`r+1`$ 행에 열 $`c`$의 노드가 있는 것은 $`P_r(c)`$가 정의될 때에 한한다. 그 값은 $`v_{r+1}(c) = v_r(c) - v_r(P_r(c))`$이다.
- $`P_{r+1}(c)`$는 $`c`$의 진 $`r`$-조상 $`c'`$ 중에서, 제 $`r+1`$ 행에 노드를 가지며 $`v_{r+1}(c') \lt  v_{r+1}(c)`$를 만족하는 최대의 것이다.
- $`H(c)`$는 열 $`c`$의 가장 높은 노드의 행이고, $`U(c) = v_{H(c)}(c)`$는 꼭대기의 값이다. 다음 층의 값은 $`U`$이며, 부모의 숲은 Phyrion의 논문 2.1절의 $`Q`$로부터 만든다.

**나쁜 뿌리.** 마지막 열 $`x`$에 제0층의 제0행의 부모가 없으면, 전개는 $`x`$를 지운다. 그렇지 않으면, 제 $`K`$ 층의 제 $`d`$ 행에서 $`x`$의 부모가 $`y`$이고 차가 1인 배치 $`(K, d, y)`$가 단 하나 있다. $`\ell = x - y`$로 한다.

**전개 $`E_N(s)`$.** 출력의 폭은 $`x + N\ell`$이다. $`c \ge x`$인 열을 $`c = y + \nu\ell + \eta`$ ($`\nu \ge 1`$, $`0 \le \eta \lt  \ell`$)로 쓰고,
$`\mathrm{sh}_\nu(c') = c'`$ ($`c' \lt  y`$), $`\mathrm{sh}_\nu(c') = c' + \nu\ell`$ ($`c' \ge y`$)로 한다. $`c \lt  x`$인 열은 각 층의 높이와 부모를 유지한다. $`c \ge x`$인 열의 높이 $`H'`$와 부모 $`P'`$는 다음 규칙으로 정해진다.

1. 층 $`\lambda \gt  K`$: 열 $`c`$는 $`y + \eta`$의 사본이다. $`H'(c) = H^{(\lambda)}(y+\eta)`$, $`P'_r(c) = \mathrm{sh}_\nu(P^{(\lambda)}_r(y+\eta))`$.
2. 층 $`K`$: $`\eta \ge 1`$이면 (1)과 같다. $`\eta = 0`$이면 $`H'(c) = H^{(K)}(y)`$로 하고, $`r \lt  d`$에서는 $`P'_r(c) = \mathrm{sh}_{\nu-1}(P^{(K)}_r(x))`$, $`r \ge d`$에서는 $`P'_r(c) = P^{(K)}_r(y)`$로 한다.
3. 층 $`\lambda \lt  K`$ (윤곽 끌어올리기): $`f = H^{(\lambda)}(y)`$, $`e = H^{(\lambda)}(x) - f`$로 한다. $`\eta \ge 1`$이면 $`\sigma = y + \eta`$, $`\nu' = \nu`$, $`\eta = 0`$이면 $`\sigma = x`$, $`\nu' = \nu - 1`$로 한다. $`H^{(\lambda)}(\sigma) \ge f`$이고, 또한 $`\sigma`$의 제 $`f`$ 행의 트리의 뿌리가 $`y`$일 때, $`H'(c) = H^{(\lambda)}(\sigma) + \nu'e`$로 한다. 부모는 $`r \lt  f`$에서 $`\mathrm{sh}_{\nu'}(P_r(\sigma))`$, $`f \le r \lt  f + \nu'e`$에서 $`P_f(\sigma) + \nu'\ell`$, $`r \ge f + \nu'e`$에서 $`P_{r - \nu'e}(\sigma) + \nu'\ell`$이다. 그 밖의 경우는 $`H'(c) = H^{(\lambda)}(\sigma)`$, $`P'_r(c) = \mathrm{sh}_{\nu'}(P_r(\sigma))`$로 한다.

값은 최상층 (전부 1)에서 아래로 재구성한다. 제 $`\lambda`$ 층의 꼭대기의 값은 제 $`\lambda+1`$ 층의 값이며, $`v'_r(c) = v'_{r+1}(c) + v'_r(P'_r(c))`$ ($`r \lt  H'(c)`$)이다. 출력은 제0층의 제0행이다.

**Phyrion의 결과 (Lean).**

- 정리 1.2: $`\prec`$ (자명하지 않은 전개)는 $`\mathcal E`$ 위에서 정초적이다. $`G`$ (씨앗 $`(1,m)`$의 자손 전체) 위의 사전식 순서는 엄격 정렬 순서이다.
- 보조정리 2.2 (정준 재구성): $`E_N(s)`$로부터 산을 다시 만들면, 위의 규칙으로 지정한 층·높이·부모가 재현된다.
- 보조정리 9.1: (i) $`s \ne \emptyset`$이면 $`E_N(s) \lt _{\mathrm{lex}} s`$. (iii) 수열의 접두사는 $`E_0`$의 반복으로 얻어진다.
- 명제 9.3과 9절의 정리 1.2(iv)의 증명: $`G`$ 위에서 $`\lt _{\mathrm{lex}}`$는 $`\prec^+`$와 일치한다. 또한 $`E_1((1, m+1)) = (1, m)`$.

**정의.** $`|\text{1-Y}| := \mathrm{type}(G, \lt _{\mathrm{lex}})`$로 한다. $`s \in G`$에 대하여 $`o(s)`$를 $`s`$의 위치 $`\mathrm{type}(\lbrace u \in G : u \lt _{\mathrm{lex}} s \rbrace)`$로 한다.
명제 9.3으로부터, $`u \in G`$가 $`u \prec^+ s`$를 만족하면 $`o(u) \lt  o(s)`$이다. 나아가 $`o(s) = \sup_N (o(E_N(s)) + 1)`$가 성립한다.

### 1.3 0-Y 수열과 $`D`$, $`F`$

Phyrion의 [0Y-BMS-equivalence-proof.md](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/blob/main/0Y-BMS-equivalence-proof.md)와 Lean의 이름공간 `ZeroY`를 따른다.

**0-Y의 산.** 값 $`v^0_r(c)`$와 부모 $`P^0_r(c)`$를 다음과 같이 정한다.

- 제0행은 1-Y와 같다.
- $`P^0_r(c)`$가 정의되면 $`v^0_{r+1}(c) = v^0_r(c) - v^0_r(P^0_r(c))`$, 정의되지 않으면 $`v^0_{r+1}(c) = 1`$로 한다.
- $`P^0_{r+1}(c)`$는 $`P^0_r`$를 반복하여 얻는 $`c`$의 진조상의 집합 $`\mathrm{Anc}^0_r(c)`$의 원소 $`c'`$ 중에서 $`v^0_{r+1}(c') \lt  v^0_{r+1}(c)`$를 만족하는 최대의 것이다.

1-Y와의 차이는, 0-Y에서는 어느 열이나 모든 행에 값을 가진다는 것이다. 값은 모두 1 이상이다.

**$`D`$와 $`F`$.** $`D(s)`$의 열 $`c`$는 $`(\mathrm{depth}^0_0(c), \mathrm{depth}^0_1(c), \ldots)`$이다. 여기서 $`\mathrm{depth}^0_r(c)`$는 $`P^0_r`$의 숲에서의 $`c`$의 깊이이다. $`F(M)`$은 다음으로 정한다.

```math
w_h(i) = 1,\qquad w_r(i) = w_{r+1}(i) + w_r(p_r(M; i))\ \ (p_r(M;i)\text{가 정의되지 않으면 } w_r(i) = w_{r+1}(i)),\qquad F(M) = w_0 .
```

**0-Y의 전개 $`E^0_N(s)`$** (Lean의 `ZeroY.expandY`): $`x`$에 제0행의 부모가 없으면 $`x`$를 지운다. 그렇지 않으면 다음과 같이 한다.

- $`d^0`$를 $`P^0_r(x)`$가 정의되는 최대의 $`r`$로, $`y^0 = P^0_{d^0}(x)`$, $`\ell = x - y^0`$로 한다.
- 출력의 제 $`d^0`$ 행은 열 $`0, \ldots, x-1`$의 제 $`d^0`$ 행의 값에, 열 $`y^0, \ldots, x-1`$의 제 $`d^0`$ 행의 값의 사본을 $`N`$개 이어 붙인 것이다.
- $`r \lt  d^0`$인 행은 $`v'_r(c) = v'_{r+1}(c) + v'_r(P'_r(c))`$ (부모가 없으면 $`v'_r(c) = v'_{r+1}(c)`$)로 아래로 구한다. $`P'_r`$는 1-Y의 규칙 2의 제 $`d^0`$ 행 미만의 부분과 같은 식이다.

**Phyrion의 결과 (Lean).** 모든 합법적인 $`s`$에 대하여 다음이 성립한다.

- $`F(D(s)) = s`$ (`decode_encode`)
- $`D(E^0_N(s)) = D(s)[N]`$ (`encode_expandY`; 표준 생성성은 가정하지 않는다)

### 1.4 이론과 증명론적 순서수

$`\mathcal L_3`$는 수·집합 (유형 1)·집합의 집합 (유형 2, 클래스라고 부른다)의 세 종류로 된 언어이다. $`\Pi^2_k`$ 논리식은 유형 2의 양화사가 $`\forall\exists\cdots`$ ($`k`$개의 교대 블록)의 관두형으로 늘어서고, 그 뒤에 유형 2의 양화사를 포함하지 않는 논리식이 이어지는 것이다. 수와 집합의 양화사는 자유롭게 쓸 수 있다.

$`\Pi^2_k\text{-}\mathsf{CA}_0`$의 공리는 다음과 같다.

- 기본 산술
- 외연성
- 집합 형태의 귀납법 공리 $`\forall V\,(0 \in V \land \forall \xi\,(\xi \in V \to \xi+1 \in V) \to \forall \xi\, \xi \in V)`$
- 유형 1과 유형 2의 내포 공리: $`\exists V\, \forall \xi\, (\xi \in V \leftrightarrow \varphi)`$와 $`\exists \mathcal X\, \forall Y\, (Y \in \mathcal X \leftrightarrow \varphi)`$. $`\varphi`$는 매개변수가 있는 $`\Pi^2_k`$ 논리식이다.

$`|T|`$는 Goucher와 hzyhhzy의 정의 (산술적인 비교 논리식으로 주어진 $`\mathbb N`$ 위의 재귀적 선형 순서 $`\prec`$ 중에서 $`T`$가 최소원 원리 $`\mathrm{WO}(\prec)`$를 도출하는 것의 순서형의 상한)로 한다. $`\mathrm{WO}(\prec)`$는 $`\mathcal L_2`$의 문장이다.

## 2. 주결과

**정리 A.** 각 $`h \ge 1`$에 대하여 $`\mathrm{rowLimit}(h) \le o(q_{h+1})`$.

**따름정리.** 각 $`n \ge 0`$에 대하여 다음이 성립한다.

```math
|\Pi^1_n\text{-}\mathsf{CA}_0| = \mathrm{rowLimit}(n+1) \le o(q_{n+2}) < o((1,3)),\qquad |Z_2| = \sup_n |\Pi^1_n\text{-}\mathsf{CA}_0| \le o((1,3)) < o((1,4)) < |\text{1-Y}| .
```

*증명.* 등호는 hzyhhzy와 Goucher의 결과이다. $`q_{n+2} = E_{n+2}((1,3))`$ (보조정리 3.6)이므로 $`q_{n+2} \prec^+ (1,3)`$이다. 또한 $`(1,3) = E_1((1,4)) \prec^+ (1,4)`$이다. $`\square`$

**정리 B.** $`|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2|`$.

**답.** 정리 B와 따름정리로부터 $`|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2| \lt  |\text{1-Y}|`$이다. 따라서 $`k = 0`$을 잡으면 된다.

## 3. 정리 A의 증명

### 3.1 one-layer인 1-Y 수열

**정의.** $`s \in \mathcal E`$가 one-layer라는 것은 제0층의 모든 열 $`c`$에서 $`U(c) = 1`$이 되는 것이다. 이때 제1층의 값은 전부 1이며, 제1층 이상에는 부모의 변이 없다.

**보조정리 3.1.** $`s`$를 비어 있지 않은 one-layer 수열로 한다.

- (a) $`r \le H(c)`$이면 $`v^0_r(c) = v_r(c)`$이고, $`r \lt  H(c)`$이면 $`P^0_r(c) = P_r(c)`$이다. $`r \ge H(c)`$이면 $`v^0_r(c) = 1`$이고, $`P^0_r(c)`$는 정의되지 않는다.
- (b) $`x`$에 제0행의 부모가 있을 때, 1-Y의 나쁜 뿌리는 $`(K, d, y) = (0, H(x) - 1, P_{H(x)-1}(x))`$이다. 0-Y의 전개 위치도 $`(d^0, y^0) = (d, y)`$이다.
- (c) $`E_N(s) = E^0_N(s)`$.
- (d) $`E_N(s)`$는 one-layer이다.

*증명.* (a) $`r`$에 대한 귀납법에 의한다. 제0행은 양자에서 같다. 제 $`r`$ 행에서 성립한다고 하고, 열 $`c`$를 생각한다.

- $`r \lt  H(c)`$이면 $`c' = P_r(c) = P^0_r(c)`$이고, $`v^0_{r+1}(c) = v^0_r(c) - v^0_r(c') = v_{r+1}(c)`$이다.
- $`r \ge H(c)`$이면 $`P^0_r(c)`$가 정의되지 않으므로 $`v^0_{r+1}(c) = 1`$이다. $`r + 1 \gt  H(c)`$에서는 값 1보다 작은 값이 없으므로 $`P^0_{r+1}(c)`$도 정의되지 않는다.

남는 것은 $`r + 1 \le H(c)`$인 열의 제 $`r+1`$ 행의 부모이다. $`c`$의 제 $`r`$ 행의 조상 사슬 $`g_1 \gt  g_2 \gt  \cdots \gt  g_\mu`$는 귀납법의 가정으로부터 양자에서 같다. $`g_1, \ldots, g_{\mu-1}`$는 제 $`r`$ 행에 부모를 가지므로 제 $`r+1`$ 행에 노드를 가지며, 그 값은 양자에서 같다. 뿌리 $`g_\mu`$는 1-Y에서는 제 $`r+1`$ 행에 노드를 갖지 않고, 0-Y에서는 $`v^0_{r+1}(g_\mu) = 1`$이다.

두 부모가 다른 것은 $`g_1, \ldots, g_{\mu-1}`$ 중 어느 것도 조건을 만족하지 않고, 또한 $`v_{r+1}(c) \gt  1`$일 때에 한한다. 이때 1-Y에서는 $`c`$에 제 $`r+1`$ 행의 부모가 없으므로 $`H(c) = r+1`$이 되고, $`v_{r+1}(c) = U(c) = 1`$이 되어 모순이다.

(b) $`r + 1 \lt  H(x)`$이면 $`x`$는 제 $`r+1`$ 행에 부모를 가지므로, 차 $`v_{r+1}(x)`$는 $`v_{r+1}(P_{r+1}(x)) \ge 1`$보다 크다. $`r = H(x) - 1`$에서는 차가 $`U(x) = 1`$이다. 제1층 이상에서는 $`x`$에 부모가 없으므로, 배치는 이 하나이다. 0-Y에서는 (a)로부터 $`P^0_r(x)`$가 정의되는 최대의 $`r`$은 $`H(x) - 1`$이다.

(c) 규칙 1에 의해 제1층 이상의 출력의 높이는 모두 0이다. 따라서 출력의 제0층의 꼭대기의 값은 모두 1이다. $`c \lt  x`$인 열은 양자 모두 $`s_c`$를 돌려준다. $`c \ge x`$에 대하여 다음 세 가지가 성립한다.

- 제 $`d`$ 행 미만에서는 양자의 부모의 식이 같다 (규칙 2와 1.3절).
- 부모가 정의되는 행은 (a)에 의해 양자에서 일치한다.
- 제 $`d`$ 행의 값은 0-Y에서는 $`v^0_d(\text{복사 원본})`$이다. 1-Y에서는 제 $`d`$ 행 이상의 부모가 원래 열의 부모를 $`\mathrm{sh}_\nu`$로 옮긴 것 ($`\eta = 0`$에서는 $`P_r(y)`$ 그 자체)이므로, 꼭대기 1에서 아래로 따라가면 같은 값 $`v_d(\text{복사 원본})`$이 된다. 이것은 열에 대한 귀납법으로 보일 수 있다.

따라서 제 $`d`$ 행 미만의 값도 일치한다.

(d) Phyrion의 보조정리 2.2에 의해 $`E_N(s)`$의 산은 지정한 높이와 부모를 가진다. 따라서 제0층의 꼭대기의 값은 재구성에서 쓴 값 1이다. $`\square`$

### 3.2 계단 사상

$`h \ge 2`$로 한다. $`\pi_j \in \mathbb N^h`$를 $`\pi_j[r] = \max(j - r, 0)`$으로 정한다. 열 $`\gamma \in \mathbb N^h`$에 대하여 $`\hat\gamma[r] = \gamma[r] + (h - 1 - r)`$로 한다. 높이 $`h`$ 이하인 행렬 $`X = (X_0, \ldots, X_x)`$에 대하여

```math
\mathrm{St}_h(X) = (\pi_0, \pi_1, \ldots, \pi_{h-2},\ \hat X_0, \ldots, \hat X_x)
```

로 한다. $`X`$의 열 번호 $`i`$는 $`\mathrm{St}_h(X)`$의 열 번호 $`\hat\imath = i + h - 1`$로 옮겨진다. 번호 $`0, \ldots, h-2`$인 열을 접두열이라고 부른다. $`\mathrm{St}_1(X) = X`$로 한다.

$`R_m`$은 $`m`$행의 행렬 $`(\pi_0, \pi_1, \ldots, \pi_m)`$ (여기서는 $`\pi_j \in \mathbb N^m`$)이다.

**보조정리 3.2 (접두열의 사슬).** 처음 $`h - 1`$개의 열이 $`\pi_0, \ldots, \pi_{h-2}`$인 높이 $`h`$의 행렬 $`M`$과 $`0 \le r \le h-2`$, $`1 \le j \le h-2`$를 생각한다. $`j \ge r+1`$이면 $`p_r(M; j) = j - 1`$이고, $`j \le r`$이면 $`p_r(M; j)`$는 정의되지 않는다. 따라서 $`j \gt  r`$일 때 $`\mathrm{Anc}_r(M; j) = \lbrace r, r+1, \ldots, j-1 \rbrace`$이다.

*증명.* 부모는 왼쪽 열만으로 정해진다. $`r`$에 대한 귀납법으로 보인다. $`\pi_j[r] = j - r`$ ($`j \ge r`$)이고, $`\pi_{j-1}[r] = j-1-r \lt  j - r`$이다. 귀납법의 가정으로부터 $`j - 1 \in \mathrm{Anc}_{r-1}(M;j)`$이다. $`j \le r`$에서는 $`\pi_j[r] = 0`$이다. $`\square`$

**보조정리 3.3 (계단 사상의 사슬).** $`X`$를 높이 $`h`$ 이하인 임의의 행렬로 하고, $`S = \mathrm{St}_h(X)`$, $`J_r = \lbrace r, r+1, \ldots, h-2 \rbrace`$로 한다. $`X`$의 각 열 $`i`$에 대하여 다음이 성립한다.

- (i) $`0 \le r \le h - 2`$일 때, $`p_r(X; i)`$가 정의되면 $`p_r(S; \hat\imath) = \widehat{p_r(X; i)}`$이고, 정의되지 않으면 $`p_r(S; \hat\imath) = h - 2`$이다. 또한 $`\mathrm{Anc}_r(S; \hat\imath) = \widehat{\mathrm{Anc}_r(X; i)} \cup J_r`$이다.
- (ii) $`p_{h-1}(X; i)`$가 정의되면 $`p_{h-1}(S; \hat\imath) = \widehat{p_{h-1}(X; i)}`$이다.

*증명.* (i)을 $`r`$에 대한 귀납법으로 보인다. 부모의 후보는 사슬 안에서 번호가 큰 순서 (가까운 순서)로 조사한다. $`\hat X`$의 열은 모든 접두열보다 오른쪽에 있다. 제 $`r`$ 행에서 $`\hat X`$의 열끼리 비교한 결과는, 공통의 가산량 $`h-1-r`$이 서로 상쇄되므로 $`X`$에서의 비교와 같다.

- $`r = 0`$: $`X`$에 부모가 있으면 그 상이 가장 가까운 후보이다. 없으면, 왼쪽의 $`\hat X`$의 열의 제0행의 값은 모두 $`\hat X_i[0]`$ 이상이다. 한편 $`\pi_{h-2}[0] = h-2 \lt  h-1 \le \hat X_i[0]`$이므로 부모는 $`h - 2`$이다.
- $`1 \le r \le h-2`$: 귀납법의 가정으로부터, 사슬은 $`\widehat{\mathrm{Anc}_{r-1}(X;i)}`$ 뒤에 $`J_{r-1} \ni h-2`$가 이어진다. $`X`$에 부모가 있으면 그 상이 부모이다. 없으면, 첫 번째 접두열 $`h-2`$에 대하여 $`\pi_{h-2}[r] = h-2-r \lt  h-1-r \le \hat X_i[r]`$이므로 $`h-2`$가 부모이다.

사슬의 후반부는 보조정리 3.2로부터 $`J_r`$이다.

(ii) 제 $`h-2`$ 행의 사슬은 (i)로부터 $`\hat X`$의 부분이 먼저 온다. 비교는 $`X`$와 같으므로, $`X`$의 부모의 상이 부모가 된다. $`\square`$

**보조정리 3.4 (하강의 경로).** $`h \ge 2`$로 한다. $`X`$를 높이 $`h`$ 이하인 비어 있지 않은 행렬, $`x`$를 그 마지막 열, $`S = \mathrm{St}_h(X)`$로 한다. $`t := m_0(X)`$가 정의된다고 하고, $`b = b(X)`$로 둔다. $`z \in \mathbb N^h`$에 대하여, $`S`$의 마지막 열을 $`z`$로 바꾼 행렬을 $`S\langle z \rangle`$로 쓴다. 다음 집합을 생각한다.

```math
\mathcal Z = \lbrace z : z[r] = \hat X_x[r]\ (r \le t),\ z[r] \le \hat X_x[r]\ (r > t) \rbrace
```

$`z \in \mathcal Z`$에 대하여 다음이 성립한다.

- (i) $`r \le t`$이면 $`p_r(S\langle z \rangle; \hat x) = \widehat{p_r(X; x)}`$.
- (ii) $`r \gt  t`$이면, $`p_r(S\langle z \rangle; \hat x)`$는 정의되지 않거나 접두열이다.
- (iii) $`m_0(S\langle z \rangle) = t`$이면, 모든 $`N`$에 대하여 $`S\langle z \rangle[N] = \mathrm{St}_h(X[N])`$.
- (iv) $`\rho := m_0(S\langle z \rangle) \gt  t`$로 하고, $`j := b(S\langle z \rangle)`$로 둔다. 이때 $`S\langle z \rangle[1]`$의 오른쪽 끝 열을 $`[0]`$으로 지워 나가 원래의 열 수로 되돌리면 $`S\langle z' \rangle`$이 된다. 여기서 $`z'[r] = z[r]`$ ($`r \lt  \rho`$), $`z'[r] = \pi_j[r]`$ ($`r \ge \rho`$)이다. 나아가 $`z' \in \mathcal Z`$이고 $`z' \lt _{\mathrm{lex}} z`$가 성립한다.

*증명.*
(i) 제 $`r`$ 행의 부모는 제 $`0, \ldots, r`$ 행만으로 정해지며, $`z`$는 거기서 $`\hat X_x`$와 같다. 따라서 보조정리 3.3으로부터 따른다 ($`r = t = h-1`$이면 3.3(ii)를 쓴다).

(ii) $`r = t + 1`$ ($`\le h-1`$, 따라서 $`t \le h-2`$)일 때, 사슬은 (i)과 보조정리 3.3으로부터 $`\widehat{\mathrm{Anc}_t(X; x)} \cup J_t`$이다. 어떤 $`\hat c`$가 조건을 만족한다고 하면, $`\hat X_c[t+1] \lt  z[t+1] \le \hat X_x[t+1]`$로부터 $`X_c[t+1] \lt  X_x[t+1]`$이 된다. 이것은 $`X`$에서 $`x`$가 제 $`t+1`$ 행의 부모를 가짐을 의미하며, $`t`$의 최대성에 반한다. $`r \ge t + 2`$일 때는 $`r`$에 대한 귀납법에 의한다. 제 $`r-1`$ 행의 부모가 접두열 $`j'`$이면, 사슬은 $`\lbrace j' \rbrace \cup \mathrm{Anc}_{r-1}(j')`$이며, 보조정리 3.2로부터 모두 접두열이다.

(iii) 나쁜 뿌리는 (i)로부터 $`\hat b`$이다. 좋은 부분은 접두열과 $`\hat X_0, \ldots, \hat X_{b-1}`$이다. 올라가는 행은 $`r \lt  t \le h - 1`$이며, $`\hat b \in \mathrm{Anc}_r(S\langle z\rangle; \widehat{b+\eta})`$인 것은 보조정리 3.3(i)로부터 $`b \in \mathrm{Anc}_r(X; b+\eta)`$와 동치이다. $`\Delta[r] = z[r] - \hat X_b[r] = X_x[r] - X_b[r]`$도 $`X`$와 같다. $`\hat\gamma + \nu\,(a_\eta \cdot \Delta) = \widehat{\gamma + \nu\,(a_\eta \cdot \Delta)}`$이므로, 전개의 결과는 접두열에 $`X[N]`$의 상을 이어 붙인 것이 된다.

(iv) 규칙에 의해 블록 $`B_1`$의 첫 열은 $`\pi_j + \Delta`$이며, $`\Delta[r] = z[r] - \pi_j[r]`$ ($`r \lt  \rho`$)이다. 원래의 열 수에서 자르면, 좋은 부분과 $`B_0`$와 $`\pi_j + \Delta`$가 남는다. 따라서 $`z'`$는 주장대로이다.

- $`\rho \gt  t`$이므로 제 $`t`$ 행 이하는 변하지 않는다.
- $`r \gt  t`$에서는 $`z'[r] \le \max(h-2-r, 0) \le h - 1 - r \le \hat X_x[r]`$이다. 따라서 $`z' \in \mathcal Z`$.
- $`\pi_j`$는 제 $`\rho`$ 행의 부모이므로 $`z'[\rho] = \pi_j[\rho] \lt  z[\rho]`$이며, 그보다 위의 행은 같다. 따라서 $`z' \lt _{\mathrm{lex}} z`$.

각 단계는 전개 $`[1]`$과 $`[0]`$의 반복이므로 BMS의 하강이다. $`\square`$

**명제 3.5 (모방).** $`h \ge 1`$로 하고, $`X`$를 높이 $`h`$ 이하인 비어 있지 않은 행렬, $`N \in \mathbb N`$으로 한다. 이때 $`\mathrm{St}_h(X[N])`$은 $`\mathrm{St}_h(X)`$로부터 1회 이상의 BMS 전개로 얻어진다.

*증명.* $`h = 1`$이면 자명하다. $`h \ge 2`$로 한다.

- $`m_0(X)`$가 정의되지 않으면, $`X[N]`$은 $`X`$의 마지막 열을 지운 것이므로 $`\mathrm{St}_h(X)[0] = \mathrm{St}_h(X[N])`$이다.
- 그렇지 않으면 $`z_0 = \hat X_x \in \mathcal Z`$로부터 보조정리 3.4(iv)를 반복한다. $`z`$는 $`\mathbb N^h`$의 사전식 순서에서 엄격하게 감소하므로 유한 번에 멈춘다. 멈춘 곳에서 $`m_0 = t`$가 되고, 보조정리 3.4(iii)을 쓴다. $`\square`$

이 보조정리는 $`X`$가 생성 행렬이라는 것을 쓰지 않는다. 6절의 `check-stair-any.js`는 임의의 행렬에서 이것을 확인한다.

### 3.3 씨앗 등식

**보조정리 3.6.**

- (i) $`E_m((1,3)) = q_m`$.
- (ii) $`q_m`$은 one-layer이다.
- (iii) $`D(q_m) = R_m`$.
- (iv) $`R_{h+1}[m] = \mathrm{St}_h(\mathrm{seed}(h+1)[m+1])`$. 또한 $`\mathrm{St}_h(\mathrm{seed}(h+1)[0])`$은 $`R_{h+1}[0]`$의 마지막 열을 지운 것이다.

*증명.*
(i) $`(1,3)`$의 제0층에서는 $`P_0(1) = 0`$, $`v_1(1) = 2`$이고, $`H = (0, 1)`$, $`U = (1, 2)`$이다. 제1층에서는 $`Q(1) = 0`$이고 차가 1이므로, $`(K, d, y) = (1, 0, 0)`$, $`\ell = 1`$이다. 제1층 이상의 출력의 높이는 모두 0이므로, 제0층의 꼭대기의 값은 모두 1이다.

제0층 (규칙 3)에서는 $`f = 0`$, $`e = 1`$이다. 열 $`i \ge 1`$은 $`\nu = i`$, $`\eta = 0`$, $`\sigma = x`$, $`\nu' = i - 1`$로 윤곽 위에 있으므로, $`H'(i) = i`$, 모든 $`r \lt  i`$에서 $`P'_r(i) = i - 1`$이 된다. 값은 $`v'_r(i) = v'_{r+1}(i) + v'_r(i-1)`$, $`v'_i(i) = 1`$로 정해진다. $`i`$에 대한 귀납법으로 $`v'_r(i) = 2^{i-r}`$이 되고, $`v'_0(i) = 2^i`$를 얻는다.

(ii) $`q_m`$의 제0층에서는 $`r \lt  i`$일 때 $`P_r(i) = i - 1`$, $`v_r(i) = 2^{i-r}`$이다. 열 $`r+1`$은 제 $`r+1`$ 행에 부모를 갖지 않는다 (후보인 $`r`$은 제 $`r+1`$ 행에 노드를 갖지 않는다). 따라서 $`H(i) = i`$, $`U(i) = 1`$이다.

(iii) (ii)와 보조정리 3.1(a)로부터, $`P^0_r`$의 숲에서 열 $`i`$의 깊이는 $`\max(i - r, 0) = \pi_i[r]`$이며, 제 $`m`$ 행 이상의 깊이는 모두 0이다.

(iv) $`R_{h+1}`$의 마지막 열 $`\pi_{h+1}`$은 $`m_0 = h`$이며, 나쁜 뿌리는 $`\pi_h`$, $`\Delta = (1, \ldots, 1, 0)`$이다. 따라서 $`R_{h+1}[m]`$은 $`\pi_0, \ldots, \pi_{h-1}`$에 열 $`(h+\nu, h-1+\nu, \ldots, 1+\nu)`$ ($`0 \le \nu \le m`$)를 이은 것 (제 $`h`$ 행은 영이므로 제외한다)이 된다.

한편 $`\mathrm{seed}(h+1)[m+1] = (0^h)(1^h)\cdots((m+1)^h)`$이다. $`\mathrm{St}_h`$의 상은 $`\pi_0, \ldots, \pi_{h-2}`$에 $`(\nu + h - 1, \ldots, \nu)`$ ($`0 \le \nu \le m+1`$)를 이은 것이다. $`\nu = 0`$인 열은 $`\pi_{h-1}`$이고, $`\nu \ge 1`$인 열은 위의 식에서 $`\nu - 1`$로 한 것과 같다. 후반의 주장도 같은 계산으로 얻어진다. $`\square`$

### 3.4 이송과 순위의 비교

**보조정리 3.7.** $`h \ge 1`$로 하고, $`M`$이 $`R_{h+1}`$로부터 유한 번의 BMS 전개로 얻어진다고 하자. 이때 다음이 성립한다.

- $`u = F(M)`$은 one-layer이고, $`D(u) = M`$이며, $`q_{h+1}`$의 1-Y의 자손이다.
- 모든 $`N`$에 대하여 $`E_N(u) = F(M[N])`$.

*증명.* 경로의 길이에 대한 귀납법에 의한다. 출발점에서는 보조정리 3.6으로부터 $`D(q_{h+1}) = R_{h+1}`$이고, $`q_{h+1}`$은 one-layer이다. $`M = D(u)`$이고 $`u`$가 one-layer이면 다음이 성립한다.

- `encode_expandY`로부터 $`M[N] = D(u)[N] = D(E^0_N(u))`$.
- 보조정리 3.1(c)로부터 $`E^0_N(u) = E_N(u)`$이고, 보조정리 3.1(d)로부터 이것은 one-layer이다.
- `decode_encode`로부터 $`F(M[N]) = E_N(u)`$. $`\square`$

**정리 A의 증명.** $`h \ge 1`$을 고정한다. $`\mathcal D_h`$를 $`\mathrm{seed}(h+1)`$의 진자손인 생성 행렬 전체로 한다. 그 높이는 $`h`$ 이하이다.

먼저 $`X \in \mathcal D_h`$에 대하여, $`\mathrm{St}_h(X)`$는 $`R_{h+1}`$로부터 전개로 얻어진다. $`\mathrm{seed}(h+1)`$로부터의 경로의 첫걸음은 보조정리 3.6(iv)로 다루고, 나머지 한 걸음씩은 명제 3.5로 다룬다. 따라서 보조정리 3.7로부터 $`F(\mathrm{St}_h(X)) \in G`$이다 ($`q_{h+1} = E_{h+1}((1,3)) \in G`$).

다음으로, $`\prec^+`$에 대한 정초 귀납법으로 $`o(F(\mathrm{St}_h(X))) \ge \mathrm{rank}(X)`$를 보인다. 각 $`N`$에 대하여, 명제 3.5는 $`\mathrm{St}_h(X)`$에서 $`\mathrm{St}_h(X[N])`$로의 비어 있지 않은 경로를 준다. 보조정리 3.7에 의해 $`F`$는 그것을 1-Y의 비어 있지 않은 경로로 옮긴다. 보조정리 9.1(i)로부터 각 걸음은 자명하지 않으므로 $`F(\mathrm{St}_h(X[N])) \prec^+ F(\mathrm{St}_h(X))`$이다. 따라서

```math
o(F(\mathrm{St}_h(X))) \ge \sup_N \bigl(o(F(\mathrm{St}_h(X[N]))) + 1\bigr) \ge \sup_N \bigl(\mathrm{rank}(X[N]) + 1\bigr) = \mathrm{rank}(X)
```

이다 (마지막 등호는 사실 1.1).

마지막으로, 보조정리 3.6과 3.7로부터 다음이 성립한다.

- $`m \ge 1`$이면 $`F(\mathrm{St}_h(\mathrm{seed}(h+1)[m])) = E_{m-1}(q_{h+1})`$
- $`m = 0`$이면 $`F(\mathrm{St}_h(\mathrm{seed}(h+1)[0]))`$은 $`q_{h+1}`$의 접두사

어느 것이나 $`q_{h+1}`$의 진자손이다. 따라서

```math
\mathrm{rowLimit}(h) = \sup_m \bigl(\mathrm{rank}(\mathrm{seed}(h+1)[m]) + 1\bigr) \le \sup_m \bigl(o(F(\mathrm{St}_h(\mathrm{seed}(h+1)[m]))) + 1\bigr) \le o(q_{h+1})
```

를 얻는다. $`\square`$

**주의.** $`R_{h+1}`$ ($`h \ge 1`$)은 BMS의 생성 행렬이 아니다. 생성 행렬 위에서는 $`\prec^+`$가 전순서이며 (Goucher), 전개는 사전식 순서를 엄격하게 낮춘다. $`R_{h+1}`$의 제1열은 $`(1, 0, \ldots, 0)`$이고, 제2열 $`\pi_2`$의 제1행은 1이다. 따라서 $`R_{h+1}`$은 사전식 순서에서 $`\mathrm{seed}(2) = (0,0)(1,1)`$보다 작고, 높이는 2 이상이다. 만약 생성 행렬이라면 $`\mathrm{seed}(2)`$의 진자손이 되어, 높이는 1 이하여야 한다. 위의 논의는 BMS 전개의 경로만 쓰며, $`R_{h+1}`$의 BMS에서의 순위는 쓰지 않는다. 순위는 1-Y 측 ($`o`$)과 생성 행렬 측 ($`\mathrm{rank}`$)에서 따로따로 잰다.

## 4. 정리 B의 증명

$`Z_2 \subseteq \Pi^2_0\text{-}\mathsf{CA}_0`$ ($`\mathcal L_2`$의 부분)이므로 $`|Z_2| \le |\Pi^2_0\text{-}\mathsf{CA}_0|`$이다.

역방향으로는, $`\Pi^2_0\text{-}\mathsf{CA}_0`$가 $`\mathcal L_2`$의 문장 $`\theta`$에 대하여 $`Z_2`$의 보존적 확대임을 보인다. $`(\mathfrak N, \mathcal S) \models Z_2`$를 임의의 헨킨 모델로 한다. $`\mathcal C`$를 $`\mathfrak N \cup \mathcal S`$로부터의 매개변수가 있는 $`\mathcal L_2`$ 논리식으로 $`(\mathfrak N, \mathcal S)`$ 위에서 정의할 수 있는 $`\mathcal S`$의 부분집합 전체로 한다.

$`(\mathfrak N, \mathcal S, \mathcal C) \models \Pi^2_0\text{-}\mathsf{CA}_0`$를 확인한다. $`\Pi^2_0`$ 논리식에 나타나는 클래스의 매개변수 $`\mathcal X_i`$에 대하여, 원자식 $`Y \in \mathcal X_i`$를 그 정의식으로 바꾼다. 그러면 유형 2의 양화사를 포함하지 않는 $`\mathcal L_2`$ 논리식이 된다.

- 유형 1의 내포 공리는 $`Z_2`$의 내포 공리로부터 따른다.
- 유형 2의 내포 공리는, 얻어진 집합족이 정의 가능하므로 $`\mathcal C`$에 속한다는 것으로부터 따른다.
- 귀납법 공리는 $`(\mathfrak N, \mathcal S)`$에서 성립한다.

$`Z_2 \nvdash \theta`$이면, $`Z_2 + \lnot\theta`$의 모델을 이와 같이 확장하여 $`\Pi^2_0\text{-}\mathsf{CA}_0 + \lnot\theta`$의 모델을 얻는다. 따라서 $`\Pi^2_0\text{-}\mathsf{CA}_0 \nvdash \theta`$이다. $`\mathrm{WO}(\prec)`$는 $`\mathcal L_2`$의 문장이므로, 두 이론은 같은 $`\mathrm{WO}(\prec)`$를 증명하며, $`|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2|`$가 된다. $`\square`$

**주의.**

- 유형 1의 내포 공리를 $`\Pi^2_0`$보다 약한 식으로 제한한 버전에서는 이론이 약해질 뿐이다. 따라서 $`k=0`$이라는 답은 변하지 않는다.
- 첨자 $`0`$을 떼고 $`\mathcal L_3`$의 모든 논리식에 귀납법을 허용하면 위의 논의는 통하지 않는다. $`\mathsf{ACA}`$가 $`\mathsf{ACA}_0`$보다 강한 것과 마찬가지로, 강해질 가능성이 있다.

## 5. $`k \ge 1`$에 대하여

[upper.md](upper-ko.md)는 다음 상계의 증명의 개략을 준다.

```math
|\text{1-Y}| < |\Pi^2_1\text{-}\mathsf{CA}_0| .
```

$`k \ge 1`$이면 $`\Pi^2_k\text{-}\mathsf{CA}_0`$는 $`\Pi^2_1\text{-}\mathsf{CA}_0`$를 포함하므로 $`|\Pi^2_k\text{-}\mathsf{CA}_0| \ge |\Pi^2_1\text{-}\mathsf{CA}_0| \gt |\text{1-Y}|`$이다. 따라서 이 개략이 옳다면, $`|\Pi^2_k\text{-}\mathsf{CA}_0| \le |\text{1-Y}|`$를 만족하는 $`k`$는 $`0`$뿐이다.

개략 중 보조정리 A' (공급문으로부터 정초성을 이끄는 부분), 보조정리 C' ($`\Pi^2_1\text{-}\mathsf{CA}_0`$의 모델에서 공급문을 만족하는 집합을 만드는 부분), 그리고 그것들의 결합은 Lean으로 검사했다. 1-Y 전개의 정초성은 1y-wo-por의 Lean 증명을 쓴다.

하계 $`|Z_2|`$와 상계 $`|\Pi^2_1\text{-}\mathsf{CA}_0|`$ 사이는 넓다. 이하는 1-Y의 실제 강도에 대한 예상이며, 증명이 아니다.

1. 본고의 하계의 방법은 BMS를 경유하므로, $`|Z_2|`$ (BMS 전체의 순서수)를 넘는 하계를 주지 않는다. $`|Z_2|`$를 넘는 길은 TBMS (초한 Bashicu 행렬계)를 경유한다. Phyrion의 [WO-PTO-Lean](https://github.com/Phyrion1343/WO-PTO-Lean)은 $`\mathrm{otp}(\mathrm{BMS}) \lt \mathrm{otp}(\mathrm{TBMS}) \lt |\text{1-Y}|`$를 Lean으로 검사했다 (`TBMS.PTO.bms_tbms_oneY`). 거기서 $`\mathrm{otp}(\mathrm{TBMS})`$는 정렬 순서 위의 조작 $`L \mapsto F(L)`$에 대해 닫힌, $`\omega`$보다 큰 최소의 순서수이다 ($`F(L)`$은 $`L`$ 위에 BMS 같은 도식을 만든다. `TBMS.PTO.least_closed`). 이것은 $`\mathsf{ACA}_0 + \lbrace \mathrm{WO}(F^n(\omega)) : n \ge 1 \rbrace`$의 순서수이기도 하다 (`TBMS.PTO.exact_wo_pto`. 이론의 순서수는 1.4절에 가까운 형태로 정의되어 있다). 이 이론의 순서수는 $`|Z_2|`$를 넘지만, 그 공리는 순서 자체를 지명한다. 통상적인 형태의 이론에 대해서는 다음이 예상된다. $`F(L)`$은 $`Z_2 + \mathrm{WO}(L)`$에 대응하고, $`\mathrm{otp}(\mathrm{TBMS})`$는 $`\Pi^2_0\text{-}\mathsf{CA}_0'`$의 순서수이다. $`\Pi^2_0\text{-}\mathsf{CA}_0'`$는 $`\Pi^2_0\text{-}\mathsf{CA}_0`$에 “각 $`n`$에 대해, $`n`$번 거듭한 충족 클래스가 존재한다”를 더한 이론이다. 한 단계 아래 유형에서 이것은 $`\mathsf{ACA}_0'`$에 해당한다. $`\alpha \ge \omega`$일 때 $`\mathsf{ACA}_0 + \mathrm{WO}(\alpha)`$의 순서수는 $`\alpha`$보다 큰 최소의 $`\varepsilon`$ 수이고, 이 조작에 대해 닫힌 $`\omega`$보다 큰 최소의 순서수는 $`\varepsilon_\omega = |\mathsf{ACA}_0'|`$이다. 이 예상이 옳다면 $`|Z_2| \lt |\Pi^2_0\text{-}\mathsf{CA}_0'| \lt |\text{1-Y}|`$이다. 상계 $`|\Pi^2_0\text{-}\mathsf{CA}_0'| \le \mathrm{otp}(\mathrm{TBMS})`$에 빠져 있는 단계는 Goucher의 z2_eq_bm4의 $`|Z_2| \le \mathrm{otp}(\mathrm{BMS})`$ 방향의 상대화이다. 즉, $`Z_2 + \mathrm{WO}(L)`$에서의 최소원 원리의 도출로부터 $`F(L)`$의 어떤 점 아래로의 매장을 얻는 것이다. 이것은 Goucher의 증명 중 도출을 매장으로 바꾸는 방향이다 ([IntrinsicZ2Ranking.lean](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicZ2Ranking.lean)).
2. $`\Pi^2_1\text{-}\mathsf{CA}_0`$는 $`Z_2`$의 진리 클래스의 존재를 이끈다. 이것은 $`\mathsf{ACA}_0`$에 대한 $`\Pi^1_1\text{-}\mathsf{CA}_0`$의 위치 ($`\varepsilon_0`$에 대한 $`\psi_0(\Omega_\omega)`$)에 해당하며, $`|Z_2|`$로부터의 큰 도약이다.
3. 상계는 Lean으로 $`|\text{1-Y}| \le |T_{\lt\omega}| \le |\Pi^2_0\text{-}\mathsf{CA}_0^+|`$까지 내려갔다 ([upper.md](upper-ko.md) 7절). $`\Pi^2_0\text{-}\mathsf{CA}_0^+`$는 $`\mathsf{ACA}_0^+`$의 3계 유사물이다. 증명이 쓰는 재귀는 길이 $`\omega_1`$과 $`\omega`$의 것뿐이다. 선택 공리도 구성 가능 계층도 쓰지 않는다. Phyrion의 논문 10절도 정초성의 집합론적 증명이 구성 가능 계층과 진리 술어의 탑만 쓴다고 말한다.
4. 1-Y의 행 번호는 $`\omega\cdot \lambda + r`$ ($`\lambda`$는 층)의 형태를 취하며, 모두 $`\omega^2`$ 미만이다. BMS에서는 행의 수가 $`\omega`$에 도달한 곳에서 $`|Z_2|`$가 된다. $`\omega^2`$ 미만의 행은 $`Z_2`$ 위의 반복 (진리 클래스의 유한 번의 쌓아 올림과 그것을 $`\omega`$번 묶은 것)에 해당한다고 보는 것이 자연스럽다. 한 단계 아래 유형에서는 이런 종류의 반복은 $`\mathsf{ACA}_0^+`$ 정도에 머물며, $`\Pi^1_1\text{-}\mathsf{CA}_0`$에 미치지 못한다.
5. 1, 3, 4로부터 1-Y의 위치는 $`|\Pi^2_0\text{-}\mathsf{CA}_0'| \lt |\text{1-Y}| \le |\Pi^2_0\text{-}\mathsf{CA}_0^+|`$로 예상된다. 첫 번째 부등식은 예상이고, 두 번째는 Lean으로 검사했다. 한 단계 아래 유형에서 이것은 $`|\mathsf{ACA}_0'| = \varepsilon_\omega`$에서 $`|\mathsf{ACA}_0^+| = \varphi_2(\varepsilon_0)`$까지의 구간에 해당한다.

사용자가 $`\Pi^1_k`$를 의도하고 쓴 경우에는, 따름정리로부터 모든 $`k`$에서 $`|\Pi^1_k\text{-}\mathsf{CA}_0| \lt  |\text{1-Y}|`$가 성립한다.

## 6. 컴퓨터 검사

모두 `tools/`의 Node.js 스크립트이며, 결과는 `results/`에 있다.

| 스크립트 | 내용 | 범위 | 결과 |
|---|---|---|---|
| `check-engine.js` | 본고의 1-Y 구현 `oney.js`와 Phyrion의 독립 구현 `y1/engine.js`의 일치 | 길이 $`\le 7`$, 값 $`\le 9`$, $`N \le 3`$인 모든 수열 | 2,391,484건 일치, 불일치 0 |
| `check-onelayer.js` | 보조정리 3.1(c)(d) | 길이 $`\le 7`$, 값 $`\le 10`$인 one-layer 수열 5,957개, $`N \le 3`$ | 23,828건, 실패 0 |
| `check-onelayer-desc.js` | 보조정리 3.1, $`q_m`$의 자손이 one-layer | $`m \le 6`$, 길이 $`\le 11`$, $`N \le 3`$ | 208,609개 수열·834,436건, 실패 0 |
| `check-seeds.js` | 보조정리 3.6 | $`m, h \le 14`$ | 269건, 실패 0 |
| `check-stair-any.js` | 보조정리 3.3, 3.4 (임의의 행렬) | $`h=2`$: 4열·값 $`\le 3`$, $`h=3`$: 4열·값 $`\le 2`$, $`h=4`$: 3열·값 $`\le 3`$, $`h=5`$: 3열·값 $`\le 2`$ | 31,872,991개 행렬, 실패 0 |
| `check-simulation.js` | 보조정리 3.6, 명제 3.5, 보조정리 3.7을 생성 행렬로 처음부터 끝까지 이어서 검사 | 아래 표 | 실패 0 |

`check-simulation.js`는 $`\mathrm{seed}(h+1)`$의 진자손 $`X`$ (전개 인수 $`\le 3`$)와 $`N \le 3`$에 대하여 다음을 확인한다.

- 경로의 각 행렬 $`M`$에서 $`D(F(M)) = M`$이고 $`F(M)`$이 one-layer이다.
- $`E_N(F(M)) = F(M[N])`$이다.
- 경로의 종점이 $`\mathrm{St}_h(X[N])`$이다.

| $`h`$ | 열 수의 상한 | 행렬의 수 | 경우 A / B / C | 실패 |
|---|---|---|---|---|
| 1 | 10 | 283 | 129 / 154 / 0 | 0 |
| 2 | 10 | 34,348 | 2,456 / 31,892 / 0 | 0 |
| 3 | 10 | 882,253 | 20,689 / 538,949 / 322,615 | 0 |
| 4 | 8 | 234,960 | 4,246 / 106,831 / 123,883 | 0 |
| 5 | 7 | 45,866 | 659 / 14,050 / 31,157 | 0 |

$`h = 4`$에서 열 수의 상한 10인 실행은 50분 제한으로 중단했다. 중단할 때까지 실패 출력은 없었다.

경우 A는 $`m_0(X)`$가 정의되지 않는 경우, B는 $`m_0(X) \ge h-2`$, C는 $`m_0(X) \lt  h - 2`$ (보조정리 3.4(iv)의 단계를 1회 이상 거친다)인 경우이다.

## 7. 참고 문헌

1. hzyhhzy, *proof-theoretic-ordinal-results* (bms-bounds). <https://github.com/hzyhhzy/proof-theoretic-ordinal-results>
2. A. P. Goucher, *z2_eq_bm4*. <https://github.com/apgoucher/z2_eq_bm4> (rev fd800eccc0d345f9d23dddbe86781d92c0de86b0)
3. Phyrion, *1Y-Well-Ordering-Lean* (논문 PDF, 0Y-BMS-equivalence-proof.md, `y1/engine.js`). <https://github.com/Phyrion1343/1Y-Well-Ordering-Lean>
   ZFC에서의 정초성 증명: <https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/blob/main/research/1y-zfc-well-ordering-proof.md>
4. koteitan, *1y-wo-por*, study/05-1y-mountain.md. <https://github.com/koteitan/1y-wo-por>
5. R. Hunter, BMS의 정초성. <https://arxiv.org/abs/2307.04606>
6. MathOverflow 518288. <https://mathoverflow.net/q/518288>
7. Phyrion, *WO-PTO-Lean* (TBMS, WO-PTO에 의한 이론의 순서수). <https://github.com/Phyrion1343/WO-PTO-Lean> (rev b13ce446d7a25b6e7fe380502cfd370020b020e1)
