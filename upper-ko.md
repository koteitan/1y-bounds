[← Back](README-ko.md) | [Chinese (Simplified)](upper-zh-hans.md) | [Chinese (Traditional)](upper-zh-hant.md) | [English](upper.md) | [Japanese](upper-ja.md) | [Korean](upper-ko.md)

# 1-Y의 상계: $`|\text{1-Y}| \lt |\Pi^2_1\text{-}\mathsf{CA}_0|`$ (증명의 개략)

[lower.md](lower-ko.md)의 하계와 합치면 다음 부등식이 된다.

```math
|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2| < |\text{1-Y}| < |\Pi^2_1\text{-}\mathsf{CA}_0| < |Z_3| .
```

$`|\Pi^x_y\text{-}\mathsf{CA}_0|`$ 형태의 상계로는 $`x = 2`$, $`y = 1`$을 잡을 수 있다. $`y = 0`$은 하계이다. 따라서 $`|\Pi^2_k\text{-}\mathsf{CA}_0| \le |\text{1-Y}|`$를 만족하는 최대의 $`k`$는 $`0`$이다.

**상태.**

- 증명은 순서 $`P`$의 구성 (1절), 보조정리 A' (3절), 보조정리 C' (5절)와 그것들의 결합 (6절)으로 이루어진다.
- 1절의 $`|\text{1-Y}| \lt \mathrm{otp}(P)`$, 보조정리 A', 보조정리 C', 결합은 Lean으로 검사했다 ([docs/plan.md](docs/plan-ko.md)). Lean의 정리 `OneYBounds.upperBound`는 가정 없이 목표 부등식을 결론짓는다.
- 전개의 정초성은 [1y-wo-por](https://github.com/koteitan/1y-wo-por)에서 Lean으로 증명되어 있다 (`Por.expansion_wellFounded`). 유형 이론에서의 증명이므로 강도의 상계에는 쓸 수 없지만, 1절의 바깥쪽 사실로 쓰는 것은 문제없다. Lean 프로젝트는 이 정리를 import하여 쓴다.
- Phyrion은 $`Z_3`$에서의 상계를 미확정으로 두고 있다 ([1y-well-ordering-proof.md](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/blob/main/research/1y-well-ordering-proof.md) 첫머리). 본고의 개략이 옳다면, 그보다 강한 상계가 된다.

의미 층에는 1y-wo-por의 관계 $`R`$를 쓴다. 1y-wo-por는 Phyrion의 증명 ([Phyrion1343/1Y-Well-Ordering-Lean](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean))의 조합 층을 그대로 쓰고, 의미 층을 patterns of resemblance에 의한 관계로 바꾸어, 1-Y의 정초성을 Lean으로 증명한 것이다. $`\Pi^2_k\text{-}\mathsf{CA}_0`$와 $`|T|`$의 정의는 [lower.md의 1.4절](lower-ko.md#14-이론과-증명론적-순서수)과 같다. $`\Pi^2_0\text{-}\mathsf{CA}_0`$의 정의는 [pi20-ca0-definition.md](pi20-ca0-definition-ko.md)에 있다.

## 1. 증명의 형태

```math
|\text{1-Y}| \lt \mathrm{otp}(P) \le |\Pi^2_1\text{-}\mathsf{CA}_0| .
```

**트리와 순서.** $`\mathcal T`$를 다음 유한열 $`\sigma`$ 전체의 트리로 한다.

```math
\sigma = \bigl(D_0, (D_1, \pi_1), (D_2, \pi_2), \ldots\bigr) \quad (\text{유한열})
```

각 $`D_l`$은 비어 있지 않은 도식 (1-Y 수열의 산을 나타내는 유한 그래프)이며, $`l \ge 1`$인 $`\pi_l`$은 단계 $`(D_{l-1}, D_l)`$의 증명서로서 검사기에 수리되는 것이다 (3절). $`P`$는 $`\mathcal T`$의 Kleene–Brouwer 순서를 $`\mathbb N`$으로 옮긴 것이다. $`\mathcal T`$의 부호가 아닌 수는 모든 노드보다 아래에, 수의 대소로 늘어놓는다.

**바깥쪽 사실.** 다음을 Lean의 유형 이론에서 보였다.

- $`P`$는 산술적인 논리식으로 표현되는 재귀적 선형 순서이다.
- 비어 있지 않은 수열 $`s`$와 $`N`$에 대하여 $`s[N]`$이 비어 있지 않으면, 단계 $`(D(s), D(s[N]))`$에 수리되는 증명서가 있다. 여기서 $`D(s)`$는 $`s`$의 산의 도식이다.
- 생성된 수열의 집합 $`G`$에서 $`t \lt_{\mathrm{lex}} s`$이면, 어떤 $`N`$에서 $`t \le_{\mathrm{lex}} s[N]`$이다. 여기에는 전개의 정초성을 쓴다.
- 이상으로부터 $`\mathrm{otp}(P) \gt |\text{1-Y}|`$이다.

**나머지.** $`\mathrm{otp}(P) \le |\Pi^2_1\text{-}\mathsf{CA}_0|`$를 위해서는 $`\Pi^2_1\text{-}\mathsf{CA}_0`$가 $`P`$의 정초성 $`\mathrm{WO}(P)`$ (집합에 대한 최소원 원리)를 증명하면 된다. 완전성 정리에 의해, $`\Pi^2_1\text{-}\mathsf{CA}_0`$의 모든 모델 $`M`$에서 $`\mathrm{WO}(P)`$가 성립함을 보이면 된다. $`M`$에서 클래스를 제외한 구조 $`M_2`$는 $`Z_2`$의 모델이며, $`\mathrm{WO}(P)`$는 $`M`$과 $`M_2`$에서 같은 집합에 대해 진술한다. 그래서 다음 두 가지를 보인다.

- 보조정리 C': $`M_2`$에 공급문 $`\mathsf S`$를 만족하는 집합이 있다 (5절).
- 보조정리 A': $`Z_2 + \mathsf S`$의 모든 모델에서 $`\mathrm{WO}(P)`$가 성립한다 (3절).

## 2. 의미 층: 1y-wo-por의 관계 R

정의는 1y-wo-por의 [설계 노트](https://github.com/koteitan/1y-wo-por/blob/main/notes/01-design.md)의 3절과 같다. 단, 층의 첨자를 $`i`$, $`j`$로 쓴다.

**구조.** 높이 $`\gamma`$, 단계 $`(i,\eta) \in \mathbb N \times \mathrm{Ord}`$의 구조를 다음으로 정한다.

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

**관계.**

```math
R(i,\eta,a,b) :\iff \eta \le a \lt b \ \land\ \mathfrak A^{a}_{i,\eta} \preccurlyeq_{\Sigma_1} \mathfrak A^{b}_{i,\eta} .
```

우변은 단계 $`(i,\eta)`$의 언어의 모든 $`\Sigma_1`$ 논리식과 $`a`$ 미만의 모든 매개변수에 대하여, 두 구조에서의 참거짓이 일치한다는 것이다. $`R`$는 (상단 $`b`$, 층 $`i`$, 첨자 $`\eta`$)의 사전식 순서에 의한 정초 재귀로 정해진다. 정의가 읽는 $`R`$의 값은 모두 키가 작다.

**성질.** 1y-wo-por는 다음을 보였다.

- 추이성, $`R(i,\eta,a,b) \Rightarrow a \lt b`$, 약화 ($`\eta' \lt \eta`$이고 $`R(i,\eta,p,q)`$이면 $`R(i,\eta',p,q)`$).
- 유한 반영: 유한 도식의 레이블링 $`f`$가 어떤 상단에 대한 요구를 만족하면, 도식을 표현하는 레이블링 $`f'`$로서 $`\mathrm{cut}`$보다 아래에서는 $`f`$와 일치하고, 값이 모두 $`f(\mathrm{cut})`$ 미만이며, 같은 요구를 상단 $`f(\mathrm{cut})`$에 대해 만족하는 것이 있다.
- 사슬: 어떤 $`c_0 \lt c_1 \lt \cdots \lt \omega_1`$이 모든 $`i`$와 $`r \le p \lt q`$에 대하여 $`R(i, c_r, c_p, c_q)`$를 만족한다.

**사슬 만드는 법.** 상단 $`\kappa`$를 고정하고, 주변 구조와 좋은 점을 다음으로 정한다. 1y-wo-por에서는 $`\kappa = \omega_1`$이다.

```math
\mathfrak B_\kappa = \bigl(\kappa;\ \lt,\ (\mathrm{Rel}_j)_{j \in \mathbb N},\ (\mathrm{Top}^\kappa_j)_{j \in \mathbb N}\bigr), \qquad \mathrm{Top}^\kappa_j(\xi,x) :\iff R(j,\xi,x,\kappa)
```

```math
\mathrm{Good}(\delta) :\iff \mathfrak B_\kappa{\restriction}\delta \preccurlyeq_{\Sigma_1} \mathfrak B_\kappa
```

1. 상단의 절대성: $`\mathrm{Good}(\delta)`$이고 $`\delta \lt \kappa`$이면, 모든 $`j`$와 $`\zeta, x \lt \delta`$에 대하여 $`R(j,\zeta,x,\delta) \iff R(j,\zeta,x,\kappa)`$이다. $`(j,\zeta)`$에 대한 귀납법으로 보인다.
2. 따라서 $`\delta \lt \delta'`$가 모두 $`\mathrm{Good}`$이면, 모든 $`i`$와 $`\eta \le \delta`$에 대하여 $`R(i,\eta,\delta,\delta')`$이다.
3. $`\Sigma_1`$ 논리식 $`\varphi`$와 매개변수 $`\vec u`$에 대하여, $`h(\varphi,\vec u)`$를 $`\mathfrak B_\kappa \models \varphi(\vec u)`$이면 증인을 잡을 수 있는 최소의 높이, 그렇지 않으면 $`0`$으로 한다. $`\mathrm{next}(\gamma) = \max\bigl(\gamma, \sup_{\varphi, \vec u \lt \gamma} h(\varphi,\vec u)\bigr) + 1`$, $`\lambda(\gamma) = \sup_m \mathrm{next}^m(\gamma)`$로 둔다. $`\lambda(\gamma) \lt \kappa`$이면 $`\mathrm{Good}(\lambda(\gamma))`$이다.
4. $`c_0 = \lambda(0)`$, $`c_{n+1} = \lambda(c_n)`$으로 한다.

3의 $`\lambda(\gamma) \lt \omega_1`$에는 $`\omega_1`$의 정칙성 (선택 공리)을 쓴다. 보조정리 C'에서는 이 부분을 교체한다.

## 3. 공급문과 보조정리 A'

**공급문.** $`\mathsf S`$는 다음 주장이다.

> 집합 $`\alpha \subseteq \mathbb N`$, 관계 $`{\prec} \subseteq \alpha^2`$, $`R \subseteq \mathbb N \times \alpha^3`$, 열 $`c : \mathbb N \to \alpha`$가 존재하여 다음을 만족한다.
>
> - (S1) $`\prec`$는 추이적이며, $`\alpha`$와 교차하는 집합에는 $`\prec`$의 극소원이 있다.
> - (S2) $`R(i,\eta,a,b)`$이면 $`a \prec b`$이다. $`\eta' \prec \eta`$이고 $`R(i,\eta,p,q)`$이면 $`R(i,\eta',p,q)`$이다.
> - (S3) 모델 안의 모든 도식 (크기가 비표준이어도 된다)에 대하여 유한 반영이 성립한다.
> - (S4) $`c_0 \prec c_1 \prec \cdots`$이며, 모든 $`i`$와 $`r \le p \lt q`$에 대하여 $`R(i, c_r, c_p, c_q)`$이다.

(S1)은 $`\Pi^1_1`$이고 나머지는 산술적이므로, $`\mathsf S`$는 $`\Sigma^1_2`$ 문장이다. ZFC에서는 2절의 $`R`$와 사슬을 $`\rho = \sup_n c_n`$ 미만으로 제한한 것이 $`\mathsf S`$를 만족한다.

**보조정리 A'.** $`Z_2 + \mathsf S`$의 모든 모델에서 $`\mathrm{WO}(P)`$가 성립한다. Lean으로 검사했다.

*증명.*

**증명서.** 1y-wo-por의 1단계 보조정리 (전개한 도식에도 끝 레이블이 작은 표현이 있다)는 레이블 구조의 4가지 성질 (추이성, $`R`$로부터 $`\prec`$, 약화, 유한 반영)만 쓰며, 정초성을 쓰지 않는다. 이 4가지를 추론 규칙으로 하고 도식의 변을 가정으로 하는 체계에서, 기호 항으로부터 구조를 자유롭게 생성하면 4가지 성질을 만족한다. 거기에 1단계 보조정리를 적용하여, 얻어진 도출을 명시적으로 적은 것이 증명서이다. 증명서는 행의 열이며, 각 행은 4가지 규칙의 1회 적용이거나 가정이다. 검사기는 각 행의 전제가 앞의 행에 있는지와 마지막 사실의 형태를 조사한다. 이것은 산술적 술어이다. Goucher는 BMS (BM4)에서 같은 방법을 썼다.

**건전성.** $`Z_2 + \mathsf S`$의 모델 안에서, 도식 $`D`$의 표현 $`g`$와 단계 $`(D, D')`$에 수리된 증명서가 있으면, $`D'`$의 표현 $`g'`$로서 끝 레이블이 $`g`$의 끝 레이블보다 $`\prec`$에서 작은 것이 있다. 증명은 행에 대한 귀납법이다. 증명서의 길이는 비표준이어도 된다. 귀납법의 가정은, 항에서 레이블로의 함수 $`E`$ (집합)로서 여기까지의 행의 사실이 $`E`$ 아래에서 참이 되는 것이 있다는 것이다. 유한 반영의 행에서 새 항이 나타나면, (S3)으로 증인을 잡아 $`E`$를 넓힌다.

**최소원.** 집합 $`X`$가 비어 있지 않고, $`P`$의 최소원을 갖지 않는다고 하자.

1. $`X`$는 $`\mathcal T`$의 부호가 아닌 수를 포함하지 않는다. 포함한다면, 그중 최소의 수가 $`P`$의 최소원이 된다.
2. $`Q`$를, $`X`$의 어떤 원소가 연장하고 $`X`$의 어느 원소도 그보다 왼쪽에 없는 노드의 집합으로 한다. $`Q`$는 산술적으로 정의할 수 있다. 뿌리는 $`Q`$에 속한다. $`Q`$의 노드에는 $`Q`$에 속하는 자식이 있다. $`X`$의 원소 중 그 노드를 진연장하는 것의 다음 항의 최솟값을 잡으면 된다.
3. $`Y`$를 $`Q`$의 뿌리가 아닌 노드의 마지막 도식의 표현의 끝 레이블 전체로 한다. $`Y`$의 정의는 표현 (집합)에 대한 양화를 포함하지만, $`Z_2`$의 내포 공리는 모든 논리식에 대해 성립한다.
4. 뿌리의 자식의 도식은 (S4)의 사슬로 표현할 수 있으므로 $`Y`$는 비어 있지 않다. 건전성에 의해, $`Y`$의 어느 원소에도 그보다 $`\prec`$에서 작은 $`Y`$의 원소가 있다. 이것은 (S1)에 반한다. $`\square`$

무한 경로는 만들지 않는다. 1-Y의 조합 층 (약 29,000행)을 모델 안에서 다시 증명할 필요도 없다.

## 4. 3계 ATR

**보조정리 B.** $`\Pi^2_1\text{-}\mathsf{CA}_0`$에서 다음이 성립한다. $`\Lambda`$를 클래스 위의 정렬 순서 (예컨대 $`\omega \times \omega_1`$, 순서수는 WO 부호로 나타낸다)로 하고, $`\mathcal C`$를 실수의 부호로 주어진 클래스 구조로 한다. 이때 각 단계에서 직전까지의 술어를 더한 구조의 완전한 충족 클래스를 잡는 계층 $`(\mathcal K_\tau)_{\tau \in \Lambda}`$가 단 하나 존재한다. 마지막 단계 위에서 한 번 더 충족 클래스를 잡을 수도 있다.

*개략.* $`\Pi^1_1\text{-}\mathsf{CA}_0 \vdash \mathsf{ATR}_0`$의 증명을 한 단계 위의 유형에서 행한다.

1. **한 단계의 충족 클래스.** 복잡도 $`d`$까지의 부분 충족 클래스는 $`\Pi^2_0`$ 내포 공리와 $`d`$에 대한 집합 귀납법으로 존재하며, 유일하다. 전체 충족 클래스는 “어떤 부분 충족 클래스에 속한다” ($`\Sigma^2_1`$)로도 “모든 부분 충족 클래스에 속한다” ($`\Pi^2_1`$)로도 쓸 수 있다. 따라서 $`\Pi^2_1`$ 내포 공리로 존재한다.
2. **유일성.** 두 계층이 어긋나는 단계의 모임은 $`\Pi^2_0`$ 내포 공리로 클래스가 된다. 그 최소원을 잡으면 모순이다.
3. **존재.** 계층이 존재하는 단계의 모임 $`F`$는 $`\Sigma^2_1`$이다. 그 여집합은 $`\Pi^2_1`$ 내포 공리로 클래스가 된다. WO 부호의 클래스에는 최소원이 있으므로 (내포 공리로 $`\lbrace d : w{\upharpoonright}d \cong \text{어떤 클래스의 원소} \rbrace`$를 만든다), 여집합이 비어 있지 않으면 최소의 단계 $`\tau`$를 잡을 수 있다. $`\tau`$ 미만의 계층은 유일성에 의해 $`\Sigma^2_1 = \Pi^2_1`$인 식으로 이어 붙일 수 있고, 1을 쓰면 $`\tau`$까지도 늘릴 수 있다. 이것은 모순이다. $`\square`$

5절에서 쓰는 것은 각 단계가 앞 단계를 매개변수로 하는 $`\Pi^2_0`$ 작용소이고, 충족 클래스를 잡지 않는 경우이다. 거기서는 1이 필요 없다.

## 5. 보조정리 C'

**보조정리 C'.** $`\Pi^2_1\text{-}\mathsf{CA}_0`$의 모델 $`M`$에서 클래스를 제외한 구조 $`M_2`$에는 $`\mathsf S`$를 만족하는 집합이 있다. Lean으로 검사했다.

$`M`$ 안에서 생각한다. 가산 순서수는 WO 부호 (실수)로 나타낸다. $`\kappa`$를 가산 순서수 전체 (WO 부호의 클래스)로 한다. 선택 공리도 $`L`$도 쓰지 않는다.

**R의 하향 절반.** 2절의 $`R`$ 대신 그 하향 절반 $`R^-`$를 쓴다.

- 층 $`i`$의 질의 $`\Phi`$는 도식 (크기와 원자의 열), 절단점 $`\mathrm{cut}`$, 상단에 대한 요구의 열의 조이다. 원자 $`(l,r,p,c)`$는 $`r \le p \lt c`$를 만족한다. 요구 $`(l,r,p)`$는 $`l \le i`$, $`r \le p`$를 만족하며, $`l = i`$이면 $`r \lt \mathrm{cut}`$이다.
- 매개변수 $`f`$는 $`\mathrm{cut}`$ 미만의 열에 순서수를 할당하는 함수이다.
- $`\Phi`$가 $`f`$에 대해 높이 $`\gamma`$에서 성립한다 ($`\mathrm{Sat}_\gamma(\Phi,f)`$)는 것은, $`\mathrm{cut}`$ 미만에서 $`f`$와 일치하고 값이 모두 $`\gamma`$ 미만인 증가 함수 $`g`$로서, 각 원자에 대해 $`R^-(l, g(r), g(p), g(c))`$, 각 요구에 대해 $`R^-(l, g(r), g(p), \gamma)`$가 되는 것이 있다는 것이다. $`g`$를 증인이라고 한다.

```math
R^-(i,\eta,x,y) :\iff \eta \le x \lt y \land \forall \Phi\, \forall f\, \bigl(\mathrm{Sat}_y(\Phi,f) \Rightarrow \mathrm{Sat}_x(\Phi,f)\bigr)
```

여기서 $`\Phi`$는 층 $`i`$의 질의 전체를 범위로 하고, $`f`$는 값이 $`x`$ 미만이며 층 $`i`$의 요구 $`(i,r,p)`$의 뿌리 $`f(r)`$가 $`\eta`$ 미만인 매개변수 전체를 범위로 한다. $`\mathrm{Sat}_\gamma`$는 $`\mathfrak A^\gamma_{i,\eta}`$의 양의 존재 논리식 (원자는 $`\mathrm{Rel}_l`$, 요구는 $`\mathrm{Top}`$)이다. $`R^-(i,\eta,x,y)`$는 $`\mathfrak A^x_{i,\eta} \preccurlyeq_{\Sigma_1} \mathfrak A^y_{i,\eta}`$ 중 $`y`$에서 $`x`$로의 방향을 이 형태의 논리식으로 한정한 것이다. $`\mathrm{Sat}_y`$가 읽는 $`R^-`$의 값은 모두 2절의 키의 순서에서 작다.

1. **가산 높이의 R.** WO 부호 위에서 $`R^-`$는 키의 순서를 따르는 초한 재귀로 정해진다. 각 단계는 산술적이므로 $`Z_2`$의 모델 안에서 할 수 있다. (S1)–(S3)은 모든 $`Z_2`$의 모델의 모든 WO 부호에 대하여 성립한다. 여기까지는 Lean으로 검사했다. 시작 절편이 동형인 부호 위의 $`R^-`$는 동형으로 서로 옮겨지므로, $`R^-`$를 가산 순서수 위의 관계로 볼 수 있다.

2. **보조정리 D (좋은 점의 사슬).** 상단 $`\beta`$의 좋은 점을 $`\mathrm{Good}_\beta(\delta) :\iff \delta \lt \beta \land \forall i\ R^-(i,\delta,\delta,\beta)`$로 한다. $`\delta \lt \delta'`$가 모두 $`\mathrm{Good}_\beta`$이면, 모든 $`i`$와 $`\eta \le \delta`$에 대하여 $`R^-(i,\eta,\delta,\delta')`$이다.

   *증명.* $`\Phi`$를 층 $`i`$의 질의, $`f`$를 값이 $`\delta`$ 미만이고 뿌리가 $`\eta`$ 미만인 매개변수로 하고, $`\mathrm{Sat}_{\delta'}(\Phi,f)`$의 증인 $`g`$를 잡는다. $`g`$의 요구 $`(l,r,p)`$에 대하여 $`R^-(l, g(r), g(p), \delta')`$이다. 여기서 $`R^-(l, g(r), g(p), \beta)`$가 나온다. 실제로, 층 $`l`$의 질의가 높이 $`\beta`$에서 성립하면, 그것을 층 $`l+1`$의 질의로 보고 $`\mathrm{Good}_\beta(\delta')`$를 쓰면 높이 $`\delta'`$에서 성립하고, $`R^-(l, g(r), g(p), \delta')`$에 의해 높이 $`g(p)`$에서 성립한다. 따라서 $`g`$는 $`\mathrm{Sat}_\beta(\Phi,f)`$의 증인이다. $`\mathrm{Good}_\beta(\delta)`$에 의해 $`\mathrm{Sat}_\delta(\Phi,f)`$이다. $`\square`$

   따라서 $`\mathrm{Good}_\beta`$인 점의 증가열은 (S4)를 만족한다.

3. **상단 술어.** $`\mathrm{Top}_i(\eta,x)`$를 $`(i,\eta) \in \mathbb N \times \kappa`$의 사전식 순서에 의한 재귀로 정한다.

   $`\mathrm{Top}_i(\eta,x) :\iff \eta \le x \land \forall \Phi\ \forall f\ \bigl(\mathrm{Sat}_\kappa(\Phi,f) \Rightarrow \mathrm{Sat}_x(\Phi,f)\bigr)`$

   $`\mathrm{Sat}_\kappa(\Phi,f)`$는 값이 가산 순서수인 증인 $`g`$로서 요구를 $`\mathrm{Top}_l(g(r), g(p))`$로 만족하는 것이 있다는 것이다. 읽는 단계 $`(l, g(r))`$은 모두 $`(i,\eta)`$보다 앞에 있다. 각 단계는 앞 단계를 매개변수로 하는 $`\Pi^2_0`$ 작용소이므로, 보조정리 B에 의해 $`\mathrm{Top}`$은 클래스로서 존재한다. 이하 $`R^-(i,\eta,x,\kappa)`$는 $`\mathrm{Top}_i(\eta,x)`$를 뜻하는 것으로 읽고, $`\mathrm{Good}_\kappa(\delta) :\iff \forall i\ \mathrm{Top}_i(\delta,\delta)`$로 한다.

4. **보조정리 E (상단의 교체).** $`\tau`$를 가산 순서수 또는 $`\kappa`$로 하고, $`\nu \lt \tau`$로 한다. 매개변수의 값이 $`\nu`$ 미만인 질의가 높이 $`\tau`$에서 성립하면, 값이 $`\nu`$ 미만인 증인을 잡을 수 있다고 하자. 이때 $`\eta \le x \lt \nu`$이면 $`R^-(i,\eta,x,\nu) \iff R^-(i,\eta,x,\tau)`$이고, $`\mathrm{Good}_\tau(\nu)`$이다.

   *증명.* 동치는 $`(i,\eta)`$에 대한 귀납법으로 보인다. 층 $`i`$에서 뿌리가 $`\eta`$ 미만인 질의에 대하여, $`\mathrm{Sat}_\nu`$는 값이 $`\nu`$ 미만이고 요구를 상단 $`\nu`$의 $`R^-`$로 만족하는 증인이 있다는 것이다. 귀납법의 가정에 의해, 이것은 요구를 상단 $`\tau`$의 $`R^-`$로 만족하는 것과 같다. 가정에 의해, 이것은 $`\mathrm{Sat}_\tau`$와 동치이다. 따라서 $`R^-(i,\eta,x,\nu)`$와 $`R^-(i,\eta,x,\tau)`$의 정의는 일치한다. $`\mathrm{Good}_\tau(\nu)`$도 동치를 요구에 써서 같은 방식으로 보일 수 있다. $`\square`$

5. **이름.** 다음 연산으로 만드는 항의 값을 이름이라고 한다.
   - 최소 증인의 높이 $`h_\tau(\Phi,f)`$: $`\mathrm{Sat}_\tau(\Phi,f)`$가 성립할 때, 값이 모두 $`h`$ 이하인 증인 (요구는 상단 $`\tau`$)을 잡을 수 있는 최소의 $`h`$. $`\tau`$는 $`\kappa`$ 또는 항의 값이며, $`f`$의 값은 항의 값이다.
   - 다음 좋은 점: 항의 값 $`\gamma`$보다 큰 최소의 $`\mathrm{Good}_\tau`$인 점. $`\tau`$는 $`\kappa`$ 또는 항의 값이다.

   항은 수로 번호가 매겨지며, 항의 값은 $`\mathrm{Top}`$을 매개변수로 하는 $`\Pi^2_0`$ 논리식으로 정해진다. 최소 증인은 순서수이므로 선택 없이 정해진다. 이름의 순서 (항의 값의 대소)는 내포 공리로 집합이 된다. $`f`$의 값에 이름이 있으면, 그 이름의 유한열 (모델 안에서 유한)은 내포 공리와 귀납법으로 잡을 수 있다.

   **첫 간극.** 이름이 없는 최소의 가산 순서수 $`\nu_0`$가 있다. 나아가 다음 중 하나가 성립한다.
   - (a) 이름은 모두 $`\nu_0`$ 미만이다.
   - (b) $`\nu_0`$보다 큰 최소의 이름 $`\nu_1`$이 있으며, $`\nu_1`$ 미만의 이름은 $`\nu_0`$ 미만의 것뿐이다.

   이름이 없는 가산 순서수가 있는 것은, 모두에 이름이 있다면 이름의 순서의 순서형 (가산 순서수)이 자기 자신보다 커지기 때문이다. Goucher는 z2_eq_bm4에서 BM4의 씨앗을 선택 공리 없이 만드는 데 같은 방법을 썼다 ([FirstGap.lean](https://github.com/apgoucher/z2_eq_bm4/blob/master/Z2BM4/Converse/FirstGap.lean)의 `firstGap`과 `nextNamed`).

6. **사슬.** $`\nu_0`$ 미만의 순서수에는 모두 이름이 있다.
   - 경우 (a): $`\tau = \kappa`$, $`\beta = \nu_0`$로 한다. $`h_\kappa(\Phi,f)`$는 이름이므로 $`\nu_0`$ 미만이다. 보조정리 E에 의해 $`\mathrm{Good}_\kappa(\nu_0)`$이고, $`\delta \lt \nu_0`$에 대하여 $`\mathrm{Good}_\kappa(\delta) \iff \mathrm{Good}_{\nu_0}(\delta)`$이다.
   - 경우 (b): $`\tau = \beta = \nu_1`$로 한다. $`h = h_{\nu_1}(\Phi,f)`$는 이름이며, 높이 $`\nu_1`$인 증인의 값의 최댓값 이하이므로 $`\nu_1`$ 미만이다. (b)에 의해 $`h`$는 $`\nu_0`$ 미만이다. 보조정리 E에 의해 $`\mathrm{Good}_{\nu_1}(\nu_0)`$이다.

   어느 경우에도 $`\gamma \lt \nu_0`$의 다음 $`\mathrm{Good}_\tau`$인 점은 이름을 가지며, $`\nu_0`$ 이하이므로 $`\nu_0`$ 미만이고, $`\mathrm{Good}_\beta`$이다. 따라서 $`\mathrm{Good}_\beta`$인 점은 $`\nu_0`$ 아래에서 비유계이다. $`c_0`$를 최소의 $`\mathrm{Good}_\beta`$인 점, $`c_{n+1}`$을 $`c_n`$보다 큰 최소의 $`\mathrm{Good}_\beta`$인 점으로 한다. 이것은 $`\beta+1`$의 WO 부호 위의 $`R^-`$로부터 산술적으로 정해지므로, $`c`$는 집합이다.

7. **S.** $`\alpha`$를 $`\beta+1`$의 WO 부호의 영역, $`\prec`$를 그 순서, $`R`$를 그 위의 $`R^-`$, $`c`$를 6의 열로 한다. (S1)–(S3)은 1에 의한다. (S4)는 6과 보조정리 D에 의한다. $`\square`$

**선택 공리를 쓰지 않는다는 것.** 1y-wo-por는 $`\omega_1`$의 정칙성 (선택 공리)을 2절의 3에서 쓴다. $`\Pi^2_1\text{-}\mathsf{CA}_0`$에는 클래스의 선택 공리가 없으며, $`\omega_1`$의 정칙성도 증명하지 않는다. Feferman–Lévy의 모델에서는 $`\omega_1`$의 공종도가 $`\omega`$이지만, 그 $`(\mathbb N, \mathcal P(\mathbb N), \mathcal P(\mathcal P(\mathbb N)))`$는 내포 공리를 모두 만족하기 때문이다. 여기서는 폐포점 대신 이름의 첫 간극을 쓴다. 이름은 수로 번호가 매겨지고 최소 증인은 선택 없이 정해지므로, 선택 공리도 $`L`$도 필요 없다.

## 6. 결론

**정리 (개략).** $`\Pi^2_1\text{-}\mathsf{CA}_0`$는 $`P`$의 정초성을 증명한다. 따라서 $`|\text{1-Y}| \lt \mathrm{otp}(P) \le |\Pi^2_1\text{-}\mathsf{CA}_0|`$이다.

*증명.* 보조정리 C'와 보조정리 A'에 의해 $`\Pi^2_1\text{-}\mathsf{CA}_0`$의 모든 모델에서 $`\mathrm{WO}(P)`$가 성립한다. 완전성 정리에 의해 도출이 있다. 1절의 바깥쪽 사실과 합친다. 보조정리 C'와 이 결합은 Lean으로 검사했다 (`Supplied.lemmaC`, `OneYBounds.upperBound`). $`\square`$

**주의.**

- $`\Pi^2_1`$ 내포 공리를 쓰는 것은 보조정리 B (3계 ATR)뿐이고, 보조정리 C'가 보조정리 B를 쓰는 것은 두 재귀뿐이다. 따라서 상계는 3계 $`\mathsf{ATR}_0`$와 그보다 약한 이론 $`T_{\mathrm{1Y}}`$에서도 성립한다. 7절을 보라 (Lean으로 검사했다).
- $`\Pi^2_0\text{-}\mathsf{CA}_0`$로는 부족하다. 이것은 $`Z_2`$의 보존적 확대이며, $`|Z_2| \lt |\text{1-Y}|`$이기 때문이다.

## 7. $`Z_2`$와 $`\Pi^2_1\text{-}\mathsf{CA}_0`$ 사이

**$`k`$의 경계.** lower.md의 하계와 이 상계를 합치면

```math
|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2| \le o((1,3)) < |\text{1-Y}| < |\Pi^2_1\text{-}\mathsf{CA}_0| .
```

$`\Pi^2_k\text{-}\mathsf{CA}_0`$의 열에는 $`k = 0`$과 $`k = 1`$ 사이에 단계가 없다. 따라서 다음이 성립한다.

- $`|\Pi^2_k\text{-}\mathsf{CA}_0| \le |\text{1-Y}|`$를 만족하는 $`k`$는 $`0`$뿐이다.
- $`|\text{1-Y}| \lt |\Pi^2_k\text{-}\mathsf{CA}_0|`$를 만족하는 최소의 $`k`$는 $`1`$이다.
- $`|\Pi^2_k\text{-}\mathsf{CA}_0| = |\text{1-Y}|`$가 되는 $`k`$는 없다.

**구간의 폭.** $`|Z_2|`$와 $`|\Pi^2_1\text{-}\mathsf{CA}_0|`$ 사이는 넓다. 한 단계 아래 유형에서는 $`\Pi^1_0\text{-}\mathsf{CA}_0 = \mathsf{ACA}_0`$와 $`\Pi^1_1\text{-}\mathsf{CA}_0`$ 사이가 대응한다.

| 이론 | 순서수 |
|---|---|
| $`\mathsf{ACA}_0`$ | $`\varepsilon_0`$ |
| $`\mathsf{ACA}_0^+`$ (튜링 점프의 $`\omega`$회 반복) | $`\varphi_2(\varepsilon_0)`$ |
| $`\mathsf{ATR}_0`$ | $`\Gamma_0`$ |
| $`\mathsf{KP}\omega`$, $`\mathsf{ID}_1`$ | $`\psi_0(\varepsilon_{\Omega+1})`$ |
| $`\Pi^1_1\text{-}\mathsf{CA}_0`$ | $`\psi_0(\Omega_\omega)`$ |

BMS에서는 이 구간이 2행 행렬 전체 ($`(0,0)(1,1)`$에서 $`(0,0,0)(1,1,1)`$까지)에 해당한다. 한 단계 위의 유형에서도 같은 형태의 이론이 $`Z_2`$와 $`\Pi^2_1\text{-}\mathsf{CA}_0`$ 사이에 늘어선다.

- $`\Pi^2_0\text{-}\mathsf{CA}_0`$에 “실수 전체의 충족 클래스가 존재한다”를 더한 이론. 이것은 $`\mathrm{Con}(Z_2)`$를 증명한다.
- 3계 $`\mathsf{ATR}_0`$ (보조정리 B의 초한 재귀).

**1-Y의 위치.** 보조정리 C'가 보조정리 B를 쓰는 것은 두 재귀뿐이다. 첫째는 상단 술어 $`\mathrm{Top}`$을 길이 $`\omega_1 \cdot \omega`$의 순서(층, 그리고 각 층 안에서는 가산 순서수)를 따라 만든다. 둘째는 이름의 값의 클래스 $`\mathrm{VC}`$를 만들며, $`\mathrm{Top}`$을 매개변수로 받는다. 이름의 값은 번호가 더 작은 이름의 값만 읽는다. 따라서 둘째 재귀는 이름의 번호의 순서를 따르며, 그 길이는 $`\omega`$이다 (`Val.stageVal_local`). 증명의 나머지는 $`\Pi^2_0`$ 내포 공리만 쓴다. 그래서 다음 공리를 쓴다.

**재귀 공리.** $`\lhd`$와 $`\theta`$를 $`\Pi^2_0`$ 논리식이라 하자. 매개변수를 포함해도 된다. $`X \lhd Y`$는 집합 위의 관계이고, $`\theta(H, X)`$는 클래스 변수 $`H`$와 집합 변수 $`X`$를 가진다. $`\mathrm{Rec}(\lhd, \theta)`$는 매개변수의 모든 값에 대해 다음을 말한다. 다음 1–3을 가정하자.

1. $`\lhd`$는 추이적이다.
2. 비어 있지 않은 모든 클래스는 $`\lhd`$ 극소원을 가진다.
3. $`\theta(H, X)`$가 성립하는지는 $`Y \lhd X`$인 집합 $`Y`$ 중 어느 것이 $`H`$에 속하는지에만 의존한다.

그러면 모든 집합 $`X`$에 대해 $`X \in H \leftrightarrow \theta(H, X)`$인 클래스 $`H`$가 있다.

다음 두 이론을 정의한다. $`\lhd_{\mathrm{Top}}`$은 $`\mathrm{Top}`$의 재귀의 순서이고, $`\lhd_{\mathrm{layer}}`$는 층만 비교하는 순서이다 ($`\mathrm{VC}`$에서는 이름의 번호를 비교한다). $`\theta_{\mathrm{Top}}`$, $`\theta_{\mathrm{VC}}`$는 $`\mathrm{Top}`$과 $`\mathrm{VC}`$의 단계이다. $`\mathrm{Top}`$의 단계 $`\theta^{\le b}_{\mathrm{Top}}(H, X)`$는 수 매개변수 $`b`$를 가지며, "$`X`$의 층이 $`b`$보다 위이거나 $`\theta_{\mathrm{Top}}(H, X)`$"를 나타낸다. 그 해는 $`b`$ 이하의 층에서 $`\mathrm{Top}`$과 일치하고, 그보다 위의 층의 집합을 모두 포함한다.

```math
\begin{aligned}
\mathsf{ATR}^3_0 &= \Pi^2_0\text{-}\mathsf{CA}_0 + \lbrace \mathrm{Rec}(\lhd, \theta) : \lhd, \theta \text{ 는 } \Pi^2_0 \text{ 논리식} \rbrace ,\cr
T_{\mathrm{1Y}} &= \Pi^2_0\text{-}\mathsf{CA}_0 + \mathrm{Rec}(\lhd_{\mathrm{Top}}, \theta^{\le b}_{\mathrm{Top}}) + \mathrm{Rec}(\lhd_{\mathrm{layer}}, \theta_{\mathrm{VC}}) .
\end{aligned}
```

$`\mathsf{ATR}^3_0`$은 보조정리 B 형태의 3계 $`\mathsf{ATR}_0`$를 충족 클래스를 잡지 않는 $`\Pi^2_0`$ 작용소로 제한한 것이다. $`T_{\mathrm{1Y}}`$는 보조정리 C'가 쓰는 두 재귀만 가진 부분 이론이다.

**정리 (Lean으로 검사했다).**

```math
|\text{1-Y}| < |T_{\mathrm{1Y}}| \le |\mathsf{ATR}^3_0| \le |\Pi^2_1\text{-}\mathsf{CA}_0| .
```

여기서 $`|T|`$는 [lower.md의 1.4절](lower-ko.md#14-이론과-증명론적-순서수)대로 정의한다. 세 이론은 3계 산술의 표준 모델에서 참이므로, 그 정의의 순서는 정렬 순서이다.

*증명.*

1. $`T_{\mathrm{1Y}}`$의 모든 모델에서 보조정리 C'가 성립한다 (`Supplied.lemmaC_rec`, `Weak.lemmaC_1Y`). 6절과 마찬가지로 $`T_{\mathrm{1Y}}`$는 $`\mathrm{WO}(P)`$를 도출하며, $`|\text{1-Y}| \lt \mathrm{otp}(P) \le |T_{\mathrm{1Y}}|`$이다 (`Weak.oneY_lt_pto1Y`).
2. $`T_{\mathrm{1Y}}`$의 공리는 $`\mathsf{ATR}^3_0`$의 공리이다 (`Weak.pto1Y_le_ptoATR`).
3. 보조정리 B에 의해 $`\Pi^2_1\text{-}\mathsf{CA}_0`$의 모든 모델은 $`\mathsf{ATR}^3_0`$의 모델이다 (`ClassRec.recFix_of_one`, `Weak.models_of_one`). 완전성 정리에 의해 $`\mathsf{ATR}^3_0`$의 정리는 $`\Pi^2_1\text{-}\mathsf{CA}_0`$의 정리이다 (`Weak.ptoATR_le_pto₃`). $`\square`$

두 $`\le`$가 진부등호인지는 검사하지 않았다.

**층의 제한.** 보조정리 A'가 (S4)를 쓰는 것은 증명의 단계 4에서 뿌리의 자식의 첫 도식을 표현할 때뿐이다. 거기서 중요한 것은 그 도식의 원자의 층뿐이다. $`\mathsf S_L`$을 (S4)를 층 $`i \lt L`$로 제한한 $`\mathsf S`$라 하자. $`P_L`$을, 경로의 첫 도식의 원자가 모두 $`L`$ 미만의 층에 있을 때만 부호를 노드로 보는 $`P`$라 하자. 나머지 수는 맨 앞에 $`\mathbb N`$의 순서로 놓인다.

- $`P_L`$의 보조정리 A': $`Z_2 + \mathsf S_L`$의 모든 모델에서 $`\mathrm{WO}(P_L)`$가 성립한다 (`Minimum.minimumL`). $`P`$의 보조정리 A'에는 모든 $`L`$에 대한 $`\mathsf S_L`$로 충분하다 (`Minimum.minimum_all`).
- $`\mathsf S_L`$의 보조정리 C'는 $`\mathrm{Top}`$을 $`L`$ 이하의 층에서만 읽는다. 따라서 $`\mathrm{Top}`$에는 재귀 $`\mathrm{Rec}(\lhd_{\mathrm{Top}}, \theta^{\le L}_{\mathrm{Top}})`$로 충분하다. $`L`$ 이하의 층 위에서 이 재귀의 길이는 $`\omega_1 \cdot (L+1)`$이다 (`Supplied.lemmaC_rec`). $`\mathrm{VC}`$의 재귀는 바뀌지 않는다.
- $`P`$에서 노드의 자손은 그 노드의 첫 도식을 유지한다. $`L(m)`$을 씨앗 $`(1, m+1)`$의 도식의 원자의 층의 상한이라 하자. 그러면 1-Y에서 $`(1, m+1)`$의 순위는 $`\mathrm{otp}(P_{L(m)})`$보다 작다 (`Layer.typein_seed_lt_type`).

다음과 같이 정의한다. $`L`$은 수사이다.

```math
T_{\lt\omega} = \Pi^2_0\text{-}\mathsf{CA}_0 + \lbrace \mathrm{Rec}(\lhd_{\mathrm{Top}}, \theta^{\le L}_{\mathrm{Top}}) : L \in \mathbb N \rbrace + \mathrm{Rec}(\lhd_{\mathrm{layer}}, \theta_{\mathrm{VC}}) .
```

**정리 (Lean으로 검사함).**

```math
|\text{1-Y}| \le |T_{\lt\omega}| \le |T_{\mathrm{1Y}}| .
```

*증명.*

1. 위의 세 가지로부터 $`T_{\lt\omega}`$는 모든 $`L`$에 대해 $`\mathrm{WO}(P_L)`$를 도출한다. 씨앗은 1-Y에서 공종적이므로 $`|\text{1-Y}| = \sup_m (\mathrm{rank}((1,m+1)) + 1) \le \sup_L \mathrm{otp}(P_L) \le |T_{\lt\omega}|`$이다 (`Weak.oneY_le_ptoOmega`).
2. $`T_{\mathrm{1Y}}`$의 모델에서 $`b = L`$로 둔 $`\theta^{\le b}_{\mathrm{Top}}`$의 재귀는 $`\theta^{\le L}_{\mathrm{Top}}`$의 재귀이다. 따라서 $`T_{\mathrm{1Y}}`$의 모든 모델은 $`T_{\lt\omega}`$의 모델이다 (`Weak.models_omega`, `Weak.ptoOmega_le_pto1Y`). $`\square`$

단계 1에서 얻는 것은 $`\le`$뿐이다. 하나의 $`L`$로는 $`P`$에 부족하며, $`\mathrm{otp}(P_L)`$가 $`|\text{1-Y}|`$를 넘는지는 알려져 있지 않다. $`\mathrm{VC}`$의 재귀의 길이는 $`\omega`$이다. 따라서 $`T_{\lt\omega}`$의 모든 재귀는 $`\omega_1 \cdot \omega`$보다 짧다.

한 단계 아래 유형으로 옮기면 $`\omega_1`$은 $`\omega`$에 해당한다. 그러면 $`T_{\mathrm{1Y}}`$는 튜링 점프를 길이 $`\omega \cdot \omega = \omega^2`$만큼 반복한 뒤 길이 $`\omega`$만큼 반복하는 이론에 해당한다 (두 번째는 첫 번째를 매개변수로 받는다). 이것은 $`\mathsf{ACA}_0^+`$보다 위이며, $`\mathsf{ATR}_0`$보다 아래이다. 이 대응으로부터, 1-Y는 구간 $`(|Z_2|, |\Pi^2_1\text{-}\mathsf{CA}_0|)`$의 아래쪽에 있다고 예상된다. 이것은 예상이며 증명이 아니다.

같은 대응에서 $`T_{\lt\omega}`$는 각 $`L`$에 대해 튜링 점프를 길이 $`\omega \cdot (L+1)`$만큼 반복하고, 그것을 매개변수로 받아 길이 $`\omega`$의 반복을 하는 이론에 해당한다. 이 반복들은 $`\mathsf{ACA}_0^+`$에서 할 수 있다. 다음에서 이것을 3계에서 정확히 서술한다.

**길이 $`\omega_1`$의 재귀.** 수 $`c`$에 대해, 부호화된 조 위의 순서 $`\lhd^c_{\omega_1}`$를 다음과 같이 정한다. $`Y`$의 층이 $`c`$보다 아래이고 $`X`$의 층은 그렇지 않을 때, 또는 두 층이 모두 $`c`$보다 아래가 아니고 $`Y`$의 순서수가 $`X`$의 순서수보다 작을 때, $`Y \lhd^c_{\omega_1} X`$이다. $`c`$보다 아래인 층의 조는 맨 아래에서 하나의 덩어리를 이룬다. 그 위에서 순서는 가산 순서수를 따르므로, 길이는 $`1 + \omega_1 = \omega_1`$이다. 다음과 같이 정의한다.

```math
\Pi^2_0\text{-}\mathsf{CA}_0^+ = \Pi^2_0\text{-}\mathsf{CA}_0 + \lbrace \mathrm{Rec}(\lhd^c_{\omega_1}, \theta), \mathrm{Rec}(\lhd_{\mathrm{layer}}, \theta) : \theta \text{ 는 } \Pi^2_0 \text{ 논리식} \rbrace .
```

여기서 $`c`$는 재귀의 매개변수이다. 한 단계 아래 유형으로 옮기면 $`\Pi^2_0\text{-}\mathsf{CA}_0^+`$는 $`\mathsf{ACA}_0`$에 길이 $`\omega`$의 산술적 재귀를 더한 이론에 해당하며, 이것은 $`\mathsf{ACA}_0^+`$와 동치이다.

**정리 (Lean으로 검사함).**

```math
|\text{1-Y}| \le |T_{\lt\omega}| \le |\Pi^2_0\text{-}\mathsf{CA}_0^+| \le |\mathsf{ATR}^3_0| .
```

*증명.*

1. $`T'`$을, 층이 $`c`$보다 아래인 모든 $`X`$에서 $`X \in T' \leftrightarrow \theta_{\mathrm{Top}}(T', X)`$를 만족하는 클래스라 하자. 단계 $`\theta(H, X)`$를, $`X`$의 층이 $`c`$보다 아래이면 $`X \in T'`$, 그렇지 않으면 $`\theta^{\le c}_{\mathrm{Top}}(H, X)`$로 둔다. 층 $`c`$에서 $`\theta_{\mathrm{Top}}`$가 읽는 것은 더 아래의 층과 층 $`c`$의 더 작은 순서수뿐이며, 이들은 모두 $`\lhd^c_{\omega_1}`$에서 아래에 있다. 따라서 $`\mathrm{Rec}(\lhd^c_{\omega_1}, \theta)`$를 쓸 수 있고, 그 해는 $`\theta^{\le c}_{\mathrm{Top}}`$의 재귀의 해가 된다 (`Plus.step`).
2. $`c`$보다 아래인 층이 없는 $`c = 0`$에서 시작하여 단계 1을 $`L+1`$번 쓴다. 이로써 각 수사 $`L`$에 대해 $`\theta^{\le L}_{\mathrm{Top}}`$의 재귀를 얻는다 (`Plus.exists_topL`). $`\mathrm{VC}`$의 재귀는 $`\mathrm{Rec}(\lhd_{\mathrm{layer}}, \theta)`$의 한 경우이다. 따라서 $`\Pi^2_0\text{-}\mathsf{CA}_0^+`$의 모든 모델은 $`T_{\lt\omega}`$의 모델이다 (`Plus.models_omega`, `Plus.ptoOmega_le_ptoPlus`).
3. $`\Pi^2_0\text{-}\mathsf{CA}_0^+`$의 공리는 $`\mathsf{ATR}^3_0`$의 공리이다 (`Plus.ptoPlus_le_ptoATR`). $`\square`$

따라서 상계는 $`\mathsf{ACA}_0^+`$의 3계 유사물에 이른다. 앞의 두 $`\le`$가 진부등호인지, 그리고 $`|\Pi^2_0\text{-}\mathsf{CA}_0^+|`$의 값은 알려져 있지 않다.

## 8. 검사하지 않은 점

| 점 | 내용 |
|---|---|
| 보조정리 B의 일반적인 형태 | 충족 클래스를 잡는 형태는 개략이다. 5절에서 쓰는 형태 (충족 클래스를 잡지 않는 경우)는 Lean으로 검사했다 (`ClassRec.exists_fix`) |
| 7절 | $`\lvert T_{\mathrm{1Y}}\rvert \lt \lvert\mathsf{ATR}^3_0\rvert`$와 $`\lvert\mathsf{ATR}^3_0\rvert \lt \lvert\Pi^2_1\text{-}\mathsf{CA}_0\rvert`$가 성립하는지는 검사하지 않았다. $`\lvert T_{\mathrm{1Y}}\rvert`$와 $`\lvert\mathsf{ATR}^3_0\rvert`$의 값은 계산하지 않았다. $`\lvert T_{\lt\omega}\rvert \lt \lvert T_{\mathrm{1Y}}\rvert`$와 $`\lvert T_{\lt\omega}\rvert \lt \lvert\Pi^2_0\text{-}\mathsf{CA}_0^+\rvert`$가 성립하는지, $`\lvert\Pi^2_0\text{-}\mathsf{CA}_0^+\rvert`$와 $`\lvert T_{\mathrm{1Y}}\rvert`$의 대소, $`\lvert\Pi^2_0\text{-}\mathsf{CA}_0^+\rvert`$의 값도 검사하지 않았다 |
