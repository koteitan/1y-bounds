[Chinese (Simplified)](README-zh-hans.md) | [Chinese (Traditional)](README-zh-hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# 1-Y 수열의 순서수의 상계와 하계

1-Y 수열의 순서수는 다음 두 이론의 증명론적 순서수 사이에 있다.

```math
|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2|
\lt |\text{1-Y}|
\lt |\Pi^2_1\text{-}\mathsf{CA}_0|.
```

여기서 $`|\text{1-Y}|`$는 1-Y 규칙으로 생성한 표준 수열을 사전식으로 정렬했을 때의 순서형이다.
따라서 $`|\Pi^2_k\text{-}\mathsf{CA}_0| \le |\text{1-Y}|`$을 만족하는 자연수는
**$`k=0`$뿐이다**. $`k \ge 1`$인 경우는 위 부등식과 [증명론적 순서수의 단조성](lean/OneYBounds/Ordinal3.lean#L79)에 의해 제외된다.

## 주정리

| 결과 | 명제 | 증명 | 증명을 처음 수록한 커밋 시각(JST) |
|---|---|---|---|
| 1-Y의 하계 | $`\lvert\Pi^2_0\text{-}\mathsf{CA}_0\rvert = \lvert Z_2\rvert \lt \lvert\text{1-Y}\rvert`$ | [정리 A의 따름정리와 정리 B](lower-ko.md#2-주결과)(지면 증명) | [2026-12-13 14:08:21](https://github.com/koteitan/1y-bounds/commit/0afbfdbb5ec3c7605b6776daae500e0344c0f46d) |
| 1-Y의 상계 | $`\lvert\text{1-Y}\rvert \lt \lvert\Pi^2_1\text{-}\mathsf{CA}_0\rvert`$ | [`OneYBounds.upperBound`](lean/OneYBounds/Main.lean#L17) | [2026-12-13 23:03:48](https://github.com/koteitan/1y-bounds/commit/09dc27ab862f5fc7d40d207c553cc18901a750f1) |
| 두 가지 재귀에 의한 상계 | $`\lvert\text{1-Y}\rvert \lt \lvert T_{\mathrm{1Y}}\rvert`$ | [`Weak.oneY_lt_pto1Y`](lean/OneYBounds/Weak.lean#L377) | [2026-12-14 05:58:27](https://github.com/koteitan/1y-bounds/commit/787b77ab17c2924be91477d9a40c4428a84beef5) |
| 층수를 제한한 상계 | $`\lvert\text{1-Y}\rvert \le \lvert T_{\lt\omega}\rvert`$ | [`Weak.oneY_le_ptoOmega`](lean/OneYBounds/Weak.lean#L398) | [2026-12-14 05:58:27](https://github.com/koteitan/1y-bounds/commit/787b77ab17c2924be91477d9a40c4428a84beef5) |
| 재귀의 길이를 제한한 상계 | $`\lvert\text{1-Y}\rvert \le \lvert\Pi^2_0\text{-}\mathsf{CA}_0^+\rvert`$ | [`Plus.oneY_le_ptoPlus`](lean/OneYBounds/Plus.lean#L364) | [2026-12-14 05:58:27](https://github.com/koteitan/1y-bounds/commit/787b77ab17c2924be91477d9a40c4428a84beef5) |

표의 시각은 완성된 증명을 처음 수록한 커밋의 일본 표준시이다.
해당 시각까지 증명이 완성되었음을 뜻한다. 마지막 세 증명은 같은 커밋에 수록되었다.

표의 상계는 모두 [Lean](lean/OneYBounds.lean)으로 증명했다. `Weak`와 `Plus`는 `OneYBounds` 안의 이름공간이다.
마지막 두 부등식에서 등호가 성립할 수 있는지는 이 증명으로 알 수 없다.

### 상계에 쓰이는 이론의 관계

[기초 이론](pi20-ca0-definition-ko.md) $`\Pi^2_0\text{-}\mathsf{CA}_0`$에 어떤 초한 재귀를 추가하는지에 따라 상계를 더 세밀하게 비교할 수 있다.
$`\mathsf{ATR}^3_0`$는 3차 초한 재귀를 허용하고, $`T_{\mathrm{1Y}}`$는 1-Y의 상계를 증명하는 데 쓰이는 두 가지 재귀만 허용한다.
$`T_{\lt\omega}`$는 그중 상단 술어의 층수에 유한한 상한을 두고 각 상한에 대해 공리를 둔다.
$`\Pi^2_0\text{-}\mathsf{CA}_0^+`$는 재귀의 길이를 $`\omega_1`$ 이하로 제한한다. 정의는 [상계 증명 제7절](upper-ko.md)에 있다.

| 순서수 비교 | Lean 정리(왼쪽부터) |
|---|---|
| $`\lvert T_{\lt\omega}\rvert \le \lvert T_{\mathrm{1Y}}\rvert \le \lvert\mathsf{ATR}^3_0\rvert`$ | [`Weak.ptoOmega_le_pto1Y`](lean/OneYBounds/Weak.lean#L408), [`Weak.pto1Y_le_ptoATR`](lean/OneYBounds/Weak.lean#L416) |
| $`\lvert T_{\lt\omega}\rvert \le \lvert\Pi^2_0\text{-}\mathsf{CA}_0^+\rvert \le \lvert\mathsf{ATR}^3_0\rvert`$ | [`Plus.ptoOmega_le_ptoPlus`](lean/OneYBounds/Plus.lean#L344), [`Plus.ptoPlus_le_ptoATR`](lean/OneYBounds/Plus.lean#L353) |
| $`\lvert\mathsf{ATR}^3_0\rvert \le \lvert\Pi^2_1\text{-}\mathsf{CA}_0\rvert`$ | [`Weak.ptoATR_le_pto₃`](lean/OneYBounds/Weak.lean#L427) |

### 다른 순서수 표기법과의 비교

다음 외부 Lean 증명들을 결합해도 $`|Z_2| \lt |\text{1-Y}|`$을 얻을 수 있다. $`\operatorname{otp}`$는 순서형을 나타낸다.

| 명제 | 외부 Lean 증명 |
|---|---|
| $`\lvert Z_2\rvert = \operatorname{otp}(\mathrm{BM4})`$ | Goucher [`Z2BM4.z2_eq_bm4`](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Equality.lean#L46) |
| $`\operatorname{otp}(\mathrm{BM4}) \lt \operatorname{otp}(\mathrm{TBMS}) \lt \lvert\text{1-Y}\rvert \lt \operatorname{otp}(\omega\text{-Y}_{\mathrm{weak}})`$ | Phyrion1343 [`OrdinalPTO.comparison`](https://github.com/Phyrion1343/WO-PTO-Lean/blob/e198ad45ffc3c8cc697eee354471cd58da20998b/OrdinalPTO.lean#L33) |

Phyrion1343은 또한 1-Y의 순서형이 산술 이론의 증명론적 순서수와 같음을 보였다.
층 $`r`$의 뿌리로 첨자를 붙인 반사 공리를 $`F_r`$로 쓰면 [`oneY_pto`](https://github.com/Phyrion1343/WO-PTO-Lean/blob/e198ad45ffc3c8cc697eee354471cd58da20998b/OneYTruth/ACA.lean#L22)의 첫 번째 등식은 다음과 같다.

```math
|\text{1-Y}| = \left|\mathsf{ACA}_0 + \{F_r \mid r \ge 1\}\right|_{\mathrm{WO}}.
```

이 저장소의 [`wy-pto/`](wy-pto/README-ko.md)에서는 위 표의 weak-magma ω-Y와 공식 ω-Y를 비교했다.

| 결과 | Lean 정리 |
|---|---|
| 공식 ω-Y와 weak-magma ω-Y의 순서형은 같다. | [`WyPto.omegaType_eq_weak`](wy-pto/WyPto/Transfer/Cofinality.lean#L46) |
| weak-magma 순서에서 공식 순서로 가는 공종인 순서 매장이 존재한다. | [`WyPto.weakEmbedding_cofinal`](wy-pto/WyPto/Transfer/Cofinality.lean#L35) |
| 두 시작 수열 계열의 순위는 서로 공종이다. | [`WyPto.seeds_mutually_cofinal`](wy-pto/WyPto/Transfer/Cofinality.lean#L49) |
| 공식 순서형은 $`\mathsf{ACA}_0`$에 모든 유한 키 길이에 대한 유한 띠 반사 공리를 추가한 이론의 WO-PTO와 같다. | [`WyPto.omegaType_eq_woPTO`](wy-pto/WyPto/Transfer/Cofinality.lean#L64) |

## 1-Y의 하계 증명

표준 수열 $`s`$의 순위를 $`o(s)`$라 하자. [계단 사상을 이용한 지면 증명](lower-ko.md#2-주결과)에서 각 자연수 $`n`$에 대해 다음 부등식을 얻는다.

```math
|\Pi^1_n\text{-}\mathsf{CA}_0| \le o((1,2,4,\ldots,2^{n+2})) \lt o((1,3)),
\qquad |Z_2| \le o((1,3)) \lt |\text{1-Y}|.
```

계단 사상을 통한 이송과 보존성 논증은 아직 Lean으로 형식화하지 않았다. 전개와 계단 사상에 관한 보조정리는 [유한 범위의 컴퓨터 검사](#컴퓨터-검사)도 거쳤다.

1. hzyhhzy는 Lean으로 $`|\Pi^1_n\text{-}\mathsf{CA}_0| = \mathrm{rowLimit}(n+1)`$ (높이 $`n+1`$ 이하인 BMS의 순서형)을 증명했다. Goucher는 Lean으로 BMS 전체의 순서수가 $`|Z_2|`$와 같음을 증명했다. hzyhhzy는 이것과 합쳐 $`\sup_n |\Pi^1_n\text{-}\mathsf{CA}_0| = |Z_2|`$를 Lean으로 보였다.
2. 본고는 **계단 사상** $`\mathrm{St}_h`$를 정의한다. 이것은 높이 $`h`$인 BMS 행렬 $`X`$ 앞에 $`h-1`$개의 열 $`\pi_j = (j, j-1, \ldots, 1, 0, \ldots)`$를 놓고, 각 열에 $`(h-1, h-2, \ldots, 0)`$를 더하는 것이다. $`X`$의 전개 $`X[N]`$의 상 $`\mathrm{St}_h(X[N])`$는 $`\mathrm{St}_h(X)`$로부터의 BMS 전개 경로에서 반드시 얻어진다.
3. 그 경로 위의 행렬은 모두 Phyrion의 부호화 $`D`$의 상이며, one-layer인 1-Y 수열에 대응한다. one-layer 수열에서는 1-Y의 전개가 0-Y의 전개와 일치한다. Phyrion은 Lean으로 $`D(E^0_N(s)) = D(s)[N]`$를 증명했다. 따라서 $`\mathrm{seed}(h+1)`$ 아래의 BMS 하강은 1-Y의 $`(1,2,4,\ldots,2^{h+1}) = (1,3)[h+1]`$ 아래의 하강으로 옮겨진다. 하강의 길이에 대한 귀납법으로 $`\mathrm{rowLimit}(h) \le o((1,2,4,\ldots,2^{h+1}))`$를 얻는다.
4. $`\Pi^2_0\text{-}\mathsf{CA}_0`$는 $`\mathcal L_2`$의 문장에 대하여 $`Z_2`$의 보존적 확대이다 (정의 가능한 클래스로 모델을 확장한다).

## 1-Y의 상계 증명

[상계 증명](upper-ko.md)에서는 1-Y의 산 도식과 전개 인증서를 나열한 트리를 만들고, 그 Kleene–Brouwer 순서를 자연수 위의 순서 $`P`$로 나타낸다.

```math
|\text{1-Y}| \lt \operatorname{otp}(P) \le |\Pi^2_1\text{-}\mathsf{CA}_0|.
```

1. 결과가 빈 수열이 아닌 전개를 트리의 자식으로 이동하는 것에 대응시켜 [`Child.lt_type`](lean/OneYBounds/Child.lean#L78)로 왼쪽 부등식을 증명한다.
2. [`Supplied.lemmaC`](lean/OneYBounds/LemmaC.lean#L478)와 [`LemmaA.minimumPrinciple_true`](lean/OneYBounds/LemmaA.lean#L33)에 의해 $`\Pi^2_1\text{-}\mathsf{CA}_0`$의 모든 모델에서 $`P`$의 최소원 원리가 성립한다. [`Final.presentation`](lean/OneYBounds/Final.lean#L29)에서 완전성 정리를 이용해 도출을 얻어 오른쪽 부등식을 증명한다.

## 1-Y 상계의 Lean 증명 검증

1-Y 상계의 주정리는 [`OneYBounds.upperBound`](lean/OneYBounds/Main.lean#L17)이다. `UpperBound`의 [정의](lean/OneYBounds/Statement.lean#L30)에 따르면 생성된 1-Y 수열의 사전식 순서가 정렬 순서라는 임의의 증명 `wo`에 대해 `oneYType wo < pto₃ 1`가 성립한다. 이를 다음 세 가지 방법으로 확인했다.

1. **주정리 기술의 감사.** 증명을 쓴 것과는 다른 에이전트에게, 기술에 나타나는 정의를 Goucher의 z2_eq_bm4와 Mathlib까지 추적하게 했다. 결과는 다음과 같다.
   - `Presentation₃ k`는 수만을 양화하는 계산 가능한 순서의 논리식과, 그 최소원 원리의 `theory₃ k`에서의 도출의 쌍이다. 이것은 Goucher의 `Presentation`과 필드마다 같은 형태이다. `pto₃ k`는 그 순서형의 상한이며, Goucher의 `z2Ordinal`과 같은 형태이다.
   - `UpperBound`는 공허하지 않다. `wo`는 명제의 증명이므로 `oneYType wo`는 `wo`에 의존하지 않으며, 증인 `Por.generated_strictWellOrder`가 있다.
   - 표준 모델에서의 건전성 (`fullModel₃_models`)에 의해 각 표시의 순서는 실제로 정초적이다. 따라서 `pto₃ 1`이 본래 값보다 커지는 일은 없다.
   - `theory₃ 1`의 공리는 [lower.md](lower-ko.md)의 1.4절의 정의와 일치한다. 유형 1의 내포 공리의 본체에도 $`\Pi^2_1`$를 허용하고 있지만, 클래스의 내포 공리로부터 이끌어낼 수 있으므로 본체를 $`\Pi^2_0`$로 제한해도 같은 이론이 된다 (종이 위의 논의).
   - OneYBounds, 1y-wo-por, z2_eq_bm4 어디에도 `sorry`, `axiom`, `opaque`, `native_decide` 등은 없다. `#print axioms`는 `propext`, `Classical.choice`, `Quot.sound`뿐이다.
   - 1y-wo-por의 1-Y 정의는 Phyrion의 [1Y-Well-Ordering-Lean](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean)과 일치한다 (차이는 이름공간의 개명과 증명의 수정뿐).
2. **comparator.** [leanprover/comparator](https://github.com/leanprover/comparator) (Lean v4.33.0-rc1용, landrun 샌드박스 포함)로 검사했다.
   - 과제 파일은 `OneYBounds.Statement`만 import하고, `OneYBounds.upperBound : UpperBound`와 `Por.generated_strictWellOrder`를 `sorry`로 진술한다.
   - 증명 측은 `OneYBounds.Main`이다. 허용한 공리는 `propext`, `Quot.sound`, `Classical.choice`이다.
   - 결과는 “Lean default kernel accepts the solution”이었다.
   - 대조군으로, 문장을 `pto₃ 0`으로 바꾼 과제 (문장 불일치로 거부되었다)와 `Classical.choice`를 허용하지 않는 설정 (공리 위반으로 거부되었다)도 실행했다.
3. **expand의 수치 대조.** 1y-wo-por의 [`OneY.Numeric.expandValues`](https://github.com/koteitan/1y-wo-por/blob/e3bf087c937ec02171b761cf9cdf4f73e92b4e62/OneY/Expansion.lean#L51)를 Lean 실행 파일로 만들어, naruyoko의 [YNySequence](https://naruyoko.github.io/YNySequence/) (Version 1 (+0.1.1)-a)의 `expand` (script.js를 Node.js로 실행)와 비교했다. **첫 대조 549건과 추가 대조 4,000건을 합한 4,549건 모두에서 Lean과 JS의 출력이 일치했다.**
   - **첫 대조**에서는 씨앗 $`(1,m)`$에서 전개로 얻은 표준열을 입력으로 사용했다. 먼저 JS만으로 다음 두 묶음(중복 포함 총 171,000건)을 실행했다.
     - 씨앗 $`(1,2), \dots, (1,8)`$로부터 9회 이내의 전개로 얻어지는, 값이 40 이하이고 길이가 14 이하인 표준열 1,689개와 $`N = 0,1,2,3`$의 쌍 6,756건
     - 씨앗 $`(1,2), \dots, (1,10)`$로부터 40회 이내의 전개로 얻어지는, 값이 10 이하이고 길이가 12 이하인 표준열 27,374개와 $`N = 0, \dots, 5`$의 쌍 164,244건
   - 이 171,000건에서 한 번이라도 실행되는 script.js의 부분을 V8 커버리지로 조사했다. 다음 549건은 그 부분을 모두 실행한다.
     - 값이 5 이하인 수열의 540건
     - 값이 8 이하인 수열에서 고른 7건
     - $`(1,3,6,8,11)`$의 $`N = 0`$과 $`(1,3,7,15)`$의 $`N = 1`$
   - 첫 549건을 실행하는 데 `@[csimp]`로 최적화한 Lean은 14초, JS는 0.02초가 걸렸다(Intel Core i7-14700F, WSL2).
   - **추가 대조**에서는 첫 탐색에서 한 번도 실행되지 않은 [`script.js`의 244행](https://github.com/Naruyoko/YNySequence/blob/2de13970b9ac818c935577b8284c41dec01f0039/script.js#L227-L245)을 실행하는 표준열을 찾았다. 씨앗 $`(1,3),(1,4),(1,5)`$에서 시작해 최대 32회 전개까지 너비 우선 탐색을 했다. 중간에 나오는 수열을 포함해 모든 수열의 길이는 12 이하, 각 항의 값은 64 이하로 제한했다.
     - $`N = 1`$일 때 244행을 실행하는 서로 다른 표준열을 발견한 순서대로 1,000개 골라 각각 $`N = 0,1,2,3`$으로 대조했다. 원본 `script.js`를 그대로 실행해 V8의 커버리지 기능으로 분기별 건수를 측정했다.
     - [Yukito 버전의 Lean 구현](https://github.com/koteitan/1y-expand-equiv/blob/272302f203389abadd98137c12f0de487075febc/Equiv/Yukito.lean#L578)에서도 씨앗부터 모든 생성 경로를 재현하고 4,000건 모두에서 JS와 출력이 일치함을 확인했다.
   - Lean 측에서는 후속인 경우와, bad root의 층 $`K`$에 대해 $`k \lt K`$, $`k = K`$, $`k \gt K`$의 세 가지 층 구성 방법을 모두 거쳤다.
   - **계산의 고속화.** `expandValues`는 층과 산의 행을 값을 저장하지 않는 함수로 가진다. 그 때문에 층의 수 (수열의 최댓값)가 1 늘 때마다 계산 시간이 약 3배가 된다 ($`(1,2,4,8,9)`$의 $`N = 0`$은 170초 안에 끝나지 않는다).
     - 대조에서는 `rows`와 `layers`를, 열 $`0, \dots, c`$를 표로 만들어 계산하는 버전 `rowsFast`, `layersFast`로 교체했다.
     - 교체에는 `@[csimp]`를 사용했다. 이것은 컴파일된 코드만 바꾸는 장치이며, 원래 정의와 같다는 정리 `rows_eq_rowsFast`, `layers_eq_layersFast`를 Lean으로 증명해 두었다. 정의와 증명은 바꾸지 않았다.
     - 교체는 이 대조를 위한 작업용 사본에서만 했으며, 1y-wo-por에는 넣지 않았다.
     - 첫 대조 중 547건(값이 8 이하)은 최적화를 적용하지 않은 버전으로도 계산했다. 두 버전의 출력은 바이트 단위로 일치했다.

### 수치 대조의 분기와 건수

**⛔️로 표시한 7개 분기를 제외하고 표의 각 분기를 10건 이상 확인했다.** 추가 대조에서만 서로 다른 표준열 145개가 v 표기법 분기를 거쳤다.

표준열과 전개 번호 $`N`$의 쌍을 1건으로 센다. 재귀 호출을 포함해 같은 쌍에서 같은 분기를 여러 번 거쳐도 1건으로 센다.

| script.js의 분기 | 행 | 건수(전체 4,549건) |
|---|---:|---:|
| 후속 (끝에 부모가 없음) | 181 | 140 |
| 극한 (끝에 부모가 있음) | 183 | 4,409 |
| 극한 › yamakazi (대각선의 끝이 1) | 193 | 4,409 |
| 극한 › funka (대각선을 재귀적으로 전개) | 203 | 580 |
| 극한 › 부모를 고정한 원소의 전달 (v 표기법) | 141 | 581 |
| 사본 만들기 (N ≥ 1) | 227 | 3,307 |
| 사본 › 오름차순 | 257 | 3,307 |
| 오름차순 › Bb | 260 | 3,005 |
| 오름차순 › Bb › bad root의 열 | 263 | 3,005 |
| 오름차순 › Bb › 그 밖의 열 | 265 | 3,002 |
| ⛔️ 오름차순 › Bb › 부모를 찾지 못함 | 273 | 0 |
| 오름차순 › Br replace | 281 | 3,307 |
| 오름차순 › Br replace › funka일 때의 bad root의 열 | 284 | 435 |
| 오름차순 › Br replace › 그 밖의 열 | 286 | 3,307 |
| 오름차순 › Br replace › 부모를 찾지 못함 | 294 | 3,155 |
| 오름차순 › Br extend | 302 | 435 |
| 오름차순 › Br extend › funka일 때의 bad root의 열 | 305 | 435 |
| ⛔️ 오름차순 › Br extend › 그 밖의 열 | 307 | 0 |
| 오름차순 › Br extend › 부모를 찾지 못함 | 315 | 435 |
| 오름차순 › Be | 324 | 3,259 |
| ⛔️ 오름차순 › Be › funka일 때의 bad root의 열 | 327 | 0 |
| 오름차순 › Be › 그 밖의 열 | 329 | 3,259 |
| 오름차순 › Be › 부모를 찾지 못함 | 337 | 3,259 |
| 사본 › 오름차순 아님 | 348 | 3,002 |
| ⛔️ 오름차순 아님 › bad root 열의 경고 | 347 | 0 |
| ⛔️ 오름차순 아님 › 새 단 추가 | 349 | 0 |
| ⛔️ 오름차순 아님 › bad root의 열 | 355 | 0 |
| 오름차순 아님 › 그 밖의 열 | 357 | 3,002 |
| 오름차순 아님 › 부모를 찾지 못함 | 365 | 3,002 |
| 오름차순 판정에서 bad root 단의 해당 위치가 비어 있음 | 244 | 3,000 |
| 산에서 수열로의 복원 › 값이 이미 있음 | 385 | 4,545 |
| 산에서 수열로의 복원 › 왼쪽 위와 부모로부터 계산 | 386 | 3,271 |
| ⛔️ 예외 “Mountain not complete” | 388 | 0 |

- funka에서도 대각선을 재귀적으로 전개할 때 yamakazi를 실행한다. 따라서 yamakazi의 건수는 극한의 건수와 같다.
- Bb, Br replace, Br extend, Be는 `script.js`의 주석에 있는 이름이다.

#### 244행을 실행하는 예

**bad root의 열과 잘라 내는 열 사이에 bad root가 있는 단까지 닿지 않는 열이 있을 수 있다.** 추가로 대조한 표준열 1,000개 중 958개는 가장 바깥쪽 호출에서, 42개는 대각선을 전개하는 재귀 호출 안에서만 244행을 실행했다. $`N = 0`$일 때는 복사본을 만들지 않아 이 판정을 건너뛰므로 표의 건수는 3,000건이다.

예를 들어 씨앗 $`(1,3)`$에 전개 번호 `4,1,1,1,0,1,1,0,1,0,1,0,1,1,1,0`을 차례로 적용하면 표준열 $`(1,2,4,8,9,8)`$을 얻는다. 열과 단을 0부터 세고 빈 위치를 `.`으로 표시하면 산은 다음과 같다.

```text
열 번호  0  1  2  3  4  5
3단      .  .  .  1  .  1
2단      .  .  1  2  .  2
1단      .  1  2  4  1  4
0단      1  2  4  8  9  8
```

bad root는 2단의 2번 열에 있고, 잘라 내는 열은 5번 열이다. 2단에는 2번, 3번, 5번 열만 있으므로 4번 열을 판정할 때 244행의 `isAscending=false`를 실행한다. $`N = 1`$로 전개하면 $`(1,2,4,8,9,7,12,13)`$이 된다.

#### 0건인 분기

⛔️로 표시한 7개 분기가 실행되지 않는 이유는 다음과 같다. 이는 `script.js`를 읽고 도출한 논증으로, 기계 검증은 거치지 않았다.

- **Br extend › 그 밖의 열 (307행)** Br extend에 들어가는 것은 bad root의 열뿐이며, 그 안의 else에 들어가는 것은 yamakazi일 때뿐이다. yamakazi에서는 `cutHeight`와 `badRootHeight`가 같으므로 Br extend의 행 범위가 비게 된다.
- **Be › funka일 때의 bad root의 열 (327행)** funka에서는 `badRootHeight`가 bad root 열의 최상단이므로, bad root의 열에서는 Be의 행 범위가 비게 된다.
- **오름차순 아님 › bad root 열의 경고 (347행), 오름차순 아님 › bad root의 열 (355행)** bad root의 단은 bad root의 열을 포함하므로, bad root의 열에서는 오름차순 판정이 첫걸음에서 참이 된다.
- **오름차순 아님 › 새 단 추가 (349행)** 행 번호는 `seamHeight` 미만이고, `seamHeight`는 자른 뒤의 단의 수 이하이므로, 그 단은 이미 있다.
- **Bb › 부모를 찾지 못함 (273행)** 복사하는 원소의 부모는 원래 열이나, 같은 회차 (bad root의 열에서는 한 회차 전)에 복사한 열에 있다. 그 열에는 같은 단의 원소가 이미 있다.
- **예외 “Mountain not complete” (388행)** 복사한 열의 각 단 위에는 다음 단이 만들어진다. 각 열의 사본의 최상단은 원래 열의 최상단에서 복사하므로 부모를 갖지 않는다.

#### Lean의 경우 구분

극한 4,409건 모두에서 가장 바깥쪽 호출이 yamakazi이면 $`K = 0`$, funka이면 $`K \ge 1`$이었다.

| Lean의 경우 나누기 | 건수(전체 4,549건) |
|---|---:|
| 후속 (bad root가 없음) | 140 |
| bad root의 층 $`K = 0`$ | 3,829 |
| bad root의 층 $`K \ge 1`$ ($`k \lt K`$인 층이 있음) | 580 |
| $`k \gt K`$인 층이 있음 | 4,409 |
| bad root의 행 $`d = 0`$ | 954 |
| bad root의 행 $`d \ge 1`$ | 3,455 |

## 컴퓨터 검사

Node.js만으로 동작한다. 외부 패키지는 사용하지 않는다.

```sh
sh tools/run-all.sh                 # 기본 범위로 전체 검사를 실행
node tools/check-simulation.js 1 3 8 3   # h=1..3, 8열 이하, 전개 인수 3 이하
node tools/check-engine.js PATH/TO/engine.js 6 7 3   # Phyrion의 y1/engine.js와의 대조
```

| 스크립트 | 검사하는 주장 |
|---|---|
| `tools/check-engine.js` | 본고의 1-Y 구현과 [Phyrion의 y1/engine.js](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/blob/main/y1/engine.js)의 일치 |
| `tools/check-onelayer.js` | one-layer 수열에서 1-Y의 전개 = 0-Y의 전개, one-layer가 전개로 유지됨 |
| `tools/check-onelayer-desc.js` | $`(1,2,\ldots,2^m)`$의 자손에서 같은 주장 |
| `tools/check-seeds.js` | $`(1,3)[m] = (1,2,\ldots,2^m)`$, $`D(1,2,\ldots,2^m) = R_m`$, $`R_{h+1}[m] = \mathrm{St}_h(\mathrm{seed}(h+1)[m+1])`$ |
| `tools/check-stair-any.js` | 계단 사상의 보조정리 (임의의 행렬에서) |
| `tools/check-simulation.js` | 생성 행렬 $`X`$마다, $`\mathrm{St}_h(X)`$에서 $`\mathrm{St}_h(X[N])`$로의 경로와, 그 각 단계의 1-Y로의 이송 |

결과는 `results/`에 있다. 모두 실패 0이다. 범위는 [lower.md의 6절](lower-ko.md#6-컴퓨터-검사)에 있다.

## 파일

- [lean/OneYBounds.lean](lean/OneYBounds.lean)은 1-Y 상계의 Lean 증명을 불러오고 각 정리가 의존하는 공리를 표시한다.
- [lower-ko.md](lower-ko.md)에는 하계 증명과 검사 범위가, [upper-ko.md](upper-ko.md)에는 상계 증명에 대한 해설이 있다.
- [wy-pto/README-ko.md](wy-pto/README-ko.md)에는 ω-Y의 주정리와 빌드 방법이 있다.
- [형식화 계획](docs/plan-ko.md)과 [진행 기록](docs/task-ko.md)에 1-Y 증명의 각 단계를 정리했다.
- `map.html`: PrSS에서 WBM까지의 정의일과 강도의 도표. 공개판은 [koteitan.github.io/1y-bounds/map.html?lang=ko](https://koteitan.github.io/1y-bounds/map.html?lang=ko)
- `tools/bms.js`: BM4 (Goucher의 참조 정의에 맞춘 구현)
- `tools/oney.js`: 1-Y 수열 (Phyrion의 정의의 독립 구현)
- `tools/zeroy.js`: 0-Y의 부호화 $`D`$와 복호 $`F`$
- `tools/staircase.js`: 계단 사상 $`\mathrm{St}_h`$와 $`R_m`$
- `tools/check-*.js`: 검사
- `results/`: 검사 출력

## 참고 문헌

- hzyhhzy, *proof-theoretic-ordinal-results*: <https://github.com/hzyhhzy/proof-theoretic-ordinal-results>
- A. P. Goucher, *z2_eq_bm4*: <https://github.com/apgoucher/z2_eq_bm4>
- Phyrion, *1Y-Well-Ordering-Lean* (1-Y의 정의·정렬성의 Lean 증명·0-Y와 BMS의 동형): <https://github.com/Phyrion1343/1Y-Well-Ordering-Lean>
- Phyrion, 1-Y 정초성의 ZFC에서의 증명: <https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/blob/main/research/1y-zfc-well-ordering-proof.md>
- koteitan, *1y-wo-por* (1-Y 산의 정의 해설): <https://github.com/koteitan/1y-wo-por>
- R. Hunter: <https://arxiv.org/abs/2307.04606>
- MathOverflow 518288: <https://mathoverflow.net/q/518288>
