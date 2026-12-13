[Chinese (Simplified)](README-zh-hans.md) | [Chinese (Traditional)](README-zh-hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# 1-Y 수열의 순서수의 상계와 하계: $`|\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2| \lt |\text{1-Y}| \lt |\Pi^2_1\text{-}\mathsf{CA}_0|`$

## 물음

1-Y 수열 (Y 수열)의 순서수 $`|\text{1-Y}|`$에 대하여, $`|\Pi^2_k\text{-}\mathsf{CA}_0| \le |\text{1-Y}|`$가 되는 $`k`$를
[hzyhhzy/proof-theoretic-ordinal-results](https://github.com/hzyhhzy/proof-theoretic-ordinal-results)와 같은 방법
(BMS의 행 수를 거쳐 증명론적 순서수를 재는 방법)으로 구한다.
또한 $`|\text{1-Y}| \lt |\Pi^x_y\text{-}\mathsf{CA}_0|`$가 되는 상계를 구한다.

## 답

$`k = 0`$이다.

```math
|\Pi^1_n\text{-}\mathsf{CA}_0| \le o\bigl((1,2,4,\ldots,2^{n+2})\bigr) < o((1,3)),\qquad |\Pi^2_0\text{-}\mathsf{CA}_0| = |Z_2| \le o((1,3)) < |\text{1-Y}| .
```

여기서 $`o(s)`$는 1-Y의 표준열 $`s`$의 순서수이고, $`|\text{1-Y}|`$는 표준열 전체의 사전식 순서의 순서형이다.

상계는 $`x = 2`$, $`y = 1`$이다 (Lean으로 검사 완료).

```math
|\text{1-Y}| < |\Pi^2_1\text{-}\mathsf{CA}_0| < |Z_3| .
```

따라서 이 개략이 옳다면 $`|\Pi^2_k\text{-}\mathsf{CA}_0| \le |\text{1-Y}|`$를 만족하는 것은 $`k = 0`$뿐이며, 1-Y의 순서수는 $`\Pi^2_0\text{-}\mathsf{CA}_0`$와 $`\Pi^2_1\text{-}\mathsf{CA}_0`$의 증명론적 순서수 사이에 있다. 이 사이는 넓다 (한 단계 아래의 유형에서는 $`\mathsf{ACA}_0`$와 $`\Pi^1_1\text{-}\mathsf{CA}_0`$의 사이, BMS에서는 2행 행렬 전체에 해당한다). 자세한 내용은 [upper.md](upper-ko.md)의 7절에 있다.
사용자가 $`\Pi^1_k`$를 의도하고 쓴 경우에는, 모든 $`k`$에서 $`|\Pi^1_k\text{-}\mathsf{CA}_0| \lt  |\text{1-Y}|`$가 성립한다.

상계는 더 약한 두 이론에서도 성립한다 (Lean으로 검사 완료. [upper-ko.md](upper-ko.md)의 7절).

```math
|\text{1-Y}| < |T_{\mathrm{1Y}}| \le |\mathsf{ATR}^3_0| \le |\Pi^2_1\text{-}\mathsf{CA}_0| .
```

여기서 $`\mathsf{ATR}^3_0`$은 3계 $`\mathsf{ATR}_0`$ ($`\Pi^2_0\text{-}\mathsf{CA}_0`$에 클래스에 대해 정초인 관계를 따르는 $`\Pi^2_0`$ 작용소의 초한 재귀를 더한 것)이고, $`T_{\mathrm{1Y}}`$는 $`\Pi^2_0\text{-}\mathsf{CA}_0`$에 상계의 증명이 쓰는 두 재귀만 더한 것이다.

상단 술어의 층을 수사로 제한하면 $`|\text{1-Y}| \le |T_{\lt\omega}| \le |T_{\mathrm{1Y}}|`$인 이론 $`T_{\lt\omega}`$를 얻는다 (Lean으로 검사함). 첫 $`\le`$가 진부등호인지는 알려져 있지 않다. $`T_{\lt\omega}`$는 $`\Pi^2_0\text{-}\mathsf{CA}_0`$에 길이 $`\omega_1`$ 이하의 재귀만 더한 이론 $`\Pi^2_0\text{-}\mathsf{CA}_0^+`$ ($`\mathsf{ACA}_0^+`$의 3계 유사물)에 포함된다. 따라서 $`|\text{1-Y}| \le |\Pi^2_0\text{-}\mathsf{CA}_0^+| \le |\mathsf{ATR}^3_0|`$이다 (Lean으로 검사함).

## 방법

1. hzyhhzy는 Lean으로 $`|\Pi^1_n\text{-}\mathsf{CA}_0| = \mathrm{rowLimit}(n+1)`$ (높이 $`n+1`$ 이하인 BMS의 순서형)을 증명했다. Goucher는 Lean으로 BMS 전체의 순서수가 $`|Z_2|`$와 같음을 증명했다. hzyhhzy는 이것과 합쳐 $`\sup_n |\Pi^1_n\text{-}\mathsf{CA}_0| = |Z_2|`$를 Lean으로 보였다.
2. 본고는 **계단 사상** $`\mathrm{St}_h`$를 정의한다. 이것은 높이 $`h`$인 BMS 행렬 $`X`$ 앞에 $`h-1`$개의 열 $`\pi_j = (j, j-1, \ldots, 1, 0, \ldots)`$를 놓고, 각 열에 $`(h-1, h-2, \ldots, 0)`$를 더하는 것이다. $`X`$의 전개 $`X[N]`$는 $`\mathrm{St}_h(X)`$로부터의 BMS 전개 경로에서 반드시 얻어진다.
3. 그 경로 위의 행렬은 모두 Phyrion의 부호화 $`D`$의 상이며, one-layer인 1-Y 수열에 대응한다. one-layer 수열에서는 1-Y의 전개가 0-Y의 전개와 일치한다. Phyrion은 Lean으로 $`D(E^0_N(s)) = D(s)[N]`$를 증명했다. 따라서 $`\mathrm{seed}(h+1)`$ 아래의 BMS 하강은 1-Y의 $`(1,2,4,\ldots,2^{h+1}) = (1,3)[h+1]`$ 아래의 하강으로 옮겨진다. 하강의 길이에 대한 귀납법으로 $`\mathrm{rowLimit}(h) \le o((1,2,4,\ldots,2^{h+1}))`$를 얻는다.
4. $`\Pi^2_0\text{-}\mathsf{CA}_0`$는 $`\mathcal L_2`$의 문장에 대하여 $`Z_2`$의 보존적 확대이다 (정의 가능한 클래스로 모델을 확장한다).

상계는 다음 절차에 따른다.

1. Phyrion은 ZFC에서 1-Y의 정초성을 증명했다 (종이 위의 증명). 강도를 쓰는 것은 $`L_{\omega_1}`$ 위의 진리 술어의 탑과 그 위의 Skolem 폐포로부터 가산 순서수의 열 $`\alpha_0 \lt \alpha_1 \lt \cdots`$를 만드는 단계뿐이다. 후반부는 그 열의 부호만 읽는다.
2. 본고는 이 열의 존재를 나타내는 $`\Sigma^1_2`$ 문장 $`\mathsf S`$를 잡고, $`\mathsf{ATR}_0 + \mathsf S`$가 1-Y의 정초성을 증명함을 개략적으로 보인다.
3. $`\Pi^2_1\text{-}\mathsf{CA}_0`$는 3계 ATR (클래스 위의 초한 재귀)을 증명하며, 그것으로 만드는 상단 술어와 이름 (항의 값)의 첫 간극을 쓰면 선택 공리 없이 $`\mathsf S`$를 증명한다.

하계의 자세한 정의와 증명은 [lower.md](lower-ko.md)에, 상계의 개략은 [upper.md](upper-ko.md)에 있다. $`\Pi^2_0\text{-}\mathsf{CA}_0`$의 정의는 [pi20-ca0-definition.md](pi20-ca0-definition-ko.md)에 있다.

## 무엇이 증명되었는가

| 부분 | 상태 |
|---|---|
| $`\lvert\Pi^1_n\text{-}\mathsf{CA}_0\rvert = \mathrm{rowLimit}(n+1)`$, $`\sup = \lvert Z_2\rvert`$ | hzyhhzy와 Goucher의 Lean 증명 |
| 1-Y의 정렬성, 정준 재구성, $`F(D(s)) = s`$, $`D(E^0_N(s)) = D(s)[N]`$ | Phyrion의 Lean 증명 |
| one-layer 보조정리, 계단 사상의 보조정리, 씨앗 등식, 조립, $`\Pi^2_0`$의 보존성 | 본고의 종이 위의 증명 + 컴퓨터 검사 (Lean 미형식화) |
| 상계 $`\lvert\text{1-Y}\rvert \lt \lvert\Pi^2_1\text{-}\mathsf{CA}_0\rvert`$ | 본고의 개략 (upper.md). Lean으로 검사 완료 |
| $`\lvert\text{1-Y}\rvert \lt \lvert T_{\mathrm{1Y}}\rvert \le \lvert\mathsf{ATR}^3_0\rvert \le \lvert\Pi^2_1\text{-}\mathsf{CA}_0\rvert`$ | 본고의 개략 (upper.md의 7절). Lean으로 검사 완료 |
| $`\lvert\text{1-Y}\rvert \le \lvert T_{\lt\omega}\rvert \le \lvert T_{\mathrm{1Y}}\rvert`$ | 본고의 개략 (upper.md의 7절). Lean으로 검사 완료 |
| $`\lvert\text{1-Y}\rvert \le \lvert T_{\lt\omega}\rvert \le \lvert\Pi^2_0\text{-}\mathsf{CA}_0^+\rvert \le \lvert\mathsf{ATR}^3_0\rvert`$ | 본고의 개략 (upper.md의 7절). Lean으로 검사 완료 |

## 상계의 Lean 증명의 검증

Lean의 주정리는 `OneYBounds.upperBound : UpperBound` ([lean/OneYBounds/Main.lean](lean/OneYBounds/Main.lean))이다. `UpperBound`는 “생성된 1-Y 수열의 사전식 순서의 정렬성의 증명 `wo` 중 어느 것에 대해서도 `oneYType wo < pto₃ 1`”이라는 명제이다 ([lean/OneYBounds/Statement.lean](lean/OneYBounds/Statement.lean)). 이것을 다음 세 가지 방법으로 확인했다.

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
3. **expand의 수치 대조.** 1y-wo-por의 `OneY.Numeric.expandValues`를 Lean 실행 파일로 만들어, naruyoko의 [YNySequence](https://naruyoko.github.io/YNySequence/) (Version 1 (+0.1.1)-a)의 `expand` (script.js를 Node.js로 실행)와 비교했다.
   - 입력은 씨앗 $`(1,m)`$로부터 전개로 얻어지는 표준열로 했다. 먼저 JS만으로 다음 두 묶음 (총 171,000건, 중복 포함)을 실행했다.
     - 씨앗 $`(1,2), \dots, (1,8)`$로부터 9회 이내의 전개로 얻어지는, 값이 40 이하이고 길이가 14 이하인 표준열 1,689개와 $`N = 0,1,2,3`$의 쌍 6,756건
     - 씨앗 $`(1,2), \dots, (1,10)`$로부터 40회 이내의 전개로 얻어지는, 값이 10 이하이고 길이가 12 이하인 표준열 27,374개와 $`N = 0, \dots, 5`$의 쌍 164,244건
   - 이 171,000건에서 한 번이라도 실행되는 script.js의 부분을 V8 커버리지로 조사했다. 다음 549건은 그 부분을 모두 실행한다.
     - 값이 5 이하인 수열의 540건
     - 값이 8 이하인 수열에서 고른 7건
     - $`(1,3,6,8,11)`$의 $`N = 0`$과 $`(1,3,7,15)`$의 $`N = 1`$
   - 결과: 549건 모두에서 Lean과 JS의 출력이 일치했다.
   - 실행 시간 (Intel Core i7-14700F, WSL2): 549건에서 csimp로 교체한 Lean이 14초, JS가 0.02초였다.
   - `expand`의 분기 중 171,000건 어디에서도 실행되지 않은 것이 8개 있다. 그중 7개는 코드로부터 어떤 입력에서도 실행되지 않음을 알 수 있다 (아래 표 뒤에 이유를 적었다).
   - Lean 측에서는 후속인 경우와, bad root의 층 $`K`$에 대해 $`k \lt K`$, $`k = K`$, $`k \gt K`$의 세 가지 층 구성 방법을 모두 거쳤다.
   - **계산의 고속화.** `expandValues`는 층과 산의 행을 값을 저장하지 않는 함수로 가진다. 그 때문에 층의 수 (수열의 최댓값)가 1 늘 때마다 계산 시간이 약 3배가 된다 ($`(1,2,4,8,9)`$의 $`N = 0`$은 170초 안에 끝나지 않는다).
     - 대조에서는 `rows`와 `layers`를, 열 $`0, \dots, c`$를 표로 만들어 계산하는 버전 `rowsFast`, `layersFast`로 교체했다.
     - 교체에는 `@[csimp]`를 사용했다. 이것은 컴파일된 코드만 바꾸는 장치이며, 원래 정의와 같다는 정리 `rows_eq_rowsFast`, `layers_eq_layersFast`를 Lean으로 증명해 두었다. 정의와 증명은 바꾸지 않았다.
     - 교체는 이 대조를 위한 작업용 사본에서만 했으며, 1y-wo-por에는 넣지 않았다.
     - 교체한 버전의 출력은 교체하지 않은 버전으로 계산한 547건 (값이 8 이하)과 바이트 단위로 같았다.

### 수치 대조의 분기와 건수

script.js의 `expand`의 분기마다, 그 분기 안의 구문을 실행한 케이스의 수를 세었다.

| script.js의 분기 | 행 | 대조한 549건 |
|---|---:|---:|
| 후속 (끝에 부모가 없음) | 181 | 140 |
| 극한 (끝에 부모가 있음) | 183 | 409 |
| 극한 › yamakazi (대각선의 끝이 1) | 193 | 409 |
| 극한 › funka (대각선을 재귀적으로 전개) | 203 | 16 |
| 극한 › 부모를 고정한 원소의 전달 (v 표기법) | 141 | 1 |
| 사본 만들기 (N ≥ 1) | 227 | 307 |
| 사본 › 오름차순 | 257 | 307 |
| 오름차순 › Bb | 260 | 5 |
| 오름차순 › Bb › bad root의 열 | 263 | 5 |
| 오름차순 › Bb › 그 밖의 열 | 265 | 2 |
| ⛔️ 오름차순 › Bb › 부모를 찾지 못함 | 273 | 0 |
| 오름차순 › Br replace | 281 | 307 |
| 오름차순 › Br replace › funka일 때의 bad root의 열 | 284 | 12 |
| 오름차순 › Br replace › 그 밖의 열 | 286 | 307 |
| 오름차순 › Br replace › 부모를 찾지 못함 | 294 | 158 |
| 오름차순 › Br extend | 302 | 12 |
| 오름차순 › Br extend › funka일 때의 bad root의 열 | 305 | 12 |
| ⛔️ 오름차순 › Br extend › 그 밖의 열 | 307 | 0 |
| 오름차순 › Br extend › 부모를 찾지 못함 | 315 | 12 |
| 오름차순 › Be | 324 | 259 |
| ⛔️ 오름차순 › Be › funka일 때의 bad root의 열 | 327 | 0 |
| 오름차순 › Be › 그 밖의 열 | 329 | 259 |
| 오름차순 › Be › 부모를 찾지 못함 | 337 | 259 |
| 사본 › 오름차순 아님 | 348 | 2 |
| ⛔️ 오름차순 아님 › bad root 열의 경고 | 347 | 0 |
| ⛔️ 오름차순 아님 › 새 단 추가 | 349 | 0 |
| ⛔️ 오름차순 아님 › bad root의 열 | 355 | 0 |
| 오름차순 아님 › 그 밖의 열 | 357 | 2 |
| 오름차순 아님 › 부모를 찾지 못함 | 365 | 2 |
| 오름차순 판정에서 bad root 단의 해당 위치가 비어 있음 | 244 | 0 |
| 산에서 수열로의 복원 › 값이 이미 있음 | 385 | 545 |
| 산에서 수열로의 복원 › 왼쪽 위와 부모로부터 계산 | 386 | 271 |
| ⛔️ 예외 “Mountain not complete” | 388 | 0 |

- 건수는 그 분기 안의 구문을 한 번이라도 실행한 케이스의 수이다. 재귀 호출 안에서 실행한 경우도 센다. V8 커버리지로 측정했다.
- funka 케이스는 대각선을 재귀적으로 전개하는 중에 yamakazi도 실행한다. 그 때문에 yamakazi의 건수는 극한의 건수와 같아진다. 가장 바깥쪽 호출에서 yamakazi가 되는 것은 549건 중 393건이다.
- Bb, Br replace, Br extend, Be는 script.js의 주석에 있는 이름이다.
- 건수가 0인 8개의 분기는 171,000건 어디에서도 실행되지 않았다. 그중 ⛔️를 붙인 7개는 다음 이유로 어떤 입력에서도 실행되지 않는다. 이것은 script.js를 읽은 논의이며, 기계로는 검사하지 않았다.
  - Br extend › 그 밖의 열 (307행): Br extend에 들어가는 것은 bad root의 열뿐이며, 그 안의 else에 들어가는 것은 yamakazi일 때뿐이다. yamakazi에서는 `cutHeight`와 `badRootHeight`가 같으므로 Br extend의 행 범위가 비게 된다.
  - Be › funka일 때의 bad root의 열 (327행): funka에서는 `badRootHeight`가 bad root 열의 최상단이므로, bad root의 열에서는 Be의 행 범위가 비게 된다.
  - 오름차순 아님 › bad root 열의 경고 (347행), 오름차순 아님 › bad root의 열 (355행): bad root의 단은 bad root의 열을 포함하므로, bad root의 열에서는 오름차순 판정이 첫걸음에서 참이 된다.
  - 오름차순 아님 › 새 단 추가 (349행): 행 번호는 `seamHeight` 미만이고, `seamHeight`는 자른 뒤의 단의 수 이하이므로, 그 단은 이미 있다.
  - Bb › 부모를 찾지 못함 (273행): 복사하는 원소의 부모는 원래 열이나, 같은 회차 (bad root의 열에서는 한 회차 전)에 복사한 열에 있다. 그 열에는 같은 단의 원소가 이미 있다.
  - 예외 “Mountain not complete” (388행): 복사한 열의 각 단 위에는 다음 단이 만들어진다. 각 열의 사본의 최상단은 원래 열의 최상단에서 복사하므로 부모를 갖지 않는다.
- 나머지 “오름차순 판정에서 bad root 단의 해당 위치가 비어 있음” (244행)은, bad root의 열과 자른 열 사이의 열이 bad root의 단에 반드시 있는가 하는 산의 성질에 따른다. 코드만으로는 정해지지 않으며, 확인하지 않았다.

Lean 측의 경우 나누기와 건수는 다음과 같다. 가장 바깥쪽 호출에서 yamakazi가 되는 케이스는, 극한의 409건 모두에서, Lean에서 bad root의 층이 $`K = 0`$이 되는 케이스와 일치했다 (funka는 $`K \ge 1`$에 해당한다).

| Lean의 경우 나누기 | 대조한 549건 |
|---|---:|
| 후속 (bad root가 없음) | 140 |
| bad root의 층 $`K = 0`$ | 393 |
| bad root의 층 $`K \ge 1`$ ($`k \lt K`$인 층이 있음) | 16 |
| $`k \gt K`$인 층이 있음 | 409 |
| bad root의 행 $`d = 0`$ | 402 |
| bad root의 행 $`d \ge 1`$ | 7 |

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

- `lower.md`: 하계의 정의, 정리, 증명, 검사 범위
- `upper.md`: 상계 증명의 개략
- `docs/plan.md`: 상계를 Lean으로 형식화하는 계획
- `docs/task.md`: 진척 트리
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
