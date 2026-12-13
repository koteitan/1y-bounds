[← Back](../README-ko.md) | [Chinese (Simplified)](plan-zh-hans.md) | [Chinese (Traditional)](plan-zh-hant.md) | [English](plan.md) | [Japanese](plan-ja.md) | [Korean](plan-ko.md)

# upper.md의 형식화 계획

**상태.** M0 (언어·이론·순서수의 정의와 목표 정리의 기술), M1 (바깥쪽의 (E1)–(E4)와 내부 언어), M2 (보조정리 A'), M3 (WO 부호 위의 $`R`$와 (S1)–(S3)), M4 (부호에 의존하지 않음, 보조정리 D, 보조정리 E), M5 (3계 내부 언어, 보조정리 B, 상단 술어 $`\mathrm{Top}`$), M6 (이름, 첫 간극, 사슬, 보조정리 C')가 끝났다. M7 (결합)도 끝났다. 보조정리 C'는 증명 완료이며 (`Supplied.lemmaC`), 목표 정리 `UpperBound`는 가정 없이 증명 완료이다 (`OneYBounds.upperBound`). 진척은 [task.md](task-ko.md)에 있다. Lean 코드는 [lean/](../lean/)에 있다. 나머지는 계획이다. [upper.md](../upper-ko.md)의 상계 $`|\text{1-Y}| \lt |\Pi^2_1\text{-}\mathsf{CA}_0|`$를 Lean으로 증명하는 계획을 적는다. 증명론적 순서수는 Goucher 및 hzyhhzy와 같은 정의를 쓴다.

## 0. 요약

- 목표는 1절의 명제 `UpperBound`를 증명하는 것이다. $`|\Pi^2_k\text{-}\mathsf{CA}_0|`$는 Goucher의 $`|Z_2|`$의 정의를 3계 언어로 넓혀 정한다.
- 증명은 Goucher와 마찬가지로 완전성 정리를 거친다. $`\Pi^2_1\text{-}\mathsf{CA}_0`$의 모든 모델에서 어떤 재귀적 순서 $`P`$의 최소원 원리가 성립함을 보인다. $`P`$의 순서형은 $`|\text{1-Y}|+1`$ 이상으로 잡는다.
- upper.md 구판의 개략을, 형식화하기 쉬운 형태로 세 군데 재구성했다. upper.md는 재구성한 형태로 다시 써 두었다.

| 부분 | 구판의 upper.md | 이 계획 |
|---|---|---|
| 의미 층 | $`L_{\omega_1}`$ 위의 진리의 탑, Skolem 폐포, Mostowski 붕괴 | 순서수 위의 관계 $`R`$ ([1y-wo-por](https://github.com/koteitan/1y-wo-por)의 patterns of resemblance에 의한 의미 층) |
| 보조정리 A | 조합 층을 모델 내부에서 다시 증명한다 | 증명서 (Goucher의 방법). 모델 내부에서는 검사기의 건전성만 보인다 |
| 공급문 | 열 $`(\alpha_n)`$과 탑의 부호 | 레이블 구조 $`(\alpha, \prec, R, c)`$의 존재만 진술하는 문장 |

- 규모 추정은 6만~12만 행이다 (3절). 비교로서, Goucher의 z2_eq_bm4는 46,027행이다.

## 1. 목표 정리

Goucher의 논리 라이브러리 ([z2_eq_bm4](https://github.com/apgoucher/z2_eq_bm4))는 다중 소트 1계 논리이다. 강완전성 정리는 시그니처 기호의 부호화 (`SymbolCoding`)를 받는 일반적인 형태로 증명되어 있다 ([NativeCompleteness.lean](https://github.com/apgoucher/z2_eq_bm4/blob/master/Z2BM4/NativeCompleteness.lean)). 2계 산술의 시그니처 `sig` (소트는 수와 집합) 옆에 3계 시그니처를 더한다.

| 이름 | 내용 |
|---|---|
| `sig₃` | 소트는 수·집합·클래스의 3개. 함수는 $`0, S, +, \cdot`$. 관계는 “수 $`\in`$ 집합”과 “집합 $`\in`$ 클래스”의 2개 |
| `theory₃ k` | [lower.md의 1.4절](../lower-ko.md#14-이론과-증명론적-순서수)의 $`\Pi^2_k\text{-}\mathsf{CA}_0`$의 공리 |
| `Presentation₃ k` | Goucher의 `Presentation`의 필드 (산술적인 비교 논리식, 재귀성, 추이성, 비교 가능성)와, `theory₃ k`에서의 최소원 원리의 Hilbert 도출 |
| `pto₃ k` | `Presentation₃ k` 전체에 걸친 순서형의 상한. 이것이 $`|\Pi^2_k\text{-}\mathsf{CA}_0|`$이다 |
| `oneYType wo` | 생성된 1-Y 수열 전체 `GeneratedExpr`의 사전식 순서 `GeneratedLt`의 순서형. 정의는 1y-wo-por의 [OneY/Dynamics.lean](https://github.com/koteitan/1y-wo-por/blob/main/OneY/Dynamics.lean) (Phyrion의 정의) |

`Presentation₃`는 hzyhhzy의 `FragmentPresentation` ([Fragment.lean](https://github.com/hzyhhzy/proof-theoretic-ordinal-results/blob/main/bms-bounds/Fragment.lean))과 같은 형태이다. 단, $`Z_2`$의 도출 필드는 갖지 않는다. 비교 논리식은 `sig`로 쓰고, `Reduct.formula`로 `sig₃`로 번역한다 (2.3절). 최소원 원리의 문장은 z2_eq_bm4의 `minimumSentence`를 “수 $`\in`$ 집합” 관계에 대해 쓴다.

```lean
def UpperBound : Prop :=
  ∀ wo : Por.StrictWellOrder GeneratedExpr GeneratedLt, oneYType wo < pto₃ 1
```

`wo`는 1y-wo-por의 `generated_strictWellOrder expansion_wellFounded`로 주어진다. 이것은 Goucher의 `bm4Type wo`와 같은 형태이다.

Lean 파일은 다음과 같다 (총 12,000행). 모두 `sorry`를 포함하지 않으며, 공리는 `propext`, `Classical.choice`, `Quot.sound`뿐이다.

| 파일 | 내용 |
|---|---|
| [Theory3.lean](../lean/OneYBounds/Theory3.lean) | `sig₃`, $`\Pi^2_k`$ 논리식 `Pi2`, `theory₃ k`, 표준 모델 `fullModel₃`에서 공리가 성립함 (`fullModel₃_models`), 완전성 정리의 적용 `derive₃` |
| [Ordinal3.lean](../lean/OneYBounds/Ordinal3.lean) | `Presentation₃ k`, 건전성에 의한 정초성, `pto₃ k`, `pto₃`의 단조성 |
| [Statement.lean](../lean/OneYBounds/Statement.lean) | `oneYType`, `UpperBound`, 마지막 단계의 보조정리 `oneYType_lt_pto₃_of_lt_type` |
| [Rank.lean](../lean/OneYBounds/Rank.lean) | (E2) `Gen.exists_le_expand`, 순서형의 비교 `oneYType_lt_type` |
| [Free.lean](../lean/OneYBounds/Free.lean) | 자유 프레임 (`Term`, `Fact`, `Derives`), 그 유한 반영 `finiteReflection`, 자유 프레임에서의 (E1) `step` |
| [Cert.lean](../lean/OneYBounds/Cert.lean) | 증명서의 행 `Line`, 검사기 `Valid`와 `Accept`, 자유 프레임의 도출을 증명서로 쓸 수 있음 `certified`, 어느 단계에나 수리되는 증명서가 있음 `exists_accept` |
| [Reduct.lean](../lean/OneYBounds/Reduct.lean) | `sig`에서 `sig₃`로의 번역 `formula`와 참거짓의 일치 `satisfies_formula`, 클래스를 제외한 구조 `reduct`, 그것이 Goucher의 `Z2`의 모델임 `reduct_models`, 최소원 원리 문장의 이송 `trueIn_minimumPrinciple` |
| [Arith.lean](../lean/OneYBounds/Arith.lean) | 변수를 de Bruijn 번호로 쓰는 내부 언어 (`Tm`, `Fm`), 의미 `Fm.holds`, `sig`의 논리식으로의 변환과 읽기 `Fm.read`, $`Z_2`$의 모델에서의 내포·귀납법·최소수 원리 |
| [ModelArith.lean](../lean/OneYBounds/ModelArith.lean) | $`Z_2`$의 모델에서의 덧셈과 순서의 성질, 쌍과 β 함수의 값의 상계 |
| [Code.lean](../lean/OneYBounds/Code.lean) | 도식·항·사실·행·증명서의 수로의 부호화, 표준 모델 `Std` |
| [Form.lean](../lean/OneYBounds/Form.lean) | 쌍의 분해와 열의 읽기의 논리식 (양화사는 모두 유계)과, 어느 모델에서나 성립하는 의미의 보조정리 |
| [Check.lean](../lean/OneYBounds/Check.lean) | 검사기의 논리식 `accept`와 그 의미 `Accept` (`holds_accept`) |
| [CheckStd.lean](../lean/OneYBounds/CheckStd.lean) | 수리되는 증명서의 부호가 표준 모델에서 검사기의 논리식을 만족함 `accept_code` |
| [Tree.lean](../lean/OneYBounds/Tree.lean) | 트리 $`T`$의 노드의 논리식 `node`, Kleene–Brouwer 순서 `kb`, 순서 $`P`$의 논리식 `ord`와 그 의미 |
| [TreeStd.lean](../lean/OneYBounds/TreeStd.lean) | 표준 모델에서 $`P`$가 엄격 선형 순서임 (`ord_irrefl`, `ord_trans`, `ord_total`), 자식 노드의 존재 `exists_child` |
| [ArithFree.lean](../lean/OneYBounds/ArithFree.lean) | 집합 변수가 없는 논리식을 산술적인 논리식으로 쓰는 것 `Fm.writeA`, 두 자유 변수를 가지는 형태 `Fm.twoF` |
| [Decide.lean](../lean/OneYBounds/Decide.lean) | 유계 논리식의 평가 `Fm.evalL`이 원시 재귀적이며, 표준 모델에서의 참거짓과 일치함 |
| [Order.lean](../lean/OneYBounds/Order.lean) | $`P`$의 비교 논리식 `formula`가 산술적이고 (`arithmetic`), 재귀적이며 (`recursive`), 선형 순서임 (`transitive`, `comparable`) |
| [Child.lean](../lean/OneYBounds/Child.lean) | 노드와 수열의 대응 `SeqNode`, 뿌리 아래의 씨앗 노드 `start`, 자식 노드 `child`, 비교 논리식이 `formula`인 표시의 순서형이 $`|\text{1-Y}|`$보다 큼 `lt_type` |
| [Supply.lean](../lean/OneYBounds/Supply.lean) | 공급문의 집합 `Data` (레이블, $`\prec`$, $`R`$, 사슬)와 (S1)–(S4) `Holds` |
| [SoundForm.lean](../lean/OneYBounds/SoundForm.lean) | 건전성 귀납법의 불변 조건 `qF`와, 내포로 만드는 집합의 논리식, 그 의미 |
| [Sound.lean](../lean/OneYBounds/Sound.lean) | 검사기의 건전성 `sound`: 수리된 증명서는 표현을 끝 레이블이 작은 표현으로 옮긴다 |
| [MinForm.lean](../lean/OneYBounds/MinForm.lean) | 표현 `repF`, 왼쪽 끝 경로의 노드 `pathF`, 끝 레이블의 집합 `yF`의 논리식과 그 의미 |
| [Minimum.lean](../lean/OneYBounds/Minimum.lean) | 최소원의 논의: 왼쪽 끝 경로의 자식 `path_child`, $`Y`$가 비어 있지 않음 `y_nonempty`, $`Y`$가 아래로 뻗음 `y_step`, 최소원의 존재 `minimum` |
| [LemmaA.lean](../lean/OneYBounds/LemmaA.lean) | 보조정리 A': $`Z_2`$의 모델 `minimumSentence_true`와 `theory₃ k`의 모델의 축약 `minimumPrinciple_true`에서의 $`P`$의 최소원 원리 |
| [Final.lean](../lean/OneYBounds/Final.lean) | 보조정리 C'의 주장 `LemmaC`, 그것을 가정으로 한 $`P`$의 표시 `presentation`, 보조정리 C'와 전개의 정초성을 가정으로 한 목표 정리 `upperBound` |
| [Recursion.lean](../lean/OneYBounds/Recursion.lean) | 내부 언어의 논리식으로 준 국소적 작용소의, 정초적인 부호를 따르는 초한 재귀 `recursion` (z2_eq_bm4의 `DiagramRecursion.history`를 쓴다) |
| [Keys.lean](../lean/OneYBounds/Keys.lean) | $`R`$의 재귀의 키 $`(k, \eta, a, b)`$와, $`(b, k, \eta)`$의 사전식 순서의 부호 `keyCode`, 그 정초성 `minimum` |
| [Resemble.lean](../lean/OneYBounds/Resemble.lean) | 질의의 충족 `Sat`, 재귀의 한 단계 `Rule` (2.4절의 $`R^-`$), 그것이 키보다 아래만 읽음 `keyRule_local` |
| [Construct.lean](../lean/OneYBounds/Construct.lean) | WO 부호마다의 공급문의 집합 `exists_data`와, 그것이 (S1)–(S3)을 만족함 `holds_of_data` |
| [Good.lean](../lean/OneYBounds/Good.lean) | 좋은 점 `Good`, 보조정리 D `chain_rule`, 좋은 점의 증가열로부터 공급문이 성립함 `holds_of_good`, 보조정리 E `replace`, 가산 상단의 경우 `good_top` |
| [Transport.lean](../lean/OneYBounds/Transport.lean) | 시작 절편의 동형 `PIso`를 따라 질의의 충족과 매개변수가 옮겨짐 (`sat_along`, `params_along`), $`R^-`$가 동형으로 서로 옮겨짐 `transport` |
| [Arith3.lean](../lean/OneYBounds/Arith3.lean) | 3계 내부 언어 (`Fm3`, 클래스의 양화사와 “집합 $`\in`$ 클래스”를 가진다), 의미 `Fm3.holds`, `sig₃`로의 변환과 읽기, $`\Pi^2_1`$ 내포 공리에 의한 집합과 클래스의 내포 (`setOf`, `classOf`) |
| [ClassRec.lean](../lean/OneYBounds/ClassRec.lean) | 보조정리 B: 클래스 위의 정초적인 순서를 따르는, 클래스를 매개변수로 하는 $`\Pi^2_0`$ 작용소의 재귀 `exists_fix` |
| [CodeForm.lean](../lean/OneYBounds/CodeForm.lean) | WO 부호에 대한 논리식 (정렬 순서 `woF`, 시작 절편의 동형 `initIsoF`, `Below`, 재귀의 고정점 `fixF`)과, 조 $`(l, V, a, b)`$를 집합으로 나타내는 부호 `Enc` |
| [Top.lean](../lean/OneYBounds/Top.lean) | 상단 술어: 클래스 상단에서의 충족 `SatK`, 단계의 논리식 `StageTop`, 단계의 순서 `LtTop`의 추이성과 정초성, 단계가 앞 단계만 읽음 `stage_local`, $`\mathrm{Top}`$의 존재 `exists_top` |
| [TopIso.lean](../lean/OneYBounds/TopIso.lean) | $`\mathrm{Top}`$이 부호에 의존하지 않음: 시작 절편이 동형인 부호는 동시에 $`\mathrm{Top}`$에 속한다 `mem_of_topR` |
| [Val.lean](../lean/OneYBounds/Val.lean) | 항의 값: 4종의 항 (증인의 높이 $`h_\kappa`$와 $`h_s`$, 다음 좋은 점 $`\mathrm{next}_\kappa`$와 $`\mathrm{next}_s`$)의 단계의 논리식 `StageVal`, 보조정리 B에 의한 값의 클래스 `exists_val`, 값이 시작 절편의 동형을 제외하고 유일함 `val_unique` |
| [Names.lean](../lean/OneYBounds/Names.lean) | 이름 `Raw`, 이름이 없는 최소의 순서형 $`\nu_0`$와 경우 (a), (b) `gap`, 각 연산의 값의 존재 (`val_winK`, `val_winS`, `val_goodK`, `val_goodS`) |
| [Assemble.lean](../lean/OneYBounds/Assemble.lean) | 증인의 시작 절편의 동형을 따른 이송 `transfer`, $`R^-`$의 부호 교체 (`fix_agree`, `sat_fix`), 좋은 점의 증가열 `chain` |
| [LemmaC.lean](../lean/OneYBounds/LemmaC.lean) | 보조정리 C' `lemmaC`: 경우 (a) `caseA` (보조정리 E), 경우 (b) `caseB` (`good_top`). 전개의 정초성만을 가정으로 한 목표 정리 `upperBound` |
| [Main.lean](../lean/OneYBounds/Main.lean) | 1y-wo-por의 `Por.expansion_wellFounded`를 쓴, 가정 없는 목표 정리 `upperBound`와 그 순서형의 형태 `generated_lt_pto₃` |
| [Weak.lean](../lean/OneYBounds/Weak.lean) | 재귀 공리 `recSentence`, 이론 `theoryATR` ($`\mathsf{ATR}^3_0`$), `theory1Y` ($`T_{\mathrm{1Y}}`$), `theoryOmega` ($`T_{\lt\omega}`$), 그 순서수 `ptoIn`, 부등식 `oneY_lt_pto1Y`, `pto1Y_le_ptoATR`, `ptoATR_le_pto₃`, `oneY_le_ptoOmega`, `ptoOmega_le_pto1Y` |
| [Layer.lean](../lean/OneYBounds/Layer.lean) | 층을 $`L`$로 제한한 순서 $`P_L`$ (`ordLFm`)와 그 제시, $`P_L`$에 대한 보조정리 A' `minimumPrincipleL_true`, 씨앗의 순위가 $`\mathrm{otp}(P_{L(m)})`$보다 작다는 것 `typein_seed_lt_type` |
| [Plus.lean](../lean/OneYBounds/Plus.lean) | 블록 순서 $`\lhd^c_{\omega_1}`$ `LtBlock`, 길이 $`\omega_1`$의 재귀로 만드는 $`\mathrm{Top}`$의 한 층 `step`, 층 $`L`$까지의 $`\mathrm{Top}`$ `exists_topL`, 이론 `theoryPlus` ($`\Pi^2_0\text{-}\mathsf{CA}_0^+`$)와 부등식 `ptoOmega_le_ptoPlus`, `ptoPlus_le_ptoATR`, `oneY_le_ptoPlus` |

## 2. 증명의 형태

```math
|\text{1-Y}| \lt \mathrm{otp}(P) \le |\Pi^2_1\text{-}\mathsf{CA}_0| .
```

### 2.1 순서 P

$`T`$를 다음 유한열 $`\sigma`$ 전체의 트리로 한다.

```math
\sigma = \bigl(D_0, (D_1, c_1), \ldots, (D_j, c_j)\bigr)
```

여기서 $`D_i`$는 비어 있지 않은 도식 (1y-wo-por의 `Diagram`)이며, $`c_i`$는 단계 $`(D_{i-1}, D_i)`$의 증명서로서 검사기 `Cert.Accept`에 수리되는 것이다 (2.3절). 수로의 부호화에서는 열의 항을 쌍 $`(D_i, c_i)`$ (단, $`c_0 = 0`$)로 하고, 열의 부호는 길이와 β 함수 부호의 쌍 중 최소의 것으로 한다 (`Tree.node`). 1-Y의 전개는 트리의 정의에 나타나지 않는다. $`P`$는 $`T`$의 Kleene–Brouwer 순서를 $`\mathbb N`$ 전체로 옮긴 것이다. $`T`$의 부호가 아닌 수는 모두 $`T`$의 부호보다 아래에 두고, 그것들 사이는 수의 대소로 늘어놓는다. 뿌리 (빈 열)가 최대원이 된다.

노드 $`\sigma \in T`$가 수열 $`s`$를 담당한다는 것은 $`\sigma`$의 마지막 도식이 $`s`$의 도식 `exprDiagram s`인 것으로 한다. 빈 수열은 $`T`$의 부호가 아닌 수가 모두 담당한다.

바깥쪽 (Lean의 유형 이론)에서 다음을 보인다.

- (E1) 비어 있지 않은 수열 $`s`$와 $`N`$에 대하여 $`s[N]`$이 비어 있지 않으면, 단계 $`(\texttt{exprDiagram}\ s, \texttt{exprDiagram}\ s[N])`$에 수리되는 증명서가 있다 (`Cert.exists_accept`, 증명 완료). 출발점의 수열이 생성된 수열이라는 가정은 필요 없다. 따라서 $`s`$를 담당하는 노드에는 $`s[N]`$을 담당하는 자식 노드나 $`T`$의 부호가 아닌 수가 있다.
- (E2) $`G`$에서 $`t \lt_{\mathrm{lex}} s`$이면, 어떤 $`N`$에서 $`t \le_{\mathrm{lex}} s[N]`$이다. 이것은 1y-wo-por의 `generated_exprLt_iff` ($`G`$ 위에서 $`\lt_{\mathrm{lex}}`$와 전개에 의한 도달이 일치한다)로부터 따른다. 따라서 $`T`$의 뿌리의 랭크는 $`|\text{1-Y}|`$ 이상이다. Lean으로 증명 완료이다 (`Gen.exists_le_expand`).
- (E3) $`P`$에서는 자식 노드가 부모 노드보다 작고, $`T`$의 부호가 아닌 수는 어느 노드보다도 작다. 어느 노드 아래에도 전개마다의 자식 노드가 있는 정렬 순서의 순서형은 $`|\text{1-Y}|`$보다 크다 (`oneYType_lt_type`, 증명 완료). 따라서 $`\mathrm{otp}(P) \gt |\text{1-Y}|`$이다 (`Child.lt_type`, 증명 완료). 트리의 랭크와 Kleene–Brouwer 순서의 순서형의 일반적인 비교는 필요 없다.
- (E4) $`P`$는 산술적인 논리식으로 표현되고, 재귀적이며, $`\mathbb N`$ 위의 선형 순서이다 (`Order.arithmetic`, `Order.recursive`, `Order.transitive`, `Order.comparable`, 증명 완료). 논리식의 양화사는 모두 유계이므로, 표준 모델에서의 참거짓은 원시 재귀적인 평가 함수로 정해진다 (`Decide.Fm.holds_std`).

### 2.2 공급문 S

$`\mathsf S`$는 다음 주장이다.

> 집합 $`\alpha \subseteq \mathbb N`$, 관계 $`{\prec} \subseteq \alpha^2`$, $`R \subseteq \mathbb N \times \alpha^3`$, 열 $`c : \mathbb N \to \alpha`$가 존재하여 다음을 만족한다.
>
> - (S1) $`\prec`$는 $`\alpha`$의 정렬 순서이다.
> - (S2) $`R(k,\eta,a,b)`$이면 $`a \prec b`$이다. $`\eta' \prec \eta`$이고 $`R(k,\eta,p,q)`$이면 $`R(k,\eta',p,q)`$이다.
> - (S3) 유한 반영 `FiniteReflection`이 모델 안의 모든 유한 도식에 대해 성립한다.
> - (S4) $`c_0 \prec c_1 \prec \cdots`$이며, 모든 $`k`$와 $`r \le p \lt q`$에 대하여 $`R(k, c_r, c_p, c_q)`$이다.

(S1)은 $`\Pi^1_1`$이고 나머지는 산술적이므로, $`\mathsf S`$는 $`\Sigma^1_2`$ 문장이다. Lean에서는 $`\mathsf S`$를 문장으로 만들지 않고, $`Z_2`$의 모델의 4개의 집합 `Supply.Data`와 그것이 만족하는 조건 `Supply.Holds`로 진술한다. (S1)은 추이성과, $`\alpha`$와 교차하는 집합에 $`\prec`$의 극소원이 있다는 것 (정초성)이다. (S3)은 모델 안의 도식 (길이가 비표준이어도 된다)과 레이블의 함수 (집합)에 대하여, 1y-wo-por의 `FiniteReflection`의 가정으로부터 증인의 함수가 있음을 진술한다 (`Supply.Reflection`). (S1)–(S4)는 조합 층의 입구 정리가 요구하는 6개의 가정 (1y-wo-por의 [notes/01-design.md](https://github.com/koteitan/1y-wo-por/blob/main/notes/01-design.md)의 2.3절)을 가산 구조에 대해 진술한 것이다. ZFC에서는 1y-wo-por의 $`R`$와 사슬 $`c`$를 $`\rho = \sup_t c_t`$ 미만으로 제한한 것이 $`\mathsf S`$를 만족한다.

### 2.3 보조정리 A' (증명서): $`Z_2 + \mathsf S`$의 모든 모델에서 $`\mathrm{WO}(P)`$가 성립한다

**언어.** 보조정리 A'는 2계 언어 `sig`로 진술한다. $`\Pi^2_1\text{-}\mathsf{CA}_0`$의 모델에서 클래스를 제외한 구조는 Goucher의 `Z2`의 모델이다 (`Reduct.reduct_models`, 증명 완료). 따라서 Goucher의 z2_eq_bm4의 내부 도구를 import하여 쓸 수 있다. 검사기와 순서의 논리식은 수 변수와 집합 변수를 가지는 작은 언어로 쓴다. 원자식에는 z2_eq_bm4의 쌍, 대소, Gödel의 β 함수 (`DiagramColumns`, `DiagramFormula`)를 쓰고, `sig`의 논리식으로의 변환과 임의의 모델에서의 읽기의 보조정리를 갖춘다 (1-3-2-1). $`\mathsf S`$는 문장으로 만들지 않는다. 보조정리 C'는 $`\Pi^2_1\text{-}\mathsf{CA}_0`$의 모델에서 클래스를 제외한 구조에 `Supply.Holds`를 만족하는 집합이 있음을 보인다.

**증명서.** 1단계 보조정리 `expand_lastRepresentation_lower` (1y-wo-por의 [OneY/RootIndexed/ExpansionWellFounded.lean](https://github.com/koteitan/1y-wo-por/blob/main/OneY/RootIndexed/ExpansionWellFounded.lean))는 레이블의 타입 $`\alpha`$에 대해 일반적이다. 쓰는 가정은 추이성, $`R \Rightarrow \prec`$, 약화, 유한 반영의 4개뿐이며, 정초성은 쓰지 않는다. 증명서의 규칙을 다음 5개로 한다.

1. 추이성
2. $`R(k,\eta,a,b)`$로부터 $`a \prec b`$
3. 약화
4. 유한 반영의 1회 적용 (새 레이블 기호를 도입한다)
5. 가정 (출발하는 도식의 변)

이 규칙으로 생성한 기호의 구조 (자유 프레임)는 4개의 가정을 만족한다. 거기에 1단계 보조정리를 적용하면, 표준적인 $`s`$와 $`N`$마다 $`s[N]`$의 도식의 표현과, 끝 레이블이 작아진다는 것의 도출이 얻어진다. 그 도출을 명시적으로 적은 것이 증명서이다. Goucher는 BM4의 전개 정리를 자유 프레임에 적용하여 증명서를 만들었다. 이것과 같은 방법이다.

증명서는 행의 열이다 (`Cert.Line`). 각 행은 자유 프레임의 사실을 1개 진술하며, 그 전제는 앞 행의 사실에서 찾는다. 행 번호로는 가리키지 않는다. 따라서 수리되는 2개의 열을 이은 열도 수리되며, 자유 프레임의 도출은 모두 증명서로 쓸 수 있다 (`Cert.certified`). 단계의 증명서 (`Cert.Step`)는 행의 열과, 새 도식의 레이블이 되는 항의 열로 이루어진다. 검사기 `Cert.Accept`는 행의 열이 수리되고, 그 사실 안에 항의 열이 새 도식을 표현하며 끝 레이블이 출발하는 도식의 끝 생성원보다 작다는 것이 포함되는지를 조사한다. 수로의 부호화에서는 항을 쌍으로, 열을 β 함수로 나타낸다.

**안쪽.** $`Z_2 + \mathsf S`$의 모델 $`M`$ 안에서 다음을 보인다.

1. 검사기의 건전성 (1-3-4-3-1). $`D`$의 표현 $`g`$와 단계 $`(D, D')`$에 수리된 증명서가 있으면, $`D'`$의 표현 $`g'`$로서 끝 레이블이 $`g`$의 끝 레이블보다 $`\prec`$에서 작은 것이 있다. 증명은 행에 대한 귀납법이다. 항의 부호에서 레이블로의 함수를 집합으로 가지며, 유한 반영의 행에서 새 항이 나타났을 때 (S3)으로 증인을 골라 넓힌다. 증명서의 길이는 비표준이어도 된다 (`Sound.sound`, 증명 완료).
2. 최소원 (1-3-4-3-2). 집합 $`X`$가 비어 있지 않고, $`P`$의 최소원을 갖지 않는다고 하자. $`X`$는 $`T`$의 부호가 아닌 수를 포함하지 않는다 (포함한다면, 그중 최소의 수가 $`P`$의 최소원이 된다). $`L`$을, 부분 트리가 $`X`$와 교차하고 그보다 왼쪽에 $`X`$의 원소가 없는 노드의 집합으로 한다. 뿌리는 $`L`$에 속한다. $`L`$의 노드에는 $`L`$에 속하는 자식이 있다 (없다면, 그 노드가 $`X`$의 최소원이 된다). $`Y`$를 $`L`$의 뿌리가 아닌 노드의 마지막 도식의 표현의 끝 레이블 전체로 한다. 뿌리의 자식의 도식은 (S4)의 사슬로 표현할 수 있으므로 $`Y`$는 비어 있지 않다. 1에 의해, $`Y`$의 어느 원소에도 그보다 $`\prec`$에서 작은 $`Y`$의 원소가 있다. 이것은 (S1)에 반한다 (`Minimum.minimum`, 증명 완료). 최소원 원리의 문장 형태로 만든 것이 `LemmaA.minimumSentence_true`이고, `theory₃ k`의 모델로 옮긴 것이 `LemmaA.minimumPrinciple_true`이다.

무한 경로를 만들 필요도, Kleene–Brouwer 순서에 대한 일반적인 정리도 필요 없다. $`Y`$의 정의는 표현의 집합에 대한 양화를 포함하지만, $`Z_2`$의 내포 공리는 모든 논리식에 대해 성립한다.

1-Y의 조합 층 (약 29,000행)을 모델 내부에서 다시 증명할 필요는 없다. 모델 내부에서 쓰는 것은 도식과 증명서의 부호뿐이다.

### 2.4 보조정리 C': $`\Pi^2_1\text{-}\mathsf{CA}_0`$의 모든 모델에서 $`\mathsf S`$가 성립한다

증명의 개략은 [upper.md의 5절](../upper-ko.md#5-보조정리-c)에 있다. 여기서는 형식화의 단위로 나눈다.

1. **R (완료).** Lean의 $`R`$는 1y-wo-por의 $`R`$의 하향 절반 $`R^-`$이다. 층 $`k`$의 질의는 도식, 절단점, 상단에 대한 요구의 조이다 (`Supply.DiagOK`). 질의가 높이 $`\gamma`$에서 성립한다 (`Resemble.Sat`)는 것은, 값이 $`\gamma`$ 미만인 증가 함수로서 원자를 $`R^-`$로 만족하고 요구를 상단 $`\gamma`$의 $`R^-`$로 만족하는 것이 있다는 것이다. $`R^-(k,\theta,a,b)`$는 $`\theta \le a \lt b`$이고, 매개변수가 $`a`$ 미만이며 층 $`k`$의 이름 붙은 뿌리가 $`\theta`$ 미만인 모든 질의에 대하여, 높이 $`b`$에서 성립하면 높이 $`a`$에서도 성립한다는 것이다 (`Resemble.Rule`). 1y-wo-por의 $`R`$는 $`\Sigma_1`$ 진리의 일치를 양방향으로 요구하지만, (S2)–(S4)에서 쓰는 것은 $`b`$에서 $`a`$로의 방향뿐이다. WO 부호 $`W`$ 위에서 키 $`(k,\theta,a,b)`$를 $`(b,k,\theta)`$의 사전식 순서로 늘어놓고 (`Keys`), z2_eq_bm4의 `DiagramRecursion.history`로 재귀한다 (`Arith.recursion`). 각 단계가 산술적이므로 $`Z_2`$의 모델 안에서 할 수 있으며, $`\mathsf{ATR}_0`$의 일반론도 가산 구조의 충족 관계도 필요 없다. (S1)–(S3)은 모든 $`Z_2`$의 모델의 모든 WO 부호에 대하여 증명 완료이다 (`Construct.exists_data`, `Construct.holds_of_data`).
2. **부호에 의존하지 않음.** 시작 절편이 동형인 두 WO 부호 위의 $`R^-`$는 동형으로 서로 옮겨진다. 이로써 $`R^-`$를 가산 순서수 (z2_eq_bm4의 `OrdinalTypes`) 위의 관계로 다룰 수 있다.
3. **보조정리 D (사슬).** 상단 $`T`$의 좋은 점을 $`\mathrm{Good}_T(\delta) :\iff \forall k\ R^-(k,\delta,\delta,T)`$로 한다. $`\delta \lt \delta' \lt T`$가 모두 좋은 점이면, 모든 $`k`$와 $`\theta \le \delta`$에 대하여 $`R^-(k,\theta,\delta,\delta')`$이다. 따라서 좋은 점의 증가열은 (S4)의 사슬이다. 2계의 논의이다.
4. **보조정리 E (상단의 교체).** $`a \lt \tau`$로 하고, 매개변수가 $`a`$ 미만인 질의가 높이 $`\tau`$에서 성립하면 값이 $`a`$ 미만인 증인을 잡을 수 있다고 하자. 이때 $`\theta \le x \lt a`$에서 $`R^-(k,\theta,x,a) \iff R^-(k,\theta,x,\tau)`$이고, $`a`$는 상단 $`\tau`$의 좋은 점이다. $`(k,\theta)`$에 대한 귀납법에 의한다. $`\tau`$가 가산 순서수인 경우와 다음 5의 $`\kappa`$인 경우를 하나의 추상적인 보조정리로 다룬다.
5. **상단 술어.** $`\kappa`$를 가산 순서수 전체 ($`\omega_1`$, 클래스)로 하고, $`\mathrm{Top}_k(\theta,x) :\iff R^-(k,\theta,x,\kappa)`$를 $`(k,\theta) \in \omega \times \kappa`$에 대한 재귀로 만든다. 각 단계는 클래스를 매개변수로 하는 $`\Pi^2_0`$ 작용소이다. 보조정리 B (3계 초한 재귀)를 쓴다. $`\Pi^2_1`$ 내포 공리를 쓰는 것은 여기뿐이다.
6. **이름 (완료).** 항을 최소 증인의 높이 $`h_\kappa`$와 $`h_s`$ (상단은 $`\kappa`$ 또는 항 $`s`$의 값), 다음 좋은 점 $`\mathrm{next}_\kappa`$와 $`\mathrm{next}_s`$의 4개 연산으로 만든다 (`Val`). $`h`$는 “증인의 값이 모두 $`x`$ 이하가 되는 최소의 $`x`$”이다. 항의 값을 이름이라고 부른다. 이름의 순서는 $`\mathrm{Top}`$을 매개변수로 하는 $`\Pi^2_0`$ 내포 공리로 집합이 된다. Goucher의 z2_eq_bm4의 `FirstGap.firstGap`과 `FirstGap.nextNamed` (BM4의 씨앗을 선택 공리 없이 만드는 데 쓰였다)에 의해, 이름이 없는 최소의 가산 순서수 $`a`$가 있으며, 이름 전체가 $`a`$ 미만이거나, $`a`$보다 위에 최소의 이름 $`b`$가 있고 $`b`$ 미만의 이름은 $`a`$ 미만의 것뿐이다.
7. **사슬 (완료).** 이름 전체가 $`a`$ 미만인 경우는 $`\tau = \kappa`$, $`T = a`$로 하고, $`b`$가 있는 경우는 $`\tau = T = b`$로 한다. 최소 증인의 높이에는 이름이 있으므로 보조정리 E의 가정이 성립한다. $`a`$ 미만인 $`\gamma`$의 다음 좋은 점에도 이름이 있으며, $`a`$ 이하이므로 $`a`$ 미만이다. 따라서 $`\mathrm{Good}_T`$는 $`a`$ 아래에서 비유계이다. 그 처음 $`\omega`$개를 $`c`$로 하고, 보조정리 D를 쓴다. $`\alpha`$와 $`\prec`$는 $`T+1`$의 WO 부호로부터 잡는다.

### 2.5 결합

$`M`$을 `theory₃ 1`의 모델로 한다.

1. $`M`$에서 클래스를 제외한 구조 $`M_2`$는 $`Z_2`$의 모델이다 (`Reduct.reduct_models`).
2. 2.4절에 의해, $`M_2`$에 `Supply.Holds`를 만족하는 집합이 있다.
3. 2.3절에 의해, $`M_2`$에서 $`\mathrm{WO}(P)`$가 성립한다.
4. 최소원 원리는 “원소를 가지는 집합에는 극소원이 있다”는 주장이며, 집합은 $`M`$과 $`M_2`$에서 같으므로, $`M`$에서 번역한 $`P`$의 최소원 원리가 성립한다 (`Reduct.trueIn_minimumPrinciple`). 3과 4는 `LemmaA.minimumPrinciple_true`로 증명 완료이다.
5. 완전성 정리 (`derive₃`)로부터 `theory₃ 1`에서의 도출이 얻어지고, `Presentation₃ 1`의 원소가 생긴다.
6. (E3)에 의해 그 순서형은 $`|\text{1-Y}|`$보다 크다. `oneYType_lt_pto₃_of_lt_type`으로 목표 명제가 따른다.

1–6은 보조정리 C' (`Final.LemmaC`)와 전개의 정초성 (`WellFounded Step`)을 가정으로 한 형태로 증명 완료이다 (`Final.upperBound`). 보조정리 C'는 증명 완료이므로 (`Supplied.lemmaC`), 목표 정리는 전개의 정초성만을 가정으로 한 형태로 증명 완료이다 (`Supplied.upperBound`). 전개의 정초성은 1y-wo-por의 `Por.expansion_wellFounded`로 주어지므로, 목표 정리는 가정 없이 증명 완료이다 (`OneYBounds.upperBound`).

## 3. 단계

| 단계 | 내용 | 추정 (행) | 활용 가능한 자산 |
|---|---|---|---|
| M0 (완료) | `sig₃`, `theory₃`, `Presentation₃`, `pto₃`, 표준 모델 $`(\mathbb N, \mathcal P(\mathbb N), \mathcal P(\mathcal P(\mathbb N)))`$에서의 건전성, 완전성 정리의 적용, 목표 명제의 기술 | 464 (실적) | Goucher의 논리 라이브러리 |
| M1 (완료) | 바깥쪽: 자유 프레임과 증명서의 존재 (E1), (E2), (E3), $`P`$의 산술화와 재귀성 (E4), 내부 언어 | 3,571 (실적) | 1y-wo-por의 조합 층, Goucher와 hzyhhzy의 산술화 도구 |
| M2 (완료) | 보조정리 A'의 안쪽: 2계 언어로의 축약, 검사기의 건전성, 최소원의 논의 | 1,742 (실적) | Goucher의 검사기 건전성 증명 (같은 형태) |
| M3 (완료) | WO 부호 위의 $`R^-`$의 초한 재귀와 (S1)–(S3) (2.4절의 1) | 797 (실적) | z2_eq_bm4의 `DiagramRecursion` |
| M4 (완료) | 부호에 의존하지 않음, 보조정리 D, 보조정리 E (2.4절의 2–4) | 689 (실적) | z2_eq_bm4의 `OrdinalChart`, `OrdinalTypes` |
| M5 (완료) | 3계 내부 언어, 보조정리 B, 상단 술어 (2.4절의 5) | 1,624 (실적) | `Reduct`의 번역, M3의 재귀 형태 |
| M6 (완료) | $`\mathrm{Top}`$이 부호에 의존하지 않음, 이름, 첫 간극, 사슬, 보조정리 C' (2.4절의 6, 7) | 1,960 (실적) | z2_eq_bm4의 `FirstGap`, `OrdinalTypes` |
| M7 (완료) | 결합과 목표 정리 | 65 (실적) | 1y-wo-por의 `Por.expansion_wellFounded` |

완료된 부분은 11,000행이다. 이전 계획에서는 모델 내부에 $`L`$을 만드는 단계 (15,000–30,000행)가 있었지만, 2.4절의 이름의 방법으로 필요 없어졌다.

## 4. 의존성과 라이선스

- z2_eq_bm4와 hzyhhzy의 proof-theoretic-ordinal-results에는 라이선스 표시가 없다. hzyhhzy와 마찬가지로 lake 의존성으로 고정한 버전을 가져오기만 하고, 코드는 복사하지 않는다.
- 1y-wo-por (Apache-2.0. Phyrion의 코드를 수정한 부분을 포함한다)도 lake 의존성으로 한다. 코드를 복사하거나 수정하는 경우에는 THIRDPARTY.md에 출처와 저작권 표시를 적는다.
- 툴체인은 z2_eq_bm4에 맞추어 Lean v4.33.0-rc1로 했다. 1y-wo-por는 v4.33.1과 Mathlib v4.33.1용이지만, ZeroY/, OneY/, Por/BMS/는 Lean의 코어만 import하고, Por/의 나머지는 Mathlib의 3개 모듈 (`Mathlib.Algebra.Order.BigOperators.Group.List`, `Mathlib.Data.List.GetD`, `Mathlib.SetTheory.Cardinal.Regular`)만 import하므로, v4.33.0-rc1과 z2_eq_bm4의 Mathlib (`eba3d88`)으로 그대로 빌드할 수 있었다 (확인했다). 의존성의 버전은 [lakefile.toml](../lean/lakefile.toml)에서 고정하고 있다 (z2_eq_bm4는 `fd800ec`, 1y-wo-por는 `bc30234`).

## 5. 미확정인 점

| 점 | 내용 |
|---|---|
| `pto₃`가 자명하지 않음 | 표준 모델에서의 건전성으로부터 `pto₃ k`는 모든 표시의 순서형 이상이지만, 표시의 예 (예컨대 $`\omega`$)는 아직 만들지 않았다. M2와 M3의 도구로 만들 수 있다 |

## 6. 다음 작업

M0–M7은 완료되었고, 상계의 형식화는 끝났다. 남은 것은 5절의 점이다.

Goucher의 z2_eq_bm4의 Converse/ (약 12,000행)는 BM4에 대해 같은 형태의 논의 (자유롭게 생성한 프레임, 유한한 증명서, 모델 안에서의 검사기의 건전성)를 형식화하고 있다. 라이선스 표시가 없으므로 코드는 복사하지 않고, import하여 쓸 수 있는 부분 (예컨대 `Source/Constructible/`의 원시 재귀적 관계의 산술화)을 쓴다.

빌드는 `lean/`에서 `leanman build` (또는 `lake build`)이다. z2_eq_bm4의 Mathlib 캐시를 가져오는 방법은 z2_eq_bm4의 README에 있다.
