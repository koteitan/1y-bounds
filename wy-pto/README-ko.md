[← Back](../README-ko.md) | [Chinese (Simplified)](README-zh-hans.md) | [Chinese (Traditional)](README-zh-hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# 공식 ω-Y의 순서형

이 디렉터리는 공식 ω-Y 수열의 순서형 $`|\text{official ω-Y}|`$를 weak magma ω-Y 수열의 순서형 $`|\text{weak ω-Y}|`$와 비교한다. 후자는 [Phyrion1343/WO-PTO-Lean](https://github.com/Phyrion1343/WO-PTO-Lean)이 Lean으로 구했다. 다음 등식을 Lean으로 증명했다.

```math
|\text{official ω-Y}| = |\text{weak ω-Y}| .
```

## 현황

- 종이 위의 증명: 완료. 작업 노트는 [notes/](notes/)(일본어만)에 있다. 증명 사슬의 개요는 [notes/24-status.md](notes/24-status.md), 그 재검토는 [notes/40-review.md](notes/40-review.md)에 있다.
- Lean으로 [순서형의 등식](WyPto/Transfer/Cofinality.lean)을 추가 가정 없이 증명했다. `WyPto.omegaType_eq_weak`
- 각 수열을 그대로 보내면 weak 순서에서 공식 순서로 가는 공종인 순서 매장이 된다. 두 계열의 시작 수열의 순위도 서로 공종이다. `WyPto.weakEmbedding_cofinal`, `WyPto.seeds_mutually_cofinal`
- [marker 규칙과 weak 전개의 일치](notes/50-rmk-proof.md)를 보였다. [변의 세분](notes/51-subdivision.md)으로 전개 후의 부모 번호의 일치와 `HypRouteTotals`를 증명했다.
- [틀 사이의 비교](notes/45-transfer-lean.md)에서 틀 자체에 대한 부모 열 번호의 식을 증명했다. 전개 후의 식은 [뿌리의 위치와 누적 개수](notes/46-frame-cuts.md)(`HypFrameCuts`)로 환원했다. [`omegaType_eq_weak_of_cells_cuts`](WyPto/Transfer/FrameCuts.lean)
- 모든 높이와 열에 대해 [뿌리의 위치](notes/47-root-cases.md)를 증명했다. [`LinkedFrames.root_cases`](WyPto/Transfer/RootCases.lean)
- 전개 후 부모 번호의 나열이 일치하는 것은 [부모별 삽입 개수가 일치하는 것](notes/48-parent-totals.md)과 동치이다. [`hypExpandedParents_iff_totals`](WyPto/Transfer/RouteTotals.lean)
- [weak의 표식 표](notes/49-marker-bucket.md)를 써서 marker의 세 가지 판정을 바꾸어도 출력은 같다.
- 위의 모든 정리는 공리 `propext`, `Classical.choice`, `Quot.sound`에만 의존한다.

## 구성

- [WyPto/](WyPto/): Lean 소스. [WyPto/Official/](WyPto/Official/)은 공식 전개이며 [koteitan/wy-wo-por](https://github.com/koteitan/wy-wo-por)에서 복사했다.
- [notes/](notes/): 작업 노트(일본어만).

## 빌드

이 디렉터리에서 `lake build`를 실행한다. 툴체인은 [lean-toolchain](lean-toolchain)에 있다. Lake를 통해 Mathlib과 [Phyrion1343/WO-PTO-Lean](https://github.com/Phyrion1343/WO-PTO-Lean)에 의존한다.

## 라이선스

Apache-2.0 ([LICENSE](LICENSE)). 복사하거나 수정한 코드의 고지는 [NOTICE](NOTICE)와 [THIRDPARTY-ko.md](../THIRDPARTY-ko.md)에 있다.
