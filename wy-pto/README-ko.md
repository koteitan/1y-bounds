[← Back](../README-ko.md) | [Chinese (Simplified)](README-zh-hans.md) | [Chinese (Traditional)](README-zh-hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# 공식 ω-Y의 순서형

이 디렉터리는 공식 ω-Y 수열의 순서형 $`|\text{official ω-Y}|`$를 weak magma ω-Y 수열의 순서형 $`|\text{weak ω-Y}|`$와 비교한다. 후자는 [Phyrion1343/WO-PTO-Lean](https://github.com/Phyrion1343/WO-PTO-Lean)이 Lean으로 구했다. 목표는 다음 등식이다.

```math
|\text{official ω-Y}| = |\text{weak ω-Y}| .
```

## 현황

- 종이 위의 증명: 완료. 작업 노트는 [notes/](notes/)(일본어만)에 있다. 증명 사슬의 개요는 [notes/24-status.md](notes/24-status.md), 그 재검토는 [notes/40-review.md](notes/40-review.md)에 있다.
- Lean으로 증명한 것: $`|\text{official ω-Y}| \le |\text{weak ω-Y}|`$ ([WyPto/Total/Dynamics.lean](WyPto/Total/Dynamics.lean)의 `WyPto.Dyn.omegaType_le_weak`).
- Lean에서의 등식: [WyPto/Cmp/RmkCells.lean](WyPto/Cmp/RmkCells.lean)의 `WyPto.Cmp.omegaType_eq_weak_of_Cells_TR`가 다음 두 가정에서 등식을 증명한다. 둘 다 종이 위에서는 증명했지만 Lean으로는 아직이다.
  - `HypRmkCells`: 복사된 각 열에서 weak 규칙과 marker 규칙은 같은 노드를 놓는다 ([notes/12-leaves.md](notes/12-leaves.md)의 명제 10.27; 계획은 [notes/44-rmk-lean.md](notes/44-rmk-lean.md)).
  - `HypTRw`: 틀 $`W_k`$의 성질 (TR⁺) (명제 10.68; 계획은 [notes/41-lean.md](notes/41-lean.md) §7).
- 위의 모든 정리는 공리 `propext`, `Classical.choice`, `Quot.sound`에만 의존한다.

## 구성

- [WyPto/](WyPto/): Lean 소스. [WyPto/Official/](WyPto/Official/)은 공식 전개이며 [koteitan/wy-wo-por](https://github.com/koteitan/wy-wo-por)에서 복사했다.
- [notes/](notes/): 작업 노트(일본어만).

## 빌드

이 디렉터리에서 `lake build`를 실행한다. 툴체인은 [lean-toolchain](lean-toolchain)에 있다. Lake를 통해 Mathlib과 [Phyrion1343/WO-PTO-Lean](https://github.com/Phyrion1343/WO-PTO-Lean)에 의존한다.

## 라이선스

Apache-2.0 ([LICENSE](LICENSE)). 복사하거나 수정한 코드의 고지는 [NOTICE](NOTICE)와 [THIRDPARTY-ko.md](../THIRDPARTY-ko.md)에 있다.
