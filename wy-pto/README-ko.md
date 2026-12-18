[← Back](../README-ko.md) | [Chinese (Simplified)](README-zh-hans.md) | [Chinese (Traditional)](README-zh-hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# 공식 ω-Y의 순서형

## 주정리

공식 ω-Y와 weak-magma ω-Y의 규칙으로 각각 생성한 수열을 사전식 순서로 정렬하면 두 순서형이 같다. 이 공통 순서형은 이론 T의 정렬 순서에 관한 증명론적 순서수와 같다.

[WO-PTO-Lean](https://github.com/Phyrion1343/WO-PTO-Lean)의 표기법을 따라 ACA₀에 층 r ≥ 1과 키 길이 k ≥ 0에 대한 모든 유한 띠 반사 공리 F<sub>r,k</sub>를 추가한 이론을 T라 하자. |T|<sub>WO</sub>는 T가 정초성을 증명할 수 있는 계산 가능한 정렬 순서들의 순서형의 상한이다.

```math
\begin{aligned}
\mathrm{otp}(\omega\text{-Y}_{\mathrm{off}})&=\mathrm{otp}(\omega\text{-Y}_{\mathrm{weak}})\cr
&=|T|_{\mathrm{WO}}.
\end{aligned}
```

공식 순서와 weak-magma 순서에서 시작 수열의 순위로 이루어진 두 집합은 서로 공종이다. 어느 한쪽 순서에서 시작 수열을 하나 고르면 다른 쪽 순서에 그보다 순위가 더 큰 시작 수열이 있다. 시작 수열 [1,D+2]의 공식 순서와 weak-magma 순서에서의 순위를 각각 a(D)와 b(D)라 하자. D와 K는 0을 포함한 자연수이다.

```math
\begin{aligned}
&\forall D\ \exists K,\quad a(D) \lt b(K),\cr
&\forall K\ \exists D,\quad b(K) \lt a(D).
\end{aligned}
```

[Cofinality.lean](WyPto/Transfer/Cofinality.lean)의 `WyPto.omegaType_eq_weak`와 `WyPto.omegaType_eq_woPTO`가 두 등식을, `WyPto.seeds_mutually_cofinal`이 상호 공종성을 증명한다.

## 구성

- [WyPto/](WyPto/): Lean 소스. [WyPto/Official/](WyPto/Official/)은 공식 전개이며 [koteitan/wy-wo-por](https://github.com/koteitan/wy-wo-por)에서 복사했다.
- [notes/](notes/): 작업 노트(일본어만).

## 빌드

Git과 [elan](https://github.com/leanprover/elan)을 설치한 뒤 다음 명령으로 저장소를 복제하고 전체 프로젝트를 빌드한다.

```sh
git clone https://github.com/koteitan/1y-bounds.git
cd 1y-bounds/wy-pto
lake build
```

저장소를 이미 복제했다면 `wy-pto/`에서 `lake build`를 실행한다. 처음 빌드할 때는 [lean-toolchain](lean-toolchain)에 지정된 Lean 4.33.1과 [lake-manifest.json](lake-manifest.json)에 고정된 의존 패키지를 받기 위해 네트워크 연결이 필요하다.

주정리와 그 의존 항목만 빌드하려면 `wy-pto/`에서 다음 명령을 실행한다.

```sh
lake build WyPto.Transfer.Cofinality
```

## 라이선스

Apache-2.0 ([LICENSE](LICENSE)). 복사하거나 수정한 코드의 고지는 [NOTICE](NOTICE)와 [THIRDPARTY-ko.md](../THIRDPARTY-ko.md)에 있다.
