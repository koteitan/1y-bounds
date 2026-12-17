[Chinese (Simplified)](THIRDPARTY-zh-hans.md) | [Chinese (Traditional)](THIRDPARTY-zh-hant.md) | [English](THIRDPARTY.md) | [Japanese](THIRDPARTY-ja.md) | [Korean](THIRDPARTY-ko.md)

# 서드파티 코드

이 저장소의 다음 파일은 다른 프로젝트에서 복사했거나 수정한 것이다. 모두 Apache License 2.0을 따르며, 그 본문은 [wy-pto/LICENSE](wy-pto/LICENSE)에 있다.

| 파일 | 출처 | 리비전 | 변경 |
| --- | --- | --- | --- |
| `wy-pto/WyPto/Official/`, `wy-pto/WyPto/Official.lean` | [koteitan/wy-wo-por](https://github.com/koteitan/wy-wo-por): `OmegaY/Official/`, `OmegaY/Official.lean` | `6db72e0372aa5af7d639f96efed1d483bd70372e` | 모듈 이름만 (`OmegaY.Official.*` → `WyPto.Official.*`) |
| `wy-pto/WyPto/Vendor/RowShadow.lean` | [koteitan/wy-wo-por](https://github.com/koteitan/wy-wo-por): `OmegaY/Canonical/RowShadow.lean`. 이는 [Phyrion1343/omega-Y-Well-Ordering-Lean](https://github.com/Phyrion1343/omega-Y-Well-Ordering-Lean) (리비전 `33c16a8ce8f7e01bb3794881f3ff9109474beaed`)을 수정한 것 | `6db72e0372aa5af7d639f96efed1d483bd70372e` | 모듈 이름만 |
| `wy-pto/WyPto/Total/Dynamics.lean` | [Phyrion1343/WO-PTO-Lean](https://github.com/Phyrion1343/WO-PTO-Lean): `OmegaY/Expansion/LegalDynamics.lean`, `OmegaY/Expansion/GeneratedWellOrder.lean`, `OneYTruth/OmegaPTO/Native.lean` | `e198ad45ffc3c8cc697eee354471cd58da20998b` | weak magma 전개를 공식 전개로 바꿈; 전개 계수와의 비교는 새로 추가됨 |

`wy-pto/`의 Lean 프로젝트는 Lake를 통해 [Phyrion1343/WO-PTO-Lean](https://github.com/Phyrion1343/WO-PTO-Lean) (Apache-2.0)에도 의존한다. 같은 고지가 [wy-pto/NOTICE](wy-pto/NOTICE)에 있다.
