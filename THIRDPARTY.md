[Chinese (Simplified)](THIRDPARTY-zh-hans.md) | [Chinese (Traditional)](THIRDPARTY-zh-hant.md) | [English](THIRDPARTY.md) | [Japanese](THIRDPARTY-ja.md) | [Korean](THIRDPARTY-ko.md)

# Third-party code

The following files of this repository are copied from or adapted from other projects. All of them are under the Apache License 2.0; its text is in [wy-pto/LICENSE](wy-pto/LICENSE).

| Files | Source | Revision | Change |
| --- | --- | --- | --- |
| `wy-pto/WyPto/Official/`, `wy-pto/WyPto/Official.lean` | [koteitan/wy-wo-por](https://github.com/koteitan/wy-wo-por): `OmegaY/Official/`, `OmegaY/Official.lean` | `6db72e0372aa5af7d639f96efed1d483bd70372e` | module names only (`OmegaY.Official.*` → `WyPto.Official.*`) |
| `wy-pto/WyPto/Vendor/RowShadow.lean` | [koteitan/wy-wo-por](https://github.com/koteitan/wy-wo-por): `OmegaY/Canonical/RowShadow.lean`, adapted from [Phyrion1343/omega-Y-Well-Ordering-Lean](https://github.com/Phyrion1343/omega-Y-Well-Ordering-Lean) (revision `33c16a8ce8f7e01bb3794881f3ff9109474beaed`) | `6db72e0372aa5af7d639f96efed1d483bd70372e` | module name only |
| `wy-pto/WyPto/Total/Dynamics.lean` | [Phyrion1343/WO-PTO-Lean](https://github.com/Phyrion1343/WO-PTO-Lean): `OmegaY/Expansion/LegalDynamics.lean`, `OmegaY/Expansion/GeneratedWellOrder.lean`, `OneYTruth/OmegaPTO/Native.lean` | `e198ad45ffc3c8cc697eee354471cd58da20998b` | the official expansion replaces the weak-magma expansion; the comparison with the expansion rank is new |

The Lean project in `wy-pto/` also depends on [Phyrion1343/WO-PTO-Lean](https://github.com/Phyrion1343/WO-PTO-Lean) (Apache-2.0) through Lake. The same notices are in [wy-pto/NOTICE](wy-pto/NOTICE).
