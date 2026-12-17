[Chinese (Simplified)](THIRDPARTY-zh-hans.md) | [Chinese (Traditional)](THIRDPARTY-zh-hant.md) | [English](THIRDPARTY.md) | [Japanese](THIRDPARTY-ja.md) | [Korean](THIRDPARTY-ko.md)

# 他のプロジェクトのコード

このリポジトリの次のファイルは、他のプロジェクトから写したもの、または手を加えたものである。どれも Apache License 2.0 の下にあり、その本文は [wy-pto/LICENSE](wy-pto/LICENSE) にある。

| ファイル | 元 | リビジョン | 変更 |
| --- | --- | --- | --- |
| `wy-pto/WyPto/Official/`、`wy-pto/WyPto/Official.lean` | [koteitan/wy-wo-por](https://github.com/koteitan/wy-wo-por)：`OmegaY/Official/`、`OmegaY/Official.lean` | `6db72e0372aa5af7d639f96efed1d483bd70372e` | モジュール名だけ（`OmegaY.Official.*` → `WyPto.Official.*`） |
| `wy-pto/WyPto/Vendor/RowShadow.lean` | [koteitan/wy-wo-por](https://github.com/koteitan/wy-wo-por)：`OmegaY/Canonical/RowShadow.lean`。これは [Phyrion1343/omega-Y-Well-Ordering-Lean](https://github.com/Phyrion1343/omega-Y-Well-Ordering-Lean)（リビジョン `33c16a8ce8f7e01bb3794881f3ff9109474beaed`）に手を加えたもの | `6db72e0372aa5af7d639f96efed1d483bd70372e` | モジュール名だけ |
| `wy-pto/WyPto/Total/Dynamics.lean` | [Phyrion1343/WO-PTO-Lean](https://github.com/Phyrion1343/WO-PTO-Lean)：`OmegaY/Expansion/LegalDynamics.lean`、`OmegaY/Expansion/GeneratedWellOrder.lean`、`OneYTruth/OmegaPTO/Native.lean` | `e198ad45ffc3c8cc697eee354471cd58da20998b` | weak magma の展開を公式の展開に置き換えた。展開の階数との比較は新しい |

`wy-pto/` の Lean プロジェクトは、Lake で [Phyrion1343/WO-PTO-Lean](https://github.com/Phyrion1343/WO-PTO-Lean)（Apache-2.0）にも依存する。同じ表示が [wy-pto/NOTICE](wy-pto/NOTICE) にある。
