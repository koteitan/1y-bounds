[Chinese (Simplified)](THIRDPARTY-zh-hans.md) | [Chinese (Traditional)](THIRDPARTY-zh-hant.md) | [English](THIRDPARTY.md) | [Japanese](THIRDPARTY-ja.md) | [Korean](THIRDPARTY-ko.md)

# 第三方代码

本仓库的以下文件复制或改编自其他项目。它们都采用 Apache License 2.0，其全文见 [wy-pto/LICENSE](wy-pto/LICENSE)。

| 文件 | 来源 | 修订版本 | 改动 |
| --- | --- | --- | --- |
| `wy-pto/WyPto/Official/`、`wy-pto/WyPto/Official.lean` | [koteitan/wy-wo-por](https://github.com/koteitan/wy-wo-por)：`OmegaY/Official/`、`OmegaY/Official.lean` | `6db72e0372aa5af7d639f96efed1d483bd70372e` | 仅模块名（`OmegaY.Official.*` → `WyPto.Official.*`） |
| `wy-pto/WyPto/Vendor/RowShadow.lean` | [koteitan/wy-wo-por](https://github.com/koteitan/wy-wo-por)：`OmegaY/Canonical/RowShadow.lean`，改编自 [Phyrion1343/omega-Y-Well-Ordering-Lean](https://github.com/Phyrion1343/omega-Y-Well-Ordering-Lean)（修订版本 `33c16a8ce8f7e01bb3794881f3ff9109474beaed`） | `6db72e0372aa5af7d639f96efed1d483bd70372e` | 仅模块名 |
| `wy-pto/WyPto/Total/Dynamics.lean` | [Phyrion1343/WO-PTO-Lean](https://github.com/Phyrion1343/WO-PTO-Lean)：`OmegaY/Expansion/LegalDynamics.lean`、`OmegaY/Expansion/GeneratedWellOrder.lean`、`OneYTruth/OmegaPTO/Native.lean` | `e198ad45ffc3c8cc697eee354471cd58da20998b` | 用官方展开替换 weak magma 展开；与展开秩的比较是新增的 |

`wy-pto/` 中的 Lean 项目还通过 Lake 依赖 [Phyrion1343/WO-PTO-Lean](https://github.com/Phyrion1343/WO-PTO-Lean)（Apache-2.0）。相同的声明见 [wy-pto/NOTICE](wy-pto/NOTICE)。
