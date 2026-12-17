[Chinese (Simplified)](THIRDPARTY-zh-hans.md) | [Chinese (Traditional)](THIRDPARTY-zh-hant.md) | [English](THIRDPARTY.md) | [Japanese](THIRDPARTY-ja.md) | [Korean](THIRDPARTY-ko.md)

# 第三方程式碼

本儲存庫的以下檔案複製或改編自其他專案。它們都採用 Apache License 2.0，其全文見 [wy-pto/LICENSE](wy-pto/LICENSE)。

| 檔案 | 來源 | 修訂版本 | 改動 |
| --- | --- | --- | --- |
| `wy-pto/WyPto/Official/`、`wy-pto/WyPto/Official.lean` | [koteitan/wy-wo-por](https://github.com/koteitan/wy-wo-por)：`OmegaY/Official/`、`OmegaY/Official.lean` | `6db72e0372aa5af7d639f96efed1d483bd70372e` | 僅模組名（`OmegaY.Official.*` → `WyPto.Official.*`） |
| `wy-pto/WyPto/Vendor/RowShadow.lean` | [koteitan/wy-wo-por](https://github.com/koteitan/wy-wo-por)：`OmegaY/Canonical/RowShadow.lean`，改編自 [Phyrion1343/omega-Y-Well-Ordering-Lean](https://github.com/Phyrion1343/omega-Y-Well-Ordering-Lean)（修訂版本 `33c16a8ce8f7e01bb3794881f3ff9109474beaed`） | `6db72e0372aa5af7d639f96efed1d483bd70372e` | 僅模組名 |
| `wy-pto/WyPto/Total/Dynamics.lean` | [Phyrion1343/WO-PTO-Lean](https://github.com/Phyrion1343/WO-PTO-Lean)：`OmegaY/Expansion/LegalDynamics.lean`、`OmegaY/Expansion/GeneratedWellOrder.lean`、`OneYTruth/OmegaPTO/Native.lean` | `e198ad45ffc3c8cc697eee354471cd58da20998b` | 以官方展開取代 weak magma 展開；與展開秩的比較是新增的 |

`wy-pto/` 中的 Lean 專案還透過 Lake 依賴 [Phyrion1343/WO-PTO-Lean](https://github.com/Phyrion1343/WO-PTO-Lean)（Apache-2.0）。相同的聲明見 [wy-pto/NOTICE](wy-pto/NOTICE)。
