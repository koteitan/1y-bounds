[← Back](../README-zh-hant.md) | [Chinese (Simplified)](README-zh-hans.md) | [Chinese (Traditional)](README-zh-hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# 官方 ω-Y 的序型

## 主定理

將官方 ω-Y 和 weak-magma ω-Y 各自生成的數列按字典序排列，所得的兩個良序具有相同的序型。這個共同的序型等於理論 T 的良序證明論序數。

沿用 [WO-PTO-Lean](https://github.com/Phyrion1343/WO-PTO-Lean) 的記號，令 T 為在 ACA₀ 上加入所有層 r ≥ 1、鍵長 k ≥ 0 的有限帶反射公理 F<sub>r,k</sub> 得到的理論。|T|<sub>WO</sub> 表示 T 能證明其良基性的可計算良序的序型的上確界。

```math
\begin{aligned}
\mathrm{otp}(\omega\text{-Y}_{\mathrm{off}})&=\mathrm{otp}(\omega\text{-Y}_{\mathrm{weak}})\cr
&=|T|_{\mathrm{WO}}.
\end{aligned}
```

這兩族種子的秩互相共尾。在任一順序中任取一個種子，另一順序中都存在一個秩嚴格更大的種子。設種子 [1,D+2] 在官方和 weak-magma 兩種順序中的秩分別為 a(D) 和 b(D)。D 和 K 取遍包括 0 在內的自然數。

```math
\begin{aligned}
&\forall D\ \exists K,\quad a(D) \lt b(K),\cr
&\forall K\ \exists D,\quad b(K) \lt a(D).
\end{aligned}
```

[Cofinality.lean](WyPto/Transfer/Cofinality.lean) 中的 `WyPto.omegaType_eq_weak` 和 `WyPto.omegaType_eq_woPTO` 證明了上述兩個等式，`WyPto.seeds_mutually_cofinal` 證明了相互共尾性。

## 結構

- [WyPto/](WyPto/)：Lean 原始碼。[WyPto/Official/](WyPto/Official/) 是官方展開，複製自 [koteitan/wy-wo-por](https://github.com/koteitan/wy-wo-por)。
- [notes/](notes/)：工作筆記（僅日語）。

## 建置

安裝 Git 和 [elan](https://github.com/leanprover/elan) 後，執行以下指令複製儲存庫並建置整個專案。

```sh
git clone https://github.com/koteitan/1y-bounds.git
cd 1y-bounds/wy-pto
lake build
```

如果已有儲存庫副本，在 `wy-pto/` 中執行 `lake build` 即可。首次建置需要連網取得 [lean-toolchain](lean-toolchain) 指定的 Lean 4.33.1 和 [lake-manifest.json](lake-manifest.json) 鎖定的相依套件。

若只建置主定理及其相依項目，在 `wy-pto/` 中執行以下指令。

```sh
lake build WyPto.Transfer.Cofinality
```

## 授權

Apache-2.0（[LICENSE](LICENSE)）。複製和改編的程式碼的聲明見 [NOTICE](NOTICE) 和 [THIRDPARTY-zh-hant.md](../THIRDPARTY-zh-hant.md)。
