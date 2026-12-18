[← Back](../README-zh-hans.md) | [Chinese (Simplified)](README-zh-hans.md) | [Chinese (Traditional)](README-zh-hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# 官方 ω-Y 的序型

## 主定理

将官方 ω-Y 和 weak-magma ω-Y 各自生成的序列按字典序排列，所得的两个良序具有相同的序型。这个共同的序型等于理论 T 的良序证明论序数。

沿用 [WO-PTO-Lean](https://github.com/Phyrion1343/WO-PTO-Lean) 的记号，令 T 为在 ACA₀ 上加入所有层 r ≥ 1、键长 k ≥ 0 的有限带反射公理 F<sub>r,k</sub> 得到的理论。|T|<sub>WO</sub> 表示 T 能证明其良基性的可计算良序的序型的上确界。

```math
\begin{aligned}
\mathrm{otp}(\omega\text{-Y}_{\mathrm{off}})&=\mathrm{otp}(\omega\text{-Y}_{\mathrm{weak}})\cr
&=|T|_{\mathrm{WO}}.
\end{aligned}
```

这两族种子的秩互相共尾。在任一顺序中任取一个种子，另一顺序中都存在一个秩严格更大的种子。设种子 [1,D+2] 在官方和 weak-magma 两种顺序中的秩分别为 a(D) 和 b(D)。D 和 K 取遍包括 0 在内的自然数。

```math
\begin{aligned}
&\forall D\ \exists K,\quad a(D) \lt b(K),\cr
&\forall K\ \exists D,\quad b(K) \lt a(D).
\end{aligned}
```

[Cofinality.lean](WyPto/Transfer/Cofinality.lean) 中的 `WyPto.omegaType_eq_weak` 和 `WyPto.omegaType_eq_woPTO` 证明了上述两个等式，`WyPto.seeds_mutually_cofinal` 证明了相互共尾性。

## 结构

- [WyPto/](WyPto/)：Lean 源代码。[WyPto/Official/](WyPto/Official/) 是官方展开，复制自 [koteitan/wy-wo-por](https://github.com/koteitan/wy-wo-por)。
- [notes/](notes/)：工作笔记（仅日语）。

## 构建

安装 Git 和 [elan](https://github.com/leanprover/elan) 后，运行以下命令克隆仓库并构建整个项目。

```sh
git clone https://github.com/koteitan/1y-bounds.git
cd 1y-bounds/wy-pto
lake build
```

如果已有仓库副本，在 `wy-pto/` 中运行 `lake build` 即可。首次构建需要联网获取 [lean-toolchain](lean-toolchain) 指定的 Lean 4.33.1 和 [lake-manifest.json](lake-manifest.json) 锁定的依赖包。

若只构建主定理及其依赖项，在 `wy-pto/` 中运行以下命令。

```sh
lake build WyPto.Transfer.Cofinality
```

## 许可

Apache-2.0（[LICENSE](LICENSE)）。复制和改编的代码的声明见 [NOTICE](NOTICE) 和 [THIRDPARTY-zh-hans.md](../THIRDPARTY-zh-hans.md)。
