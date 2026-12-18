[← Back](../README.md) | [Chinese (Simplified)](README-zh-hans.md) | [Chinese (Traditional)](README-zh-hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# The order type of the official ω-Y

## Main theorem

The official and weak-magma ω-Y rules generate sequences with the same lexicographic order type. This common order type is the well-ordering proof-theoretic ordinal of a theory T.

In the notation of [WO-PTO-Lean](https://github.com/Phyrion1343/WO-PTO-Lean), T is ACA₀ with all finite-band reflection axioms F<sub>r,k</sub> for layers r ≥ 1 and key lengths k ≥ 0. The ordinal |T|<sub>WO</sub> is the supremum of the order types of computable orders that T proves to be well-founded.

```math
\begin{aligned}
\mathrm{otp}(\omega\text{-Y}_{\mathrm{off}})&=\mathrm{otp}(\omega\text{-Y}_{\mathrm{weak}})\cr
&=|T|_{\mathrm{WO}}.
\end{aligned}
```

The seed ranks are mutually cofinal. Every seed in either order has strictly smaller rank than some seed in the other order. Let a(D) and b(D) be the ranks of the seed [1,D+2] in the official and weak-magma orders, respectively. D and K range over the natural numbers, including 0.

```math
\begin{aligned}
&\forall D\ \exists K,\quad a(D) \lt b(K),\cr
&\forall K\ \exists D,\quad b(K) \lt a(D).
\end{aligned}
```

[Cofinality.lean](WyPto/Transfer/Cofinality.lean) proves the two equalities in `WyPto.omegaType_eq_weak` and `WyPto.omegaType_eq_woPTO`, and mutual cofinality in `WyPto.seeds_mutually_cofinal`.

## Layout

- [WyPto/](WyPto/): the Lean sources. [WyPto/Official/](WyPto/Official/) is the official expansion, copied from [koteitan/wy-wo-por](https://github.com/koteitan/wy-wo-por).
- [notes/](notes/): the working notes (Japanese only).

## Build

Install Git and [elan](https://github.com/leanprover/elan). To build the whole project from a fresh clone, run the following commands.

```sh
git clone https://github.com/koteitan/1y-bounds.git
cd 1y-bounds/wy-pto
lake build
```

If you already have a checkout, run `lake build` in `wy-pto/`. The first build needs network access to fetch Lean 4.33.1 as specified in [lean-toolchain](lean-toolchain) and the dependencies pinned in [lake-manifest.json](lake-manifest.json).

To build just the main theorem and its dependencies, run the following command in `wy-pto/`.

```sh
lake build WyPto.Transfer.Cofinality
```

## License

Apache-2.0 ([LICENSE](LICENSE)). The notices of the copied and adapted code are in [NOTICE](NOTICE) and [THIRDPARTY.md](../THIRDPARTY.md).
