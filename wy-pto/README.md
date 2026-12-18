[← Back](../README.md) | [Chinese (Simplified)](README-zh-hans.md) | [Chinese (Traditional)](README-zh-hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# The order type of the official ω-Y

This directory compares the order type of the official ω-Y sequence, $`|\text{official ω-Y}|`$, with the order type of the weak-magma ω-Y sequence, $`|\text{weak ω-Y}|`$, which [Phyrion1343/WO-PTO-Lean](https://github.com/Phyrion1343/WO-PTO-Lean) determined in Lean. We prove the following equality in Lean.

```math
|\text{official ω-Y}| = |\text{weak ω-Y}| .
```

## Status

- Paper proof: complete. The working notes are in [notes/](notes/) (Japanese only). [notes/24-status.md](notes/24-status.md) gives an overview of the chain, and [notes/40-review.md](notes/40-review.md) records its review.
- Lean proves [equality of the order types](WyPto/Transfer/Cofinality.lean) without additional hypotheses. `WyPto.omegaType_eq_weak`
- The identity on sequences gives a cofinal embedding of the weak order into the official order. The two families of seed ranks are mutually cofinal. `WyPto.weakEmbedding_cofinal`, `WyPto.seeds_mutually_cofinal`
- The [marker rule](notes/50-rmk-proof.md) agrees with weak expansion. [Subdividing edges](notes/51-subdivision.md) proves the expanded parent identity and hence `HypRouteTotals`.
- The [transfer proof](notes/45-transfer-lean.md) now establishes the parent formula for the frames. For the expanded columns, [root positions and cumulative counts](notes/46-frame-cuts.md) (`HypFrameCuts`) suffice. [`omegaType_eq_weak_of_cells_cuts`](WyPto/Transfer/FrameCuts.lean)
- The [root position proof](notes/47-root-cases.md) now covers all heights and root columns. [`LinkedFrames.root_cases`](WyPto/Transfer/RootCases.lean)
- Equality of the expanded parent lists is equivalent to [equal insertion counts for each relevant parent](notes/48-parent-totals.md). [`hypExpandedParents_iff_totals`](WyPto/Transfer/RouteTotals.lean)
- [Weak markers](notes/49-marker-bucket.md) now give the same item output as the three marker tests.
- Every theorem above depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Layout

- [WyPto/](WyPto/): the Lean sources. [WyPto/Official/](WyPto/Official/) is the official expansion, copied from [koteitan/wy-wo-por](https://github.com/koteitan/wy-wo-por).
- [notes/](notes/): the working notes (Japanese only).

## Build

Run `lake build` in this directory. The toolchain is in [lean-toolchain](lean-toolchain). The project depends on Mathlib and on [Phyrion1343/WO-PTO-Lean](https://github.com/Phyrion1343/WO-PTO-Lean) through Lake.

## License

Apache-2.0 ([LICENSE](LICENSE)). The notices of the copied and adapted code are in [NOTICE](NOTICE) and [THIRDPARTY.md](../THIRDPARTY.md).
