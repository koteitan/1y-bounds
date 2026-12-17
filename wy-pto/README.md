[← Back](../README.md) | [Chinese (Simplified)](README-zh-hans.md) | [Chinese (Traditional)](README-zh-hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# The order type of the official ω-Y

This directory compares the order type of the official ω-Y sequence, $`|\text{official ω-Y}|`$, with the order type of the weak-magma ω-Y sequence, $`|\text{weak ω-Y}|`$, which [Phyrion1343/WO-PTO-Lean](https://github.com/Phyrion1343/WO-PTO-Lean) determined in Lean. The goal is

```math
|\text{official ω-Y}| = |\text{weak ω-Y}| .
```

## Status

- Paper proof: complete. The working notes are in [notes/](notes/) (Japanese only). [notes/24-status.md](notes/24-status.md) gives an overview of the chain, and [notes/40-review.md](notes/40-review.md) records its review.
- Lean, proved: $`|\text{official ω-Y}| \le |\text{weak ω-Y}|`$ (`WyPto.Dyn.omegaType_le_weak` in [WyPto/Total/Dynamics.lean](WyPto/Total/Dynamics.lean)).
- Lean, equality: `WyPto.Cmp.omegaType_eq_weak_of_Cells_TR` in [WyPto/Cmp/RmkCells.lean](WyPto/Cmp/RmkCells.lean) proves the equality from two hypotheses. Both are proved on paper but not yet in Lean:
  - `HypRmkCells`: at every copied column, the weak rule and the marker rule place the same nodes (Proposition 10.27 of [notes/12-leaves.md](notes/12-leaves.md); plan in [notes/44-rmk-lean.md](notes/44-rmk-lean.md)).
  - `HypTRw`: the property (TR⁺) of the frames $`W_k`$ (Proposition 10.68; plan in [notes/41-lean.md](notes/41-lean.md) §7).
- Every theorem above depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Layout

- [WyPto/](WyPto/): the Lean sources. [WyPto/Official/](WyPto/Official/) is the official expansion, copied from [koteitan/wy-wo-por](https://github.com/koteitan/wy-wo-por).
- [notes/](notes/): the working notes (Japanese only).

## Build

Run `lake build` in this directory. The toolchain is in [lean-toolchain](lean-toolchain). The project depends on Mathlib and on [Phyrion1343/WO-PTO-Lean](https://github.com/Phyrion1343/WO-PTO-Lean) through Lake.

## License

Apache-2.0 ([LICENSE](LICENSE)). The notices of the copied and adapted code are in [NOTICE](NOTICE) and [THIRDPARTY.md](../THIRDPARTY.md).
