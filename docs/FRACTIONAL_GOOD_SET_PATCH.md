# Planned Lean Integration: Fractional-Grid Good-Set Discharge

This note records a verified, self-contained extension to `lean/Mathematics212/FractionalGridBounds.lean` that has **not** yet been merged into the compiled Lean package because it must be built and checked under `leanchecker` in CI (or with a local Mathlib cache).

## Source

From companion repository `411-Mathematics` (`research/gevrey1-toda-bridge`, commit `b0376330`, `IchigoCoherenceBridges.lean`, lines `836–1143`, 0 `sorry`, 0 custom axioms):

- `fractional_gap_range_telescope` (`:836`)
- `fractional_selected_gaps_sum_le_initial` (`:847`)
- `fractional_selected_gaps_sum_le_first_m` (`:875`)
- `fractional_occupied_gap_has_derivative_root` (`:884`)
- `fractional_gap_index_unique` (`:893`)
- `fractional_occupied_gaps_finset_card_le` (`:910`)
- `fractional_occupied_gaps_finite_card_le` (`:953`)
- `fractional_node_good_zero` (`:975`)
- `bad_point_mem_fractional_gap` (`:987`)
- `polynomial_fractional_bad_set_measure_le_gap_sum` (`:1035`)
- `polynomial_fractional_good_measure` (`:1081`) — discharges `he_low` of `Mathematics212.fractional_remez_chebyshev_envelope`
- `fractional_remez_discharged` (`:1116`) — discharges **both** `he_low` and `he_high` at `k = L * m` directly from `P.natDegree ≤ m` and `∀ n > 0, |P(n^(-α))| ≤ B`
- `fractional_markov_scaling_identity` (`:1147`) — `(m^2)^s / (m^(-α))^s = m^((2+α)*s)`

## Why It Belongs Here

Unlike the rest of `IchigoCoherenceBridges.lean` (which bridges unrelated arithmetic-convolution and tent-ramp files), lines `836–1143` depend only on `Mathematics212.FractionalGridBounds`, `OccupiedGap`, `GevreyMomentFactorial`, and Mathlib `MeasureTheory`. Integrating them directly into `FractionalGridBounds.lean` closes the fractional-grid analogue of `polynomial_reciprocal_remez_argument` with zero new dependencies.

## Integration Checklist

1. Append lines `836–1158` of `IchigoCoherenceBridges.lean` into `lean/Mathematics212/FractionalGridBounds.lean` under `namespace Mathematics212` (dropping the `Mathematics212.` prefix on local names).
2. Export `polynomial_fractional_good_measure` and `fractional_remez_discharged` from `MainTheorems.lean` with matching `#print axioms` lines.
3. Verify locally (`lake build Mathematics212 && lake env leanchecker Mathematics212`) and in GitHub Actions `verify.yml`.
