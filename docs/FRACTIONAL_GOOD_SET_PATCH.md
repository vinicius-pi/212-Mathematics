# Fractional-Grid Good-Set Discharge (Integrated)

This note records the provenance of the fractional-grid good-set measure theorems integrated into `lean/Mathematics212/FractionalGridBounds.lean` and exported via `Mathematics212.MainTheorems` (`fractionalGoodMeasure`, `fractionalRemezDischarged`).

## Source

Extracted from companion repository `411-Mathematics` (`research/gevrey1-toda-bridge`, commit `b0376330`, `IchigoCoherenceBridges.lean`, lines `836–1153`, 0 `sorry`, 0 custom axioms):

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

Unlike the rest of `IchigoCoherenceBridges.lean` (which bridges unrelated arithmetic-convolution and tent-ramp modules), these declarations depend only on `Mathematics212.FractionalGridBounds`, `Mathematics212.OccupiedGap`, and Mathlib `MeasureTheory`.
