# Architecture & Module Inventory

`Mathematics212` is a Lean 4 formalization of polynomial extremal inequalities, discrete-grid Gevrey expansions, graded Newton algebras, and triangular sampling sharpness. Every module in `lean/Mathematics212/` lives in the single root namespace `Mathematics212` and builds against the pinned toolchain (`lean/lean-toolchain`) and Mathlib manifest (`lean/lake-manifest.json`).

## Core Library (`lean/Mathematics212/`, 30 modules)

- **Remez & Chebyshev inequalities (3 modules):** `RemezNormalization`, `ChebyshevExponentialEnvelope`, `RemezInequality` — Bojanov's cumulative-measure interpolation proof of the outer-measure Remez inequality $|P(x)| \le T_n(2(b-a)/|E| - 1)\,B$ (with exact sharpness witness `remez_inequality_sharp` and exterior growth `remez_exterior_inequality`), the Chebyshev exponential envelope $T_m(1 + 2/L) \le \exp(2m/\sqrt{L})$, and combined Remez–Markov bounds.
- **Bernstein & Markov inequalities (6 modules):** `MarkovAlgebraicFactors`, `MarkovFactorialNormalization`, `MarkovAffineTransport`, `MarkovChebyshevEndpoint`, `MarkovChebyshevGeneral`, `MarkovInterior` — van der Corput–Schaake form of Bernstein's inequality, A. A. Markov's 1889 interior derivative bound, V. A. Markov's endpoint derivative bound at $\pm 1$ with affine interval transport, exterior Chebyshev growth, and factorial normalization.
- **Discrete grids & sharpness witnesses (9 modules):** `ReciprocalGap`, `ReciprocalGapOrder`, `ReciprocalMeasure`, `OccupiedGap`, `ReciprocalGapSum`, `PolynomialReciprocalMeasure`, `ReciprocalSharpnessWitness`, `FractionalGridBounds`, `AntitoneGapRemez` — Rolle-based bad-gap counting on $\{1/n\}$, $\{n^{-\alpha}\}$ ($\alpha > 0$), and general antitone-gap grids, Lebesgue measure lower bounds, unified antitone-gap Remez–Chebyshev bounds, and explicit derivative sharpness witnesses.
- **Gevrey expansions & exact sharpness (8 modules):** `GevreyMomentFactorial`, `ReciprocalGevreyMajorant`, `ReciprocalCoefficientProfile`, `ReciprocalTaylorRemainder`, `ReciprocalRemainderSeries`, `ReciprocalGevreyExpansion`, `FractionalGevreyExpansion`, `GevreySharpness` — geometric-moment factorial bounds, tightened $27L/d^3$ reciprocal profile majorants, open-disk holomorphy of coefficient profiles on $|u| < R$, tightened $(7C/6d)(54L/d^3)^p$ Gevrey-1 remainders (including zero-indexed, complex-polynomial, and explicit $L(r/R)$ forms), full fractional-grid Gevrey-$\alpha$ expansions for all $\alpha > 0$, and exact Gevrey-$\alpha$ lower-bound sharpness via annihilator polynomials.
- **Graded Newton & small-disk algebra (2 modules):** `GradedNewtonAlgebra`, `SmallDiskNewton` — reciprocal Newton basis expansion, $e^{1/4}$-submultiplicative graded Newton algebra norm, and small-disk Newton-series holomorphy and Gevrey convergence without the Remez chain.
- **Triangular sampling sharpness (2 modules):** `TriangularLagrange`, `TriangularLambertSharpness` — triangular-array Lagrange interpolation on $\{1/j\}_{j=1}^m$, exact extremal norms on disks, and Lambert-$W$ exponential loss sharpness (`triangularLossConst` $w \approx 0.27846454$) with moving-node sharpness witnesses.

## Supporting Directories

- `paper/` — Standalone LaTeX manuscript and bibliography (decoupled from `leanblueprint` macros).
- `blueprint/` — Lightweight `leanblueprint` dependency-graph site for GitHub Pages.
- `tests/` — Numerical boundary probes and structural integrity checks.
- `docs/` — Architecture and module inventory overview.
- `legacy/` — Quarantined `v1.0.x` analytic-number-theory companions (`legacy/companions/`, standalone Lake package `Mathematics212Legacy`), archived Rocq rational envelope (`legacy/rocq/`), and frozen `v1.0.0` monolithic blueprint source (`legacy/blueprint-v1.0.0/`). Excluded from the default build and verified separately by `.github/workflows/verify-legacy.yml`.
