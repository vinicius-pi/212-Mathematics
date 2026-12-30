# Architecture & Module Inventory

`Mathematics212` is a Lean 4 formalization of polynomial extremal inequalities, discrete-grid Gevrey expansions, graded Newton algebras, and triangular sampling sharpness. Every module under `lean/Mathematics212/` lives in the single root namespace `Mathematics212` and builds against the pinned toolchain (`lean/lean-toolchain`) and Mathlib manifest (`lean/lake-manifest.json`).

## Core Library (`lean/Mathematics212/`, 16 modules across 6 domain directories)

```text
lean/Mathematics212/
  Remez/
    ChebyshevEnvelope.lean   # Remez argument normalization & Chebyshev exponential envelope
    Inequality.lean          # Outer-measure Remez inequality, exterior growth, sharpness, combined Remez–Markov
  Markov/
    Endpoint.lean            # Algebraic Markov factors, factorial normalization, Chebyshev endpoint bounds
    AffineTransport.lean     # Affine derivative transport & scaled exterior/endpoint Markov bounds
    Interior.lean            # Bernstein (van der Corput–Schaake) & A. A. Markov (1890) interior bounds
    HigherInterior.lean      # Duffin–Schaeffer (1941) & V. A. Markov (1892) sharp higher-order interior bounds
  Grid/
    AntitoneGapRemez.lean    # Unified antitone-gap Rolle counting & {1/n}, {n^{-α}} specializations
    Sharpness.lean           # Derivative growth of orders 3 and 5/2, Gevrey-α coefficient lower bounds
  Gevrey/
    Moments.lean             # Tight factorial/binomial moments & cubic geometric Gevrey-1 majorants
    CoefficientProfile.lean  # Open-disk holomorphy of reciprocal coefficient profiles on |u| < R
    ReciprocalExpansion.lean # Explicit 27L/d³ & 3250/δ⁵ real/complex Gevrey-1 expansions
    FractionalExpansion.lean # Real-polynomial fractional-grid Gevrey-α expansions for all α > 0
    SmallDiskNewton.lean     # Elementary 2My/(1-y) small-disk Newton-series & unconstrained expansions
  NewtonBasis/
    GradedAlgebra.lean       # Reciprocal Newton basis & exp(1/4)-submultiplicative graded algebra norm
  Triangular/
    LagrangeExtremizer.lean  # Triangular-array Lagrange basis & exact disk extremizer (full + P(1)=0)
    LambertSharpness.lean    # Lambert-W exponential radius loss (w e^w = e^{-1}, full + moving-node)
```

### What the statements cover

- The proof of the higher-order node estimate follows [Shadrin’s interpolation argument](https://www.damtp.cam.ac.uk/user/na/people/Alexei/papers/markov.pdf#page=49). The Chebyshev product is sharp. Simplifying the product and composing inequalities can introduce slack.
- The derivative examples realize the known orders of [Erdélyi, Kroó and Szabados, Example 2](https://people.tamu.edu/~terdelyi/papers-online/discrete_rev.pdf#page=6). Lean checks the cases $\alpha=1$ and $1/2$. The [paper](../paper/main.pdf) supplies the general derivative construction and the argument excluding every smaller Gevrey order.
- The fractional expansion uses positive indices, real coefficients, complex $u$ and $\sigma=(r/R)\exp(2\sqrt{2\alpha/L})<1$. The $\alpha\le1$ window lemma permits a smaller exponent. The exported fractional theorem bounds the modulus of the sum. The paper proves the absolute error sum, complex extension and general boundary rate. The reciprocal library separately handles complex families and explicit rates. The sharp boundary power $2+\alpha$, rank selection lemma and averaged witness in the paper have no Lean declarations yet.
- The triangular theorems give extremizers, root limits and eventual zeros. The paper applies Cauchy–Hadamard. For Newton coordinates the paper separately derives a wider sufficient disk by splitting at $k=n$. The graded multiplication estimate assumes degree bounds and vanishing at 1.

The [v1 evaluation calculation](https://github.com/vinicius-pi/212-Mathematics/blob/v1.0.1/docs/SMALL_DISK_AND_GRADED_REMARK.md#L49) explains why multiplication control alone cannot give uniform sample bounds. At $1/2$ only $\Phi_{m,1}$ survives, with value $2^{-m}$. Dividing by its weight $2/(m!(m+1)!)$ gives evaluation norm $m!(m+1)!/2^{m+1}$ for $m\ge1$. This is a written deduction with rational regression tests. Lean verifies the multiplication bound.

### Boundary growth in the manuscript

The [original question](https://github.com/vinicius-pi/212-Mathematics/blob/4c36693/paper/main.tex#L807) proposed $2+\alpha$ as a possible power. [Theorem 4.4](../paper/main.pdf#page=13) proves it for the uniform Gevrey base. The [first derivative result](https://people.tamu.edu/~terdelyi/papers-online/discrete_rev.pdf#page=6) alone leaves the radius-dependent prefactor free to absorb any fixed-order bound. Averaging the product construction over degree splits gives a single family for which the Taylor order can tend to infinity at each fixed radius.

The [exact tests](../tests/test_boundary_growth.py) include the failure of moving nodes outward without preserving their ratios, the Chebyshev generating function and the numerical bracket at $r=0.9R$. The leading constant remains undetermined. The reciprocal bound $3250/\delta^5$ below describes the formalized proof.

### Domain Breakdown

- **`Remez/` (2 modules):**
  - `Remez.ChebyshevEnvelope` — Real-number Remez argument reduction `2(1/(Lm))/e - 1 ≤ 1 + 2/L`, hyperbolic monotonicity of `T_m` on `[1, ∞)`, and the Chebyshev exponential envelope $T_m(1 + 2/L) \le \exp(2m/\sqrt{L})$.
  - `Remez.Inequality` — Bojanov's cumulative-measure interpolation proof of the outer-measure Remez inequality $|P(x)| \le T_n(2(b-a)/|E| - 1)\,B$ (`remez_inequality`), exact sharpness witness (`remez_inequality_sharp`), exterior growth (`remez_exterior_inequality`), exponential envelope (`remez_exponential_inequality`), and combined Remez–Markov interior derivative bounds (`remez_markov_sharp_interior_derivative_bound`, `remez_markov_interior_derivative_bound`).
- **`Markov/` (4 modules):**
  - `Markov.Endpoint` — Algebraic Markov product envelopes $\prod_{j < s}(m^2 - j^2) \le m^{2s}$, odd-denominator factorial normalization $(2s)! = 2^s s!\,(2s-1)!!$, and two-sided Chebyshev endpoint/exterior derivative bounds on $[1, \infty)$.
  - `Markov.AffineTransport` — Exact affine chain rule for iterated polynomial derivatives, closed-form $T_m^{(s)}(1)$ formula, exterior Chebyshev growth $|P(x)| \le B\,T_m(|x|)$, endpoint Markov bounds at $\pm 1$, and interval transport to $[0, \Delta]$ and $[0, 1/(Lm)]$.
  - `Markov.Interior` — van der Corput–Schaake form of Bernstein's inequality and A. A. Markov's interior derivative bound $|P'(x)| \le n^2 B$ (plus iterated interior bounds).
  - `Markov.HigherInterior` — Duffin–Schaeffer (1941) nodewise bound for $s\ge1$ (`duffin_schaeffer_higher_interior_abs_le`), V. A. Markov's 1892 sharp bound $|P^{(s)}(x)| \le T_n^{(s)}(1)\,B$ for $s\ge0$ assuming $|P|\le B$ on $[-1,1]$ (`markov_higher_interior_abs_le`) via Shadrin's interlacing proof, and uniform $[0, h]$ Taylor-coefficient transport (`markov_zero_interval_sharp_factorial_bound`).
- **`Grid/` (2 modules):**
  - `Grid.AntitoneGapRemez` — Unified Rolle bad-gap counting and outer-measure Remez theorem (`polynomial_antitone_gap_good_measure`, `polynomial_antitone_gap_grid_remez`) for general antitone-gap grids, with direct specializations to `{1/n}` (`polynomial_reciprocal_good_measure`, `polynomial_reciprocal_endpoint_factorial_bound`, `polynomial_reciprocal_sample_factorial_bound`) and `{n^{-\alpha}}` for all $\alpha > 0$ (`polynomial_fractional_good_measure`, `fractional_remez_chebyshev_envelope`, `fractional_remez_discharged`, `polynomial_fractional_remez_exponential_le_one`, `polynomial_fractional_remez_exponential_all_pos`).
  - `Grid.Sharpness` — Explicit discrete-grid sharpness witnesses: cubic derivative witness on `{1/n}` (`reciprocalSharpnessWitness_cubic_lower_bound`), $2m^{5/2}$ witness on `{1/\sqrt{n}}` (`sqrtSharpnessWitness_derivative_at_zero`), and a Gevrey-$\alpha$ coefficient lower bound for all $\alpha > 0$ (`gevreySharpnessPoly_real_lower_bound`, `gevreySharpnessPoly_complex_lower_bound`).
- **`Gevrey/` (5 modules):**
  - `Gevrey.Moments` — Negative-binomial geometric power moments, tight weighted binomial/factorial ratios $(3s)!/(2s)! \le (27/4)^s s!$ and $(p+2s)!/(2s)! \le 3^p (9/4)^s p!$, and explicit $27L/d^3$ cubic geometric Gevrey-1 majorants.
  - `Gevrey.CoefficientProfile` — Uniform convergence on closed subdisks and open-disk holomorphy of reciprocal coefficient profiles on $|u| < R$.
  - `Gevrey.ReciprocalExpansion` — Finite Lagrange and integral Taylor remainders, family-independent additive remainder majorant, explicit $(7C/6d)(27L/d^3)^p p!/n^p$ Gevrey-1 expansions (positive-index, zero-indexed, and complex-polynomial forms with the same constants), and explicit $L = \lceil 25/\delta^2 \rceil$ rate corollaries with constant $3250/\delta^5$.
  - `Gevrey.FractionalExpansion` — Fractional-grid Gevrey-$\alpha$ profile holomorphy and remainder estimates for real families and all $\alpha > 0$ (`polynomial_fractional_gevrey_expansion_of_param`, `polynomial_fractional_gevrey_expansion`), using V. A. Markov's sharp interior bound so the remainder base matches the profile base identically.
  - `Gevrey.SmallDiskNewton` — Elementary small-disk Newton-series Gevrey-1 expansion with sufficient prefactor $2My/(1-y)$ (`smallDisk_gevrey_expansion`, `smallDisk_gevrey_expansion_explicit`, and the unconstrained extension `smallDisk_gevrey_expansion_unconstrained` with prefactor $4My/(1-y)$ and a geometric tail).
- **`NewtonBasis/` (1 module):**
  - `NewtonBasis.GradedAlgebra` — Reciprocal Newton basis $\Phi_{m,a}(X) = X^{m-a}\prod_{h=1}^a(1 - hX)$, falling-factorial multiplication law, forward-difference coordinate expansion, and $e^{1/4}$-submultiplicative graded Newton algebra norm (`gradedNewtonNorm_mul_le`).
- **`Triangular/` (2 modules):**
  - `Triangular.LagrangeExtremizer` — Triangular-array Lagrange cardinal basis on $\{1/j\}_{j=1}^{m+1}$ and exact shrinking-disk supremum norms with explicit alternating-sign extremizers (both full degree-$\le m$ and $P(1) = 0$ subspaces).
  - `Triangular.LambertSharpness` — Lambert-$W$ exponential radius-loss sharpness (`triangularLossConst` $w \approx 0.27846454$ solving $w e^w = e^{-1}$), full and constrained root limits (`triangularMaxNorm_root_tendsto`, `triangularMaxNormFull_root_tendsto`), and moving-node sharpness witnesses (`moving_node_sharpness_witness`).

## Supporting Directories

- `paper/` — Standalone LaTeX manuscript and bibliography (decoupled from `leanblueprint` macros).
- `blueprint/` — Lightweight `leanblueprint` dependency-graph site for GitHub Pages.
- `tests/` — Numerical boundary probes and structural integrity checks.
- `docs/` — Architecture and module inventory overview.
- `legacy/` — Quarantined `v1.0.x` analytic-number-theory companions (`legacy/companions/`, standalone Lake package `Mathematics212Legacy`), archived Rocq rational envelope (`legacy/rocq/`), and frozen `v1.0.0` monolithic blueprint source (`legacy/blueprint-v1.0.0/`). Excluded from the default build and verified separately by `.github/workflows/verify-legacy.yml`.
