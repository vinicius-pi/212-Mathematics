# 212-Mathematics (`Mathematics212`)

Lean 4 formalization (`leanprover/lean4:v4.34.0`, `mathlib@5ed2965256430c3649e86755f9576b54eca72435`) of polynomial extremal and Remez–Markov inequalities and Gevrey-1 expansions on reciprocal grids, accompanied by independent companion formalizations (`Companion Part I & II`) and a separate Rocq `9.0` finite rational envelope.

```text
  Reciprocal Grid Measure   -->   Measurable Remez   -->   Markov Bounds   -->   Reciprocal Gevrey-1
  |E| >= 1 / (k + m)              T_n(2(b-a)/|E| - 1)      VdC–Schaake,          (3C/d)(72L/d^3)^p p!/n^p
                                  <= exp(2n / sqrt(L))     Markov (1889)         on every |u| <= r < R
```

All 49 Lean submodules build without `sorry`, custom axioms, `native_decide`, or `Lean.ofReduceBool` under `lake build` and `leanchecker`, using only `[propext, Classical.choice, Quot.sound]`. Self-contained signatures live in [`TargetStatements.lean`](lean/Mathematics212/TargetStatements.lean); the full proof index lives in [`MainTheorems.lean`](lean/Mathematics212/MainTheorems.lean) (44 aliases, 44 `#print axioms` checks); the manuscript and blueprint live in [`blueprint/src/print.pdf`](blueprint/src/print.pdf) ([`content.tex`](blueprint/src/content.tex)).

## Theorem 1 (Reciprocal Gevrey-1 Expansion)

Let `C, R > 0` and let `P_m ∈ ℝ[X]` (`m ≥ 1`) satisfy `deg P_m ≤ m` and `|P_m(1/k)| ≤ C R^(-m)` for all positive integers `m, k`. Define
`q_n(u) = 1 + ∑_{m ≥ 1} P_m(1/n) u^m` and `F_s(u) = ∑_{m ≥ 1} ([X^s] P_m) u^m`.
Then for every `0 ≤ r < R`, there exists a single natural `L > 0` (chosen before all positive `n, p` and all complex `u` with `|u| ≤ r`) such that, writing `d = 1 - (r/R) exp(2/√L) > 0`,

```text
|q_n(u) - (1 + ∑_{s < p} F_s(u) n^(-s))|
  ≤ (3C / d) (72L / d^3)^p p! / n^p.
```

Each profile `F_s` converges absolutely and uniformly on closed subdisks (`|F_s(u)| ≤ (C/d)(64L/d^3)^s s!`) and is holomorphic on `|u| < R`. The full zeroth profile is `1 + F_0`. See [`docs/RECIPROCAL_GEVREY_PROOF.md`](docs/RECIPROCAL_GEVREY_PROOF.md) for the exact proof chain and interface distinctions.

## What Is NOT Claimed

- **Not convergent in `p`:** the expansion in `1/n` is asymptotic as `n → ∞` for fixed truncation order `p`; the majorant ratio grows with `p` and does not converge as `p → ∞` at fixed `n`.
- **No boundary claim:** convergence and remainder control are proved on strict subdisks `|u| ≤ r < R`, not on `|u| = R`.
- **Higher interior Markov derivatives (`s ≥ 2`):** `markovIterateInteriorBound` proves the *iterated* bound `∏_{j < s} (n - j)^2 B`, **not** V. A. Markov's sharp 1892 inequality `∏_{j < s} (n^2 - j^2) / (2j + 1) · B`.
- **Written notes are not Lean-certified:** [`docs/TRIANGULAR_SAMPLING_SHARPNESS.md`](docs/TRIANGULAR_SAMPLING_SHARPNESS.md) and [`docs/SMALL_DISK_AND_GRADED_REMARK.md`](docs/SMALL_DISK_AND_GRADED_REMARK.md) contain written proofs only.
- **No cross-language proof check:** `rocq/` verifies a standalone finite rational signed-square envelope; it does not cross-check the Lean 4 analysis.

## Prior Art & Literature Context

The polynomial extremal ingredients are classical, and the discrete-to-analytic reciprocal mechanism has close literature precedents:

- A. A. Markov (1889), J. G. van der Corput & G. Schaake (1935–1936), E. J. Remez (1936), and B. Bojanov (1993) — Markov, Bernstein, and elementary equioscillation Remez proofs.
- Y. Yomdin (2009), *Remez-type inequality for discrete sets* (`arXiv:0911.1937v1`) — discrete Remez inequalities.
- J. Wimp (1981) and H. E. Salzer (Wimp–Salzer extrapolation); R. B. Platte, L. N. Trefethen & A. B. J. Kuijlaars (2011); B. Adcock, R. B. Platte & A. Shadrin (2019) — stability limits of finite-sample polynomial approximation.
- Related Lean 4 ecosystem: `josefgreilhuber/DiscretePhaseRetrieval` (`arXiv:2609.28341`, Lean `v4.31.0-rc2`) already formalizes 1D measurable Remez (Bojanov 1993) and multivariate Brudnyi–Ganzburg Remez; `TauCetiProject/TauCeti` independently formalizes `Vaughan.lean`, `Moebius/Basic.lean` & `Moebius/GramTao.lean` (Meissel's identity and Gram–Tao `|m_S(x)| ≤ 1`), and an interior Markov derivative bound (without `van_der_corput_schaake`). This repository's distinct Lean 4 contributions are the `leanchecker`-verified reciprocal-grid Gevrey-1 expansion, `van_der_corput_schaake`, and the unconditional fractional-grid good-set discharge (`fractional_remez_discharged`).

## Publications & Companion Notes

- **Primary paper:** Vinícius Marques Pimenta, *A Gevrey-1 Expansion from Reciprocal Samples of Polynomial Families*, [`aiXiv:2611.01893`](https://aixiv.online/abs/2611.01893) ([Blueprint PDF](blueprint/src/print.pdf)).
- **Applied companion:** Vinícius Marques Pimenta, *Reciprocal Gevrey-1 Asymptotics, Hybrid Majorants, and Newton Shift Structure for a Second-Difference Logarithmic Recurrence*, [`aiXiv:2611.02366`](https://aixiv.online/abs/2611.02366). The recurrence-specific Lean modules remain outside this core repository.
- **Written notes (not Lean-certified):** [`TRIANGULAR_SAMPLING_SHARPNESS.md`](docs/TRIANGULAR_SAMPLING_SHARPNESS.md) (sharp Lambert-`W` shrinking-disk radius loss and moving-node witness), [`SMALL_DISK_AND_GRADED_REMARK.md`](docs/SMALL_DISK_AND_GRADED_REMARK.md) (`75(4/n)^p p!` on `|u| ≤ 1/40`, graded Newton `e^(1/4)` norm, and `32L/d^3` constant remark).
- **Implementation & deployment notes:** [`FRACTIONAL_GOOD_SET_PATCH.md`](docs/FRACTIONAL_GOOD_SET_PATCH.md) and [`BLUEPRINT_SITE.md`](docs/BLUEPRINT_SITE.md).

## Headline Theorems

### 1. Polynomial Approximation, Bernstein & Markov–Remez Core

| Mathematical Result | Lean Declaration (`Mathematics212.MainTheorems`) | Core Hypothesis / Bound |
| :--- | :--- | :--- |
| Reciprocal Gevrey-1 expansion | `reciprocalGevreyExpansion` | $0 \le r < R \implies \exists L > 0,\; \lvert q_n(u) - 1 - \sum_{s<p} F_s(u)n^{-s}\rvert \le (3C/d)(72L/d^3)^p p!/n^p$ |
| Bernstein inequality (van der Corput–Schaake form) | `bernsteinVanDerCorputSchaake` | $n^2 P(\cos\theta)^2 + (P'(\cos\theta)\sin\theta)^2 \le n^2 B^2$ ($\deg P \le n$) |
| Markov interior derivative inequality (1889) | `markovInteriorDerivative` | $\forall x \in [-1, 1],\; \lvert P'(x)\rvert \le n^2 B$ |
| Iterated interior Markov inequality (non-sharp for $s \ge 2$) | `markovIterateInteriorBound` | $\forall x \in [-1, 1],\; \lvert P^{(s)}(x)\rvert \le B \prod_{j < s}(n - j)^2$ |
| Interior interval transport | `markovInteriorIntervalTransfer` | $\lvert P^{(s)}(t)\rvert \le (2Lm)^s B \prod_{j < s}(m - j)^2$ on $[0, (Lm)^{-1}]$ |
| Exterior Chebyshev growth & endpoint Markov | `chebyshevExteriorBound`, `reciprocalEndpointMarkov` | $\lvert P(x)\rvert \le B\,T_m(\lvert x\rvert)$ ($\lvert x\rvert \ge 1$); $\lvert P^{(s)}(0)\rvert/s! \le M(4L)^s m^{3s}/(2s)!$ |
| Reciprocal-grid good-set measure | `reciprocalGoodMeasure` | $\lvert P(1/n)\rvert \le B \;(\forall n \ge 1) \implies \mathrm{meas}(\{t \in [0, 1/k] : \lvert P(t)\rvert \le B\}) \ge \frac{1}{k+m}$ |
| Remez–Chebyshev exponential envelope | `remezChebyshevEnvelope` | $m \ge 1,\; L > 0,\; (Lm+m)^{-1} \le e \le (Lm)^{-1} \implies T_m(2(Lm)^{-1}/e - 1) \le \exp(2m/\sqrt{L})$ |
| Measurable equioscillation Remez & Markov derivative | `remezInequality`, `remezInequalityOfSubset`, `remezExponentialInequality`, `remezMarkovInteriorBound` | $E \subseteq [a,b]$ Borel or arbitrary (outer measure): $\lvert P(x)\rvert \le T_n(2(b-a)/\lvert E\rvert - 1) B$; iterated Markov bound |
| Affine Markov scaling & Gevrey factorial | `markovAffineTransfer`, `gevreyFactorialBound` | Factor $(2k)^s$ on $[0, 1/k]$; $(3k)!/(2k)! \le 8^k k!$ |
| Cubic witness against quadratic degree bounds on $\{1/n\}$ | `cubicSharpnessBound` | $\deg P_{m,m} \le 2m$, $\lvert P_{m,m}(1/n)\rvert \le 1$, $\lvert P_{m,m}'(0)\rvert \ge 2m^3$ |
| Fractional $\{n^{-\alpha}\}$ envelope, good-set discharge & $n^{-1/2}$ witness | `fractionalRemezEnvelope`, `fractionalGoodMeasure`, `fractionalRemezDischarged`, `sqrtSharpnessDerivative` | $0 < \alpha \le 1,\; (Lm+m)^{-\alpha} \le e \le (Lm)^{-\alpha} \implies T_m(2(Lm)^{-\alpha}/e - 1) \le \exp(2m\sqrt{\alpha/L})$; $\lvert Q_{m,m}'(0)\rvert \ge 2m^{5/2}$ |

### 2. Companion Part I: Multiplicative Convolutions, Euler Products & Arithmetic Identities

*Mathematically independent of the polynomial Gevrey-1 chain above (scheduled for separation in `v2.0`; see [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md)).*

| Mathematical Result | Lean Declaration (`Mathematics212.MainTheorems`) | Core Hypothesis / Bound |
| :--- | :--- | :--- |
| Actual coprime Möbius factorization | `coprimeMobiusFactorization` | $f(n)\mathbf{1}_{(n,d)=1} = (\mu * g_d)(n)$, $g_d$ multiplicative |
| Infinite Euler product on $s > 1/2$ | `coprimeKernelEulerProduct` | $d \ne 0$, real $s > 1/2 \implies \sum_{n \ge 1} g_d(n)n^{-s} = \prod_p \sum_k g_d(p^k)p^{-ks}$ |
| Modulus-uniform $s = 3/4$ local Euler bound | `coprimeEulerRatioBound` | $d \ne 0$, $r_p = p/(p+1)$ $\implies \prod_{p \mid d}(1 - r_p p^{-3/4})^{-1} \le \tau(d)$ |
| Uniform harmonic Möbius partial sums | `mobiusHarmonicBound` | $\forall N \ge 1,\; \lvert\sum_{n=1}^N \mu(n)/n\rvert \le 1$ |
| Laurent–exponential tail decay | `mobiusTailAntideriv`, `mobiusTailLogDecay` | Derivative gives $-2z^3 e^{-cz}$; $z^3 e^{-cz} = O_{c,A}(z^{-2A})$ on $z \ge 1$ |
| Vaughan, Baez–Duarte & signed-square identities | `vaughanIdentity`, `finiteEnergyExact`, `coprimeSignedSquare` | Dirichlet Vaughan split; $E_{\mathrm{tail}} = E_{\mathrm{trunc}} - 1$; `CommRing` identity |

### 3. Companion Part II: Mellin Multipliers, Stieltjes Tails & Conditional Obstructions

*Mathematically independent of the polynomial Gevrey-1 chain above.*

| Mathematical Result | Lean Declaration (`Mathematics212.MainTheorems`) | Core Hypothesis / Bound |
| :--- | :--- | :--- |
| Critical-strip tent Mellin non-vanishing | `tentMellinNonvanishing` | $0 < \mathrm{Re}(s) < 1 \implies \int_1^2 \tau(u)u^{s-1}\,\mathrm{d}u \ne 0$ |
| Prime-power Mellin–$\zeta'/\zeta$ identity | `primePowerMellinZeta` | $\mathrm{Re}(s) > 1$: Mellin transform equals $M_\tau(s)(-\zeta'(s)/\zeta(s))$ |
| Sharp critical-line tent gap | `tentHalfLineGap` | $\mathrm{Re}(s) = 1/2 \implies \lvert\mathrm{num}_\tau(s)\rvert \ge \sqrt{3} - 1 - 1/\sqrt{2} > 0$ |
| Off-axis zeros of tent numerator | `tentOffAxisZeros` | $\forall H > 0,\; \exists s$ with $2 < \mathrm{Re}(s) < 4$, $\mathrm{Im}(s) > H$, $\mathrm{num}_\tau(s) = 0$ |
| Floor-kernel $O(K^{-\gamma})$ transfer | `floorKernelErrorBound` | $\lvert G(t)\rvert \le C t^{-\gamma}$ ($0 < \gamma < 1$) $\implies$ error $\le C(1/\gamma + 1/(1-\gamma))K^{-\gamma}$ |
| Abel summation & polylogarithmic $L^1$ tails | `abelSummationInv`, `logDecayIntegrableTail` | $1 \le u \le N$; $\lvert G(t)\rvert \le C(\log t)^{-1-\delta}$ $\implies G(t)/t \in L^1((K,\infty))$ |
| Parity pseudo-density, conditional Hilbert defect & $2\times 2$ minor test | `parityPseudoDensityNonneg`, `modelSpaceDefectLowerBound`, `negMinorNotPosSemidef` | $1 + t^{-1/4}\cos(\omega\log t) \ge 0$; defect $\ge (2\,\mathrm{Re}\,z - 1)/\lVert z\rVert^2 > 0$; negative $2\times 2$ minor refutes PSD |

## Repository Layout

- [`lean/Mathematics212.lean`](lean/Mathematics212.lean) — Root module (49 submodules).
- [`lean/Mathematics212/MainTheorems.lean`](lean/Mathematics212/MainTheorems.lean) — 44 headline aliases with 44 `#print axioms` checks.
- [`lean/Mathematics212/TargetStatements.lean`](lean/Mathematics212/TargetStatements.lean) — Self-contained signatures and explicit examples.
- [`rocq/`](rocq/) — Separate Rocq `9.0` finite rational signed-square envelope (`rocqchk`).
- [`blueprint/src/content.tex`](blueprint/src/content.tex) — Manuscript & LaTeX blueprint ([PDF](blueprint/src/print.pdf)).
- [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md) — Module inventory, namespace coverage, and `v2.0` separation plan.
- [`CITATION.cff`](CITATION.cff) — Machine-readable citation metadata.
- [`tests/`](tests/) — Mathematical probes and structural/integrity guards.

## Verification

```bash
python3 -m unittest discover -s tests -p "test_*.py" -v
```

```bash
cd lean
lake exe cache get
lake build Mathematics212
lake env leanchecker Mathematics212
```

```bash
python3 rocq/verify_rocq.py   # requires Docker image rocq/rocq-prover:9.0
```

## Author, Provenance & AI Disclosure

**Author:** Vinícius Marques Pimenta (`Apache-2.0`, see [`LICENSE`](LICENSE) and [`CITATION.cff`](CITATION.cff)).

AI tools assisted with portions of the Lean 4 and Rocq 9.0 formalizations, tests, and exposition. Lean checks the formal declarations (`lake build`, `leanchecker`), Rocq checks the finite rational envelope (`rocqchk`), and Python checks the integrity guards and numerical probes. Mechanical verification does not certify prose-to-statement correspondence or replace independent mathematical peer review.
