# Sharp Radius Loss Under Triangular Finite Reciprocal Sampling

**Status:** Written proof only (**not Lean-certified**). Extracted from the companion archive (`research/triangular-sample-transfer`, commit `258f9a10`). No claim of historical novelty is made for the classical extrapolation formula itself.

## Problem Statement

For each degree `m ≥ 1`, let `P_m ∈ ℂ[t]` satisfy:

- `deg P_m ≤ m`,
- `P_m(1) = 0`, and
- `|P_m(1/j)| ≤ C R^(-m)` for the **triangular** set of finite ranks `1 ≤ j ≤ m + 1`, with constants `C, R > 0`.

Contrast this with the all-rank hypothesis of `Mathematics212.polynomial_reciprocal_gevrey_expansion`, which assumes `|P_m(1/k)| ≤ C R^(-m)` for **every** positive integer `k ≥ 1`.

For each fixed real `d ≥ 0`, define `B_m(d)` to be the largest possible supremum norm of `P_m(t)` on the shrinking disk `|t| ≤ d / m` under the normalized bound `C R^(-m) = 1`.

## Proposition (Written Proof; Not Lean-Certified)

Let `w > 0` be the unique positive solution of `w exp(w) = exp(-1)` (so `w ≈ 0.2784645427610738`, `1/w ≈ 3.591121476668622`). Then for every fixed real `d ≥ 0`,

$$\lim_{m \to \infty} B_m(d)^{1/m} = \frac{1}{w} \exp\!\left(\int_0^1 \log(1 + d x)\, dx\right).$$

In particular, the center series `∑_{m ≥ 1} P_m(0) u^m` has radius of convergence at least `R w`, and this constant is sharp. (For example, at `R = 53/100`, `R w ≈ 0.147586`.) When **every** positive rank `k ≥ 1` is bounded instead, continuity at `t = 0` immediately gives radius at least `R`; the factor `w` measures the exact worst-case radius loss caused by keeping only the first `m + 1` samples per row.

## Proof Outline

The Lagrange cardinal polynomial at `t = 1/j` on the nodes `{1, 1/2, ..., 1/(m+1)}` is

$$L_j(t) = (-1)^{m+1-j} \frac{j^m}{(j-1)!\,(m+1-j)!} \prod_{\substack{1 \le h \le m+1 \\ h \ne j}} (1 - h t).$$

1. **Exact extremizer.** By the triangle inequality, each factor satisfies `|1 - h t| ≤ 1 + h d / m` on `|t| ≤ d / m`, with simultaneous equality at `t = -d / m`. Choosing alternating sample signs on `j ≥ 2` and zero at `j = 1` attains equality, giving `B_m(d) = ∑_{j=2}^{m+1} |L_j(-d/m)|`.
2. **Center limit (`d = 0`).** Setting `i = j - 1` and `x = i / m`, the `j`-th summand is `C(m, i) (i + 1)^m / m!`. On compact subsets of `(0, 1]`, Stirling's formula gives uniform convergence of `(1/m) log` of this summand to
   $$f(x) = 1 + \log x - x \log x - (1 - x) \log(1 - x)$$
   (with `0 log 0 = 0`), while `i ≤ ε m` is bounded by `2 e (ε + 1/m)` via `m! ≥ (m/e)^m`. Since `f''(x) = -x^(-2) - x^(-1) - (1-x)^(-1) < 0`, `f` has a unique maximum solving `1/x + log((1-x)/x) = 0`. Putting `w = (1-x)/x` yields `w e^w = e^(-1)` and `f(x) = -log w`. Since there are `m` terms, `B_m(0)^(1/m) → 1/w`.
3. **Shrinking disk (`d > 0`).** Each summand acquires the factor `∏_{h=1}^{m+1} (1 + h d / m) / (1 + j d / m)`. The omitted factor lies in `[1, 1 + 2d]`, and the normalized logarithm of the full product converges to `∫_0^1 log(1 + d x) dx` by Riemann sums.
4. **Sharpness.** Choosing the extremizer independently in each degree and scaling by `C R^(-m)` gives radius exactly `R w` by the root test (with no claim on the boundary `|u| = R w`).

## Moving-Node Sharpness Remark

Taking `n = m + 1` and letting `j_m` be the integer nearest `n / (1 + w)`, set `P_m = C R^(-m) L_{j_m}` (and `0` for the finitely many `m` with `j_m = 1`). Then `|L_{j_m}(0)|^(1/m) → 1/w`, yet for every **fixed** rank `j`, eventually `j_m > j` and therefore `P_m(1/j) = 0`. Hence every fixed-rank generating series is a polynomial, while the center series has radius exactly `R w`. Checking fixed ranks deeper is therefore no substitute for a bound uniform in rank.

## Classical Context & Prior Art

Reciprocal-grid extrapolation and exponential blow-up of finite-sample polynomial interpolation are classical:

- J. Wimp, *Sequence Transformations and Their Applications*, Academic Press (1981), and H. E. Salzer's extrapolation formulas (see also J. Abate, G. L. Choudhury, D. M. Lucantoni, and W. Whitt, *Asymptotic Analysis of Tail Probabilities Based on the Computation of Moments*, Ann. Appl. Probab. 5(4) (1995), 983–1007, eqs. (1.13)–(1.14), Wimp–Salzer extrapolation).
- R. B. Platte, L. N. Trefethen, and A. B. J. Kuijlaars, *Impossibility of fast stable approximation of analytic functions from equispaced samples*, SIAM Rev. 53 (2011), 308–318.
- B. Adcock, R. B. Platte, and A. Shadrin, *Optimal sampling rates for approximating analytic functions from pointwise samples*, IMA J. Numer. Anal. 39 (2019), 1360–1390.

The contribution of this note is the explicit shrinking-disk extremizer and the comparison between triangular and all-rank sampling contracts on `{1/n}`.
