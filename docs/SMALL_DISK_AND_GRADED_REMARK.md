# Small-Disk All-Coordinate Bound, Graded Newton Norm, and Tightened Constant Remark

**Status:** Written proofs only (**not Lean-certified**). Extracted from companion research notes (`81d11378` `research/toda-referee/{SMALL_DISK,GRADED}.md` and `32a2f4e2` `research/independent-quasi/PROVA-RAIO-INTEIRO.md`).

These three self-contained observations apply to polynomial families satisfying the reciprocal-grid sampling contract of `Mathematics212.polynomial_reciprocal_gevrey_expansion`, without needing any external analytic hypothesis.

---

## 1. Elementary All-Coordinate Gevrey-1 Bound on a Small Disk

Let `C, R > 0`, and suppose real polynomials `P_m` (`m ≥ 1`) satisfy `deg P_m ≤ m`, `P_m(1) = 0`, and `|P_m(1/j)| ≤ C R^(-m)` for every integer `j ≥ 1`. Write

$$q_n(u) = 1 + \sum_{m \ge 1} P_m(1/n)\, u^m, \qquad F_s(u) = \sum_{m \ge 1} ([X^s] P_m)\, u^m.$$

**Proposition (written proof; not Lean-certified).** Put `v = r / R`, `M = 3 C / (1 - 2 v)`, and `θ = 12 v`. Whenever `θ exp(1/2) < 1` (so in particular `2 v < 1`), for all integers `n, p ≥ 1` and all `|u| ≤ r`:

$$\left|q_n(u) - 1 - \sum_{s=0}^{p-1} F_s(u)\, n^{-s}\right| \le \frac{3 M y}{1 - y} \left(\frac{4}{n}\right)^p p!, \qquad y = \theta e^{1/2}.$$

In particular, for `(C, R, r) = (9/20, 53/100, 1/40)`, we have `v = 5/106`, `M = 477/320`, `θ = 30/53`, `y < 50/53` (using `e^(1/2) ≤ 33/20 < 5/3`), and `3 M y / (1 - y) < 2385/32 < 75`, yielding

$$\left|q_n(u) - 1 - \sum_{s=0}^{p-1} F_s(u)\, n^{-s}\right| \le 75 \left(\frac{4}{n}\right)^p p!.$$

At `n = 64, p = 16`, this explicit bound is below `8.6 × 10^(-5)` (compared with `~2.45 × 10^23` from the general `L = 1` Remez–Markov bound on the same disk).

**Proof sketch.** Expand `P_m(t) = ∑_{k=1}^m a_{m,k} t^{m-k} e_k(t)` where `e_k(t) = ∏_{h=1}^k (1 - h t)`. Taking the `k`-th forward difference of `x^m P_m(1/x)` at `x = 1` yields `|a_{m,k}| ≤ (C 2^k / k!) ((k+1)/R)^m`. Defining `G_k(t, u) = e_k(t) ∑_{m ≥ k} a_{m,k} u^m t^{m-k}` on `|t| ≤ 1/k`, we have `|e_k(t)| ≤ 2^k` and `(k+1)^k / k! ≤ e^(k+1) < 3^(k+1)`, giving `|G_k| ≤ M θ^k`. Setting `g_{k,n} = 0` for `k ≥ n` and `g_{k,n} = G_k(1/n, u)` for `k < n` gives `q_n - 1 = ∑_k g_{k,n}` (empty sum at `n = 1`). Splitting at `k / n ≤ 1/2` vs `k / n > 1/2` bounds the `p`-term Taylor error of every coordinate `k` (including far indices `k ≥ n`) by `3 M θ^k (2 k / n)^p`. Summing with `k^p ≤ 2^p p! e^(k/2)` closes the estimate.

*Limitation:* This direct forward-difference proof fails when `v ≥ 1/2` or `θ e^(1/2) ≥ 1`; it does **not** cover the full disk `0 ≤ r < R`. For full-disk coverage, use the Lean-certified `Mathematics212.polynomial_reciprocal_gevrey_expansion`.

---

## 2. Graded Reciprocal Newton Basis Algebra (`e^{1/4}` Submultiplicativity)

Write `Φ_{m,a}(t) = t^{m-a} e_a(t)` (`1 ≤ a ≤ m`) as a basis of `V_m = {P ∈ ℝ[t] : deg P ≤ m, P(1) = 0}`, with weights `w(m, a) = a!(a+1)! / [m!(m+1)!]` and weighted `ℓ¹` norm `‖P‖_m = ∑_{a=1}^m |b_a| w(m, a)`.

**Proposition (written proof; not Lean-certified).** For all integers `i, j ≥ 1` and all `P ∈ V_i, Q ∈ V_j`,

$$\|P Q\|_{i+j} \le e^{1/4}\, \|P\|_i\, \|Q\|_j.$$

**Proof sketch.** Counting pairs of ordered injections into a finite set by the number `h` of common values gives the exact falling-factorial product law after reversal `t ↦ 1/t`:

$$\Phi_{i,a} \Phi_{j,b} = \sum_{h=0}^{\min(a,b)} \binom{a}{h}\binom{b}{h} h!\, \Phi_{i+j,\, a+b-h}.$$

Let `D_h = C(a, h) C(b, h) h! w(i+j, a+b-h)`. Then `D_0 ≤ w(i, a) w(j, b)` by monotonicity of `(a+b)!/(a!b!)` and `(a+b+1)!/[(a+1)!(b+1)!]` in each index (`a ≤ i`, `b ≤ j`). Moreover, by AM–GM `(a - h)(b - h) ≤ (a + b - 2h)^2 / 4`,

$$\frac{D_{h+1}}{D_h} = \frac{(a - h)(b - h)}{(h + 1)(a + b - h)(a + b - h + 1)} \le \frac{1}{4(h + 1)}$$

for all `0 ≤ h < min(a, b)`. Summing the exponential series gives `∑_h D_h ≤ e^(1/4) w(i, a) w(j, b)`.

*Evaluation caveat:* Pointwise evaluation at `t = 1/2` has norm `m!(m+1)!/2^(m+1)` on `V_m` (only `a = 1` survives), so this graded algebra norm alone does **not** transfer to uniform sampled bounds without additional cancellation.

---

## 3. Remark on the Constant `72 L / d^3` vs `32 L / d^3`

In the Lean-certified theorem `Mathematics212.polynomial_reciprocal_gevrey_expansion`, the base constant inside the `p`-th power is `72 L / d^3`, where `d = 1 - (r/R) exp(2/√L) > 0`. An earlier written derivation (`PROVA-RAIO-INTEIRO.md`, commit `32a2f4e2`, not Lean-certified) obtains the slightly tighter constant `32 L / d^3` with the same prefactor `3 C / d` by using `b = 16 / d^2 ≥ 16` and `∑_{s < p} b^s ≤ b^p / 15` together with `(2 k)^s m^(2s) / [(2s-1)!! s!] = (4 L)^s m^(3s) / (2s)!`, `(3s)!/(2s)! ≤ 8^s s!`, and `(p + 2s)!/(2s)! ≤ 2^(p+2s) p!`. Both constants share the same asymptotic dependence on `L` and `d`.
