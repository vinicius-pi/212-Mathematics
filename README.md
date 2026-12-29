# 212-Mathematics

Lean 4 formalization and manuscript for reciprocal- and fractional-grid Gevrey expansions of polynomial families, together with the underlying Bernstein, Markov, and measurable Remez inequalities.

## Main Result

Let $\alpha > 0$ and $C, R > 0$, and let $P_m \in \mathbb{R}[X]$ ($m \ge 0$) satisfy $\deg P_m \le m$ and $|P_m(k^{-\alpha})| \le C R^{-m}$ for all $m \ge 0$ and $k \ge 1$. Set
$$q_n(u) = \sum_{m=0}^{\infty} P_m(n^{-\alpha})\, u^m, \qquad A_s(u) = \sum_{m=0}^{\infty} ([X^s]P_m)\, u^m.$$
Then every coefficient profile $A_s$ is holomorphic on $|u| < R$, and $q_n(u)$ admits a uniform Gevrey-$\alpha$ asymptotic expansion in $n^{-\alpha}$ on every closed subdisk $|u| \le r < R$. In the reciprocal case $\alpha = 1$, choosing $L \in \mathbb{N}_{>0}$ with $d := 1 - (r/R)e^{2/\sqrt{L}} > 0$ yields
$$\left|q_n(u) - \sum_{s=0}^{p-1} A_s(u)\, n^{-s}\right| \le \frac{7C}{6d}\left(\frac{54L}{d^3}\right)^p \frac{p!}{n^p} \qquad (n, p \ge 1,\ |u| \le r),$$
with matching Gevrey-$\alpha$ sharpness witnessed by $P_m(t) = R^{-m}\prod_{j=1}^m (1 - j^\alpha t)$.

## Contents

- **Paper:** [`paper/main.tex`](paper/main.tex) ([PDF](paper/main.pdf) · arXiv:`math.CA` pending · superseded v1: [`aiXiv:2611.01893`](https://aixiv.online/abs/2611.01893)).
- **Lean 4 library:** [`lean/`](lean/) (`leanprover/lean4:v4.34.0`, pinned Mathlib4; zero `sorry`, standard axioms only) and [interactive blueprint](https://vinicius-pi.github.io/212-Mathematics/blueprint/).
- **Applied companion:** V. M. Pimenta, *Reciprocal Gevrey-1 Asymptotics, Hybrid Majorants, and Newton Shift Structure for a Second-Difference Logarithmic Recurrence* ([`aiXiv:2611.02366`](https://aixiv.online/abs/2611.02366)).
- **Legacy archive:** [`legacy/`](legacy/) preserves the `v1.0.x` analytic-number-theory companions and Rocq envelope (excluded from the default build; coprime Möbius modules are superseded by [`vinicius-pi/moebius-energy-lean`](https://github.com/vinicius-pi/moebius-energy-lean)).

## Verification

```bash
cd lean && lake exe cache get && lake build && lake env leanchecker Mathematics212
python3 -m unittest discover -s tests -p "test_*.py" -v
```

## License & Provenance

Vinícius Marques Pimenta · Apache-2.0 ([`LICENSE`](LICENSE) · [`CITATION.cff`](CITATION.cff)).
AI tools assisted with Lean formalization, tests, and editing; formal proofs are checked by Lean and `leanchecker`, while mathematical exposition requires standard peer review.
