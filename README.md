# 212-Mathematics

Lean 4 formalization and manuscript for reciprocal- and fractional-grid Gevrey expansions of polynomial families, together with the underlying Bernstein, Markov, and measurable Remez inequalities.

## Main Result

Let $\alpha > 0$ and $C, R > 0$, and let $P_m \in \mathbb{R}[X]$ ($m \ge 0$) satisfy $\deg P_m \le m$ and $|P_m(k^{-\alpha})| \le C R^{-m}$ for all $m \ge 0$ and $k \ge 1$. Set
$$q_n(u) = \sum_{m=0}^{\infty} P_m(n^{-\alpha})\, u^m, \qquad A_s(u) = \sum_{m=0}^{\infty} ([X^s]P_m)\, u^m.$$
Then every coefficient profile $A_s$ is holomorphic on $|u| < R$, and $q_n(u)$ admits a uniform Gevrey-$\alpha$ asymptotic expansion in $n^{-\alpha}$ on every closed subdisk $|u| \le r < R$. Writing $\delta=1-r/R$, the optimal growth of the uniform base is $\delta^{-(2+\alpha)}$ as $r$ approaches $R$, even when the prefactor may depend arbitrarily on the radius. For $\alpha=1$ the paper gives
$$\left|q_n(u) - \sum_{s=0}^{p-1} A_s(u)\, n^{-s}\right| \le \frac{\sqrt{3}\,C}{\delta}\left(\frac{27}{2\delta^3}\right)^p \frac{p!}{n^p} \qquad (n,p\ge1,\ |u|\le r).$$
The power is sharp. The best leading constant remains open. At $r=0.9R$ the displayed base is 13,500.

**Verification scope.** The sharp boundary theorem is a paper proof. The formalized reciprocal estimate gives the sufficient base $3250/\delta^5$. For general $\alpha$, the witness for optimal order is $P_m(t) = R^{-m}\prod_{j=1}^m (1 - j^\alpha t)$.

Lean proves profile holomorphy and the remainder estimate for real polynomial families for all $\alpha>0$. Its fractional series start at $m=1$. The constant $P_0$ cancels from the remainder. The reciprocal estimates also cover complex coefficients. The [paper](paper/main.pdf) gives the general complex extension, the exclusion of smaller Gevrey orders from the coefficient lower bound, and the radius deduction from triangular growth. See the [blueprint](blueprint/src/print.pdf) for the exact hypotheses.

The derivative examples for $\alpha=1$ and $1/2$ realize known sharp orders from [Erdélyi, Kroó and Szabados, Example 2](https://people.tamu.edu/~terdelyi/papers-online/discrete_rev.pdf#page=6).

## Contents

- **Paper:** [`paper/main.tex`](paper/main.tex) ([`paper/main.pdf`](paper/main.pdf)).
- **Lean 4 library:** [`lean/`](lean/) (Lean 4.34 / Mathlib4, verified with `leanchecker`) and [interactive blueprint](https://vinicius-pi.github.io/212-Mathematics/blueprint/).
- **Legacy archive:** [`legacy/`](legacy/) preserves the `v1.0.x` monolithic draft, analytic-number-theory companions, and Rocq envelope (excluded from the default build; coprime Möbius modules are superseded by [`vinicius-pi/moebius-energy-lean`](https://github.com/vinicius-pi/moebius-energy-lean)).

## Verification

Run from the repository root. The cache download is only needed for a fresh checkout.

```bash
(cd lean && lake exe cache get && lake build Mathematics212 && lake env leanchecker Mathematics212)
python3 -B -m unittest discover -s tests -p "test_*.py" -v
python3 -B -m unittest discover -s legacy/tests -p "test_*.py" -v
```

After changing TeX or BibTeX sources, run `bash scripts/build_pdfs.sh` before the tests. The script runs pdfLaTeX and BibTeX until the references stabilize. The tests compare the source checksums embedded in both tracked PDFs.

[Site build](.github/workflows/blueprint-site.yml) · [Archived Lean and Rocq checks](.github/workflows/verify-legacy.yml)

## License & Provenance

Vinícius Marques Pimenta · Apache-2.0 ([`LICENSE`](LICENSE) · [`CITATION.cff`](CITATION.cff)).
OpenAI Codex assisted with the boundary proof, tests and editing. AI tools also assisted with portions of the Lean formalization.
