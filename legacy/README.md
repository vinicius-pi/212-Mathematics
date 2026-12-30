# Legacy Archive (`v1.0.x` Monolith)

> **Archived (`v1.0.x` monolith).** Retained for provenance with immutable git tags `v1.0.0` / `v1.0.1` and `aiXiv:2611.01893` (v1). Excluded from the active `v2.0` polynomial approximation and Gevrey expansion build and default CI. The 6 coprime Möbius convolution and harmonic-bound modules are superseded by [`vinicius-pi/moebius-energy-lean`](https://github.com/vinicius-pi/moebius-energy-lean) (`v0.1.0`, pure Mathlib4).

## Contents

- [`companions/`](companions/) — Standalone Lake package (`Mathematics212Legacy`, 24 Lean 4 modules from `v1.0.x` Companion Parts I & II: coprime Möbius convolutions, Euler products, Vaughan's identity, tent Mellin multipliers, Stieltjes tails, and parity/Pick obstructions).
- [`rocq/`](rocq/) — Standalone Rocq 9.0 finite rational signed-square envelope (`RationalEnvelope.v`, `RationalContract.v`, `verify_rocq.py`).
- [`blueprint-v1.0.0/`](blueprint-v1.0.0/) — Frozen LaTeX source snapshot (`content.tex`, `print.tex`, `web.tex`, `references.bib`) of the monolithic `v1.0.0`/`v1.0.1` blueprint (the compiled PDF is tracked in both Git tags at [v1.0.0](https://github.com/vinicius-pi/212-Mathematics/blob/v1.0.0/blueprint/src/print.pdf) and [v1.0.1](https://github.com/vinicius-pi/212-Mathematics/blob/v1.0.1/blueprint/src/print.pdf)).

## Provenance & Verification

To reproduce the exact historical monolithic repository, check out git tag `v1.0.0` or `v1.0.1`. Changes under `legacy/` are verified on demand via [`.github/workflows/verify-legacy.yml`](../.github/workflows/verify-legacy.yml).
