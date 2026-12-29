# Archived Rocq 9.0 Finite Rational Envelope

> **Archived (`v1.0.x` monolith).** Retained for provenance with immutable git tags `v1.0.0` / `v1.0.1` and `aiXiv:2611.01893` (v1). Excluded from the active `v2.0` polynomial approximation and Gevrey expansion build and default CI. The related coprime Möbius convolution and harmonic-bound Lean modules are superseded by [`vinicius-pi/moebius-energy-lean`](https://github.com/vinicius-pi/moebius-energy-lean) (`v0.1.0`, pure Mathlib4).

This directory preserves the standalone Rocq 9.0 rational signed-square envelope (`RationalEnvelope.v`, `RationalContract.v`) originally paired with `CoprimeMobiusSigned` in `v1.0.x`.

## Standalone Verification

```bash
python3 legacy/rocq/verify_rocq.py
```
