# Quarantined Lean 4 Companions (`Mathematics212Legacy`)

> **Archived (`v1.0.x` monolith).** Retained for provenance with immutable git tags `v1.0.0` / `v1.0.1` and `aiXiv:2611.01893` (v1). Excluded from the active `v2.0` polynomial approximation and Gevrey expansion build and default CI. The 6 coprime Möbius convolution and harmonic-bound modules are superseded by [`vinicius-pi/moebius-energy-lean`](https://github.com/vinicius-pi/moebius-energy-lean) (`v0.1.0`, pure Mathlib4).

This standalone Lake package preserves the 24 analytic-number-theory and Mellin-multiplier companion modules that were mathematically independent of the polynomial extremal and Gevrey-expansion core.

## Module Disposition

### Superseded by `vinicius-pi/moebius-energy-lean` (`v0.1.0`) — 6 modules

| Legacy Module (`Mathematics212Legacy`) | Superseded By (`moebius-energy-lean`) |
| :--- | :--- |
| `MobiusHarmonicBound` | `Energy411.MobiusHarmonicBound` |
| `CoprimeMobiusFinite` | `Energy411.CoprimeMobiusFinite` |
| `ActualCoprimeConvolution` | `Energy411.ActualCoprimeConvolution` |
| `CoprimeKernelBounds` | `Energy411.CoprimeKernelBounds` |
| `CoprimeKernelSummability` | `Energy411.CoprimeKernelSummability` |
| `PublishedEnergyBridge` | `Energy411.ComplementEnergy` |

### Duplicated in the Lean Ecosystem — 1 module

- `VaughanIdentity` (independently formalized in `TauCetiProject/TauCeti`).

### Archived Analytic-NT & Mellin Companion Modules — 17 modules

- **Companion Part I remainder (5):** `CoprimeMobiusSigned`, `CoprimeFilterConvolution`, `DivisorMomentBridge`, `CoprimeEulerMoment`, `MobiusExponentialTail`.
- **Companion Part II (12):** `TentMultiplier`, `TentMellin`, `PrimePowerMellin`, `MellinZetaBridge`, `DensityCalibration`, `TentMoment`, `DensityMellin`, `FixedDensityMellin`, `TentOperatorObstruction`, `PowerKernelTransfer`, `StieltjesTailBridge`, `ParityAndPickObstructions`.

## Standalone Verification

```bash
cd legacy/companions && lake exe cache get && lake build && lake env leanchecker Mathematics212Legacy
```
