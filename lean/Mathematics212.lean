-- Remez & Chebyshev
import Mathematics212.Remez.ChebyshevEnvelope
import Mathematics212.Remez.Inequality

-- Markov Inequalities
import Mathematics212.Markov.Endpoint
import Mathematics212.Markov.AffineTransport
import Mathematics212.Markov.Interior
import Mathematics212.Markov.HigherInterior

-- Discrete Grids & Sharpness
import Mathematics212.Grid.AntitoneGapRemez
import Mathematics212.Grid.Sharpness

-- Gevrey Expansions & Small-Disk Algebra
import Mathematics212.Gevrey.Moments
import Mathematics212.Gevrey.CoefficientProfile
import Mathematics212.Gevrey.ReciprocalExpansion
import Mathematics212.Gevrey.FractionalExpansion
import Mathematics212.Gevrey.SmallDiskNewton

-- Graded Newton Basis
import Mathematics212.NewtonBasis.GradedAlgebra

-- Triangular Sharpness
import Mathematics212.Triangular.LagrangeExtremizer
import Mathematics212.Triangular.LambertSharpness

/-!
  Root module for `Mathematics212`: polynomial extremal inequalities,
  Gevrey expansions on reciprocal and fractional grids, graded Newton
  algebras, and triangular sampling sharpness.

  Organized into 16 cohesive modules across 6 domain directories:
  - `Remez/`: Chebyshev exponential envelopes, outer-measure Remez inequality
    (Bojanov's interpolation proof), exterior growth, exact sharpness, and
    combined Remez–Markov interior derivative bounds.
  - `Markov/`: V. A. Markov endpoint bounds & factorial normalization, affine
    interval transport, Bernstein (van der Corput–Schaake) & A. A. Markov (1890)
    interior bounds, and V. A. Markov (1892) / Duffin–Schaeffer (1941) sharp
    higher-order interior derivative inequalities.
  - `Grid/`: Unified antitone-gap Rolle counting measure bounds with `{1/n}` and
    `{n^{-α}}` specializations, plus discrete-grid derivative and Gevrey-`α`
    sharpness witnesses.
  - `Gevrey/`: Combinatorial factorial moments and cubic geometric majorants,
    open-disk coefficient profile holomorphy, explicit Gevrey-1 reciprocal expansions
    (real, zero-indexed, lossless complex, and explicit `3250 / δ^5` rate),
    real-polynomial fractional-grid Gevrey-`α` expansions for all `α > 0`, and elementary
    small-disk Newton-series expansions (`2My/(1-y)` and unconstrained).
  - `NewtonBasis/`: Reciprocal Newton basis forward-difference expansion and
    `exp (1/4)`-submultiplicative graded Newton algebra norm.
  - `Triangular/`: Triangular-array Lagrange interpolation extremizers and
    Lambert-`W` exponential radius-loss sharpness (`w e^w = e^{-1}`, full and
    moving-node witnesses).
-/
