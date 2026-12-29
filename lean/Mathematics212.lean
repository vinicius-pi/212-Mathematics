-- Remez & Chebyshev
import Mathematics212.RemezNormalization
import Mathematics212.ChebyshevExponentialEnvelope
import Mathematics212.RemezInequality

-- Markov Inequalities
import Mathematics212.MarkovAlgebraicFactors
import Mathematics212.MarkovFactorialNormalization
import Mathematics212.MarkovAffineTransport
import Mathematics212.MarkovChebyshevEndpoint
import Mathematics212.MarkovChebyshevGeneral
import Mathematics212.MarkovInterior

-- Discrete Grids & Sharpness
import Mathematics212.ReciprocalGap
import Mathematics212.ReciprocalGapOrder
import Mathematics212.ReciprocalMeasure
import Mathematics212.OccupiedGap
import Mathematics212.ReciprocalGapSum
import Mathematics212.PolynomialReciprocalMeasure
import Mathematics212.ReciprocalSharpnessWitness
import Mathematics212.FractionalGridBounds
import Mathematics212.AntitoneGapRemez

-- Gevrey Expansions
import Mathematics212.GevreyMomentFactorial
import Mathematics212.ReciprocalGevreyMajorant
import Mathematics212.ReciprocalCoefficientProfile
import Mathematics212.ReciprocalTaylorRemainder
import Mathematics212.ReciprocalRemainderSeries
import Mathematics212.ReciprocalGevreyExpansion
import Mathematics212.FractionalGevreyExpansion
import Mathematics212.GevreySharpness

-- Graded Newton & Small-Disk Algebra
import Mathematics212.GradedNewtonAlgebra
import Mathematics212.SmallDiskNewton

-- Triangular Sharpness
import Mathematics212.TriangularLagrange
import Mathematics212.TriangularLambertSharpness

/-!
  Root module for `Mathematics212`: polynomial extremal inequalities,
  Gevrey expansions on reciprocal and fractional grids, graded Newton
  algebras, and triangular sampling sharpness.

  - Measurable and outer-measure Remez inequality (via Bojanov's interpolation proof),
    exterior growth, and Chebyshev exponential envelopes.
  - Bernstein (van der Corput–Schaake form), A. A. Markov (1889) interior,
    and V. A. Markov endpoint derivative inequalities with affine interval transport.
  - Reciprocal-, fractional-, and general antitone-gap Rolle counting measure bounds
    and discrete-grid sharpness witnesses.
  - Reciprocal-grid Gevrey-1 and fractional-grid Gevrey-α coefficient profile
    holomorphy, remainder estimates, and exact Gevrey-α sharpness.
  - Graded Newton algebra submultiplicativity and small-disk Newton-series
    holomorphy and convergence.
  - Triangular-array Lagrange interpolation and Lambert-W exponential sharpness.
-/
