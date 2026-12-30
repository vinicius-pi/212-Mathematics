import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic

/-!
# Markov Endpoint Inequalities, Algebraic Factors, and Factorial Normalization

Consolidates the foundational Markov endpoint layer:
1. Algebraic Markov product envelopes `∏_{j < s} (m² - j²) ≤ m^(2s)` and degree endpoints
   (`s > m`, `s = m`).
2. Odd-denominator `markovOddDenom s = (2s - 1)!!` and exact factorial identities
   `(2s)! = 2^s s! (2s - 1)!!`, together with the reciprocal-interval scaling
   `(2Lm)^s m^(2s) / ((2s - 1)!! s!) = (4L)^s m^(3s) / (2s)!`.
3. Two-sided analytic Chebyshev–Markov endpoint/exterior derivative bounds on `[1, ∞)`
   via Mathlib's `Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one`.
-/

namespace Mathematics212

open Polynomial

section AlgebraicFactors

/-- The exact Markov product is bounded by the coarse power `m^(2s)`.
The empty-product case `s = 0` is included. -/
theorem markov_product_le_degree_power (m s : ℕ) (hs : s ≤ m) :
    (∏ j ∈ Finset.range s,
      ((m : ℝ) ^ 2 - (j : ℝ) ^ 2)) ≤ (m : ℝ) ^ (2 * s) := by
  have hfactor (j : ℕ) (hj : j ∈ Finset.range s) :
      0 ≤ (m : ℝ) ^ 2 - (j : ℝ) ^ 2 := by
    have hjs : j < s := Finset.mem_range.mp hj
    have hjm : (j : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (le_trans (Nat.le_of_lt hjs) hs)
    have hprod : 0 ≤ ((m : ℝ) - (j : ℝ)) * ((m : ℝ) + (j : ℝ)) :=
      mul_nonneg (sub_nonneg.mpr hjm) (by positivity)
    nlinarith
  calc
    (∏ j ∈ Finset.range s, ((m : ℝ) ^ 2 - (j : ℝ) ^ 2))
      ≤ ∏ _j ∈ Finset.range s, (m : ℝ) ^ 2 := by
        apply Finset.prod_le_prod₀
        · intro j hj
          exact hfactor j hj
        · intro j _
          nlinarith [sq_nonneg (j : ℝ)]
    _ = ((m : ℝ) ^ 2) ^ s := by simp
    _ = (m : ℝ) ^ (2 * s) := by rw [pow_mul]

/-- Above the degree (`m < s`), the `s`-th iterated derivative vanishes identically. -/
theorem markov_derivative_zero_above_degree
    (P : Polynomial ℝ) (m s : ℕ)
    (hdegree : P.natDegree ≤ m) (hsm : m < s) :
    (Polynomial.derivative^[s]) P = 0 := by
  exact Polynomial.iterate_derivative_eq_zero
    (lt_of_le_of_lt hdegree hsm)

/-- At the highest allowed derivative order `s = m`, the derivative is constant. -/
theorem markov_top_derivative_constant
    (P : Polynomial ℝ) (m : ℕ) (hdegree : P.natDegree ≤ m) :
    (Polynomial.derivative^[m]) P =
      Polynomial.C (((Polynomial.derivative^[m]) P).coeff 0) := by
  have hnat :
      ((Polynomial.derivative^[m]) P).natDegree ≤ P.natDegree - m :=
    Polynomial.natDegree_iterate_derivative P m
  have hzero : ((Polynomial.derivative^[m]) P).natDegree = 0 := by
    omega
  exact Polynomial.eq_C_of_natDegree_eq_zero hzero

/-- Pointwise vanishing of the `s`-th derivative above the degree. -/
theorem markov_derivative_eval_zero_above_degree
    (P : Polynomial ℝ) (m s : ℕ)
    (hdegree : P.natDegree ≤ m) (hsm : m < s) (x : ℝ) :
    ((Polynomial.derivative^[s]) P).eval x = 0 := by
  rw [markov_derivative_zero_above_degree P m s hdegree hsm]
  simp

end AlgebraicFactors

section FactorialNormalization

/-- The odd product `(2s - 1)!!`, defined also at `s = 0`. -/
def markovOddDenom (s : ℕ) : ℝ :=
  ∏ j ∈ Finset.range s, (2 * (j : ℝ) + 1)

theorem markovOddDenom_pos (s : ℕ) : 0 < markovOddDenom s := by
  unfold markovOddDenom
  apply Finset.prod_pos
  intro j _
  positivity

/-- Exact factorial normalization `(2s)! = 2^s * s! * (2s - 1)!!`, including `s = 0`. -/
theorem markov_odd_factorial_identity (s : ℕ) :
    (Nat.factorial (2 * s) : ℝ) =
      (2 : ℝ) ^ s * (Nat.factorial s : ℝ) * markovOddDenom s := by
  induction s with
  | zero =>
      norm_num [markovOddDenom]
  | succ s ih =>
      have hfact :
          (Nat.factorial (2 * (s + 1)) : ℝ) =
            (2 * (s : ℝ) + 2) * (2 * (s : ℝ) + 1) *
              (Nat.factorial (2 * s) : ℝ) := by
        have h1 : 2 * (s + 1) = (2 * s + 1) + 1 := by omega
        have h2 : 2 * s + 1 = (2 * s) + 1 := by omega
        rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ]
        push_cast
        ring
      have hsfact :
          (Nat.factorial (s + 1) : ℝ) =
            ((s : ℝ) + 1) * (Nat.factorial s : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hodd :
          markovOddDenom (s + 1) =
            markovOddDenom s * (2 * (s : ℝ) + 1) := by
        simp [markovOddDenom, Finset.prod_range_succ]
      rw [hfact, hsfact, hodd, pow_succ, ih]
      ring

/-- The exact Markov coefficient is at most its coarse degree-power version. -/
theorem markov_normalized_product_le_degree_power
    (m s : ℕ) (hs : s ≤ m) :
    (∏ j ∈ Finset.range s, ((m : ℝ) ^ 2 - (j : ℝ) ^ 2)) /
        markovOddDenom s ≤
      (m : ℝ) ^ (2 * s) / markovOddDenom s := by
  have hden : 0 < markovOddDenom s := markovOddDenom_pos s
  apply (div_le_div_iff₀ hden hden).2
  simpa [mul_comm, mul_left_comm, mul_assoc] using
    (mul_le_mul_of_nonneg_right
      (markov_product_le_degree_power m s hs) (le_of_lt hden))

/-- The rescaled algebraic Markov coefficient for interval length `1 / (L * m)`. -/
theorem markov_scaled_coefficient_le
    (m s L : ℕ) (hs : s ≤ m) :
    ((∏ j ∈ Finset.range s, ((m : ℝ) ^ 2 - (j : ℝ) ^ 2)) /
        markovOddDenom s) * (2 * (L : ℝ) * (m : ℝ)) ^ s ≤
      ((m : ℝ) ^ (2 * s) / markovOddDenom s) *
        (2 * (L : ℝ) * (m : ℝ)) ^ s := by
  exact mul_le_mul_of_nonneg_right
    (markov_normalized_product_le_degree_power m s hs) (by positivity)

/-- Cross-multiplied form of the exact reciprocal-sampling factorial bound at scale `N = 2 m²`:
`[∏_{j < s} (m² - j²) / D_s] * (4 m²)^s / s! ≤ 8^s m^(4s) / (2s)!`. -/
theorem markov_sampling_factorial_cross_bound
    (m s : ℕ) (hs : s ≤ m) :
    (∏ j ∈ Finset.range s, ((m : ℝ) ^ 2 - (j : ℝ) ^ 2)) *
        (4 * (m : ℝ) ^ 2) ^ s * (Nat.factorial (2 * s) : ℝ) ≤
      (8 : ℝ) ^ s * (m : ℝ) ^ (4 * s) *
        ((Nat.factorial s : ℝ) * markovOddDenom s) := by
  have hbase := markov_product_le_degree_power m s hs
  have hscale : 0 ≤ (4 * (m : ℝ) ^ 2) ^ s * (Nat.factorial (2 * s) : ℝ) := by
    positivity
  have hsq : ((m : ℝ) ^ 2) ^ s = (m : ℝ) ^ (2 * s) := by
    rw [pow_mul]
  have hpow : (m : ℝ) ^ (4 * s) =
      (m : ℝ) ^ (2 * s) * (m : ℝ) ^ (2 * s) := by
    rw [show 4 * s = 2 * s + 2 * s by omega, pow_add]
  have h8 : (8 : ℝ) ^ s = (4 : ℝ) ^ s * (2 : ℝ) ^ s := by
    rw [show (8 : ℝ) = 4 * 2 by norm_num, mul_pow]
  have hident :
      (m : ℝ) ^ (2 * s) *
        ((4 * (m : ℝ) ^ 2) ^ s * (Nat.factorial (2 * s) : ℝ)) =
      (8 : ℝ) ^ s * (m : ℝ) ^ (4 * s) *
        ((Nat.factorial s : ℝ) * markovOddDenom s) := by
    rw [markov_odd_factorial_identity, mul_pow, hsq, hpow, h8]
    ring
  calc
    (∏ j ∈ Finset.range s, ((m : ℝ) ^ 2 - (j : ℝ) ^ 2)) *
        (4 * (m : ℝ) ^ 2) ^ s * (Nat.factorial (2 * s) : ℝ)
      = (∏ j ∈ Finset.range s, ((m : ℝ) ^ 2 - (j : ℝ) ^ 2)) *
          ((4 * (m : ℝ) ^ 2) ^ s * (Nat.factorial (2 * s) : ℝ)) := by ring
    _ ≤ (m : ℝ) ^ (2 * s) *
          ((4 * (m : ℝ) ^ 2) ^ s * (Nat.factorial (2 * s) : ℝ)) :=
        mul_le_mul_of_nonneg_right hbase hscale
    _ = _ := hident

/-- On a reciprocal interval of length `1 / (L * m)`, the coarse Markov
numerator contributes `m^(2s)`, while affine rescaling contributes `(2 L m)^s`.
Their product is `(2 L)^s m^(3s)`. -/
theorem markov_remez_cubic_scale (L : ℝ) (m s : ℕ) :
    (m : ℝ) ^ (2 * s) * (2 * L * (m : ℝ)) ^ s =
      (2 * L) ^ s * (m : ℝ) ^ (3 * s) := by
  have hexp : 3 * s = 2 * s + s := by omega
  rw [show (2 * L * (m : ℝ)) ^ s =
      (2 * L) ^ s * (m : ℝ) ^ s by rw [mul_pow]]
  rw [hexp, pow_add]
  ring

/-- Cross-multiplied factorial bound at the Remez sampling scale `1 / (L * m)`:
for nonnegative `L` and `s ≤ m`, equivalent to
`[∏_{j < s} (m² - j²) / D_s] * (2 L m)^s / s! ≤ (4 L)^s m^(3s) / (2s)!`. -/
theorem markov_remez_factorial_cross_bound
    (L : ℝ) (hL : 0 ≤ L) (m s : ℕ) (hs : s ≤ m) :
    (∏ j ∈ Finset.range s, ((m : ℝ) ^ 2 - (j : ℝ) ^ 2)) *
        (2 * L * (m : ℝ)) ^ s * (Nat.factorial (2 * s) : ℝ) ≤
      (4 * L) ^ s * (m : ℝ) ^ (3 * s) *
        ((Nat.factorial s : ℝ) * markovOddDenom s) := by
  have hbase := markov_product_le_degree_power m s hs
  have hnonneg : 0 ≤ 2 * L * (m : ℝ) := by positivity
  have hscale : 0 ≤ (2 * L * (m : ℝ)) ^ s *
      (Nat.factorial (2 * s) : ℝ) :=
    mul_nonneg (pow_nonneg hnonneg s) (by positivity)
  have h4 : (4 * L) ^ s = (2 * L) ^ s * (2 : ℝ) ^ s := by
    have heq : (4 : ℝ) * L = (2 * L) * 2 := by ring
    rw [heq, mul_pow]
  calc
    (∏ j ∈ Finset.range s, ((m : ℝ) ^ 2 - (j : ℝ) ^ 2)) *
        (2 * L * (m : ℝ)) ^ s * (Nat.factorial (2 * s) : ℝ)
      = (∏ j ∈ Finset.range s, ((m : ℝ) ^ 2 - (j : ℝ) ^ 2)) *
          ((2 * L * (m : ℝ)) ^ s * (Nat.factorial (2 * s) : ℝ)) := by ring
    _ ≤ (m : ℝ) ^ (2 * s) *
          ((2 * L * (m : ℝ)) ^ s * (Nat.factorial (2 * s) : ℝ)) :=
        mul_le_mul_of_nonneg_right hbase hscale
    _ = (4 * L) ^ s * (m : ℝ) ^ (3 * s) *
          ((Nat.factorial s : ℝ) * markovOddDenom s) := by
      rw [markov_odd_factorial_identity]
      calc
        _ = ((m : ℝ) ^ (2 * s) * (2 * L * (m : ℝ)) ^ s) *
              ((2 : ℝ) ^ s * ((Nat.factorial s : ℝ) * markovOddDenom s)) := by ring
        _ = ((2 * L) ^ s * (m : ℝ) ^ (3 * s)) *
              ((2 : ℝ) ^ s * ((Nat.factorial s : ℝ) * markovOddDenom s)) := by
          rw [markov_remez_cubic_scale]
        _ = _ := by rw [h4]; ring

/-- Divided factorial normalization at the Remez scale `1 / (L * m)`:
`[∏_{j < s} (m² - j²) / D_s] * (2 L m)^s / s! ≤ (4 L)^s m^(3s) / (2s)!`. -/
theorem markov_remez_factorial_bound
    (L : ℝ) (hL : 0 ≤ L) (m s : ℕ) (hs : s ≤ m) :
    (((∏ j ∈ Finset.range s, ((m : ℝ) ^ 2 - (j : ℝ) ^ 2)) /
        markovOddDenom s) * (2 * L * (m : ℝ)) ^ s) /
        (Nat.factorial s : ℝ) ≤
      ((4 * L) ^ s * (m : ℝ) ^ (3 * s)) /
        (Nat.factorial (2 * s) : ℝ) := by
  have hodd : 0 < markovOddDenom s := markovOddDenom_pos s
  have hfact : (0 : ℝ) < (Nat.factorial s : ℝ) := by
    exact_mod_cast Nat.factorial_pos s
  have hfact2 : (0 : ℝ) < (Nat.factorial (2 * s) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (2 * s)
  have hcross := markov_remez_factorial_cross_bound L hL m s hs
  calc
    (((∏ j ∈ Finset.range s, ((m : ℝ) ^ 2 - (j : ℝ) ^ 2)) /
        markovOddDenom s) * (2 * L * (m : ℝ)) ^ s) /
        (Nat.factorial s : ℝ)
      = ((∏ j ∈ Finset.range s, ((m : ℝ) ^ 2 - (j : ℝ) ^ 2)) *
          (2 * L * (m : ℝ)) ^ s) /
            (markovOddDenom s * (Nat.factorial s : ℝ)) := by
        rw [div_mul_eq_mul_div, div_div]
    _ ≤ ((4 * L) ^ s * (m : ℝ) ^ (3 * s)) /
          (Nat.factorial (2 * s) : ℝ) := by
        apply (div_le_div_iff₀ (mul_pos hodd hfact) hfact2).2
        simpa [mul_comm, mul_left_comm, mul_assoc] using hcross

/-- Pointwise transfer from an exact Markov derivative estimate to the
degree-power normalized bound. -/
theorem markov_pointwise_from_exact_bound
    (P : Polynomial ℝ) (m s L : ℕ) (hs : s ≤ m)
    (B x : ℝ) (hB : 0 ≤ B)
    (hsharp :
      |((Polynomial.derivative^[s]) P).eval x| ≤
        (((∏ j ∈ Finset.range s, ((m : ℝ) ^ 2 - (j : ℝ) ^ 2)) /
          markovOddDenom s) * (2 * (L : ℝ) * (m : ℝ)) ^ s) * B) :
    |((Polynomial.derivative^[s]) P).eval x| ≤
      (((m : ℝ) ^ (2 * s) / markovOddDenom s) *
        (2 * (L : ℝ) * (m : ℝ)) ^ s) * B := by
  calc
    _ ≤ (((∏ j ∈ Finset.range s, ((m : ℝ) ^ 2 - (j : ℝ) ^ 2)) /
            markovOddDenom s) * (2 * (L : ℝ) * (m : ℝ)) ^ s) * B := hsharp
    _ ≤ (((m : ℝ) ^ (2 * s) / markovOddDenom s) *
            (2 * (L : ℝ) * (m : ℝ)) ^ s) * B :=
        mul_le_mul_of_nonneg_right (markov_scaled_coefficient_le m s L hs) hB

/-- The odd and even double-factorial product equals `(2*s)!`,
including `s = 0` where `(2*s - 1)` is truncated subtraction in `ℕ`. -/
theorem markov_factorial_double_factorial (s : ℕ) :
    (2 * s).factorial =
      (2 * s - 1).doubleFactorial * (2 ^ s * s.factorial) := by
  cases s with
  | zero =>
      norm_num [Nat.doubleFactorial]
  | succ s =>
      have heq : 2 * (s + 1) - 1 + 1 = 2 * (s + 1) := by omega
      have h := Nat.factorial_eq_mul_doubleFactorial (2 * (s + 1) - 1)
      rw [heq, Nat.doubleFactorial_two_mul] at h
      simpa only [mul_comm] using h

/-- Exact reciprocal-interval constant identity for `I = [0, 1/(L*m)]`:
`(2*L*m)^s * m^(2*s) / ((2*s-1)!! * s!) = (4*L)^s * m^(3*s) / (2*s)!`,
valid for all `s : ℕ`. -/
theorem markov_factorial_scaling (L m : ℝ) (s : ℕ) :
    ((2 * L * m) ^ s * m ^ (2 * s)) /
      (((2 * s - 1).doubleFactorial : ℝ) * (s.factorial : ℝ)) =
    ((4 * L) ^ s * m ^ (3 * s)) / ((2 * s).factorial : ℝ) := by
  have hfactor : ((2 * s).factorial : ℝ) =
      ((2 * s - 1).doubleFactorial : ℝ) * ((2 : ℝ) ^ s * (s.factorial : ℝ)) := by
    exact_mod_cast markov_factorial_double_factorial s
  have hscale : (2 * L * m) ^ s * m ^ (2 * s) * (2 : ℝ) ^ s =
      (4 * L) ^ s * m ^ (3 * s) := by
    calc
      (2 * L * m) ^ s * m ^ (2 * s) * (2 : ℝ) ^ s =
        ((2 * L) ^ s * m ^ s) * (m ^ s * m ^ s) * (2 : ℝ) ^ s := by
          rw [mul_pow, show 2 * s = s + s by omega, pow_add]
      _ = ((2 * L) ^ s * (2 : ℝ) ^ s) * (m ^ s * m ^ s * m ^ s) := by ring
      _ = (4 * L) ^ s * m ^ (3 * s) := by
        rw [← mul_pow]
        have hfour : (2 * L) * 2 = 4 * L := by ring
        rw [hfour, show 3 * s = s + s + s by omega, pow_add, pow_add]
  have hpodd : (0 : ℝ) < ((2 * s - 1).doubleFactorial : ℝ) := by
    exact_mod_cast Nat.doubleFactorial_pos (2 * s - 1)
  have hps : (0 : ℝ) < (s.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos s
  have hp2s : (0 : ℝ) < ((2 * s).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (2 * s)
  apply (div_eq_div_iff (mul_ne_zero hpodd.ne' hps.ne') hp2s.ne').2
  calc
    ((2 * L * m) ^ s * m ^ (2 * s)) * ((2 * s).factorial : ℝ) =
      ((2 * L * m) ^ s * m ^ (2 * s) * (2 : ℝ) ^ s) *
        (((2 * s - 1).doubleFactorial : ℝ) * (s.factorial : ℝ)) := by
          rw [hfactor]
          ring
    _ = ((4 * L) ^ s * m ^ (3 * s)) *
        (((2 * s - 1).doubleFactorial : ℝ) * (s.factorial : ℝ)) := by rw [hscale]

/-- Converts a double-factorial derivative bound into the `(2*s)!`-normalized form. -/
theorem markov_factored_bound_transfer
    (D M L m : ℝ) (s : ℕ)
    (hclassical :
      D ≤ M * (((2 * L * m) ^ s * m ^ (2 * s)) /
        (((2 * s - 1).doubleFactorial : ℝ) * (s.factorial : ℝ)))) :
    D ≤ M * (((4 * L) ^ s * m ^ (3 * s)) / ((2 * s).factorial : ℝ)) := by
  simpa only [markov_factorial_scaling] using hclassical

end FactorialNormalization

section ChebyshevEndpoint

/-- The sharp Chebyshev derivative envelope to the right of `[-1, 1]`. -/
theorem markov_chebyshev_derivative_upper_outside
    (P : Polynomial ℝ) (m s : ℕ) (x : ℝ) (hx : 1 ≤ x)
    (hdeg : P.degree ≤ m)
    (hbounded : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |P.eval t| ≤ 1) :
    ((Polynomial.derivative^[s]) P).eval x ≤
      ((Polynomial.derivative^[s]) (Polynomial.Chebyshev.T ℝ m)).eval x := by
  exact Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
    (n := m) (P := P) (k := s) (x := x) hx hdeg hbounded

/-- Two-sided absolute derivative bound on the entire right ray `[1, ∞)`, including
the endpoint `x = 1`. -/
theorem markov_chebyshev_derivative_abs_outside
    (P : Polynomial ℝ) (m s : ℕ) (x : ℝ) (hx : 1 ≤ x)
    (hdeg : P.degree ≤ m)
    (hbounded : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |P.eval t| ≤ 1) :
    |((Polynomial.derivative^[s]) P).eval x| ≤
      ((Polynomial.derivative^[s]) (Polynomial.Chebyshev.T ℝ m)).eval x := by
  have hright :=
    markov_chebyshev_derivative_upper_outside P m s x hx hdeg hbounded
  have hnegdeg : (-P).degree ≤ m := by
    simpa only [Polynomial.degree_neg] using hdeg
  have hnegbounded : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |(-P).eval t| ≤ 1 := by
    intro t ht
    simpa only [Polynomial.eval_neg, abs_neg] using hbounded t ht
  have hleft :=
    markov_chebyshev_derivative_upper_outside (-P) m s x hx hnegdeg hnegbounded
  have hleft' :
      -((Polynomial.derivative^[s]) P).eval x ≤
        ((Polynomial.derivative^[s]) (Polynomial.Chebyshev.T ℝ m)).eval x := by
    simpa only [Polynomial.iterate_derivative_neg, Polynomial.eval_neg] using hleft
  exact abs_le.mpr ⟨by linarith, hright⟩

/-- Higher derivative of a bounded real polynomial at the right endpoint `x = 1`
never exceeds the corresponding Chebyshev endpoint derivative. -/
theorem markov_chebyshev_derivative_abs_at_one
    (P : Polynomial ℝ) (m s : ℕ)
    (hdeg : P.degree ≤ m)
    (hbounded : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |P.eval t| ≤ 1) :
    |((Polynomial.derivative^[s]) P).eval 1| ≤
      ((Polynomial.derivative^[s]) (Polynomial.Chebyshev.T ℝ m)).eval 1 := by
  exact markov_chebyshev_derivative_abs_outside P m s 1 (by norm_num) hdeg hbounded

end ChebyshevEndpoint

end Mathematics212
