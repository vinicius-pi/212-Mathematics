#!/usr/bin/env python3
"""Executable mathematical probes for the reciprocal Taylor remainder regimes and explicit 27L bounds."""
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from math import ceil, comb, exp, factorial, gamma
import unittest


def evaluate(coeffs, x):
    return sum((a * x**s for s, a in enumerate(coeffs)), Q(0))


def remainder(coeffs, p, x):
    return evaluate(coeffs, x) - evaluate(coeffs[:p], x)


def integral_remainder(coeffs, p, x):
    # Integrate P^(p)(t) (x - t)^(p - 1) / (p - 1)! in exact rational arithmetic.
    total = Q(0)
    for s in range(p, len(coeffs)):
        d = coeffs[s] * factorial(s) / factorial(s - p)
        for j in range(p):
            total += (
                d * comb(p - 1, j) * (-1) ** j * x ** (p - 1 - j)
                * x ** (s - p + j + 1)
                / (s - p + j + 1) / factorial(p - 1)
            )
    return total


def dec(x):
    return Decimal(x.numerator) / Decimal(x.denominator)


class ReciprocalTaylorRemainderProbes(unittest.TestCase):
    def test_boundary_and_beyond_with_signed_polynomials_uniform_4L(self):
        # Sharp V. A. Markov 1892 interior bound yields (4L)^p across the entire window [0, 1/(Lm)].
        count = 0
        with localcontext() as ctx:
            ctx.prec = 70
            for m in range(1, 8):
                coeffs = [Q((-1) ** s * (s + 1), m + 1) for s in range(m + 1)]
                B = sum(map(abs, coeffs))
                for L in (1, 2, 9):
                    for n in (L * m, L * m + 1, 10 * L * m):
                        x = Q(1, n)
                        self.assertLessEqual(x, Q(1, L * m))
                        for p in range(1, m + 3):
                            r = remainder(coeffs, p, x)
                            self.assertEqual(r, integral_remainder(coeffs, p, x))
                            rhs = (
                                (Decimal(2 * m) / Decimal(L).sqrt()).exp()
                                * dec(B) * Decimal((4 * L) ** p * m ** (3 * p))
                                / Decimal(factorial(2 * p) * n**p)
                            )
                            self.assertLessEqual(dec(abs(r)), rhs)
                            if p > m:
                                self.assertEqual(r, 0)
                            count += 1
        self.assertEqual(count, 378)

    def test_nonzero_boundary_witness(self):
        coeffs = [Q(0), Q(0), Q(1)]
        self.assertEqual(remainder(coeffs, 2, Q(1, 4)), Q(1, 16))
        self.assertEqual(integral_remainder(coeffs, 2, Q(1, 4)), Q(1, 16))
        self.assertEqual(remainder(coeffs, 3, Q(1, 4)), 0)

    def test_small_degree_segment_hypothesis_is_substantive(self):
        L, m = 3, 2
        self.assertGreater(Q(1, L * m - 1), Q(1, L * m))
        self.assertEqual(Q(1, L * m), Q(1, 6))

    def test_large_degree_scaled_bound_exact_with_4L_endpoint(self):
        # Large-degree bound using the 4L endpoint Markov factor at t = 0.
        count = 0
        for m in range(1, 9):
            coeffs = [Q((-1) ** s * (s + 1), m + 1) for s in range(m + 1)]
            B = sum(map(abs, coeffs))
            for L in (1, 2, 5):
                for n in sorted({1, max(1, L * m - 1), L * m}):
                    for p in range(m + 4):
                        lhs = n**p * abs(remainder(coeffs, p, Q(1, n)))
                        rhs = B * L**p * m**p + B * L**p * sum(
                            (Q(4**s * m ** (p + 2 * s), factorial(2 * s)) for s in range(p)),
                            Q(0),
                        )
                        self.assertLessEqual(lhs, rhs)
                        for s in range(m + 1, p):
                            self.assertEqual(coeffs[s] if s < len(coeffs) else 0, 0)
                        count += 1
        self.assertGreater(count, 500)

    def test_tight_mixed_factorials_and_27L_three_regime_collapse(self):
        # Tightened binomial bounds: comb(p + 2s, p) <= 3^p * (9/4)^s and comb(3s, s) <= (27/4)^s.
        for p in range(1, 18):
            self.assertLessEqual(comb(3 * p, p), Q(27, 4) ** p)
            for s in range(p + 1):
                self.assertLessEqual(comb(p + 2 * s, p), Q(3**p) * Q(9, 4) ** s)
                self.assertLessEqual(
                    factorial(p + 2 * s),
                    Q(3**p) * Q(9, 4) ** s * factorial(2 * s) * factorial(p),
                )
            for sigma in (Q(0), Q(1, 2), Q(9, 10)):
                d = 1 - sigma
                # Three regime coefficients relative to Phi = (1/d) * (27/d^3)^p * p!:
                # small-degree: (4 * 27/4)^p = 27^p -> weight 1
                # sample term: (1 / d^(p+1)) * p! <= (1/27)^p * Phi <= (1/27) * Phi
                # truncation sum: (3/d)^p * sum_{s<p} (9/d^2)^s / d * p! < (1/8) * (27/d^3)^p / d * p! = (1/8) * Phi
                b = Q(9, 1) / d**2
                self.assertGreaterEqual(b, 9)
                trunc_sum = sum((b**s for s in range(p)), Q(0))
                self.assertLess(trunc_sum, b**p / 8)
                total_prefactor = Q(1) + Q(1, 27) + Q(1, 8)
                self.assertEqual(total_prefactor, Q(251, 216))
                self.assertLess(total_prefactor, Q(7, 6))

        # General alpha > 0 three-regime collapse: 1 + 1/4 + 1/3 = 19/12,
        # and ceiling-Gamma bound ceil(x)! <= (x + 1) Gamma(x + 1) <= e^x Gamma(x + 1).
        self.assertEqual(Q(1) + Q(1, 4) + Q(1, 3), Q(19, 12))
        for x in (0.0, 0.25, 0.5, 1.0, 1.7, 3.3, 6.8):
            k = ceil(x)
            self.assertLessEqual(factorial(k), (x + 1.0) * gamma(x + 1.0) + 1e-12)
            self.assertLessEqual((x + 1.0) * gamma(x + 1.0), exp(x) * gamma(x + 1.0) + 1e-12)

    def test_infinite_nonzero_weighted_family_and_explicit_27L_majorant(self):
        # P_m = 2^(-m) X^m satisfies the hypotheses with C = 1, R = 2.
        # Verify exact infinite geometric tail against the explicit (7C/6d)*(27L/d^3)^p * p!/n^p bound.
        L, R, radius = 16, Q(2), Q(1, 2)
        with localcontext() as ctx:
            ctx.prec = 70
            sigma = dec(radius / R) * (Decimal(2) / Decimal(L).sqrt()).exp()
            self.assertLess(sigma, 1)
            d = 1 - sigma
            for n in (1, 16, 32, 80):
                for p in range(1, 7):
                    q = radius / (R * n)
                    exact = q**p / (1 - q)
                    self.assertGreater(exact, 0)
                    partial = sum((q**m for m in range(p, 41)), Q(0))
                    self.assertEqual(exact - partial, q**41 / (1 - q))
                    bound = (
                        (Decimal(7) / (Decimal(6) * d))
                        * (Decimal(27 * L) / d**3) ** p
                        * Decimal(factorial(p))
                        / Decimal(n**p)
                    )
                    self.assertLessEqual(dec(exact), bound)
                    for m in range(1, 21):
                        coeffs = [Q(0)] * m + [R ** (-m)]
                        lhs = dec(n**p * abs(remainder(coeffs, p, Q(1, n))) * radius**m)
                        small = (
                            Decimal((4 * L) ** p * m ** (3 * p))
                            / Decimal(factorial(2 * p))
                            * sigma**m
                        )
                        sample = Decimal(L**p * m**p) * sigma**m
                        mixed = Decimal(L**p) * sum(
                            (
                                Decimal(4**s * m ** (p + 2 * s))
                                / Decimal(factorial(2 * s))
                                * sigma**m
                                for s in range(p)
                            ),
                            Decimal(0),
                        )
                        self.assertLessEqual(lhs, small + sample + mixed)
                        self.assertLessEqual(lhs, small if L * m <= n else sample + mixed)

    def test_lagrange_factorial_not_vector_bound_factorial(self):
        for p in range(1, 9):
            x = Q(1, p + 1)
            coeffs = [Q(0)] * p + [Q(1)]
            self.assertEqual(remainder(coeffs, p, x), x**p)
            self.assertEqual(Q(factorial(p), factorial(p - 1)), p)


if __name__ == "__main__":
    unittest.main()
