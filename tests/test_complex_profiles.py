#!/usr/bin/env python3
"""Exact rational and complex numerical probes for reciprocal coefficient profiles and remainders."""
from fractions import Fraction as Q
import cmath
import math
import unittest


def poly_mul_real(a: list[float], b: list[float]) -> list[float]:
    out = [0.0] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        for j, cb in enumerate(b):
            out[i + j] += ca * cb
    return out


def eval_poly_complex(coeffs: list[complex], x: float) -> complex:
    acc = 0j
    for c in reversed(coeffs):
        acc = acc * x + c
    return acc


class ComplexProfileProbes(unittest.TestCase):
    def test_exact_nonreal_geometric_boundary_and_tail(self):
        # P_m(t) = t (m >= 1), s = 1: A_1(u) = sum_{n>=0} u^(n+1).
        # Exact rational complex pairs avoid all floating-point approximation.
        def add(z, w):
            return z[0] + w[0], z[1] + w[1]

        def mul(z, w):
            return z[0] * w[0] - z[1] * w[1], z[0] * w[1] + z[1] * w[0]

        def neg(z):
            return -z[0], -z[1]

        def norm_sq(z):
            return z[0] ** 2 + z[1] ** 2

        def div(z, w):
            d = norm_sq(w)
            return mul(z, (w[0] / d, -w[1] / d))

        zero, one = (Q(0), Q(0)), (Q(1), Q(0))
        r = Q(3, 4)
        for u, radius in (
            ((Q(9, 20), Q(3, 5)), r),
            ((Q(297, 500), Q(99, 125)), Q(99, 100)),
        ):
            self.assertEqual(norm_sq(u), radius**2)
            denominator = add(one, neg(u))
            total = div(u, denominator)
            power, partial = one, zero
            for N in range(41):
                tail = add(total, neg(partial))
                self.assertEqual(tail, div(mul(power, u), denominator))
                bound = radius ** (N + 1) / (1 - radius)
                self.assertLessEqual(norm_sq(tail), bound**2)
                if N == 0:
                    self.assertEqual(partial, zero)
                power = mul(power, u)
                partial = add(partial, power)
            self.assertLess(radius**41 / (1 - radius), radius / (1 - radius))

        # On the outer boundary |u| = R = 1, terms stay on the unit circle.
        u = (Q(3, 5), Q(4, 5))
        power = one
        for _ in range(40):
            power = mul(power, u)
            self.assertEqual(norm_sq(power), 1)

    def test_explicit_27L_profile_and_remainder_bounds_on_nonreal_subdisks(self):
        # Test |A_s(u)| <= (C/d) * (27L/d^3)^s * s! and
        # |q_n(u) - sum_{s<p} A_s(u) n^(-s)| <= (7C/(6d)) * (27L/d^3)^p * p! / n^p
        # together with the explicit 3250/delta^5 boundary rate on non-real complex polynomials
        # P_m(t) = e^(i*m) * R^(-m) * prod_{j=1}^m (1 - j*t) at non-real u (|u| <= r < R).
        C, R = 1.0, 2.0
        real_polys: list[list[float]] = [[1.0]]
        for m in range(1, 22):
            real_polys.append(poly_mul_real(real_polys[-1], [1.0, -float(m)]))
        # Rotate each degree m by a unit-modulus phase e^(i * m) so P_m in C[X] \ R[X]
        # while |P_m(1/k)| <= C * R^(-m) holds identically for all k >= 1.
        complex_polys: list[list[complex]] = [
            [cmath.exp(1j * m) * c * (R ** (-m)) for c in coeffs]
            for m, coeffs in enumerate(real_polys)
        ]

        for radius_ratio in (0.1, 0.4, 0.7):
            r = R * radius_ratio
            delta = 1.0 - radius_ratio
            N = math.floor(2.0 / math.log(R / r)) + 1
            L = N * N
            sigma = (r / R) * math.exp(2.0 / math.sqrt(L))
            d = 1.0 - sigma
            self.assertGreater(d, 0.0)
            for theta in (0.0, math.pi / 3.0, 2.1, math.pi):
                u = cmath.rect(r, theta)
                for s in range(7):
                    partial = sum(
                        (complex_polys[m][s] * (u**m) for m in range(s, len(complex_polys))),
                        0j,
                    )
                    prof_bound = (C / d) * ((27.0 * L / (d**3)) ** s) * math.factorial(s)
                    explicit_prof = (5.0 * C / (3.0 * delta)) * ((3250.0 / (delta**5)) ** s) * math.factorial(s)
                    self.assertLessEqual(abs(partial), prof_bound)
                    self.assertLessEqual(abs(partial), explicit_prof)

                # Verify explicit 27L/d^3 and 3250/delta^5 remainder bounds on complex polynomials.
                for n in (1, 4, 12):
                    q_n = sum(
                        (eval_poly_complex(complex_polys[m], 1.0 / n) * (u**m) for m in range(len(complex_polys))),
                        0j,
                    )
                    for p in range(1, 5):
                        approx = sum(
                            (
                                sum(
                                    (complex_polys[m][s] * (u**m) for m in range(s, len(complex_polys))),
                                    0j,
                                )
                                * (n ** (-s))
                                for s in range(p)
                            ),
                            0j,
                        )
                        rem = abs(q_n - approx)
                        rem_bound = (7.0 * C / (6.0 * d)) * ((27.0 * L / (d**3)) ** p) * math.factorial(p) / (n**p)
                        explicit_rem = (
                            (35.0 * C / (18.0 * delta))
                            * ((3250.0 / (delta**5)) ** p)
                            * math.factorial(p)
                            / (n**p)
                        )
                        self.assertLessEqual(rem, rem_bound)
                        self.assertLessEqual(rem, explicit_rem)


if __name__ == "__main__":
    unittest.main()
