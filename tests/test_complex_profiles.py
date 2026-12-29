#!/usr/bin/env python3
"""Exact rational and complex numerical probes for reciprocal coefficient profiles."""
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

    def test_tightened_27L_profile_bound_on_nonreal_subdisks(self):
        # Test |A_s(u)| <= (C/d) * (27L/d^3)^s * s! on nonreal points |u| <= r < R
        # for the extremal reciprocal annihilator family P_m(t) = R^(-m) prod_{j=1}^m (1 - j*t).
        C, R = 1.0, 2.0
        polys: list[list[float]] = [[1.0]]
        for m in range(1, 22):
            polys.append(poly_mul_real(polys[-1], [1.0, -float(m)]))
        # Scale by R^(-m)
        scaled = [[c * (R ** (-m)) for c in coeffs] for m, coeffs in enumerate(polys)]

        for radius_ratio in (0.1, 0.4, 0.7):
            r = R * radius_ratio
            N = math.floor(2.0 / math.log(R / r)) + 1
            L = N * N
            sigma = (r / R) * math.exp(2.0 / math.sqrt(L))
            d = 1.0 - sigma
            self.assertGreater(d, 0.0)
            for theta in (0.0, math.pi / 3.0, 2.1, math.pi):
                u = cmath.rect(r, theta)
                for s in range(7):
                    partial = sum(
                        (scaled[m][s] * (u**m) for m in range(s, len(scaled))),
                        0j,
                    )
                    bound = (C / d) * ((27.0 * L / (d**3)) ** s) * math.factorial(s)
                    self.assertLessEqual(abs(partial), bound)


if __name__ == "__main__":
    unittest.main()
