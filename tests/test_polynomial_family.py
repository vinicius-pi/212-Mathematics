#!/usr/bin/env python3
"""Independent numerical probes for polynomial-family Gevrey-alpha expansions and sharpness."""
import math
import unittest


def poly_mul(a: list[float], b: list[float]) -> list[float]:
    out = [0.0] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        for j, cb in enumerate(b):
            out[i + j] += ca * cb
    return out


class PolynomialFamilyTests(unittest.TestCase):
    def test_normalization_and_explicit_27L_monomial_family(self):
        for L in (1, 4, 25):
            C, R = 2.0, 3.0
            for ratio in (0.0, 0.2, 0.75):
                r = R * ratio * math.exp(-2.0 / math.sqrt(L))
                sigma = (r / R) * math.exp(2.0 / math.sqrt(L))
                d = 1.0 - sigma
                for s in range(7):
                    partial = 0.0
                    for m in range(1, 45):
                        # P_m = C R^(-m) X^m obeys |P_m(1/k)| <= C R^(-m) for all k >= 1.
                        term = C * (r / R) ** m if s == m else 0.0
                        partial += term
                        normalized = math.exp(2.0 * m / math.sqrt(L)) * (R ** (-m)) * (r**m)
                        self.assertAlmostEqual(normalized, sigma**m, delta=1e-12)
                        major = C * ((4.0 * L) ** s) / math.factorial(2 * s) * (m ** (3 * s)) * (sigma**m)
                        self.assertLessEqual(term, major + 1e-12)
                    bound = (C / d) * ((27.0 * L / (d**3)) ** s) * math.factorial(s)
                    self.assertLessEqual(partial, bound)

    def test_all_strict_radii_parameter_and_explicit_3250_boundary_rate(self):
        # Independent Archimedean/log witness, including zero and near-boundary radii.
        for R in (0.125, 1.0, 7.0):
            for q in (0.0, 0.01, 0.5, 0.9, 0.99, 0.9999):
                r = R * q
                N = 1 if r == 0 else math.floor(2.0 / math.log(R / r)) + 1
                L = N * N
                sigma = (r / R) * math.exp(2.0 / math.sqrt(L))
                d = 1.0 - sigma
                self.assertGreater(L, 0)
                self.assertLess(sigma, 1.0)
                if R == 1.0:
                    bound = (1.0 / d) * (27.0 * L / (d**3))
                    self.assertLessEqual(q / (1.0 - q), bound)

        # Explicit near-boundary rate delta = 1 - r/R: choosing L = ceil(25/delta^2)
        # yields d >= (3/5)*delta, C/d <= 5C/(3*delta), 7C/(6*d) <= 35C/(18*delta),
        # and unified profile/remainder base 27L/d^3 <= 3250/delta^5.
        C, R = 1.5, 2.0
        for delta in (0.5, 0.2, 0.05, 0.01):
            q = 1.0 - delta
            L = math.ceil(25.0 / (delta * delta))
            sigma = q * math.exp(2.0 / math.sqrt(L))
            d = 1.0 - sigma
            self.assertGreaterEqual(d, 0.6 * delta - 1e-12)
            self.assertLessEqual(C / d, 5.0 * C / (3.0 * delta) + 1e-12)
            self.assertLessEqual(7.0 * C / (6.0 * d), 35.0 * C / (18.0 * delta) + 1e-12)
            self.assertLessEqual(27.0 * L / (d**3), 3250.0 / (delta**5) + 1e-6)
            # Verify exact monomial family P_m = C R^(-m) X^m against the explicit 3250/delta^5 bound.
            for n in (1, 5, 20):
                for p in range(1, 6):
                    exact_rem = C * ((q / n) ** p) / (1.0 - q / n)
                    explicit_bound = (
                        (35.0 * C / (18.0 * delta))
                        * ((3250.0 / (delta**5)) ** p)
                        * math.factorial(p)
                        / (n**p)
                    )
                    self.assertLessEqual(exact_rem, explicit_bound)

    def test_general_alpha_unified_gevrey_expansion_without_factor_two(self):
        # Verify unified Gevrey-alpha remainder bound (no factor of 2 in H_r, prefactor 19/12)
        # on P_m(t) = C R^(-m) t^m for alpha in (0.5, 1.0, 1.5, 2.0).
        C, R, r = 1.0, 2.0, 0.5
        for alpha in (0.5, 1.0, 1.5, 2.0):
            # Admissible L >= max(1, alpha) with sigma = (r/R) exp(2 sqrt(2*alpha/L)) < 1.
            L = max(math.ceil(alpha), math.ceil(8.0 * alpha / (math.log(R / r) ** 2)) + 4)
            sigma = (r / R) * math.exp(2.0 * math.sqrt(2.0 * alpha / L))
            d = 1.0 - sigma
            self.assertGreater(d, 0.0)
            lambda_alpha = math.exp(alpha) * ((2.0 + alpha) ** (2.0 + alpha)) / (alpha**alpha)
            H_r = lambda_alpha * (L**alpha) / (d ** (2.0 + alpha))
            K_r = (19.0 * C / (12.0 * d)) * ((2.0 + alpha) / (alpha * d))
            for n in (1, 4, 15):
                q = (r / R) * (n ** (-alpha))
                for p in range(1, 6):
                    exact_rem = C * (q**p) / (1.0 - q)
                    bound = K_r * (H_r**p) * math.gamma(alpha * p + 1.0) / (n ** (alpha * p))
                    self.assertLessEqual(exact_rem, bound)

    def test_gevrey_alpha_sharpness_witness(self):
        # P_0 = 1, P_m(t) = R^(-m) prod_{j=1}^m (1 - j^alpha * t) witnesses exact Gevrey-alpha
        # optimality: |P_m(k^(-alpha))| <= R^(-m) for all k >= 1, alternating signs
        # (-1)^s [X^s]P_m >= 0, and |A_s(r)| >= (r/R)^s * (s!)^alpha for all r in (0, R).
        R = 2.0
        for alpha in (0.5, 1.0, 1.5, 2.0):
            polys: list[list[float]] = [[1.0]]
            for m in range(1, 13):
                polys.append(poly_mul(polys[-1], [1.0, -(float(m) ** alpha)]))
                # Sample bound on {k^(-alpha) : k >= 1}
                for k in range(1, 30):
                    val = math.prod(1.0 - ((j / k) ** alpha) for j in range(1, m + 1))
                    if k <= m:
                        self.assertAlmostEqual(val, 0.0, places=12)
                    else:
                        self.assertGreater(val, 0.0)
                        self.assertLessEqual(val, 1.0)
                # Non-cancelling coefficient signs: (-1)^s [X^s]P_m >= 0
                for s, coeff in enumerate(polys[m]):
                    self.assertGreaterEqual(((-1) ** s) * coeff, -1e-12)
            # Lower bound |A_s(r)| >= (r/R)^s * (s!)^alpha on (0, R)
            for r in (0.25, 1.0, 1.75):
                for s in range(1, 10):
                    a_s = sum(
                        ((-1) ** s) * polys[m][s] * ((r / R) ** m)
                        for m in range(s, len(polys))
                    )
                    lower = ((r / R) ** s) * (math.factorial(s) ** alpha)
                    self.assertGreaterEqual(a_s, lower * (1.0 - 1e-12))
            # Confirm no smaller Gevrey exponent beta < alpha can dominate (s!)^alpha:
            # log((s!)^alpha / (H^s * Gamma(beta*s + 1))) -> +infinity as s -> infinity.
            beta = 0.75 * alpha
            H = 5.0
            s_large = 2_000_000
            log_ratio = (
                alpha * math.lgamma(s_large + 1)
                - s_large * math.log(H)
                - math.lgamma(beta * s_large + 1.0)
            )
            self.assertGreater(log_ratio, 1000.0)


if __name__ == "__main__":
    unittest.main()
