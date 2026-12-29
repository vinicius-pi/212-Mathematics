#!/usr/bin/env python3
"""Archived numerical probes for the v1.0.x Companion Parts I & II modules.

These probes test the analytic-number-theory companions preserved under `legacy/companions/`
(coprime Möbius convolutions, Euler factors, Vaughan/harmonic sums, tent Mellin multipliers,
and Stieltjes/parity/Pick obstructions). They are excluded from the active v2.0 test suite.
"""
from decimal import Decimal, localcontext
from fractions import Fraction
import cmath
from math import cos, gcd, log, pi, prod, sqrt
import unittest


def mu(n: int) -> int:
    if n == 1:
        return 1
    sign, p = 1, 2
    while p * p <= n:
        if n % p == 0:
            n //= p
            sign = -sign
            if n % p == 0:
                return 0
        p += 1
    return -sign if n > 1 else sign


def prime_factors(n: int) -> list[int]:
    out, p = [], 2
    while p * p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        out.append(n)
    return out


def psi(n: int) -> int:
    return 0 if n == 0 else prod(p + 1 for p in prime_factors(n))


def r_weight(n: int) -> Fraction:
    return Fraction(1) if n == 0 else prod((Fraction(p, p + 1) for p in prime_factors(n)), start=Fraction(1))


def g_kernel(d: int, n: int) -> Fraction:
    if n == 0:
        return Fraction(0)
    return prod(
        (Fraction(1) if d % p == 0 else Fraction(1, p + 1) for p in prime_factors(n)),
        start=Fraction(1),
    )


class LegacyCompanionProbesTests(unittest.TestCase):
    def test_coprime_kernel_factorization_and_zero_modulus_counterexample(self):
        for d in (1, 2, 3, 6, 12, 30):
            for n in range(1, 45):
                conv = sum(
                    Fraction(mu(a)) * g_kernel(d, n // a)
                    for a in range(1, n + 1)
                    if n % a == 0
                )
                expected = Fraction(mu(n)) * r_weight(n) if gcd(n, d) == 1 else Fraction(0)
                self.assertEqual(conv, expected)
                self.assertEqual(g_kernel(d, n), Fraction(psi(gcd(n, d)), psi(n)))
                self.assertLessEqual(g_kernel(d, n), psi(d) * g_kernel(1, n))
        self.assertGreater(g_kernel(0, 2), psi(0) * g_kernel(1, 2))

    def test_euler_factor_p2_requires_r2_weight(self):
        with localcontext() as ctx:
            ctx.prec = 50
            two_neg_34 = Decimal(2) ** Decimal("-0.75")
            unweighted = 1 / (1 - two_neg_34)
            weighted = 1 / (1 - (Decimal(2) / 3) * two_neg_34)
            self.assertGreater(unweighted, 2)
            self.assertLess(unweighted, Decimal("2.5"))
            self.assertLess(weighted, 2)
            for d in range(1, 40):
                factors = prime_factors(d)
                prod_ratio = Decimal(1)
                for p in factors:
                    rp = Decimal(p) / Decimal(p + 1)
                    ratio = 1 / (1 - rp * (Decimal(p) ** Decimal("-0.75")))
                    self.assertLess(ratio, 2)
                    prod_ratio *= ratio
                tau_d = sum(1 for k in range(1, d + 1) if d % k == 0)
                self.assertLessEqual(prod_ratio, Decimal(tau_d))

    def test_harmonic_mobius_and_laurent_exponential_tail(self):
        harmonic = Fraction(0)
        for n in range(1, 101):
            harmonic += Fraction(mu(n), n)
            self.assertLessEqual(abs(harmonic), 1)
            self.assertEqual(sum(mu(k) * (n // k) for k in range(1, n + 1)), 1)
        for c in (Fraction(1, 3), Fraction(2), Fraction(7, 5)):
            p = [12 / c**4, 12 / c**3, 6 / c**2, 2 / c]
            deriv = [(i + 1) * p[i + 1] if i < 3 else Fraction(0) for i in range(4)]
            self.assertEqual([deriv[i] - c * p[i] for i in range(4)], [0, 0, 0, -2])

    def test_tent_critical_line_gap_and_off_axis_zeros(self):
        gap = sqrt(3.0) - 1.0 - 1.0 / sqrt(2.0)
        self.assertGreater(gap, 0.024)
        for t in (0.0, 1.5, 10.0, 42.3, 123.7):
            s = complex(0.5, t)
            num = 1.0 + 2.0 ** (s - 1.0) - 2.0 * ((4.0 / 3.0) ** (s - 1.0))
            self.assertGreaterEqual(abs(num) + 1e-12, gap)
        ln2, ln32 = log(2.0), log(1.5)
        sig0 = ln2 / ln32
        t_per = 2.0 * pi / ln32
        w = complex(2.26, 12.0 * t_per)
        for _ in range(40):
            w = complex(sig0, 12.0 * t_per) - cmath.log(1.0 + cmath.exp(-w * ln2)) / ln32
        s = w + 1.0
        self.assertGreater(s.real, 2.0)
        self.assertLess(s.real, 4.0)
        self.assertLess(abs(1.0 + 2.0 ** (s - 1.0) - 2.0 * ((4.0 / 3.0) ** (s - 1.0))), 1e-12)

    def test_stieltjes_abel_summation_and_parity_pick(self):
        a = [0] + [mu(n) for n in range(1, 50)]
        S = [sum(a[: k + 1]) for k in range(50)]
        for u, N in ((1, 20), (5, 40), (12, 49)):
            lhs = sum(Fraction(a[n], n) for n in range(u + 1, N + 1))
            rhs = Fraction(S[N], N) - Fraction(S[u], u) + sum(
                Fraction(S[n]) * (Fraction(1, n) - Fraction(1, n + 1)) for n in range(u, N)
            )
            self.assertEqual(lhs, rhs)
        for t in (1.0, 2.5, 17.0, 1000.0):
            for w in (0.5, 2.26618, 10.0):
                self.assertGreaterEqual(1.0 + (t ** (-0.25)) * cos(w * log(t)), 0.0)
        aii, aij, ajj = 1.0, 2.0, 1.0
        v = (-aij, aii)
        quad = v[0] ** 2 * aii + 2 * v[0] * v[1] * aij + v[1] ** 2 * ajj
        self.assertLess(quad, 0.0)


if __name__ == "__main__":
    unittest.main()
