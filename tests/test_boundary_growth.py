"""Exact probes of the sharp boundary theorem in paper/main.tex, Section 4.1."""

from fractions import Fraction as F
from itertools import product
from math import comb, factorial, prod
import unittest


def multiply(left, right):
    result = [0] * (len(left) + len(right) - 1)
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            result[i+j] += x*y
    return result


def chebyshev(d):
    """Coefficients of T_d(1+2t), by three-term recurrence."""
    prev, cur = [1], [1, 2]
    if d == 0:
        return prev
    for _ in range(1, d):
        nxt = multiply([2, 4], cur)
        for j, c in enumerate(prev):
            nxt[j] -= c
        prev, cur = cur, nxt
    return cur


def interpolate(nodes, values):
    """Newton divided differences followed by nested multiplication."""
    div = list(values)
    for order in range(1, len(nodes)):
        for i in range(len(nodes)-1, order-1, -1):
            div[i] = (div[i]-div[i-1]) / (nodes[i]-nodes[i-order])
    poly = [div[-1]]
    for i in range(len(nodes)-2, -1, -1):
        poly = multiply(poly, [-nodes[i], 1])
        poly[0] += div[i]
    return poly


def averaged_row(m, a):
    """The paper's normalized row evaluated at -t, including h=0."""
    row = [F(0)] * (m+1)
    factors = [1]
    for h in range(m+1):
        if h:
            factors = multiply(factors, [1, h**a])
        scaled = [c*h**(a*p) for p, c in enumerate(chebyshev(m-h))]
        for p, coeff in enumerate(multiply(factors, scaled)):
            row[p] += F(coeff, m+1)
    return row


class BoundaryGrowth(unittest.TestCase):
    def test_numerical_bracket_with_rational_log_bounds(self):
        # Alternating series for log(1 + 1/9), with even and odd cutoffs.
        lo = sum(F((-1)**(k+1), k*9**k) for k in range(1, 11))
        hi = lo + F(1, 11*9**11)
        self.assertGreater(360/hi, 3416)
        self.assertLess(F(27, 2)/lo**3, 11543)
        delta = F(1, 10)
        self.assertEqual(3250/delta**5, 325000000)
        self.assertEqual(F(27, 2)/delta**3, 13500)

    def test_gamma_ratio_fractional_exponents(self):
        # Gamma(qp+1)/Gamma(ap+1) is rational for rational a. Bound
        # e from above by summing through 20! and bounding the tail.
        e_upper = sum(F(1, factorial(j)) for j in range(21)) + F(1, 20*factorial(20))
        for a in (F(1, 13), F(1, 2), F(1), F(5, 3), F(17)):
            q = 2+a
            for p in (1, 2, 9, 32, 100):
                ratio = prod(a*p+j for j in range(1, 2*p+1))
                left = (e_upper/p)**(2*p)*ratio
                # Clear fractional exponents and the square root.
                power = 2*a.denominator
                right = (q/a)**(power//2)*q**int(q*p*power)/a**int(a*p*power)
                self.assertLessEqual(left**power, right)

    def test_outward_movement_alone_fails(self):
        # Both positive nodes move weakly right. Their relative spacing shrinks.
        # An alternating interpolant then violates the proposed comparison.
        old = [F(0), F(1, 4), F(1, 2)]
        bad = [F(0), F(1, 3), F(1, 2)]
        self.assertEqual(interpolate(old, [1, -1, 1])[1], -16)
        self.assertEqual(interpolate(bad, [1, -1, 1])[1], -18)

    def test_all_extreme_sign_patterns(self):
        # At these degrees the Chebyshev extrema are rational. Test all corners
        # of the interpolation data cube, independent of off-node samples.
        for m, c in [(1, [F(1)]), (2, [F(1, 2), F(1)]),
                     (3, [F(1, 4), F(3, 4), F(1)])]:
            for a in (1, 2, 4, 9):
                ranks = [1]*m
                for j in range(m-2, -1, -1):
                    target = c[j+1]*ranks[j+1]**a
                    while c[j]*ranks[j]**a < target:
                        ranks[j] += 1
                nodes = [F(0)] + [F(1, k**a) for k in ranks]
                # Use the smaller admissible scale w_1^alpha, exactly rational.
                scale = c[0]*ranks[0]**a
                ref = [u*scale**s for s, u in enumerate(chebyshev(m))]
                for signs in product((-1, 1), repeat=m+1):
                    poly = interpolate(nodes, signs)
                    for v, bound in zip(poly, ref, strict=True):
                        self.assertLessEqual(abs(v), bound)
                    for x, value in zip(nodes[1:], signs[1:], strict=True):
                        for p in range(1, m+2):
                            error = value-sum(poly[s]*x**s for s in range(p))
                            self.assertLessEqual(abs(error), (F(738, 100)*m*m*scale*x/p**2)**p)

    def test_generating_function_each_coefficient(self):
        # [z^d] of 4^p z^p (1+z) / (2(1-z)^(2p+1)), including d=p.
        for d in range(1, 51):
            for p, c in enumerate(chebyshev(d)[1:], 1):
                self.assertEqual(c, 4**p*(comb(d+p, 2*p)+comb(d+p-1, 2*p))//2)

    def test_averaged_family_and_convolution(self):
        for a in (1, 2, 5):
            for m in range(21):
                row = averaged_row(m, a)
                self.assertEqual(row[0], 1)
                for n in (*range(1, m+3), 10**5):
                    sample = sum(c*F(-1, n**a)**p for p, c in enumerate(row))
                    self.assertLessEqual(abs(sample), 1)
                for p in range(1, m+1):
                    # Keep the constant product term, using the endpoint derivative
                    # formula, independently of the recurrence used to form the row.
                    lower = sum((4*h**a)**p * prod((m-h)**2-j*j for j in range(p))
                                for h in range(1, m-p+1))
                    self.assertGreaterEqual(row[p], F(lower, (m+1)*factorial(2*p)))

    def test_fractional_samples_and_both_remainder_regimes(self):
        # For alpha=1/b take h=l^b and n=k^b. This makes all evaluations
        # rational even with fractional exponents. S_m <= m suffices here.
        regimes = set()
        for b in (2, 3, 4):
            for l in (1, 2):
                h = l**b
                # Use a Chebyshev row times factors that kill every rank <= h.
                # Rational coefficients for these factors require integer alpha,
                # so use h=1 for b>1 and test larger h via Chebyshev values only.
                for k in (l, l+1, 3*l, 100*l):
                    x = F(1, k)
                    v = F(1)-2*l*x
                    prev, cur = F(1), v
                    for d in range(1, 21):
                        self.assertLessEqual(abs(cur), 1)
                        if h == 1:
                            row = multiply([1, 1], chebyshev(d))
                            m = h+d
                            sample = (1-x)*cur
                            for p in range(1, m+2):
                                err = sample-sum(row[s]*(-x)**s for s in range(p))
                                # Compare b-th powers to eliminate m^(1/b).
                                scale = (F(m*m, p*p)*x)**b*m
                                regimes.add(scale > 1)
                                self.assertLessEqual(abs(err)**b, (F(738, 100)**b*scale)**p)
                        prev, cur = cur, 2*v*cur-prev
        self.assertEqual(regimes, {False, True})


if __name__ == "__main__":
    unittest.main()
