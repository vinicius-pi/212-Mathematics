#!/usr/bin/env python3
"""Exact rational and high-precision mathematical probes for Mathematics212.

These probes independently verify boundary cases, tightened constants, sharpness witnesses
(Gevrey-alpha, Lambert-w triangular sampling, cubic/sqrt derivative witnesses), and the
graded reciprocal Newton algebra `e^(1/4)` submultiplicativity. They do not replace Lean
kernel verification (`lake build` + `leanchecker`).
"""
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import product
from math import comb, cos, exp, factorial, floor, lgamma, log, pi, sin, sqrt
import unittest


def chebyshev_T_poly(n: int) -> list[Fraction]:
    if n == 0:
        return [Fraction(1)]
    if n == 1:
        return [Fraction(0), Fraction(1)]
    t0, t1 = [Fraction(1)], [Fraction(0), Fraction(1)]
    for _ in range(2, n + 1):
        two_x_t1 = [Fraction(0)] + [2 * c for c in t1]
        nxt = [
            (two_x_t1[i] if i < len(two_x_t1) else Fraction(0))
            - (t0[i] if i < len(t0) else Fraction(0))
            for i in range(max(len(two_x_t1), len(t0)))
        ]
        t0, t1 = t1, nxt
    return t1


def poly_mul(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        for j, cb in enumerate(b):
            out[i + j] += ca * cb
    return out


def eval_poly(coeffs: list[Fraction], x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(coeffs):
        acc = acc * x + c
    return acc


def reciprocal_newton_basis(m: int, a: int) -> list[Fraction]:
    # Phi_{m,a}(X) = X^(m - a) * prod_{h=1}^a (1 - h * X)
    p = [Fraction(0)] * (m - a) + [Fraction(1)]
    for h in range(1, a + 1):
        p = poly_mul(p, [Fraction(1), Fraction(-h)])
    return p


def newton_fwd_coeff(m: int, k: int, coeffs: list[Fraction]) -> Fraction:
    acc = Fraction(0)
    for j in range(k + 1):
        x = Fraction(1, 1 + j)
        term = ((-1) ** (k - j)) * comb(k, j) * ((1 + j) ** m) * eval_poly(coeffs, x)
        acc += term
    return acc / factorial(k)


def graded_newton_weight(m: int, a: int) -> Fraction:
    return Fraction(factorial(a) * factorial(a + 1), factorial(m) * factorial(m + 1))


def graded_newton_norm(m: int, coeffs: list[Fraction]) -> Fraction:
    return sum(
        (abs(newton_fwd_coeff(m, a, coeffs)) * graded_newton_weight(m, a) for a in range(1, m + 1)),
        Fraction(0),
    )


def solve_lambert_w() -> float:
    # Unique positive solution of w * exp(w) = exp(-1) via Newton iteration.
    target = exp(-1.0)
    w = 0.28
    for _ in range(30):
        f = w * exp(w) - target
        df = (1.0 + w) * exp(w)
        w -= f / df
    return w


class MathematicalProbesTests(unittest.TestCase):
    def test_cubic_geometric_gevrey_majorant_tight_27L(self):
        # Exact infinite moments P_j(q)/(1-q)^(j+1) with tightened 4L endpoint factor and 27L/d^3 base.
        polynomial = [Fraction(1)]
        for j in range(19):
            if j % 3 == 0:
                s = j // 3
                for sigma in (Fraction(0), Fraction(1, 2), Fraction(9, 10)):
                    d = 1 - sigma
                    moment = eval_poly(polynomial, sigma) / d ** (j + 1)
                    if j == 0:
                        moment -= 1
                    for C in (Fraction(0), Fraction(3, 2)):
                        for L in (Fraction(0), Fraction(1), Fraction(5)):
                            exact_sum = C * (4 * L) ** s / factorial(2 * s) * moment
                            bound = (C / d) * (27 * L / d**3) ** s * factorial(s)
                            self.assertGreaterEqual(exact_sum, 0)
                            self.assertLessEqual(exact_sum, bound)
            nxt = [Fraction(0)] * (len(polynomial) + 1)
            for k, coefficient in enumerate(polynomial):
                nxt[k] += k * coefficient
                nxt[k + 1] += (j + 1 - k) * coefficient
            polynomial = nxt

    def test_geometric_power_moment_uniform_bound(self):
        ratios = (
            Fraction(0), Fraction(1, 1000), Fraction(1, 2),
            Fraction(9, 10), Fraction(99, 100), Fraction(999, 1000),
        )
        polynomial = [Fraction(1)]
        for j in range(13):
            for sigma in ratios:
                with self.subTest(j=j, sigma=sigma):
                    moment = eval_poly(polynomial, sigma) / (1 - sigma) ** (j + 1)
                    if j == 0:
                        moment -= 1
                        self.assertEqual(moment, sigma / (1 - sigma))
                    self.assertGreaterEqual(moment, 0)
                    self.assertLessEqual(moment, factorial(j) / (1 - sigma) ** (j + 1))
                    if sigma == 0:
                        self.assertEqual(moment, 0)
                    if j == 2 and sigma == Fraction(1, 2):
                        self.assertEqual(moment, 6)
            nxt = [Fraction(0)] * (len(polynomial) + 1)
            for k, coefficient in enumerate(polynomial):
                nxt[k] += k * coefficient
                nxt[k + 1] += (j + 1 - k) * coefficient
            polynomial = nxt
        for n in range(20):
            for j in range(13):
                self.assertLessEqual((n + 1) ** j, factorial(j) * comb(n + j, j))

    def test_reciprocal_sample_remez_factorial_bridge(self):
        for m in range(1, 9):
            for L in (1, 2, 5, 16):
                width = Fraction(1, L * m)
                good_measure_lower = Fraction(1, L * m + m)
                self.assertEqual(width / (1 + Fraction(1, L)), good_measure_lower)
                self.assertEqual(2 * width / good_measure_lower - 1, 1 + Fraction(2, L))
                envelope = exp(2 * m / sqrt(L))
                for n in range(1, 40):
                    self.assertLessEqual(Fraction(1, n) ** m, 1)
                for j in range(9):
                    x = width * Fraction(j, 8)
                    self.assertLessEqual(float(x**m), envelope)
                    for s in range(m + 1):
                        taylor_coefficient = comb(m, s) * x ** (m - s)
                        # Uniform 4L bound across the entire window [0, 1/(Lm)] via V. A. Markov 1892.
                        factorial_factor = Fraction((4 * L) ** s * m ** (3 * s), factorial(2 * s))
                        self.assertLessEqual(float(taylor_coefficient), envelope * float(factorial_factor))

    def test_uniform_reciprocal_factorial_window(self):
        for m in range(1, 8):
            for L in (Fraction(1, 3), Fraction(1), Fraction(5, 2)):
                width = 1 / (L * m)
                coeffs = chebyshev_T_poly(m)
                for j in range(9):
                    x = width * Fraction(j, 8)
                    cur = coeffs
                    for s in range(m + 1):
                        value = (2 * L * m) ** s * eval_poly(cur, 2 * L * m * x - 1)
                        bound = (4 * L) ** s * m ** (3 * s) / factorial(2 * s)
                        self.assertLessEqual(abs(value) / factorial(s), bound)
                        cur = [i * cur[i] for i in range(1, len(cur))]

    def test_cubic_sharpness_witness_and_quadratic_obstruction(self):
        for m in range(1, 8):
            ann = [Fraction(1)]
            for j in range(1, m + 1):
                ann = poly_mul(ann, [Fraction(1), Fraction(-j)])
            t_coeffs = chebyshev_T_poly(m)
            base = [Fraction(1), Fraction(-2 * m)]
            comp, pwr = [Fraction(0)], [Fraction(1)]
            for c in t_coeffs:
                term = [c * p for p in pwr]
                comp = [
                    (comp[i] if i < len(comp) else Fraction(0))
                    + (term[i] if i < len(term) else Fraction(0))
                    for i in range(max(len(comp), len(term)))
                ]
                pwr = poly_mul(pwr, base)
            witness = poly_mul(ann, comp)
            self.assertLessEqual(len(witness) - 1, 2 * m)
            self.assertEqual(abs(witness[1]), 2 * m**3 + Fraction(m * (m + 1), 2))
            self.assertGreater(abs(witness[1]), m**2)
            for n in range(1, 25):
                val = eval_poly(witness, Fraction(1, n))
                if n <= m:
                    self.assertEqual(val, 0)
                else:
                    self.assertLessEqual(abs(val), 1)

    def test_remez_chebyshev_envelope_and_tight_gevrey_factorial(self):
        for m in (1, 3, 8, 15):
            poly = chebyshev_T_poly(m)
            for L in (1, 4, 9, 25):
                x = Fraction(1) + Fraction(2, L)
                self.assertLessEqual(float(eval_poly(poly, x)), exp(2.0 * m / sqrt(L)) * (1 + 1e-12))
        for s in range(0, 12):
            self.assertLessEqual(comb(3 * s, s), Fraction(27, 4) ** s)
        # Constant 4^s fails already at s = 3; 6^s fails at s = 25 (Stirling base is 27/4 = 6.75).
        self.assertGreater(comb(9, 3), 4**3)
        self.assertGreater(comb(75, 25), 6**25)

    def test_fractional_grid_sqrt_sharpness_and_remez_envelope(self):
        with localcontext() as ctx:
            ctx.prec = 50
            for m in (1, 3, 6):
                for n in range(1, 60):
                    x = Decimal(1) / Decimal(n).sqrt()
                    ann = Decimal(1)
                    for j in range(1, m + 1):
                        ann *= 1 - Decimal(j).sqrt() * x
                    arg = 1 - 2 * Decimal(m).sqrt() * x
                    t0, t1 = Decimal(1), arg
                    for _ in range(2, m + 1):
                        t0, t1 = t1, 2 * arg * t1 - t0
                    tm = t1
                    val = abs(ann * tm)
                    if n <= m:
                        self.assertLess(val, Decimal("1e-40"))
                    else:
                        self.assertLessEqual(val, Decimal(1) + Decimal("1e-40"))
                exact_d1 = 2 * Decimal(m) ** Decimal("2.5") + sum(
                    Decimal(j).sqrt() for j in range(1, m + 1)
                )
                self.assertGreater(exact_d1, Decimal(m * m))
        for alpha in (0.25, 0.5, 0.75, 1.0):
            for L in (4.0, 9.0, 25.0):
                self.assertLessEqual((1.0 + 1.0 / L) ** alpha, 1.0 + alpha / L + 1e-12)

    def test_bernstein_and_markov_interior(self):
        def poly_deriv(c):
            return [i * c[i] for i in range(1, len(c))]

        for n in range(1, 7):
            c = chebyshev_T_poly(n)
            dc = poly_deriv(c)
            for k in range(1, 12):
                theta = k * pi / 13.0
                x, s = cos(theta), sin(theta)
                val = sum(float(coef) * (x**i) for i, coef in enumerate(c))
                dval = sum(float(coef) * (x**i) for i, coef in enumerate(dc))
                self.assertAlmostEqual(n * n * val * val + (dval * s) ** 2, float(n * n), places=9)
            cur = c
            prod_bnd = Fraction(1)
            for s in range(min(3, n) + 1):
                for num in range(-4, 5):
                    x = Fraction(num, 4)
                    self.assertLessEqual(abs(eval_poly(cur, x)), prod_bnd)
                if s == 1:
                    self.assertEqual(abs(eval_poly(cur, Fraction(1))), Fraction(n * n))
                prod_bnd *= Fraction((n - s) ** 2)
                cur = poly_deriv(cur)
        L, m = Fraction(2), 4
        c4 = chebyshev_T_poly(m)
        dc4 = poly_deriv(c4)
        for u in (Fraction(0), Fraction(1, 16), Fraction(1, 8)):
            x = 2 * L * m * u - 1
            d_at_u = 2 * L * m * eval_poly(dc4, x)
            self.assertLessEqual(abs(d_at_u), (2 * L * m) * Fraction(m * m))

    def test_node_values_do_not_control_order_zero(self):
        # Interpolate all eight sign patterns at the extrema of T_2.
        maxima = [Fraction(0)] * 3
        for left, middle, right in product((-1, 1), repeat=3):
            coeffs = [Fraction(middle), Fraction(right-left, 2), Fraction(left+right, 2)-middle]
            self.assertEqual([eval_poly(coeffs, Fraction(t)) for t in (-1, 0, 1)], [left, middle, right])
            for order in range(3):
                values = (abs(eval_poly(coeffs, Fraction(j, 40))) for j in range(-40, 41))
                maxima[order] = max(maxima[order], max(values))
                coeffs = [i * c for i, c in enumerate(coeffs) if i]
        self.assertEqual(maxima, [Fraction(5, 4), 4, 4])
        self.assertEqual(eval_poly([1, 1, -1], Fraction(1, 2)), Fraction(5, 4))

    def test_exterior_remez_uses_distance_to_evaluation_point(self):
        # With E = [-1,1], T_m attains the bound both at and beyond b.
        a, b, measure = -1, 1, 2
        for m in range(1, 6):
            poly = chebyshev_T_poly(m)
            for x in (Fraction(1), Fraction(3, 2), Fraction(2)):
                value = abs(eval_poly(poly, x))
                self.assertEqual(value, eval_poly(poly, 2 * (x - a) / measure - 1))
                if x > b:
                    self.assertGreater(value, eval_poly(poly, Fraction(2 * (b - a), measure) - 1))
        # The exponential envelope for m = L = 1 cannot be applied to T_2(4t-1).
        self.assertEqual(eval_poly([1, -16, 32], Fraction(1)), 17)
        self.assertGreater(17, exp(2))

    def test_stirling_ratio_includes_inverse_square_root(self):
        for alpha in (0.5, 1.0, 2.0):
            base = (2+alpha)**(2+alpha) / (4*alpha**alpha)
            for s in (100, 1000):
                log_ratio = lgamma((2+alpha)*s+1) - lgamma(2*s+1) - lgamma(alpha*s+1)
                prediction = sqrt((2+alpha)/(4*pi*alpha*s))
                self.assertAlmostEqual(exp(log_ratio-s*log(base))/prediction, 1.0, delta=0.2/s)

    def test_window_and_expansion_have_distinct_fractional_parameters(self):
        alpha, L, ratio = 0.5, 4, 0.43
        self.assertLess(ratio * exp(2 * sqrt(alpha / L)), 1)
        self.assertGreater(ratio * exp(2 * sqrt(2 * alpha / L)), 1)
        self.assertLess(ratio * exp(2 * sqrt(2 * alpha / (2 * L))), 1)

    def test_newton_coordinate_split_at_sample_rank(self):
        # Check the separate paper refinement, including the zero at k = n.
        v = Fraction(3, 50)
        self.assertGreater(12 * v * exp(0.5), 1)
        self.assertLess(12 * v * exp(0.25), 1)
        for k in range(1, 11):
            annihilator = reciprocal_newton_basis(k, k)
            for inner in ([1], [0, 1, 2], [3, -5, 1, -2], [0, 0, 0, 1]):
                coeffs = poly_mul(annihilator, inner)
                norm = sum(abs(c) * Fraction(1, k)**s for s, c in enumerate(coeffs))
                for n in range(1, 15):
                    sample = eval_poly(coeffs, Fraction(1, n))
                    if k >= n:
                        self.assertEqual(sample, 0)
                    for p in range(1, 12):
                        rem = sample - eval_poly(coeffs[:p], Fraction(1, n))
                        self.assertLessEqual(abs(rem), norm * Fraction(k, n)**p)

    def test_va_markov_1892_and_duffin_schaeffer_higher_interior(self):
        # Verify V. A. Markov (1892) and Duffin-Schaeffer (1941) sharp higher-order interior bound:
        # if deg P <= n and |P(cos(j*pi/n))| <= B for 0 <= j <= n, then for s >= 1 and x in [-1, 1],
        # |P^(s)(x)| <= T_n^(s)(1) * B = (prod_{j=0}^{s-1} (n^2 - j^2) / (2s - 1)!!) * B.
        def poly_deriv(c: list[Fraction]) -> list[Fraction]:
            return [i * c[i] for i in range(1, len(c))]

        def eval_float(c: list[Fraction], x: float) -> float:
            acc = 0.0
            for coef in reversed(c):
                acc = acc * x + float(coef)
            return acc

        def markov_T_deriv_at_one(n: int, s: int) -> Fraction:
            num = Fraction(1)
            den = Fraction(1)
            for j in range(s):
                num *= Fraction(n * n - j * j)
                den *= Fraction(2 * j + 1)
            return num / den

        # At s = 0 the full interval bound is required. T_n satisfies it.
        # 1. Exact formula T_n^(s)(1) = prod_{j<s}(n^2 - j^2) / (2s - 1)!! and sharp interior bound on T_n.
        for n in range(1, 8):
            cur = chebyshev_T_poly(n)
            for s in range(n + 1):
                exact_at_one = eval_poly(cur, Fraction(1))
                self.assertEqual(exact_at_one, markov_T_deriv_at_one(n, s))
                for num in range(-20, 21):
                    x = Fraction(num, 20)
                    self.assertLessEqual(abs(eval_poly(cur, x)), exact_at_one)
                cur = poly_deriv(cur)

        # 2. Duffin-Schaeffer Chebyshev-node bound on general non-extremal signed polynomials.
        test_polys = [
            [Fraction(1), Fraction(-2), Fraction(3, 2), Fraction(-1, 3)],
            [Fraction(-1, 2), Fraction(3), Fraction(-4), Fraction(2), Fraction(1)],
            [Fraction(2), Fraction(-1), Fraction(-3), Fraction(5, 2), Fraction(-1, 4), Fraction(7, 5)],
            [Fraction(0), Fraction(1), Fraction(-5, 2), Fraction(1), Fraction(2), Fraction(-3, 2), Fraction(1, 2)],
        ]
        for coeffs in test_polys:
            n = len(coeffs) - 1
            B_nodes = max(abs(eval_float(coeffs, cos(j * pi / n))) for j in range(n + 1))
            cur = coeffs
            for s in range(1, n + 1):
                cur = poly_deriv(cur)
                tn_s_1 = float(markov_T_deriv_at_one(n, s))
                bound = tn_s_1 * B_nodes
                for k in range(-40, 41):
                    x = k / 40.0
                    self.assertLessEqual(abs(eval_float(cur, x)), bound + 1e-9)

    def test_measurable_remez_and_markov_derivative(self):
        def cheb_eval(n, x):
            if n == 0:
                return 1.0
            if n == 1:
                return x
            t0, t1 = 1.0, x
            for _ in range(2, n + 1):
                t0, t1 = t1, 2.0 * x * t1 - t0
            return t1

        def eval_float(coeffs, x):
            acc = 0.0
            for c in reversed(coeffs):
                acc = acc * x + c
            return acc

        def deriv_coeffs(coeffs):
            return [i * coeffs[i] for i in range(1, len(coeffs))]

        a, b, e_len = 0.0, 2.0, 0.8
        y_arg = 2.0 * (b - a) / e_len - 1.0
        self.assertAlmostEqual(y_arg, 4.0, places=12)

        samples_e = [i * 0.001 for i in range(401)] + [1.6 + i * 0.001 for i in range(401)]
        samples_i = [i * 0.002 for i in range(1001)]
        test_polys = [
            [1.0, -2.0, 1.5],
            [0.5, -1.0, 0.25, 0.75],
            [1.0, 0.0, -3.0, 0.5, 0.4],
        ]
        for coeffs in test_polys:
            n = len(coeffs) - 1
            B = max(abs(eval_float(coeffs, t)) for t in samples_e)
            remez_bound = cheb_eval(n, y_arg) * B
            for x in samples_i:
                self.assertLessEqual(abs(eval_float(coeffs, x)), remez_bound + 1e-9)
            cur = coeffs
            tn_s_1 = 1.0
            for s in range(1, n + 1):
                tn_s_1 *= (n * n - (s - 1) ** 2) / (2 * s - 1)
                cur = deriv_coeffs(cur)
                # Combined V. A. Markov + Remez higher-order interior bound (remez_markov_sharp_interior_derivative_bound).
                deriv_bound = ((2.0 / (b - a)) ** s) * tn_s_1 * remez_bound
                for x in samples_i:
                    self.assertLessEqual(abs(eval_float(cur, x)), deriv_bound + 1e-8)

    def test_lambert_w_unconstrained_triangular_extremizer(self):
        # Exact Lambert-w root w * exp(w) = exp(-1): w ~= 0.27846454, 1/w ~= 3.59112148.
        w = solve_lambert_w()
        self.assertAlmostEqual(w, 0.2784645427610738, places=12)
        self.assertAlmostEqual(w * exp(w), exp(-1.0), places=14)
        self.assertAlmostEqual(1.0 / w, 3.591121476668622, places=12)

        def lagrange_cardinal_abs_at_neg_d_over_m(m: int, j: int, d: float) -> float:
            # |L_j(-d/m)| = j^m / ((j-1)! (m+1-j)!) * prod_{1<=h<=m+1, h!=j} (1 + h*d/m)
            base = (j**m) / (factorial(j - 1) * factorial(m + 1 - j))
            factor = 1.0
            for h in range(1, m + 2):
                if h != j:
                    factor *= 1.0 + h * d / m
            return base * factor

        def log_lagrange_cardinal(m: int, j: int, d: float) -> float:
            val = m * log(j) - lgamma(j) - lgamma(m + 2 - j)
            if d > 0.0:
                val += sum(log(1.0 + h * d / m) for h in range(1, m + 2) if h != j)
            return val

        def root_bm(m: int, d: float, start_j: int = 1) -> float:
            logs = [log_lagrange_cardinal(m, j, d) for j in range(start_j, m + 2)]
            top = max(logs)
            log_bm = top + log(sum(exp(x - top) for x in logs))
            return exp(log_bm / m)

        # Non-asymptotic upper bound for BOTH constrained (j>=2) and unconstrained (j>=1, no P(1)=0)
        # extremizers: B_m^{full}(0) <= w^(-(m+1)), plus |L_1(-d/m)| <= (1 + 2d)^m / m!.
        for m in (4, 10, 20, 40):
            b_m_0_full = sum(lagrange_cardinal_abs_at_neg_d_over_m(m, j, 0.0) for j in range(1, m + 2))
            b_m_0_constr = sum(lagrange_cardinal_abs_at_neg_d_over_m(m, j, 0.0) for j in range(2, m + 2))
            self.assertLessEqual(b_m_0_constr, b_m_0_full)
            self.assertLessEqual(b_m_0_full, w ** (-(m + 1)))
            j_star = floor(m / (1.0 + w)) + 1
            l_star = lagrange_cardinal_abs_at_neg_d_over_m(m, j_star, 0.0)
            self.assertLessEqual(l_star, b_m_0_constr)
            for d in (0.0, 0.5, 2.0):
                l1 = lagrange_cardinal_abs_at_neg_d_over_m(m, 1, d)
                self.assertLessEqual(l1, ((1.0 + 2.0 * d) ** m) / factorial(m) + 1e-12)

        # Asymptotic convergence at m = 500 for unconstrained B_m^{full}(d) (no P(1) = 0) and constrained B_m(d).
        m_asym = 500
        self.assertAlmostEqual(root_bm(m_asym, 0.0, start_j=1), 1.0 / w, delta=0.03)
        self.assertAlmostEqual(root_bm(m_asym, 0.0, start_j=2), 1.0 / w, delta=0.03)
        j_asym = floor(m_asym / (1.0 + w)) + 1
        self.assertAlmostEqual(exp(log_lagrange_cardinal(m_asym, j_asym, 0.0) / m_asym), 1.0 / w, delta=0.05)

        for d in (0.5, 2.0):
            integral = ((1.0 + d) * log(1.0 + d) - d) / d
            expected_rate = (1.0 / w) * exp(integral)
            self.assertAlmostEqual(root_bm(m_asym, d, start_j=1), expected_rate, delta=0.05)
            self.assertAlmostEqual(root_bm(m_asym, d, start_j=2), expected_rate, delta=0.05)

    def test_graded_newton_evaluation_at_one_half(self):
        # Only the a=1 coordinate survives. Its evaluation norm grows with m.
        for m in range(1, 10):
            ratios = []
            for a in range(1, m+1):
                value = eval_poly(reciprocal_newton_basis(m, a), Fraction(1, 2))
                self.assertEqual(value, Fraction(1, 2**m) if a == 1 else 0)
                ratios.append(abs(value) / graded_newton_weight(m, a))
            self.assertEqual(max(ratios), Fraction(factorial(m)*factorial(m+1), 2**(m+1)))

    def test_graded_newton_exp_quarter_submultiplicativity(self):
        # Exact rational checks for V_m = {P in R[X] : deg P <= m, P(1) = 0} with the
        # reciprocal Newton basis Phi_{m,a}(X) = X^(m-a) * prod_{h=1}^a (1 - h*X) and
        # norm ||P||_m = sum_{a=1}^m |b_a| * a!(a+1)! / (m!(m+1)!).
        exp_quarter = exp(0.25)

        # 1. Basis duality and reconstruction.
        for m in range(1, 6):
            for b in range(1, m + 1):
                phi = reciprocal_newton_basis(m, b)
                self.assertEqual(eval_poly(phi, Fraction(1)), 0)
                for k in range(1, m + 1):
                    expected = Fraction(1) if k == b else Fraction(0)
                    self.assertEqual(newton_fwd_coeff(m, k, phi), expected)

        # 2. Basis-pair e^(1/4) submultiplicativity: ||Phi_{i,a} * Phi_{j,b}||_{i+j} <= e^(1/4) w(i,a) w(j,b).
        for i in range(1, 5):
            for j in range(1, 5):
                for a in range(1, i + 1):
                    phi_a = reciprocal_newton_basis(i, a)
                    w_a = graded_newton_weight(i, a)
                    for b in range(1, j + 1):
                        phi_b = reciprocal_newton_basis(j, b)
                        w_b = graded_newton_weight(j, b)
                        prod_norm = graded_newton_norm(i + j, poly_mul(phi_a, phi_b))
                        self.assertLessEqual(float(prod_norm), exp_quarter * float(w_a * w_b) + 1e-12)

        # 3. General signed polynomial products in V_i x V_j.
        # Construct P(X) = (1 - X) * Q(X) so deg P <= i and P(1) = 0 automatically.
        polys_by_deg = {
            2: [poly_mul([Fraction(1), Fraction(-1)], [Fraction(3), Fraction(-2)])],
            3: [
                poly_mul([Fraction(1), Fraction(-1)], [Fraction(1), Fraction(-4), Fraction(2)]),
                poly_mul([Fraction(1), Fraction(-1)], [Fraction(-2), Fraction(1), Fraction(-3)]),
            ],
            4: [poly_mul([Fraction(1), Fraction(-1)], [Fraction(1), Fraction(2), Fraction(-5), Fraction(3)])],
        }
        for i, ps in polys_by_deg.items():
            for j, qs in polys_by_deg.items():
                for P in ps:
                    for Qp in qs:
                        self.assertEqual(eval_poly(P, Fraction(1)), 0)
                        self.assertEqual(eval_poly(Qp, Fraction(1)), 0)
                        lhs = graded_newton_norm(i + j, poly_mul(P, Qp))
                        rhs = exp_quarter * float(graded_newton_norm(i, P) * graded_newton_norm(j, Qp))
                        self.assertLessEqual(float(lhs), rhs + 1e-12)

    def test_small_disk_forward_difference_bound_normalized_and_unconstrained(self):
        # 1. Sufficient small-disk bound for r < R / (12 * sqrt(e)) with P_m(1) = 0:
        # |q_n(u) - sum_{s=0}^{p-1} A_s(u) n^(-s)| <= (2 M y / (1 - y)) * (4/n)^p * p!
        # on P_m(t) = C * R^(-m) * (1 - t) * t^(m-1) (m >= 1).
        C, R = 1.0, 2.0
        r = 0.08  # r / R = 0.04 < 1 / (12 * sqrt(e)) ~= 0.05054
        v = r / R
        M = 3.0 * C / (1.0 - 2.0 * v)
        y = 12.0 * v * exp(0.5)
        self.assertLess(y, 1.0)
        for n in (2, 5, 10):
            q_n = (1.0 - 1.0 / n) * (r / R) / (1.0 - r / (R * n))
            for p in range(1, 7):
                approx = r / R
                for s in range(1, p):
                    a_s = (r / R) ** (s + 1) - (r / R) ** s
                    approx += a_s * (n ** (-s))
                rem = abs(q_n - approx)
                bound = (2.0 * M * y / (1.0 - y)) * ((4.0 / n) ** p) * factorial(p)
                self.assertLessEqual(rem, bound)

        # 2. Explicit numerical corollary (smallDisk_gevrey_expansion_explicit):
        # (C, R, r) = (9/20, 53/100, 1/40) => 2 M y / (1 - y) <= 50, giving 50 * (4/n)^p * p!.
        C_ex, R_ex, r_ex = 9.0 / 20.0, 53.0 / 100.0, 1.0 / 40.0
        v_ex = r_ex / R_ex
        M_ex = 3.0 * C_ex / (1.0 - 2.0 * v_ex)
        y_ex = 12.0 * v_ex * exp(0.5)
        self.assertLess(y_ex, 1.0)
        pref_ex = 2.0 * M_ex * y_ex / (1.0 - y_ex)
        self.assertLessEqual(pref_ex, 50.0)
        for n in (1, 3, 10):
            q_n = C_ex * (1.0 - 1.0 / n) * (r_ex / R_ex) / (1.0 - r_ex / (R_ex * n))
            for p in range(1, 7):
                approx = C_ex * (r_ex / R_ex)
                for s in range(1, p):
                    a_s = C_ex * ((r_ex / R_ex) ** (s + 1) - (r_ex / R_ex) ** s)
                    approx += a_s * (n ** (-s))
                self.assertLessEqual(abs(q_n - approx), 50.0 * ((4.0 / n) ** p) * factorial(p))

        # 3. Unconstrained small-disk bound (smallDisk_gevrey_expansion_unconstrained, no P_m(1) = 0):
        # P_m(t) = (C / 2) * R^(-m) * (t^m + (1 - t) * t^(m-1)) has P_m(1) = (C/2) R^(-m) != 0
        # and |P_m(1/k)| <= C R^(-m) for all k >= 1.
        for n in (1, 4, 12):
            rho = r / (R * n)
            q_n_mon = (C / 2.0) * rho / (1.0 - rho)
            q_n_van = (C / 2.0) * (1.0 - 1.0 / n) * (r / R) / (1.0 - rho)
            q_n_tot = q_n_mon + q_n_van
            for p in range(1, 7):
                approx_mon = sum((C / 2.0) * (rho**s) for s in range(1, p))
                approx_van = (C / 2.0) * (r / R) + sum(
                    (C / 2.0) * ((r / R) ** (s + 1) - (r / R) ** s) * (n ** (-s))
                    for s in range(1, p)
                )
                rem_tot = abs(q_n_tot - (approx_mon + approx_van))
                unconstr_bound = (
                    (4.0 * M * y / (1.0 - y)) * ((4.0 / n) ** p) * factorial(p)
                    + C * (rho**p) / (1.0 - rho)
                )
                self.assertLessEqual(rem_tot, unconstr_bound)



if __name__ == "__main__":
    unittest.main()
