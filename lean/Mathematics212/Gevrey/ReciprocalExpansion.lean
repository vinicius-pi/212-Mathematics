import Mathematics212.Grid.AntitoneGapRemez
import Mathematics212.Gevrey.Moments
import Mathematics212.Gevrey.CoefficientProfile
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Reciprocal-Grid Gevrey-1 Asymptotic Expansion

Consolidates the finite reciprocal Taylor remainder, additive family-independent
remainder series majorant, and full complex Gevrey-1 asymptotic expansion on the
open disk `‖u‖ < R` with sharp V. A. Markov (1892) remainder constant
`(7 * C / (6 * d)) * (27 * L / d^3)^p * p! / n^p` matching the coefficient profile
base `27 * L / d^3` identically:

1. Finite Lagrange remainder (`reciprocal_polynomial_lagrange`) and sharp
   small-degree / large-degree bounds (`polynomial_reciprocal_taylor_remainder_bound`,
   `polynomial_reciprocal_large_degree_remainder_bound`);
2. Family-independent additive majorant `reciprocalRemainderMajorant` and
   `polynomial_reciprocal_family_remainder_gevrey`;
3. `polynomial_reciprocal_gevrey_expansion` (positive-index `1 + ∑_{m ≥ 1}` form);
4. `polynomial_reciprocal_gevrey_expansion_zero_indexed` (`q_n(u) = ∑' m, P m (1/n) * u^m`);
5. `polynomial_reciprocal_gevrey_expansion_complex` (lossless complex polynomial family);
6. `polynomial_reciprocal_gevrey_expansion_explicit` and
   `polynomial_reciprocal_gevrey_expansion_complex_explicit` (explicit `L = ⌈25 / δ^2⌉₊`,
   rate `3250 / δ^5`).
-/

noncomputable section
namespace Mathematics212

section TaylorRemainder

open Set Polynomial

/-- Analytic and algebraic iterated derivatives agree. -/
lemma reciprocal_iteratedDeriv_eval (P : Polynomial ℝ) (s : ℕ) :
    iteratedDeriv s (fun x : ℝ => P.eval x) =
      fun x => ((Polynomial.derivative^[s]) P).eval x := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    simp only [Polynomial.deriv, Function.iterate_succ_apply']

/-- The normalized derivatives used by the profiles really are coefficients. -/
lemma reciprocal_normalized_derivative_coeff (P : Polynomial ℝ) (s : ℕ) :
    ((Polynomial.derivative^[s]) P).eval 0 / (s.factorial : ℝ) = P.coeff s := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative]
  simp only [zero_add, Nat.descFactorial_self, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity : (s.factorial : ℝ) ≠ 0)

private lemma polynomial_contDiff (P : Polynomial ℝ) (s : WithTop ℕ∞) :
    ContDiff ℝ s (fun x : ℝ => P.eval x) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simpa using hP.add hQ
  | monomial n a => simpa using contDiff_const.mul (contDiff_id.pow n)

private lemma within_derivative_polynomial (P : Polynomial ℝ) (s : ℕ)
    {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b) :
    iteratedDerivWithin s (fun t : ℝ => P.eval t) (Icc a b) x =
      ((Polynomial.derivative^[s]) P).eval x := by
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
    (polynomial_contDiff P s).contDiffAt hx, reciprocal_iteratedDeriv_eval]

/-- Exact coefficient form of the actual Taylor polynomial, including order zero. -/
lemma reciprocal_taylorWithinEval (P : Polynomial ℝ) (q : ℕ)
    {b : ℝ} (hb : 0 < b) (x : ℝ) :
    taylorWithinEval (fun t : ℝ => P.eval t) q (Icc 0 b) 0 x =
      ∑ s ∈ Finset.range (q + 1), P.coeff s * x ^ s := by
  rw [taylor_within_apply]
  apply Finset.sum_congr rfl
  intro s _
  rw [within_derivative_polynomial P s hb ⟨le_rfl, hb.le⟩]
  have hc := reciprocal_normalized_derivative_coeff P s
  simp only [sub_zero, smul_eq_mul]
  rw [← hc]
  ring

/-- Lagrange's theorem with `p` terms, expressed in polynomial coefficients.
The witness is in the open segment; no remainder estimate is assumed. -/
theorem reciprocal_polynomial_lagrange (P : Polynomial ℝ) (p : ℕ)
    (hp : 0 < p) {x : ℝ} (hx : 0 < x) :
    ∃ y ∈ Ioo (0 : ℝ) x,
      P.eval x - (∑ s ∈ Finset.range p, P.coeff s * x ^ s) =
        (x ^ p / (p.factorial : ℝ)) *
          ((Polynomial.derivative^[p]) P).eval y := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  have hfull : ContDiffOn ℝ (q + 1) (fun t : ℝ => P.eval t) (Icc 0 x) :=
    (polynomial_contDiff P (q + 1)).contDiffOn
  obtain ⟨y, hy, heq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (ne_of_lt hx) (by simpa only [uIcc_of_le hx.le] using hfull)
  rw [uIoo_of_lt hx] at hy
  rw [uIcc_of_le hx.le, reciprocal_taylorWithinEval P q hx,
    reciprocal_iteratedDeriv_eval, sub_zero] at heq
  refine ⟨y, hy, ?_⟩
  calc
    _ = _ := heq
    _ = _ := by simp only [Nat.succ_eq_add_one]; ring

/-- Above the degree the finite Taylor remainder vanishes identically. -/
theorem reciprocal_taylor_remainder_zero (P : Polynomial ℝ) (m p : ℕ)
    (hdegree : P.natDegree ≤ m) (hmp : m < p) {x : ℝ} (hx : 0 < x) :
    P.eval x - (∑ s ∈ Finset.range p, P.coeff s * x ^ s) = 0 := by
  obtain ⟨y, _, heq⟩ := reciprocal_polynomial_lagrange P p (by omega) hx
  rw [Polynomial.iterate_derivative_eq_zero (hdegree.trans_lt hmp)] at heq
  simpa using heq

/-- The small-degree reciprocal Gevrey-1 remainder, retaining `(2p)!` and the sharp
V. A. Markov (1892) `4 * L` constant.
The sample assumption is on every positive reciprocal, not the target alone. -/
theorem polynomial_reciprocal_taylor_remainder_bound
    (P : Polynomial ℝ) (B : ℝ) (L m n p : ℕ)
    (hB : 0 < B) (hL : 0 < L) (hm : 0 < m) (hn : 0 < n) (hp : 0 < p)
    (hsmall : L * m ≤ n) (hdegree : P.natDegree ≤ m)
    (hsample : ∀ k : ℕ, 0 < k → |P.eval (1 / (k : ℝ))| ≤ B) :
    |P.eval (1 / (n : ℝ)) -
      (∑ s ∈ Finset.range p, P.coeff s * (1 / (n : ℝ)) ^ s)| ≤
      Real.exp (2 * (m : ℝ) / Real.sqrt (L : ℝ)) * B *
        (4 * (L : ℝ)) ^ p * (m : ℝ) ^ (3 * p) /
          (((2 * p).factorial : ℝ) * (n : ℝ) ^ p) := by
  have hx : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  by_cases hpm : p ≤ m
  · obtain ⟨y, hy, heq⟩ := reciprocal_polynomial_lagrange P p hp hx
    have hcast : (L : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsmall
    have hsegment : y ∈ Icc (0 : ℝ) (1 / ((L : ℝ) * (m : ℝ))) := by
      refine ⟨hy.1.le, hy.2.le.trans ?_⟩
      exact one_div_le_one_div_of_le (by positivity) hcast
    have hd := polynomial_reciprocal_sample_factorial_bound
      P B L m p hB hL hm hpm hdegree hsample hsegment
    rw [heq, abs_mul, abs_div, abs_of_pos (pow_pos hx p),
      abs_of_pos (by positivity : (0 : ℝ) < (p.factorial : ℝ))]
    calc
      (1 / (n : ℝ)) ^ p / (p.factorial : ℝ) *
          |((Polynomial.derivative^[p]) P).eval y| =
          (|((Polynomial.derivative^[p]) P).eval y| / (p.factorial : ℝ)) *
            (1 / (n : ℝ)) ^ p := by ring
      _ ≤ ((Real.exp (2 * (m : ℝ) / Real.sqrt (L : ℝ)) * B) *
            (((4 * (L : ℝ)) ^ p * (m : ℝ) ^ (3 * p)) /
              ((2 * p).factorial : ℝ))) * (1 / (n : ℝ)) ^ p :=
        mul_le_mul_of_nonneg_right hd (by positivity)
      _ = _ := by rw [div_pow, one_pow]; ring
  · rw [reciprocal_taylor_remainder_zero P m p hdegree (by omega) hx, abs_zero]
    positivity

/-- Sharp endpoint coefficient control at zero (`4 * L` via `markov_reciprocal_endpoint_factorial_bound`),
including orders strictly above the degree. -/
lemma reciprocal_coefficient_bound (P : Polynomial ℝ) (B : ℝ) (L m s : ℕ)
    (hB : 0 < B) (hL : 0 < L) (hm : 0 < m)
    (hdegree : P.natDegree ≤ m)
    (hsample : ∀ k : ℕ, 0 < k → |P.eval (1 / (k : ℝ))| ≤ B) :
    |P.coeff s| ≤ (Real.exp (2 * (m : ℝ) / Real.sqrt (L : ℝ)) * B) *
      (((4 * (L : ℝ)) ^ s * (m : ℝ) ^ (3 * s)) / ((2 * s).factorial : ℝ)) := by
  by_cases hs : s ≤ m
  · have hb := polynomial_reciprocal_endpoint_factorial_bound
      P B L m s hB hL hm hs hdegree hsample
    rw [← reciprocal_normalized_derivative_coeff P s, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < (s.factorial : ℝ))]
    exact hb
  · have hc0 : P.coeff s = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (hdegree.trans_lt (Nat.lt_of_not_ge hs))
    rw [hc0, abs_zero]
    positivity

/-- Direct large-degree estimate using the sharp `4 * L` endpoint coefficient bound at zero.
No restriction `p ≤ m` is imposed; coefficients above the degree vanish. -/
theorem polynomial_reciprocal_large_degree_remainder_bound
    (P : Polynomial ℝ) (B : ℝ) (L m n p : ℕ)
    (hB : 0 < B) (hL : 0 < L) (hm : 0 < m) (hn : 0 < n)
    (hlarge : n ≤ L * m) (hdegree : P.natDegree ≤ m)
    (hsample : ∀ k : ℕ, 0 < k → |P.eval (1 / (k : ℝ))| ≤ B) :
    (n : ℝ) ^ p * |P.eval (1 / (n : ℝ)) -
      (∑ s ∈ Finset.range p, P.coeff s * (1 / (n : ℝ)) ^ s)| ≤
      B * (L : ℝ) ^ p * (m : ℝ) ^ p +
        Real.exp (2 * (m : ℝ) / Real.sqrt (L : ℝ)) * B * (L : ℝ) ^ p *
          ∑ s ∈ Finset.range p,
            (4 : ℝ) ^ s * (m : ℝ) ^ (p + 2 * s) / ((2 * s).factorial : ℝ) := by
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
  have hnm : (n : ℝ) ≤ (L : ℝ) * (m : ℝ) := by exact_mod_cast hlarge
  have hterm (s : ℕ) (hs : s ∈ Finset.range p) :
      (n : ℝ) ^ p * |P.coeff s * (1 / (n : ℝ)) ^ s| ≤
        Real.exp (2 * (m : ℝ) / Real.sqrt (L : ℝ)) * B * (L : ℝ) ^ p *
          ((4 : ℝ) ^ s * (m : ℝ) ^ (p + 2 * s) / ((2 * s).factorial : ℝ)) := by
    have hsp : s ≤ p := (Finset.mem_range.mp hs).le
    have he : p = s + (p - s) := by omega
    have hmexp : 3 * s + (p - s) = p + 2 * s := by omega
    have hb := reciprocal_coefficient_bound P B L m s hB hL hm hdegree hsample
    calc
      _ = |P.coeff s| * (n : ℝ) ^ (p - s) := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / (n : ℝ)) ^ s)]
        conv_lhs => rw [he, pow_add]
        rw [div_pow, one_pow]
        field_simp [ne_of_gt hnreal]
      _ ≤ ((Real.exp (2 * (m : ℝ) / Real.sqrt (L : ℝ)) * B) *
          (((4 * (L : ℝ)) ^ s * (m : ℝ) ^ (3 * s)) / ((2 * s).factorial : ℝ))) *
            ((L : ℝ) * (m : ℝ)) ^ (p - s) := by
        exact mul_le_mul hb (by gcongr) (by positivity) (by positivity)
      _ = _ := by
        rw [mul_pow (4 : ℝ) (L : ℝ) s, mul_pow (L : ℝ) (m : ℝ) (p - s)]
        have hLp : (L : ℝ) ^ s * (L : ℝ) ^ (p - s) = (L : ℝ) ^ p := by
          rw [← pow_add, ← he]
        have hmp : (m : ℝ) ^ (3 * s) * (m : ℝ) ^ (p - s) =
            (m : ℝ) ^ (p + 2 * s) := by rw [← pow_add, hmexp]
        calc
          ((Real.exp (2 * (m : ℝ) / Real.sqrt (L : ℝ)) * B) *
              (((4 : ℝ) ^ s * (L : ℝ) ^ s * (m : ℝ) ^ (3 * s)) / ((2 * s).factorial : ℝ))) *
                ((L : ℝ) ^ (p - s) * (m : ℝ) ^ (p - s))
              = (Real.exp (2 * (m : ℝ) / Real.sqrt (L : ℝ)) * B) *
                  ((L : ℝ) ^ s * (L : ℝ) ^ (p - s)) *
                  ((4 : ℝ) ^ s * ((m : ℝ) ^ (3 * s) * (m : ℝ) ^ (p - s)) /
                    ((2 * s).factorial : ℝ)) := by ring
          _ = _ := by rw [hLp, hmp]
  calc
    _ ≤ (n : ℝ) ^ p * (|P.eval (1 / (n : ℝ))| +
        ∑ s ∈ Finset.range p, |P.coeff s * (1 / (n : ℝ)) ^ s|) := by
      gcongr
      exact (abs_sub _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
    _ = (n : ℝ) ^ p * |P.eval (1 / (n : ℝ))| +
        ∑ s ∈ Finset.range p, (n : ℝ) ^ p * |P.coeff s * (1 / (n : ℝ)) ^ s| := by
      rw [mul_add, Finset.mul_sum]
    _ ≤ B * (L : ℝ) ^ p * (m : ℝ) ^ p +
        ∑ s ∈ Finset.range p,
          Real.exp (2 * (m : ℝ) / Real.sqrt (L : ℝ)) * B * (L : ℝ) ^ p *
            ((4 : ℝ) ^ s * (m : ℝ) ^ (p + 2 * s) / ((2 * s).factorial : ℝ)) := by
      apply add_le_add
      · calc
          _ ≤ ((L : ℝ) * (m : ℝ)) ^ p * B :=
            mul_le_mul (by gcongr) (hsample n hn) (abs_nonneg _) (by positivity)
          _ = _ := by rw [mul_pow]; ring
      · exact Finset.sum_le_sum hterm
    _ = _ := by rw [Finset.mul_sum]

end TaylorRemainder

section RemainderSeries

/-- Sum the tight mixed moments before collapsing the finite Taylor-order sum
with the sharp `4 * L` endpoint factor: `4^s * (9/4)^s = 9^s`. -/
lemma reciprocal_mixed_remainder_series (p : ℕ) {σ : ℝ}
    (hσ : 0 ≤ σ) (hσ1 : σ < 1) :
    Summable (fun k : ℕ => ∑ s ∈ Finset.range p,
      (4 : ℝ) ^ s * ((((k + 1 : ℕ) : ℝ) ^ (p + 2 * s) * σ ^ (k + 1)) /
        ((2 * s).factorial : ℝ))) ∧
    (∑' k : ℕ, ∑ s ∈ Finset.range p,
      (4 : ℝ) ^ s * ((((k + 1 : ℕ) : ℝ) ^ (p + 2 * s) * σ ^ (k + 1)) /
        ((2 * s).factorial : ℝ))) ≤
      1 / (8 * (1 - σ)) * (27 / (1 - σ) ^ 3) ^ p * (p.factorial : ℝ) := by
  have hs (s : ℕ) (_hs : s ∈ Finset.range p) :=
    (mixed_geometric_gevrey_moment p s hσ hσ1).1.mul_left ((4 : ℝ) ^ s)
  refine ⟨summable_sum hs, ?_⟩
  rw [Summable.tsum_finsetSum hs]
  calc
    _ ≤ ∑ s ∈ Finset.range p, (4 : ℝ) ^ s *
        ((3 : ℝ) ^ p * (9 / 4 : ℝ) ^ s * (p.factorial : ℝ) / (1 - σ) ^ (p + 2 * s + 1)) := by
      apply Finset.sum_le_sum
      intro s _
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (mixed_geometric_gevrey_moment p s hσ hσ1).2 (by positivity)
    _ = ((3 : ℝ) ^ p * (p.factorial : ℝ)) *
        ∑ s ∈ Finset.range p, (9 : ℝ) ^ s / (1 - σ) ^ (p + 2 * s + 1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      have h9 : (4 : ℝ) ^ s * (9 / 4 : ℝ) ^ s = (9 : ℝ) ^ s := by
        rw [← mul_pow]; norm_num
      calc
        (4 : ℝ) ^ s * ((3 : ℝ) ^ p * (9 / 4 : ℝ) ^ s * (p.factorial : ℝ) / (1 - σ) ^ (p + 2 * s + 1))
            = (3 : ℝ) ^ p * (p.factorial : ℝ) * (((4 : ℝ) ^ s * (9 / 4 : ℝ) ^ s) / (1 - σ) ^ (p + 2 * s + 1)) := by
          ring
        _ = (3 : ℝ) ^ p * (p.factorial : ℝ) * ((9 : ℝ) ^ s / (1 - σ) ^ (p + 2 * s + 1)) := by rw [h9]
    _ ≤ ((3 : ℝ) ^ p * (p.factorial : ℝ)) *
        (1 / (8 * (1 - σ)) * (9 / (1 - σ) ^ 3) ^ p) :=
      mul_le_mul_of_nonneg_left (finite_mixed_geometric_bound_tight p hσ hσ1) (by positivity)
    _ = 1 / (8 * (1 - σ)) * (27 / (1 - σ) ^ 3) ^ p * (p.factorial : ℝ) := by
      have h27 : (3 : ℝ) ^ p * (9 / (1 - σ) ^ 3) ^ p = (27 / (1 - σ) ^ 3) ^ p := by
        rw [← mul_pow]; congr 1; ring
      calc
        _ = 1 / (8 * (1 - σ)) * ((3 : ℝ) ^ p * (9 / (1 - σ) ^ 3) ^ p) * (p.factorial : ℝ) := by ring
        _ = _ := by rw [h27]

/-- Family-independent additive pointwise majorant `(S_k + T_k + U_k) / n^p` for the
`k`-th reciprocal Taylor remainder term. Because it depends only on `(C, R, r, L, n, p)`,
both real and imaginary parts of a complex polynomial family share the same majorant. -/
def reciprocalRemainderMajorant (C R r : ℝ) (L n p k : ℕ) : ℝ :=
  let σ := (r / R) * Real.exp (2 / Real.sqrt (L : ℝ))
  let S := (C * (4 * (L : ℝ)) ^ p / ((2 * p).factorial : ℝ)) *
    (((k + 1 : ℕ) : ℝ) ^ (3 * p) * σ ^ (k + 1))
  let T := C * (L : ℝ) ^ p * (((k + 1 : ℕ) : ℝ) ^ p * σ ^ (k + 1))
  let U := C * (L : ℝ) ^ p * ∑ s ∈ Finset.range p, (4 : ℝ) ^ s *
    ((((k + 1 : ℕ) : ℝ) ^ (p + 2 * s) * σ ^ (k + 1)) / ((2 * s).factorial : ℝ))
  (S + T + U) / (n : ℝ) ^ p

lemma reciprocalRemainderMajorant_nonneg {C R r : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R) (hr : 0 ≤ r)
    (L n p k : ℕ) :
    0 ≤ reciprocalRemainderMajorant C R r L n p k := by
  unfold reciprocalRemainderMajorant
  have hσ : 0 ≤ (r / R) * Real.exp (2 / Real.sqrt (L : ℝ)) := by positivity
  have hU : 0 ≤ ∑ s ∈ Finset.range p, (4 : ℝ) ^ s *
      ((((k + 1 : ℕ) : ℝ) ^ (p + 2 * s) *
        ((r / R) * Real.exp (2 / Real.sqrt (L : ℝ))) ^ (k + 1)) / ((2 * s).factorial : ℝ)) :=
    Finset.sum_nonneg fun _ _ => by positivity
  positivity

/-- Pointwise dominance of the `k`-th reciprocal Taylor remainder by
`reciprocalRemainderMajorant`. -/
lemma polynomial_reciprocal_remainder_le_majorant
    (P : ℕ → Polynomial ℝ) (L n p k : ℕ) {C R r : ℝ}
    (hC : 0 < C) (hR : 0 < R) (hr : 0 ≤ r) (hL : 0 < L)
    (hn : 0 < n) (hp : 0 < p)
    (hdegree : (P (k + 1)).natDegree ≤ k + 1)
    (hsample : ∀ j : ℕ, 0 < j → |(P (k + 1)).eval (1 / (j : ℝ))| ≤ C * (1 / R) ^ (k + 1)) :
    |(P (k + 1)).eval (1 / (n : ℝ)) -
      (∑ s ∈ Finset.range p, (P (k + 1)).coeff s * (1 / (n : ℝ)) ^ s)| * r ^ (k + 1) ≤
      reciprocalRemainderMajorant C R r L n p k := by
  let σ := (r / R) * Real.exp (2 / Real.sqrt (L : ℝ))
  let m := k + 1
  have hm : 0 < m := Nat.succ_pos k
  have hnpos : (0 : ℝ) < (n : ℝ) ^ p := by positivity
  have hB : 0 < C * (1 / R) ^ m := by positivity
  have hw := reciprocal_exponential_weight m r R (L : ℝ)
  have he : (1 : ℝ) ≤ Real.exp (2 * (m : ℝ) / Real.sqrt (L : ℝ)) :=
    Real.one_le_exp_iff.mpr (by positivity)
  have hweight : C * (1 / R) ^ m * r ^ m ≤ C * σ ^ m := by
    calc
      _ ≤ Real.exp (2 * (m : ℝ) / Real.sqrt (L : ℝ)) * (C * (1 / R) ^ m * r ^ m) :=
        le_mul_of_one_le_left (by positivity) he
      _ = _ := by dsimp [σ]; rw [← hw]; ring
  let S := (C * (4 * (L : ℝ)) ^ p / ((2 * p).factorial : ℝ)) * ((m : ℝ) ^ (3 * p) * σ ^ m)
  let T := C * (L : ℝ) ^ p * ((m : ℝ) ^ p * σ ^ m)
  let U := C * (L : ℝ) ^ p * ∑ s ∈ Finset.range p, (4 : ℝ) ^ s *
    (((m : ℝ) ^ (p + 2 * s) * σ ^ m) / ((2 * s).factorial : ℝ))
  have hσ0 : 0 ≤ σ := by dsimp [σ]; positivity
  have hmul : (n : ℝ) ^ p *
      (|(P m).eval (1 / (n : ℝ)) -
        (∑ s ∈ Finset.range p, (P m).coeff s * (1 / (n : ℝ)) ^ s)| * r ^ m) ≤ S + T + U := by
    by_cases hsmall : L * m ≤ n
    · have hb := polynomial_reciprocal_taylor_remainder_bound (P m)
        (C * (1 / R) ^ m) L m n p hB hL hm hn hp hsmall hdegree hsample
      have hb' := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hb hnpos.le) (pow_nonneg hr m)
      have heq : (n : ℝ) ^ p *
          (Real.exp (2 * (m : ℝ) / Real.sqrt (L : ℝ)) * (C * (1 / R) ^ m) *
            (4 * (L : ℝ)) ^ p * (m : ℝ) ^ (3 * p) /
              (((2 * p).factorial : ℝ) * (n : ℝ) ^ p)) * r ^ m = S := by
        dsimp [S, σ]
        rw [← hw]
        field_simp [ne_of_gt hnpos]
      rw [heq] at hb'
      have ht0 : 0 ≤ T := by dsimp [T]; positivity
      have hu0 : 0 ≤ U := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
      linarith [show (n : ℝ) ^ p * (|(P m).eval (1 / (n : ℝ)) -
          (∑ s ∈ Finset.range p, (P m).coeff s * (1 / (n : ℝ)) ^ s)| * r ^ m) =
        (n : ℝ) ^ p * |(P m).eval (1 / (n : ℝ)) -
          (∑ s ∈ Finset.range p, (P m).coeff s * (1 / (n : ℝ)) ^ s)| * r ^ m by ring]
    · have hb := polynomial_reciprocal_large_degree_remainder_bound (P m)
        (C * (1 / R) ^ m) L m n p hB hL hm hn (by omega) hdegree hsample
      have hb' := mul_le_mul_of_nonneg_right hb (pow_nonneg hr m)
      have heq : (Real.exp (2 * (m : ℝ) / Real.sqrt (L : ℝ)) *
          (C * (1 / R) ^ m) * (L : ℝ) ^ p *
            ∑ s ∈ Finset.range p,
              (4 : ℝ) ^ s * (m : ℝ) ^ (p + 2 * s) / ((2 * s).factorial : ℝ)) * r ^ m = U := by
        dsimp [U, σ]
        rw [← hw]
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => by ring
      have ht : (C * (1 / R) ^ m * (L : ℝ) ^ p * (m : ℝ) ^ p) * r ^ m ≤ T := by
        calc
          _ = (C * (1 / R) ^ m * r ^ m) * ((L : ℝ) ^ p * (m : ℝ) ^ p) := by ring
          _ ≤ (C * σ ^ m) * ((L : ℝ) ^ p * (m : ℝ) ^ p) :=
            mul_le_mul_of_nonneg_right hweight (by positivity)
          _ = T := by dsimp [T]; ring
      rw [add_mul, heq] at hb'
      have hs0 : 0 ≤ S := by dsimp [S]; positivity
      linarith [show (n : ℝ) ^ p * (|(P m).eval (1 / (n : ℝ)) -
          (∑ s ∈ Finset.range p, (P m).coeff s * (1 / (n : ℝ)) ^ s)| * r ^ m) =
        (n : ℝ) ^ p * |(P m).eval (1 / (n : ℝ)) -
          (∑ s ∈ Finset.range p, (P m).coeff s * (1 / (n : ℝ)) ^ s)| * r ^ m by ring]
  change _ ≤ (S + T + U) / (n : ℝ) ^ p
  rw [le_div_iff₀' hnpos]
  exact hmul

/-- Summability and sharp Gevrey-1 total bound `(7 * C / (6 * d)) * (27 * L / d^3)^p * p! / n^p`
for `reciprocalRemainderMajorant` (`1 + 1/27 + 1/8 = 251/216 < 7/6`). -/
theorem reciprocalRemainderMajorant_summable_and_le
    (L n p : ℕ) {C R r : ℝ}
    (hC : 0 < C) (hR : 0 < R) (hr : 0 ≤ r) (hn : 0 < n) (hp : 0 < p)
    (hσ : (r / R) * Real.exp (2 / Real.sqrt (L : ℝ)) < 1) :
    Summable (reciprocalRemainderMajorant C R r L n p) ∧
    (∑' k : ℕ, reciprocalRemainderMajorant C R r L n p k) ≤
      7 * C / (6 * (1 - (r / R) * Real.exp (2 / Real.sqrt (L : ℝ)))) *
        (27 * (L : ℝ) /
          (1 - (r / R) * Real.exp (2 / Real.sqrt (L : ℝ))) ^ 3) ^ p *
            (p.factorial : ℝ) / (n : ℝ) ^ p := by
  let σ := (r / R) * Real.exp (2 / Real.sqrt (L : ℝ))
  let d := 1 - σ
  have hσ0 : 0 ≤ σ := mul_nonneg (div_nonneg hr hR.le) (Real.exp_pos _).le
  have hd : 0 < d := sub_pos.mpr hσ
  have hd1 : d ≤ 1 := by dsimp [d]; linarith
  have hd2 : d ^ 2 ≤ 1 := by nlinarith
  have hnpos : (0 : ℝ) < (n : ℝ) ^ p := by positivity
  let S : ℕ → ℝ := fun k => (C * (4 * (L : ℝ)) ^ p / ((2 * p).factorial : ℝ)) *
    (((k + 1 : ℕ) : ℝ) ^ (3 * p) * σ ^ (k + 1))
  let T : ℕ → ℝ := fun k => C * (L : ℝ) ^ p * (((k + 1 : ℕ) : ℝ) ^ p * σ ^ (k + 1))
  let U : ℕ → ℝ := fun k => C * (L : ℝ) ^ p * ∑ s ∈ Finset.range p, (4 : ℝ) ^ s *
    ((((k + 1 : ℕ) : ℝ) ^ (p + 2 * s) * σ ^ (k + 1)) / ((2 * s).factorial : ℝ))
  obtain ⟨hS, bS⟩ := cubic_geometric_gevrey_majorant_of_scale S p hC.le
    (by norm_num : (0 : ℝ) ≤ 4) (Nat.cast_nonneg L) hσ0 hσ
    (fun k => by dsimp [S]; positivity) (fun _ => le_rfl)
  obtain ⟨hmoment, bmoment⟩ := geometric_power_moment p hσ0 hσ
  have hT : Summable T := hmoment.mul_left (C * (L : ℝ) ^ p)
  obtain ⟨hmixed, bmixed⟩ := reciprocal_mixed_remainder_series p hσ0 hσ
  have hU : Summable U := hmixed.mul_left (C * (L : ℝ) ^ p)
  let H := C / d * (27 * (L : ℝ) / d ^ 3) ^ p * (p.factorial : ℝ)
  have hH_nn : 0 ≤ H := by dsimp [H]; positivity
  have bS' : (∑' k, S k) ≤ H := by
    simpa only [H, d, σ, show (27 / 4 : ℝ) * 4 * (L : ℝ) = 27 * (L : ℝ) by ring] using bS
  have bT : (∑' k, T k) ≤ (1 / 27 : ℝ) * H := by
    change (∑' k, C * (L : ℝ) ^ p * _) ≤ _
    rw [tsum_mul_left]
    have hbaseT : (L : ℝ) / d ≤ (1 / 27 : ℝ) * (27 * (L : ℝ) / d ^ 3) := by
      have hLp : 0 ≤ (L : ℝ) := Nat.cast_nonneg L
      calc
        (L : ℝ) / d = ((L : ℝ) * d ^ 2) / d ^ 3 := by field_simp [hd.ne']
        _ ≤ (L : ℝ) / d ^ 3 := div_le_div_of_nonneg_right (by nlinarith) (by positivity)
        _ = (1 / 27 : ℝ) * (27 * (L : ℝ) / d ^ 3) := by ring
    have hpow27 : ((1 / 27 : ℝ) ^ p) ≤ 1 / 27 := by
      obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
      rw [pow_succ']
      exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
    calc
      _ ≤ C * (L : ℝ) ^ p * ((p.factorial : ℝ) / d ^ (p + 1)) :=
        mul_le_mul_of_nonneg_left bmoment (by positivity)
      _ = C / d * ((L : ℝ) / d) ^ p * (p.factorial : ℝ) := by
        rw [div_pow, pow_succ]; field_simp [hd.ne']
      _ ≤ C / d * ((1 / 27 : ℝ) * (27 * (L : ℝ) / d ^ 3)) ^ p * (p.factorial : ℝ) := by gcongr
      _ = (1 / 27 : ℝ) ^ p * H := by dsimp [H]; rw [mul_pow]; ring
      _ ≤ (1 / 27 : ℝ) * H := mul_le_mul_of_nonneg_right hpow27 hH_nn
  have bU : (∑' k, U k) ≤ (1 / 8 : ℝ) * H := by
    change (∑' k, C * (L : ℝ) ^ p * _) ≤ _
    rw [tsum_mul_left]
    calc
      _ ≤ C * (L : ℝ) ^ p * (1 / (8 * d) * (27 / d ^ 3) ^ p * (p.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left bmixed (by positivity)
      _ = (1 / 8 : ℝ) * H := by
        dsimp [H]
        have hp27 : (L : ℝ) ^ p * (27 / d ^ 3) ^ p = (27 * (L : ℝ) / d ^ 3) ^ p := by
          rw [← mul_pow]; congr 1; ring
        calc
          _ = (1 / 8 : ℝ) * (C / d * ((L : ℝ) ^ p * (27 / d ^ 3) ^ p) * (p.factorial : ℝ)) := by
            field_simp [hd.ne']
          _ = _ := by rw [hp27]
  have hsum_num : Summable (fun k => S k + T k + U k) := (hS.add hT).add hU
  have hsum : Summable (reciprocalRemainderMajorant C R r L n p) :=
    hsum_num.div_const ((n : ℝ) ^ p)
  refine ⟨hsum, ?_⟩
  change (∑' k, (S k + T k + U k) / (n : ℝ) ^ p) ≤ _
  rw [tsum_div_const, (hS.add hT).tsum_add hU, hS.tsum_add hT]
  have htot : (∑' k, S k) + (∑' k, T k) + (∑' k, U k) ≤ (7 / 6 : ℝ) * H := by linarith
  calc
    ((∑' k, S k) + (∑' k, T k) + (∑' k, U k)) / (n : ℝ) ^ p
        ≤ ((7 / 6 : ℝ) * H) / (n : ℝ) ^ p := div_le_div_of_nonneg_right htot hnpos.le
    _ = 7 * C / (6 * d) * (27 * (L : ℝ) / d ^ 3) ^ p * (p.factorial : ℝ) / (n : ℝ) ^ p := by
      dsimp [H]; field_simp [hd.ne', hnpos.ne']

/-- Original sample and degree hypotheses imply convergence and the sharp
uniform Gevrey-1 bound `(7 * C / (6 * d)) * (27 * L / d^3)^p * p! / n^p` for the
absolute weighted real remainder. -/
theorem polynomial_reciprocal_family_remainder_gevrey
    (P : ℕ → Polynomial ℝ) (L n p : ℕ) {C R r : ℝ}
    (hC : 0 < C) (hR : 0 < R) (hr : 0 ≤ r) (hL : 0 < L)
    (hn : 0 < n) (hp : 0 < p)
    (hdegree : ∀ m, 0 < m → (P m).natDegree ≤ m)
    (hsample : ∀ m, 0 < m → ∀ k : ℕ, 0 < k →
      |(P m).eval (1 / (k : ℝ))| ≤ C * (1 / R) ^ m)
    (hσ : (r / R) * Real.exp (2 / Real.sqrt (L : ℝ)) < 1) :
    Summable (fun k : ℕ =>
      |(P (k + 1)).eval (1 / (n : ℝ)) -
        (∑ s ∈ Finset.range p, (P (k + 1)).coeff s * (1 / (n : ℝ)) ^ s)| *
          r ^ (k + 1)) ∧
    (∑' k : ℕ, |(P (k + 1)).eval (1 / (n : ℝ)) -
      (∑ s ∈ Finset.range p, (P (k + 1)).coeff s * (1 / (n : ℝ)) ^ s)| *
        r ^ (k + 1)) ≤
      7 * C / (6 * (1 - (r / R) * Real.exp (2 / Real.sqrt (L : ℝ)))) *
        (27 * (L : ℝ) /
          (1 - (r / R) * Real.exp (2 / Real.sqrt (L : ℝ))) ^ 3) ^ p *
            (p.factorial : ℝ) / (n : ℝ) ^ p := by
  obtain ⟨hmaj_sum, hmaj_le⟩ :=
    reciprocalRemainderMajorant_summable_and_le L n p hC hR hr hn hp hσ
  have hpoint (k : ℕ) := polynomial_reciprocal_remainder_le_majorant P L n p k
    hC hR hr hL hn hp (hdegree (k + 1) (Nat.succ_pos k)) (hsample (k + 1) (Nat.succ_pos k))
  have ha : Summable (fun k : ℕ =>
      |(P (k + 1)).eval (1 / (n : ℝ)) -
        (∑ s ∈ Finset.range p, (P (k + 1)).coeff s * (1 / (n : ℝ)) ^ s)| *
          r ^ (k + 1)) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hpoint hmaj_sum
  exact ⟨ha, (ha.tsum_le_tsum hpoint hmaj_sum).trans hmaj_le⟩

end RemainderSeries

open Polynomial

/-- Sampled series, indexed by positive polynomial degree. -/
def reciprocalSampledFunction (P : ℕ → Polynomial ℝ) (n : ℕ) (u : ℂ) : ℂ :=
  1 + ∑' k : ℕ, (((P (k + 1)).eval (1 / (n : ℝ)) : ℝ) : ℂ) * u ^ (k + 1)

/-- Truncation with the degree-zero constant written explicitly. -/
def reciprocalProfileExpansion (P : ℕ → Polynomial ℝ) (n p : ℕ) (u : ℂ) : ℂ :=
  1 + ∑ s ∈ Finset.range p,
    reciprocalCoefficientProfile P s u * ((1 / (n : ℝ) : ℝ) : ℂ) ^ s

/-- Original sample bounds alone give absolute convergence on the open disk. -/
theorem reciprocal_sampled_summable
    (P : ℕ → Polynomial ℝ) (n : ℕ) {C R : ℝ} {u : ℂ}
    (hR : 0 < R) (hn : 0 < n) (hu : ‖u‖ < R)
    (hsample : ∀ m, 0 < m → ∀ k : ℕ, 0 < k →
      |(P m).eval (1 / (k : ℝ))| ≤ C * (1 / R) ^ m) :
    Summable (fun k : ℕ =>
      ‖(((P (k + 1)).eval (1 / (n : ℝ)) : ℝ) : ℂ) * u ^ (k + 1)‖) := by
  have hratio : ‖u‖ / R < 1 := (div_lt_one hR).2 hu
  have hg := (geometric_power_moment 0 (div_nonneg (norm_nonneg u) hR.le) hratio).1
  simp only [pow_zero, one_mul] at hg
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (hg.mul_left C)
  intro k
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ (C * (1 / R) ^ (k + 1)) * ‖u‖ ^ (k + 1) :=
      mul_le_mul_of_nonneg_right (hsample (k + 1) (Nat.succ_pos k) n hn)
        (by positivity)
    _ = C * (‖u‖ / R) ^ (k + 1) := by
      simp only [div_eq_mul_inv, mul_pow, one_mul]
      ring

/-- The finite Taylor sum may be interchanged with the degree series because
all coefficient-profile series converge. The two explicit constants cancel. -/
theorem reciprocal_complex_remainder_identity
    (P : ℕ → Polynomial ℝ) (n p : ℕ) (u : ℂ)
    (hsample : Summable (fun k : ℕ =>
      (((P (k + 1)).eval (1 / (n : ℝ)) : ℝ) : ℂ) * u ^ (k + 1)))
    (hprofile : ∀ s, Summable (fun k => reciprocalProfileTerm P s k u)) :
    reciprocalSampledFunction P n u - reciprocalProfileExpansion P n p u =
      ∑' k : ℕ, (((P (k + 1)).eval (1 / (n : ℝ)) -
        ∑ s ∈ Finset.range p, (P (k + 1)).coeff s * (1 / (n : ℝ)) ^ s : ℝ) : ℂ) *
          u ^ (k + 1) := by
  have hf (s : ℕ) (_hs : s ∈ Finset.range p) :=
    (hprofile s).mul_right (((1 / (n : ℝ) : ℝ) : ℂ) ^ s)
  have hfinite := summable_sum hf
  have hexchange :
      (∑' k : ℕ, ∑ s ∈ Finset.range p,
        reciprocalProfileTerm P s k u * ((1 / (n : ℝ) : ℝ) : ℂ) ^ s) =
      ∑ s ∈ Finset.range p,
        reciprocalCoefficientProfile P s u * ((1 / (n : ℝ) : ℝ) : ℂ) ^ s := by
    rw [Summable.tsum_finsetSum hf]
    simp only [tsum_mul_right, reciprocalCoefficientProfile]
  calc
    _ = (∑' k : ℕ, (((P (k + 1)).eval (1 / (n : ℝ)) : ℝ) : ℂ) * u ^ (k + 1)) -
        (∑' k : ℕ, ∑ s ∈ Finset.range p,
          reciprocalProfileTerm P s k u * ((1 / (n : ℝ) : ℝ) : ℂ) ^ s) := by
      rw [hexchange]
      unfold reciprocalSampledFunction reciprocalProfileExpansion
      ring
    _ = ∑' k : ℕ, ((((P (k + 1)).eval (1 / (n : ℝ)) : ℝ) : ℂ) * u ^ (k + 1) -
        ∑ s ∈ Finset.range p,
          reciprocalProfileTerm P s k u * ((1 / (n : ℝ) : ℝ) : ℂ) ^ s) :=
      (hsample.tsum_sub hfinite).symm
    _ = _ := by
      apply tsum_congr
      intro k
      simp only [reciprocalProfileTerm, reciprocal_normalized_derivative_coeff]
      push_cast
      simp only [sub_mul, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro s _
      ring

/-- Parameterized reciprocal Gevrey-1 remainder for any explicit valid Remez parameter `L`. -/
theorem polynomial_reciprocal_gevrey_expansion_of_param
    (P : ℕ → Polynomial ℝ) (L : ℕ) {C R r : ℝ}
    (hC : 0 < C) (hR : 0 < R) (hr : 0 ≤ r) (hrR : r < R) (hL : 0 < L)
    (hdegree : ∀ m, 0 < m → (P m).natDegree ≤ m)
    (hsample : ∀ m, 0 < m → ∀ k : ℕ, 0 < k →
      |(P m).eval (1 / (k : ℝ))| ≤ C * (1 / R) ^ m)
    (hσ : (r / R) * Real.exp (2 / Real.sqrt (L : ℝ)) < 1)
    {n p : ℕ} (hn : 0 < n) (hp : 0 < p) {u : ℂ} (hu : ‖u‖ ≤ r) :
    Summable (fun k : ℕ =>
      ‖(((P (k + 1)).eval (1 / (n : ℝ)) : ℝ) : ℂ) * u ^ (k + 1)‖) ∧
    reciprocalSampledFunction P n u - reciprocalProfileExpansion P n p u =
      (∑' k : ℕ, (((P (k + 1)).eval (1 / (n : ℝ)) -
        ∑ s ∈ Finset.range p, (P (k + 1)).coeff s * (1 / (n : ℝ)) ^ s : ℝ) : ℂ) *
          u ^ (k + 1)) ∧
    ‖reciprocalSampledFunction P n u - reciprocalProfileExpansion P n p u‖ ≤
      7 * C / (6 * (1 - (r / R) * Real.exp (2 / Real.sqrt (L : ℝ)))) *
        (27 * (L : ℝ) /
          (1 - (r / R) * Real.exp (2 / Real.sqrt (L : ℝ))) ^ 3) ^ p *
            (p.factorial : ℝ) / (n : ℝ) ^ p := by
  have hprofiles (s : ℕ) :=
    polynomial_reciprocal_family_gevrey P s L hC hR hr hL hdegree hsample hσ
  have hs := reciprocal_sampled_summable P n hR hn (hu.trans_lt hrR) hsample
  have hi := reciprocal_complex_remainder_identity P n p u hs.of_norm
    (fun s => ((reciprocalProfile_of_summable P s
      (hprofiles s).1 (hprofiles s).2).1 u hu).2.1)
  obtain ⟨ha, hb⟩ := polynomial_reciprocal_family_remainder_gevrey P L n p
    hC hR hr hL hn hp hdegree hsample hσ
  have hnorm : Summable (fun k : ℕ =>
      ‖(((P (k + 1)).eval (1 / (n : ℝ)) -
        ∑ s ∈ Finset.range p, (P (k + 1)).coeff s * (1 / (n : ℝ)) ^ s : ℝ) : ℂ) *
          u ^ (k + 1)‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ ha
    intro k
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    gcongr
  refine ⟨hs, hi, ?_⟩
  rw [hi]
  apply (norm_tsum_le_tsum_norm hnorm).trans
  apply (hnorm.tsum_le_tsum (fun k => ?_) ha).trans hb
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  gcongr

/-- Full reciprocal Gevrey-1 remainder from degree and sample hypotheses with sharp
constant `(7 * C / (6 * d)) * (27 * L / d^3)^p * p! / n^p`. -/
theorem polynomial_reciprocal_gevrey_expansion
    (P : ℕ → Polynomial ℝ) {C R : ℝ}
    (hC : 0 < C) (hR : 0 < R)
    (hdegree : ∀ m, 0 < m → (P m).natDegree ≤ m)
    (hsample : ∀ m, 0 < m → ∀ k : ℕ, 0 < k →
      |(P m).eval (1 / (k : ℝ))| ≤ C * (1 / R) ^ m) :
    ∀ r : ℝ, 0 ≤ r → r < R → ∃ L : ℕ, 0 < L ∧
      (r / R) * Real.exp (2 / Real.sqrt (L : ℝ)) < 1 ∧
      ∀ n p : ℕ, 0 < n → 0 < p → ∀ u : ℂ, ‖u‖ ≤ r →
        Summable (fun k : ℕ =>
          ‖(((P (k + 1)).eval (1 / (n : ℝ)) : ℝ) : ℂ) * u ^ (k + 1)‖) ∧
        reciprocalSampledFunction P n u - reciprocalProfileExpansion P n p u =
          (∑' k : ℕ, (((P (k + 1)).eval (1 / (n : ℝ)) -
            ∑ s ∈ Finset.range p, (P (k + 1)).coeff s * (1 / (n : ℝ)) ^ s : ℝ) : ℂ) *
              u ^ (k + 1)) ∧
        ‖reciprocalSampledFunction P n u - reciprocalProfileExpansion P n p u‖ ≤
          7 * C / (6 * (1 - (r / R) * Real.exp (2 / Real.sqrt (L : ℝ)))) *
            (27 * (L : ℝ) /
              (1 - (r / R) * Real.exp (2 / Real.sqrt (L : ℝ))) ^ 3) ^ p *
                (p.factorial : ℝ) / (n : ℝ) ^ p := by
  intro r hr hrR
  obtain ⟨L, hL, hσ⟩ := exists_reciprocal_gevrey_parameter hR hr hrR
  exact ⟨L, hL, hσ, fun n p hn hp u hu =>
    polynomial_reciprocal_gevrey_expansion_of_param P L hC hR hr hrR hL hdegree hsample hσ hn hp hu⟩

section ZeroIndexedForm

/-- Clean zero-indexed sampled series `q_n(u) = ∑' m, P m (1/n) * u^m` (no artificial `1 +`). -/
def reciprocalSampledSeries (P : ℕ → Polynomial ℝ) (n : ℕ) (u : ℂ) : ℂ :=
  ∑' m : ℕ, (((P m).eval (1 / (n : ℝ)) : ℝ) : ℂ) * u ^ m

/-- Clean zero-indexed coefficient profile `A_s(u) = ∑' m, ([X^s] P m) * u^m`. -/
def reciprocalProfileSeries (P : ℕ → Polynomial ℝ) (s : ℕ) (u : ℂ) : ℂ :=
  ∑' m : ℕ, (((P m).coeff s : ℝ) : ℂ) * u ^ m

/-- Clean zero-indexed truncation `∑_{s < p} A_s(u) * (1/n)^s`. -/
def reciprocalProfileSeriesExpansion (P : ℕ → Polynomial ℝ) (n p : ℕ) (u : ℂ) : ℂ :=
  ∑ s ∈ Finset.range p, reciprocalProfileSeries P s u * ((1 / (n : ℝ) : ℝ) : ℂ) ^ s

lemma reciprocalProfileSeries_eq (P : ℕ → Polynomial ℝ) (s : ℕ) (u : ℂ)
    (hsum : Summable (fun k : ℕ => reciprocalProfileTerm P s k u)) :
    reciprocalProfileSeries P s u =
      (((P 0).coeff s : ℝ) : ℂ) + reciprocalCoefficientProfile P s u := by
  have hshift : Summable (fun m : ℕ => (((P m).coeff s : ℝ) : ℂ) * u ^ m) := by
    rw [← summable_nat_add_iff 1]
    refine hsum.congr fun k => ?_
    simp [reciprocalProfileTerm, reciprocal_normalized_derivative_coeff]
  rw [reciprocalProfileSeries, hshift.tsum_eq_zero_add]
  simp only [pow_zero, mul_one]
  congr 1
  unfold reciprocalCoefficientProfile
  refine tsum_congr fun k => ?_
  simp [reciprocalProfileTerm, reciprocal_normalized_derivative_coeff]

lemma reciprocalSampledSeries_sub_expansion_eq (P : ℕ → Polynomial ℝ) (n p : ℕ) (u : ℂ)
    (hp : 0 < p) (hdeg0 : (P 0).natDegree = 0)
    (hsample : Summable (fun k : ℕ =>
      (((P (k + 1)).eval (1 / (n : ℝ)) : ℝ) : ℂ) * u ^ (k + 1)))
    (hprofile : ∀ s, Summable (fun k => reciprocalProfileTerm P s k u)) :
    reciprocalSampledSeries P n u - reciprocalProfileSeriesExpansion P n p u =
      reciprocalSampledFunction P n u - reciprocalProfileExpansion P n p u := by
  have hfull : Summable (fun m : ℕ => (((P m).eval (1 / (n : ℝ)) : ℝ) : ℂ) * u ^ m) :=
    (summable_nat_add_iff 1).mp hsample
  have hP0_eval : (P 0).eval (1 / (n : ℝ)) = (P 0).coeff 0 := by
    conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
    rw [Polynomial.eval_C]
  have hP0_sum : (∑ s ∈ Finset.range p, (((P 0).coeff s : ℝ) : ℂ) * ((1 / (n : ℝ) : ℝ) : ℂ) ^ s) =
      (((P 0).coeff 0 : ℝ) : ℂ) := by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    rw [Finset.sum_range_succ']
    have hrest : (∑ s ∈ Finset.range q,
        (((P 0).coeff (s + 1) : ℝ) : ℂ) * ((1 / (n : ℝ) : ℝ) : ℂ) ^ (s + 1)) = 0 := by
      refine Finset.sum_eq_zero fun s _ => ?_
      have hc : (P 0).coeff (s + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hc]
    rw [hrest, zero_add, pow_zero, mul_one]
  have h1 : reciprocalSampledSeries P n u =
      (((P 0).coeff 0 : ℝ) : ℂ) +
        ∑' k : ℕ, (((P (k + 1)).eval (1 / (n : ℝ)) : ℝ) : ℂ) * u ^ (k + 1) := by
    rw [reciprocalSampledSeries, hfull.tsum_eq_zero_add, hP0_eval, pow_zero, mul_one]
  have h2 : reciprocalProfileSeriesExpansion P n p u =
      (((P 0).coeff 0 : ℝ) : ℂ) +
        ∑ s ∈ Finset.range p, reciprocalCoefficientProfile P s u * ((1 / (n : ℝ) : ℝ) : ℂ) ^ s := by
    unfold reciprocalProfileSeriesExpansion
    have hterm : ∀ s ∈ Finset.range p,
        reciprocalProfileSeries P s u * ((1 / (n : ℝ) : ℝ) : ℂ) ^ s =
          (((P 0).coeff s : ℝ) : ℂ) * ((1 / (n : ℝ) : ℝ) : ℂ) ^ s +
          reciprocalCoefficientProfile P s u * ((1 / (n : ℝ) : ℝ) : ℂ) ^ s := by
      intro s _
      rw [reciprocalProfileSeries_eq P s u (hprofile s), add_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, hP0_sum]
  rw [h1, h2]
  unfold reciprocalSampledFunction reciprocalProfileExpansion
  ring

/-- **Clean Zero-Indexed Reciprocal Gevrey-1 Expansion (no artificial `1 +`):**
under `∀ m, (P m).natDegree ≤ m` and `∀ m ≥ 1, ∀ k ≥ 1, |P_m(1/k)| ≤ C * (1/R)^m`,
every profile `A_s(u) = ∑' m, ([X^s] P m) * u^m` is holomorphic on `‖u‖ < R`, and on
every `‖u‖ ≤ r < R` the zero-indexed series `q_n(u) = ∑' m, P m (1/n) * u^m` obeys the
sharp Gevrey-1 remainder bound `(7 * C / (6 * d)) * (27 * L / d^3)^p * p! / n^p`. -/
theorem polynomial_reciprocal_gevrey_expansion_zero_indexed
    (P : ℕ → Polynomial ℝ) {C R : ℝ}
    (hC : 0 < C) (hR : 0 < R)
    (hdegree : ∀ m, (P m).natDegree ≤ m)
    (hsample : ∀ m, 0 < m → ∀ k : ℕ, 0 < k →
      |(P m).eval (1 / (k : ℝ))| ≤ C * (1 / R) ^ m) :
    (∀ s : ℕ, DifferentiableOn ℂ (reciprocalProfileSeries P s) {u : ℂ | ‖u‖ < R}) ∧
    ∀ r : ℝ, 0 ≤ r → r < R → ∃ L : ℕ, 0 < L ∧
      (r / R) * Real.exp (2 / Real.sqrt (L : ℝ)) < 1 ∧
      ∀ n p : ℕ, 0 < n → 0 < p → ∀ u : ℂ, ‖u‖ ≤ r →
        ‖reciprocalSampledSeries P n u - reciprocalProfileSeriesExpansion P n p u‖ ≤
          7 * C / (6 * (1 - (r / R) * Real.exp (2 / Real.sqrt (L : ℝ)))) *
            (27 * (L : ℝ) /
              (1 - (r / R) * Real.exp (2 / Real.sqrt (L : ℝ))) ^ 3) ^ p *
                (p.factorial : ℝ) / (n : ℝ) ^ p := by
  have hdeg_pos : ∀ m, 0 < m → (P m).natDegree ≤ m := fun m _ => hdegree m
  have hdeg0 : (P 0).natDegree = 0 := Nat.eq_zero_of_le_zero (hdegree 0)
  constructor
  · intro s
    have hholo := polynomial_reciprocal_profiles_holomorphic P hC hR hdeg_pos hsample s
    have hconst : DifferentiableOn ℂ (fun _ : ℂ => (((P 0).coeff s : ℝ) : ℂ)) {u : ℂ | ‖u‖ < R} :=
      differentiableOn_const _
    refine (hconst.add hholo).congr fun u hu => ?_
    change ‖u‖ < R at hu
    obtain ⟨L, hL, hσ, hall⟩ :=
      polynomial_reciprocal_profiles_all_radii P hC hR hdeg_pos hsample ‖u‖ (norm_nonneg u) hu
    exact reciprocalProfileSeries_eq P s u ((hall s).1 u le_rfl).2.1
  · intro r hr hrR
    obtain ⟨L, hL, hσ⟩ := exists_reciprocal_gevrey_parameter hR hr hrR
    have hprofiles (s : ℕ) :=
      polynomial_reciprocal_family_gevrey P s L hC hR hr hL hdeg_pos hsample hσ
    refine ⟨L, hL, hσ, fun n p hn hp u hu => ?_⟩
    obtain ⟨hs, _, hbnd⟩ := polynomial_reciprocal_gevrey_expansion_of_param
      P L hC hR hr hrR hL hdeg_pos hsample hσ hn hp hu
    have heq := reciprocalSampledSeries_sub_expansion_eq P n p u hp hdeg0 hs.of_norm
      (fun s => ((reciprocalProfile_of_summable P s (hprofiles s).1 (hprofiles s).2).1 u hu).2.1)
    rw [heq]
    exact hbnd

end ZeroIndexedForm

section ComplexPolynomialFamily

/-- Real-part polynomial of `Q : Polynomial ℂ` (coefficientwise `Complex.re`). -/
def realPartPoly (Q : Polynomial ℂ) : Polynomial ℝ :=
  Q.sum fun i c => Polynomial.monomial i c.re

/-- Imaginary-part polynomial of `Q : Polynomial ℂ` (coefficientwise `Complex.im`). -/
def imagPartPoly (Q : Polynomial ℂ) : Polynomial ℝ :=
  Q.sum fun i c => Polynomial.monomial i c.im

lemma realPartPoly_coeff (Q : Polynomial ℂ) (s : ℕ) :
    (realPartPoly Q).coeff s = (Q.coeff s).re := by
  unfold realPartPoly
  rw [Polynomial.sum_def, Polynomial.finsetSum_coeff]
  by_cases hs : s ∈ Q.support
  · rw [Finset.sum_eq_single s]
    · simp
    · intro b _ hbs; simp [Polynomial.coeff_monomial, hbs]
    · intro h; exact absurd hs h
  · rw [Polynomial.notMem_support_iff.mp hs, Complex.zero_re]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbs : b ≠ s := fun h => hs (h ▸ hb)
    simp [Polynomial.coeff_monomial, hbs]

lemma imagPartPoly_coeff (Q : Polynomial ℂ) (s : ℕ) :
    (imagPartPoly Q).coeff s = (Q.coeff s).im := by
  unfold imagPartPoly
  rw [Polynomial.sum_def, Polynomial.finsetSum_coeff]
  by_cases hs : s ∈ Q.support
  · rw [Finset.sum_eq_single s]
    · simp
    · intro b _ hbs; simp [Polynomial.coeff_monomial, hbs]
    · intro h; exact absurd hs h
  · rw [Polynomial.notMem_support_iff.mp hs, Complex.zero_im]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbs : b ≠ s := fun h => hs (h ▸ hb)
    simp [Polynomial.coeff_monomial, hbs]

lemma realPartPoly_natDegree_le (Q : Polynomial ℂ) :
    (realPartPoly Q).natDegree ≤ Q.natDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
  rw [realPartPoly_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hn, Complex.zero_re]

lemma imagPartPoly_natDegree_le (Q : Polynomial ℂ) :
    (imagPartPoly Q).natDegree ≤ Q.natDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
  rw [imagPartPoly_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hn, Complex.zero_im]

lemma realPartPoly_eval (Q : Polynomial ℂ) (x : ℝ) :
    (realPartPoly Q).eval x = (Q.eval (x : ℂ)).re := by
  rw [Polynomial.eval_eq_sum_range' (n := Q.natDegree + 1)
      (Nat.lt_succ_of_le (realPartPoly_natDegree_le Q)),
    Polynomial.eval_eq_sum_range' (n := Q.natDegree + 1) (Nat.lt_succ_self _),
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [realPartPoly_coeff, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]

lemma imagPartPoly_eval (Q : Polynomial ℂ) (x : ℝ) :
    (imagPartPoly Q).eval x = (Q.eval (x : ℂ)).im := by
  rw [Polynomial.eval_eq_sum_range' (n := Q.natDegree + 1)
      (Nat.lt_succ_of_le (imagPartPoly_natDegree_le Q)),
    Polynomial.eval_eq_sum_range' (n := Q.natDegree + 1) (Nat.lt_succ_self _),
    Complex.im_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [imagPartPoly_coeff, ← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_add]

/-- Sampled series for a complex polynomial family `P : ℕ → Polynomial ℂ`. -/
def complexReciprocalSampledSeries (P : ℕ → Polynomial ℂ) (n : ℕ) (u : ℂ) : ℂ :=
  ∑' m : ℕ, (P m).eval ((1 / (n : ℝ) : ℝ) : ℂ) * u ^ m

/-- Coefficient profile for a complex polynomial family `P : ℕ → Polynomial ℂ`. -/
def complexReciprocalProfileSeries (P : ℕ → Polynomial ℂ) (s : ℕ) (u : ℂ) : ℂ :=
  ∑' m : ℕ, (P m).coeff s * u ^ m

/-- Truncated expansion for a complex polynomial family `P : ℕ → Polynomial ℂ`. -/
def complexReciprocalProfileExpansion (P : ℕ → Polynomial ℂ) (n p : ℕ) (u : ℂ) : ℂ :=
  ∑ s ∈ Finset.range p, complexReciprocalProfileSeries P s u * ((1 / (n : ℝ) : ℝ) : ℂ) ^ s

/-- Phase-rotation witness: for any `w : ℂ`, there exists `z : ℂ` with `‖z‖ = 1`
and `(z * w).re = ‖w‖`. -/
private lemma exists_unit_mul_re_eq_norm (w : ℂ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ (z * w).re = ‖w‖ := by
  by_cases hw : w = 0
  · subst hw; exact ⟨1, by simp, by simp⟩
  · refine ⟨(starRingEnd ℂ w) / (‖w‖ : ℂ), ?_, ?_⟩
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
        div_self (norm_ne_zero_iff.mpr hw)]
    · have hmul : (starRingEnd ℂ w) * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [div_mul_eq_mul_div, hmul, ← Complex.ofReal_div]
      have hdiv : ‖w‖ ^ 2 / ‖w‖ = ‖w‖ := by
        rw [sq, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hw)]
      simp [hdiv]

lemma realPartPoly_derivative (Q : Polynomial ℂ) :
    (realPartPoly Q).derivative = realPartPoly Q.derivative := by
  ext i
  rw [Polynomial.coeff_derivative, realPartPoly_coeff, realPartPoly_coeff,
    Polynomial.coeff_derivative]
  have hcast : ((i : ℂ) + 1) = (((i : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, mul_comm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, mul_comm]

lemma realPartPoly_iterate_derivative (Q : Polynomial ℂ) (s : ℕ) :
    (Polynomial.derivative^[s]) (realPartPoly Q) =
      realPartPoly ((Polynomial.derivative^[s]) Q) := by
  induction s generalizing Q with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      realPartPoly_derivative, ih]

private lemma iterate_derivative_C_mul (z : ℂ) (Q : Polynomial ℂ) (s : ℕ) :
    (Polynomial.derivative^[s]) (Polynomial.C z * Q) =
      Polynomial.C z * (Polynomial.derivative^[s]) Q := by
  induction s generalizing Q with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Polynomial.derivative_C_mul, ih]

/-- Lossless endpoint coefficient bound for a complex polynomial `Q : Polynomial ℂ` via phase rotation. -/
lemma complex_reciprocal_coefficient_bound (Q : Polynomial ℂ) (B : ℝ) (L m s : ℕ)
    (hB : 0 < B) (hL : 0 < L) (hm : 0 < m)
    (hdegree : Q.natDegree ≤ m)
    (hsample : ∀ k : ℕ, 0 < k → ‖Q.eval ((1 / (k : ℝ) : ℝ) : ℂ)‖ ≤ B) :
    ‖Q.coeff s‖ ≤ (Real.exp (2 * (m : ℝ) / Real.sqrt (L : ℝ)) * B) *
      (((4 * (L : ℝ)) ^ s * (m : ℝ) ^ (3 * s)) / ((2 * s).factorial : ℝ)) := by
  obtain ⟨z, hz1, hzre⟩ := exists_unit_mul_re_eq_norm (Q.coeff s)
  let Rq : Polynomial ℝ := realPartPoly (Polynomial.C z * Q)
  have hRdeg : Rq.natDegree ≤ m :=
    (realPartPoly_natDegree_le _).trans ((Polynomial.natDegree_C_mul_le _ _).trans hdegree)
  have hRsamp : ∀ k : ℕ, 0 < k → |Rq.eval (1 / (k : ℝ))| ≤ B := by
    intro k hk
    dsimp only [Rq]
    rw [realPartPoly_eval, Polynomial.eval_mul, Polynomial.eval_C]
    calc
      |(z * Q.eval ((1 / (k : ℝ) : ℝ) : ℂ)).re|
          ≤ ‖z * Q.eval ((1 / (k : ℝ) : ℝ) : ℂ)‖ := Complex.abs_re_le_norm _
      _ = ‖z‖ * ‖Q.eval ((1 / (k : ℝ) : ℝ) : ℂ)‖ := norm_mul _ _
      _ = ‖Q.eval ((1 / (k : ℝ) : ℝ) : ℂ)‖ := by rw [hz1, one_mul]
      _ ≤ B := hsample k hk
  have hcoeff : |Rq.coeff s| = ‖Q.coeff s‖ := by
    dsimp only [Rq]
    rw [realPartPoly_coeff, Polynomial.coeff_C_mul, hzre, abs_of_nonneg (norm_nonneg _)]
  rw [← hcoeff]
  exact reciprocal_coefficient_bound Rq B L m s hB hL hm hRdeg hRsamp

/-- Lossless sharp interior derivative bound (`4 * L`) on `[0, 1 / (L * m)]` for a complex
polynomial `Q : Polynomial ℂ` via phase rotation and V. A. Markov's 1892 theorem. -/
lemma complex_reciprocal_interior_deriv_bound (Q : Polynomial ℂ) (B : ℝ) (L m p : ℕ)
    (hB : 0 < B) (hL : 0 < L) (hm : 0 < m) (hpm : p ≤ m)
    (hdegree : Q.natDegree ≤ m)
    (hsample : ∀ k : ℕ, 0 < k → ‖Q.eval ((1 / (k : ℝ) : ℝ) : ℂ)‖ ≤ B)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) (1 / ((L : ℝ) * (m : ℝ)))) :
    ‖((Polynomial.derivative^[p]) Q).eval (y : ℂ)‖ / (p.factorial : ℝ) ≤
      (Real.exp (2 * (m : ℝ) / Real.sqrt (L : ℝ)) * B) *
        (((4 * (L : ℝ)) ^ p * (m : ℝ) ^ (3 * p)) / ((2 * p).factorial : ℝ)) := by
  obtain ⟨z, hz1, hzre⟩ :=
    exists_unit_mul_re_eq_norm (((Polynomial.derivative^[p]) Q).eval (y : ℂ))
  let Rq : Polynomial ℝ := realPartPoly (Polynomial.C z * Q)
  have hRdeg : Rq.natDegree ≤ m :=
    (realPartPoly_natDegree_le _).trans ((Polynomial.natDegree_C_mul_le _ _).trans hdegree)
  have hRsamp : ∀ k : ℕ, 0 < k → |Rq.eval (1 / (k : ℝ))| ≤ B := by
    intro k hk
    dsimp only [Rq]
    rw [realPartPoly_eval, Polynomial.eval_mul, Polynomial.eval_C]
    calc
      |(z * Q.eval ((1 / (k : ℝ) : ℝ) : ℂ)).re|
          ≤ ‖z * Q.eval ((1 / (k : ℝ) : ℝ) : ℂ)‖ := Complex.abs_re_le_norm _
      _ = ‖z‖ * ‖Q.eval ((1 / (k : ℝ) : ℝ) : ℂ)‖ := norm_mul _ _
      _ = ‖Q.eval ((1 / (k : ℝ) : ℝ) : ℂ)‖ := by rw [hz1, one_mul]
      _ ≤ B := hsample k hk
  have hval : |((Polynomial.derivative^[p]) Rq).eval y| =
      ‖((Polynomial.derivative^[p]) Q).eval (y : ℂ)‖ := by
    dsimp only [Rq]
    rw [realPartPoly_iterate_derivative, iterate_derivative_C_mul, realPartPoly_eval,
      Polynomial.eval_mul, Polynomial.eval_C, hzre, abs_of_nonneg (norm_nonneg _)]
  rw [← hval]
  exact polynomial_reciprocal_sample_factorial_bound Rq B L m p hB hL hm hpm hRdeg hRsamp hy

private lemma hasDerivAt_complexPoly_ofReal (Q : Polynomial ℂ) (y : ℝ) :
    HasDerivAt (fun t : ℝ => Q.eval (t : ℂ)) (Q.derivative.eval (y : ℂ)) y := by
  induction Q using Polynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ =>
    simpa [Polynomial.eval_add, Polynomial.derivative_add] using h₁.fun_add h₂
  | monomial n a =>
    have hofReal : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) y := by
      simpa using (hasDerivAt_id y).ofReal_comp
    have hpow := (hofReal.pow n).const_mul a
    refine hpow.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_) |>.congr_deriv ?_
    · simp [Polynomial.eval_monomial]
    · cases n with
      | zero => simp
      | succ k =>
        simp only [Polynomial.derivative_monomial, Polynomial.eval_monomial,
          Nat.add_sub_cancel, mul_one]
        push_cast
        ring

private lemma continuous_complexPoly_ofReal (Q : Polynomial ℂ) :
    Continuous (fun t : ℝ => Q.eval (t : ℂ)) :=
  continuous_iff_continuousAt.mpr fun y => (hasDerivAt_complexPoly_ofReal Q y).continuousAt

private lemma complex_normalized_derivative_coeff (Q : Polynomial ℂ) (s : ℕ) :
    ((Polynomial.derivative^[s]) Q).eval 0 = (s.factorial : ℂ) * Q.coeff s := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative]
  simp only [zero_add, Nat.descFactorial_self, nsmul_eq_mul]

private lemma hasDerivAt_neg_sub_pow_div_factorial (x : ℝ) (q : ℕ) (y : ℝ) :
    HasDerivAt (fun t : ℝ => -((x - t) ^ (q + 1) / ((q + 1).factorial : ℝ)))
      ((x - y) ^ q / (q.factorial : ℝ)) y := by
  have h1 : HasDerivAt (fun t : ℝ => x - t) (-1 : ℝ) y := by
    simpa using (hasDerivAt_id y).const_sub x
  have h2 := ((h1.pow (q + 1)).div_const ((q + 1).factorial : ℝ)).neg
  refine h2.congr_deriv ?_
  have hq1 : ((q + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hfac : ((q + 1).factorial : ℝ) = ((q + 1 : ℕ) : ℝ) * (q.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hfac]
  field_simp [hq1, (show (q.factorial : ℝ) ≠ 0 by positivity)]
  simp

/-- Exact integral form of Taylor's theorem for complex polynomials on `[0, x]`. -/
lemma complex_poly_taylor_integral_remainder (Q : Polynomial ℂ) (x : ℝ) (q : ℕ) :
    Q.eval (x : ℂ) - ∑ s ∈ Finset.range (q + 1), Q.coeff s * (x : ℂ) ^ s =
      ∫ y in (0 : ℝ)..x,
        (((x - y) ^ q / (q.factorial : ℝ) : ℝ) : ℂ) *
          ((Polynomial.derivative^[q + 1]) Q).eval (y : ℂ) := by
  induction q with
  | zero =>
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
      Nat.factorial_zero, Nat.cast_one, div_one, Complex.ofReal_one, one_mul,
      Function.iterate_one, Polynomial.coeff_zero_eq_eval_zero]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ => Q.eval (y : ℂ))
      (f' := fun y : ℝ => Q.derivative.eval (y : ℂ))
      (fun y _ => hasDerivAt_complexPoly_ofReal Q y)
      ((continuous_complexPoly_ofReal Q.derivative).intervalIntegrable 0 x)
    simpa using hftc.symm
  | succ q ih =>
    let w : ℝ → ℝ := fun y => -((x - y) ^ (q + 1) / ((q + 1).factorial : ℝ))
    let f₁ : ℝ → ℂ := fun y => ((Polynomial.derivative^[q + 1]) Q).eval (y : ℂ)
    let f₂ : ℝ → ℂ := fun y => ((Polynomial.derivative^[q + 2]) Q).eval (y : ℂ)
    have hderiv_g : ∀ y,
        HasDerivAt (fun t : ℝ => (w t : ℂ) * f₁ t)
          ((((x - y) ^ q / (q.factorial : ℝ) : ℝ) : ℂ) * f₁ y + (w y : ℂ) * f₂ y) y := by
      intro y
      have hw : HasDerivAt (fun t : ℝ => (w t : ℂ))
          ((((x - y) ^ q / (q.factorial : ℝ) : ℝ) : ℂ)) y :=
        (hasDerivAt_neg_sub_pow_div_factorial x q y).ofReal_comp
      have hf : HasDerivAt f₁ (f₂ y) y := by
        simpa [f₁, f₂, Function.iterate_succ_apply'] using
          hasDerivAt_complexPoly_ofReal ((Polynomial.derivative^[q + 1]) Q) y
      exact hw.mul hf
    have hc1 : Continuous (fun y : ℝ =>
        (((x - y) ^ q / (q.factorial : ℝ) : ℝ) : ℂ) * f₁ y) :=
      (Complex.continuous_ofReal.comp (((continuous_const.sub continuous_id).pow q).div_const _)).mul
        (continuous_complexPoly_ofReal _)
    have hc2 : Continuous (fun y : ℝ => (w y : ℂ) * f₂ y) :=
      (Complex.continuous_ofReal.comp
        ((((continuous_const.sub continuous_id).pow (q + 1)).div_const _).neg)).mul
        (continuous_complexPoly_ofReal _)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => hderiv_g y) ((hc1.add hc2).intervalIntegrable 0 x)
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable 0 x) (hc2.intervalIntegrable 0 x)] at hftc
    have hgx : (w x : ℂ) * f₁ x = 0 := by
      simp [w]
    have hg0 : (w 0 : ℂ) * f₁ 0 = -(Q.coeff (q + 1) * (x : ℂ) ^ (q + 1)) := by
      dsimp only [w, f₁]
      rw [sub_zero, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_pow,
        Complex.ofReal_natCast, Complex.ofReal_zero, complex_normalized_derivative_coeff Q (q + 1)]
      have hfac : (((q + 1).factorial : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hfac]
    have hneg_int :
        (∫ y in (0 : ℝ)..x, (w y : ℂ) * f₂ y) =
          -(∫ y in (0 : ℝ)..x,
            (((x - y) ^ (q + 1) / ((q + 1).factorial : ℝ) : ℝ) : ℂ) * f₂ y) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun y _ => ?_
      simp [w]
    rw [hgx, hg0, zero_sub, neg_neg, hneg_int] at hftc
    rw [Finset.sum_range_succ, sub_add_eq_sub_sub, ih]
    linear_combination hftc

/-- Lossless sharp small-degree Taylor remainder bound (`4 * L`) for a complex polynomial
`Q : Polynomial ℂ` (via phase rotation + integral Taylor remainder + V. A. Markov 1892). -/
theorem complex_polynomial_reciprocal_taylor_remainder_bound
    (Q : Polynomial ℂ) (B : ℝ) (L m n p : ℕ)
    (hB : 0 < B) (hL : 0 < L) (hm : 0 < m) (hn : 0 < n) (hp : 0 < p)
    (hsmall : L * m ≤ n) (hdegree : Q.natDegree ≤ m)
    (hsample : ∀ k : ℕ, 0 < k → ‖Q.eval ((1 / (k : ℝ) : ℝ) : ℂ)‖ ≤ B) :
    ‖Q.eval ((1 / (n : ℝ) : ℝ) : ℂ) -
      (∑ s ∈ Finset.range p, Q.coeff s * ((1 / (n : ℝ) : ℝ) : ℂ) ^ s)‖ ≤
      Real.exp (2 * (m : ℝ) / Real.sqrt (L : ℝ)) * B *
        (4 * (L : ℝ)) ^ p * (m : ℝ) ^ (3 * p) /
          (((2 * p).factorial : ℝ) * (n : ℝ) ^ p) := by
  have hx : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [complex_poly_taylor_integral_remainder Q (1 / (n : ℝ)) q]
  by_cases hpm : q + 1 ≤ m
  · let M : ℝ := ((q + 1).factorial : ℝ) *
      ((Real.exp (2 * (m : ℝ) / Real.sqrt (L : ℝ)) * B) *
        (((4 * (L : ℝ)) ^ (q + 1) * (m : ℝ) ^ (3 * (q + 1))) / ((2 * (q + 1)).factorial : ℝ)))
    have hM_bound : ∀ y ∈ Set.Icc (0 : ℝ) (1 / (n : ℝ)),
        ‖((Polynomial.derivative^[q + 1]) Q).eval (y : ℂ)‖ ≤ M := by
      intro y hy
      have hcast : (L : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsmall
      have hseg : y ∈ Set.Icc (0 : ℝ) (1 / ((L : ℝ) * (m : ℝ))) :=
        ⟨hy.1, hy.2.trans (one_div_le_one_div_of_le (by positivity) hcast)⟩
      have hd := complex_reciprocal_interior_deriv_bound Q B L m (q + 1) hB hL hm hpm hdegree hsample hseg
      have hfac_pos : (0 : ℝ) < ((q + 1).factorial : ℝ) := by positivity
      exact (div_le_iff₀ hfac_pos).mp hd |>.trans_eq (by dsimp only [M]; ring)
    have hnorm_bound : ∀ y ∈ Set.Ioc (0 : ℝ) (1 / (n : ℝ)),
        ‖(((1 / (n : ℝ) - y) ^ q / (q.factorial : ℝ) : ℝ) : ℂ) *
            ((Polynomial.derivative^[q + 1]) Q).eval (y : ℂ)‖ ≤
          ((1 / (n : ℝ) - y) ^ q / (q.factorial : ℝ)) * M := by
      intro y hy
      have hsub_nn : 0 ≤ 1 / (n : ℝ) - y := sub_nonneg.mpr hy.2
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hM_bound y ⟨hy.1.le, hy.2⟩) (by positivity)
    have hint_g : IntervalIntegrable
        (fun y : ℝ => ((1 / (n : ℝ) - y) ^ q / (q.factorial : ℝ)) * M)
        MeasureTheory.volume 0 (1 / (n : ℝ)) :=
      ((((continuous_const.sub continuous_id).pow q).div_const _).mul continuous_const).intervalIntegrable _ _
    have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le hx.le
      (Filter.Eventually.of_forall hnorm_bound) hint_g
    have heval_int :
        (∫ y in (0 : ℝ)..(1 / (n : ℝ)), ((1 / (n : ℝ) - y) ^ q / (q.factorial : ℝ)) * M) =
          ((1 / (n : ℝ)) ^ (q + 1) / ((q + 1).factorial : ℝ)) * M := by
      rw [intervalIntegral.integral_mul_const]
      congr 1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := (0 : ℝ)) (b := 1 / (n : ℝ))
        (fun y _ => hasDerivAt_neg_sub_pow_div_factorial (1 / (n : ℝ)) q y)
        ((((continuous_const.sub continuous_id).pow q).div_const _).intervalIntegrable 0 (1 / (n : ℝ)))
      simpa using hftc
    rw [heval_int] at hnorm_int
    refine hnorm_int.trans_eq ?_
    dsimp only [M]
    have hfac_ne : ((q + 1).factorial : ℝ) ≠ 0 := by positivity
    rw [div_pow, one_pow]
    field_simp [hfac_ne, (show (n : ℝ) ^ (q + 1) ≠ 0 by positivity)]
  · have hz : (Polynomial.derivative^[q + 1]) Q = 0 :=
      Polynomial.iterate_derivative_eq_zero (hdegree.trans_lt (Nat.lt_of_not_ge hpm))
    simp only [hz, Polynomial.eval_zero, mul_zero, intervalIntegral.integral_zero, norm_zero]
    positivity

/-- Lossless large-degree remainder bound for a complex polynomial `Q : Polynomial ℂ`. -/
theorem complex_polynomial_reciprocal_large_degree_remainder_bound
    (Q : Polynomial ℂ) (B : ℝ) (L m n p : ℕ)
    (hB : 0 < B) (hL : 0 < L) (hm : 0 < m) (hn : 0 < n)
    (hlarge : n ≤ L * m) (hdegree : Q.natDegree ≤ m)
    (hsample : ∀ k : ℕ, 0 < k → ‖Q.eval ((1 / (k : ℝ) : ℝ) : ℂ)‖ ≤ B) :
    (n : ℝ) ^ p * ‖Q.eval ((1 / (n : ℝ) : ℝ) : ℂ) -
      (∑ s ∈ Finset.range p, Q.coeff s * ((1 / (n : ℝ) : ℝ) : ℂ) ^ s)‖ ≤
      B * (L : ℝ) ^ p * (m : ℝ) ^ p +
        Real.exp (2 * (m : ℝ) / Real.sqrt (L : ℝ)) * B * (L : ℝ) ^ p *
          ∑ s ∈ Finset.range p,
            (4 : ℝ) ^ s * (m : ℝ) ^ (p + 2 * s) / ((2 * s).factorial : ℝ) := by
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
  have hnm : (n : ℝ) ≤ (L : ℝ) * (m : ℝ) := by exact_mod_cast hlarge
  have hterm (s : ℕ) (hs : s ∈ Finset.range p) :
      (n : ℝ) ^ p * ‖Q.coeff s * ((1 / (n : ℝ) : ℝ) : ℂ) ^ s‖ ≤
        Real.exp (2 * (m : ℝ) / Real.sqrt (L : ℝ)) * B * (L : ℝ) ^ p *
          ((4 : ℝ) ^ s * (m : ℝ) ^ (p + 2 * s) / ((2 * s).factorial : ℝ)) := by
    have hsp : s ≤ p := (Finset.mem_range.mp hs).le
    have he : p = s + (p - s) := by omega
    have hmexp : 3 * s + (p - s) = p + 2 * s := by omega
    have hb := complex_reciprocal_coefficient_bound Q B L m s hB hL hm hdegree hsample
    calc
      (n : ℝ) ^ p * ‖Q.coeff s * ((1 / (n : ℝ) : ℝ) : ℂ) ^ s‖
          = ‖Q.coeff s‖ * (n : ℝ) ^ (p - s) := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        conv_lhs => rw [he, pow_add]
        rw [div_pow, one_pow]
        field_simp [ne_of_gt hnreal]
      _ ≤ ((Real.exp (2 * (m : ℝ) / Real.sqrt (L : ℝ)) * B) *
          (((4 * (L : ℝ)) ^ s * (m : ℝ) ^ (3 * s)) / ((2 * s).factorial : ℝ))) *
            ((L : ℝ) * (m : ℝ)) ^ (p - s) :=
        mul_le_mul hb (by gcongr) (by positivity) (by positivity)
      _ = _ := by
        rw [mul_pow (4 : ℝ) (L : ℝ) s, mul_pow (L : ℝ) (m : ℝ) (p - s)]
        have hLp : (L : ℝ) ^ s * (L : ℝ) ^ (p - s) = (L : ℝ) ^ p := by rw [← pow_add, ← he]
        have hmp : (m : ℝ) ^ (3 * s) * (m : ℝ) ^ (p - s) = (m : ℝ) ^ (p + 2 * s) := by
          rw [← pow_add, hmexp]
        calc
          ((Real.exp (2 * (m : ℝ) / Real.sqrt (L : ℝ)) * B) *
              (((4 : ℝ) ^ s * (L : ℝ) ^ s * (m : ℝ) ^ (3 * s)) / ((2 * s).factorial : ℝ))) *
                ((L : ℝ) ^ (p - s) * (m : ℝ) ^ (p - s))
              = (Real.exp (2 * (m : ℝ) / Real.sqrt (L : ℝ)) * B) *
                  ((L : ℝ) ^ s * (L : ℝ) ^ (p - s)) *
                  ((4 : ℝ) ^ s * ((m : ℝ) ^ (3 * s) * (m : ℝ) ^ (p - s)) /
                    ((2 * s).factorial : ℝ)) := by ring
          _ = _ := by rw [hLp, hmp]
  calc
    (n : ℝ) ^ p * ‖Q.eval ((1 / (n : ℝ) : ℝ) : ℂ) -
        (∑ s ∈ Finset.range p, Q.coeff s * ((1 / (n : ℝ) : ℝ) : ℂ) ^ s)‖
        ≤ (n : ℝ) ^ p * (‖Q.eval ((1 / (n : ℝ) : ℝ) : ℂ)‖ +
          ∑ s ∈ Finset.range p, ‖Q.coeff s * ((1 / (n : ℝ) : ℝ) : ℂ) ^ s‖) := by
      gcongr
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ = (n : ℝ) ^ p * ‖Q.eval ((1 / (n : ℝ) : ℝ) : ℂ)‖ +
        ∑ s ∈ Finset.range p, (n : ℝ) ^ p * ‖Q.coeff s * ((1 / (n : ℝ) : ℝ) : ℂ) ^ s‖ := by
      rw [mul_add, Finset.mul_sum]
    _ ≤ B * (L : ℝ) ^ p * (m : ℝ) ^ p +
        ∑ s ∈ Finset.range p,
          Real.exp (2 * (m : ℝ) / Real.sqrt (L : ℝ)) * B * (L : ℝ) ^ p *
            ((4 : ℝ) ^ s * (m : ℝ) ^ (p + 2 * s) / ((2 * s).factorial : ℝ)) := by
      apply add_le_add
      · calc
          _ ≤ ((L : ℝ) * (m : ℝ)) ^ p * B :=
            mul_le_mul (by gcongr) (hsample n hn) (norm_nonneg _) (by positivity)
          _ = _ := by rw [mul_pow]; ring
      · exact Finset.sum_le_sum hterm
    _ = _ := by rw [Finset.mul_sum]

/-- Lossless pointwise majorant dominance for complex polynomial families (identical to real case). -/
lemma complex_polynomial_reciprocal_remainder_le_majorant
    (P : ℕ → Polynomial ℂ) (L n p k : ℕ) {C R r : ℝ}
    (hC : 0 < C) (hR : 0 < R) (hr : 0 ≤ r) (hL : 0 < L)
    (hn : 0 < n) (hp : 0 < p)
    (hdegree : (P (k + 1)).natDegree ≤ k + 1)
    (hsample : ∀ j : ℕ, 0 < j → ‖(P (k + 1)).eval ((1 / (j : ℝ) : ℝ) : ℂ)‖ ≤ C * (1 / R) ^ (k + 1)) :
    ‖(P (k + 1)).eval ((1 / (n : ℝ) : ℝ) : ℂ) -
      (∑ s ∈ Finset.range p, (P (k + 1)).coeff s * ((1 / (n : ℝ) : ℝ) : ℂ) ^ s)‖ * r ^ (k + 1) ≤
      reciprocalRemainderMajorant C R r L n p k := by
  let σ := (r / R) * Real.exp (2 / Real.sqrt (L : ℝ))
  let m := k + 1
  have hm : 0 < m := Nat.succ_pos k
  have hnpos : (0 : ℝ) < (n : ℝ) ^ p := by positivity
  have hB : 0 < C * (1 / R) ^ m := by positivity
  have hw := reciprocal_exponential_weight m r R (L : ℝ)
  have he : (1 : ℝ) ≤ Real.exp (2 * (m : ℝ) / Real.sqrt (L : ℝ)) :=
    Real.one_le_exp_iff.mpr (by positivity)
  have hweight : C * (1 / R) ^ m * r ^ m ≤ C * σ ^ m := by
    calc
      _ ≤ Real.exp (2 * (m : ℝ) / Real.sqrt (L : ℝ)) * (C * (1 / R) ^ m * r ^ m) :=
        le_mul_of_one_le_left (by positivity) he
      _ = _ := by dsimp [σ]; rw [← hw]; ring
  let S := (C * (4 * (L : ℝ)) ^ p / ((2 * p).factorial : ℝ)) * ((m : ℝ) ^ (3 * p) * σ ^ m)
  let T := C * (L : ℝ) ^ p * ((m : ℝ) ^ p * σ ^ m)
  let U := C * (L : ℝ) ^ p * ∑ s ∈ Finset.range p, (4 : ℝ) ^ s *
    (((m : ℝ) ^ (p + 2 * s) * σ ^ m) / ((2 * s).factorial : ℝ))
  have hσ0 : 0 ≤ σ := by dsimp [σ]; positivity
  have hmul : (n : ℝ) ^ p *
      (‖(P m).eval ((1 / (n : ℝ) : ℝ) : ℂ) -
        (∑ s ∈ Finset.range p, (P m).coeff s * ((1 / (n : ℝ) : ℝ) : ℂ) ^ s)‖ * r ^ m) ≤
      S + T + U := by
    by_cases hsmall : L * m ≤ n
    · have hb := complex_polynomial_reciprocal_taylor_remainder_bound (P m)
        (C * (1 / R) ^ m) L m n p hB hL hm hn hp hsmall hdegree hsample
      have hb' := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hb hnpos.le) (pow_nonneg hr m)
      have heq : (n : ℝ) ^ p *
          (Real.exp (2 * (m : ℝ) / Real.sqrt (L : ℝ)) * (C * (1 / R) ^ m) *
            (4 * (L : ℝ)) ^ p * (m : ℝ) ^ (3 * p) /
              (((2 * p).factorial : ℝ) * (n : ℝ) ^ p)) * r ^ m = S := by
        dsimp [S, σ]
        rw [← hw]
        field_simp [ne_of_gt hnpos]
      rw [heq] at hb'
      have ht0 : 0 ≤ T := by dsimp [T]; positivity
      have hu0 : 0 ≤ U := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
      linarith [show (n : ℝ) ^ p * (‖(P m).eval ((1 / (n : ℝ) : ℝ) : ℂ) -
          (∑ s ∈ Finset.range p, (P m).coeff s * ((1 / (n : ℝ) : ℝ) : ℂ) ^ s)‖ * r ^ m) =
        (n : ℝ) ^ p * ‖(P m).eval ((1 / (n : ℝ) : ℝ) : ℂ) -
          (∑ s ∈ Finset.range p, (P m).coeff s * ((1 / (n : ℝ) : ℝ) : ℂ) ^ s)‖ * r ^ m by ring]
    · have hb := complex_polynomial_reciprocal_large_degree_remainder_bound (P m)
        (C * (1 / R) ^ m) L m n p hB hL hm hn (by omega) hdegree hsample
      have hb' := mul_le_mul_of_nonneg_right hb (pow_nonneg hr m)
      have heq : (Real.exp (2 * (m : ℝ) / Real.sqrt (L : ℝ)) *
          (C * (1 / R) ^ m) * (L : ℝ) ^ p *
            ∑ s ∈ Finset.range p,
              (4 : ℝ) ^ s * (m : ℝ) ^ (p + 2 * s) / ((2 * s).factorial : ℝ)) * r ^ m = U := by
        dsimp [U, σ]
        rw [← hw]
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => by ring
      have ht : (C * (1 / R) ^ m * (L : ℝ) ^ p * (m : ℝ) ^ p) * r ^ m ≤ T := by
        calc
          _ = (C * (1 / R) ^ m * r ^ m) * ((L : ℝ) ^ p * (m : ℝ) ^ p) := by ring
          _ ≤ (C * σ ^ m) * ((L : ℝ) ^ p * (m : ℝ) ^ p) :=
            mul_le_mul_of_nonneg_right hweight (by positivity)
          _ = T := by dsimp [T]; ring
      rw [add_mul, heq] at hb'
      have hs0 : 0 ≤ S := by dsimp [S]; positivity
      linarith [show (n : ℝ) ^ p * (‖(P m).eval ((1 / (n : ℝ) : ℝ) : ℂ) -
          (∑ s ∈ Finset.range p, (P m).coeff s * ((1 / (n : ℝ) : ℝ) : ℂ) ^ s)‖ * r ^ m) =
        (n : ℝ) ^ p * ‖(P m).eval ((1 / (n : ℝ) : ℝ) : ℂ) -
          (∑ s ∈ Finset.range p, (P m).coeff s * ((1 / (n : ℝ) : ℝ) : ℂ) ^ s)‖ * r ^ m by ring]
  change _ ≤ (S + T + U) / (n : ℝ) ^ p
  rw [le_div_iff₀' hnpos]
  exact hmul

/-- Parameterized **100% lossless** complex reciprocal Gevrey-1 profile and remainder bounds
for any valid Remez parameter `L` (zero `√2` loss, identical base `27 * L / d^3`!). -/
theorem polynomial_reciprocal_gevrey_expansion_complex_of_param
    (P : ℕ → Polynomial ℂ) (L : ℕ) {C R r : ℝ}
    (hC : 0 < C) (hR : 0 < R) (hr : 0 ≤ r) (hrR : r < R) (hL : 0 < L)
    (hdegree : ∀ m, (P m).natDegree ≤ m)
    (hsample : ∀ m, ∀ k : ℕ, 0 < k →
      ‖(P m).eval ((1 / (k : ℝ) : ℝ) : ℂ)‖ ≤ C * (1 / R) ^ m)
    (hσ : (r / R) * Real.exp (2 / Real.sqrt (L : ℝ)) < 1)
    {u : ℂ} (hu : ‖u‖ ≤ r) :
    (∀ s : ℕ, ‖complexReciprocalProfileSeries P s u‖ ≤
      C / (1 - (r / R) * Real.exp (2 / Real.sqrt (L : ℝ))) *
        (27 * (L : ℝ) /
          (1 - (r / R) * Real.exp (2 / Real.sqrt (L : ℝ))) ^ 3) ^ s *
        (s.factorial : ℝ)) ∧
    ∀ n p : ℕ, 0 < n → 0 < p →
      ‖complexReciprocalSampledSeries P n u - complexReciprocalProfileExpansion P n p u‖ ≤
        7 * C / (6 * (1 - (r / R) * Real.exp (2 / Real.sqrt (L : ℝ)))) *
          (27 * (L : ℝ) /
            (1 - (r / R) * Real.exp (2 / Real.sqrt (L : ℝ))) ^ 3) ^ p *
          (p.factorial : ℝ) / (n : ℝ) ^ p := by
  let σ : ℝ := (r / R) * Real.exp (2 / Real.sqrt (L : ℝ))
  have hσ0 : 0 ≤ σ := mul_nonneg (div_nonneg hr hR.le) (Real.exp_pos _).le
  have hdeg0 : (P 0).natDegree = 0 := Nat.eq_zero_of_le_zero (hdegree 0)
  have hprof_point : ∀ s k : ℕ,
      ‖(P (k + 1)).coeff s‖ * r ^ (k + 1) ≤
        (C * (4 * (L : ℝ)) ^ s / ((2 * s).factorial : ℝ)) *
          (((k + 1 : ℕ) : ℝ) ^ (3 * s) * σ ^ (k + 1)) := by
    intro s k
    have hb := complex_reciprocal_coefficient_bound (P (k + 1)) (C * (1 / R) ^ (k + 1))
      L (k + 1) s (by positivity) hL (Nat.succ_pos k) (hdegree (k + 1)) (hsample (k + 1))
    refine (mul_le_mul_of_nonneg_right hb (pow_nonneg hr (k + 1))).trans_eq ?_
    calc
      _ = (C * (4 * (L : ℝ)) ^ s / ((2 * s).factorial : ℝ)) *
          (((k + 1 : ℕ) : ℝ) ^ (3 * s) *
            (Real.exp (2 * ((k + 1 : ℕ) : ℝ) / Real.sqrt (L : ℝ)) *
              (1 / R) ^ (k + 1) * r ^ (k + 1))) := by ring
      _ = _ := by rw [reciprocal_exponential_weight]
  have hprof_summ : ∀ s : ℕ,
      Summable (fun k : ℕ => ‖(P (k + 1)).coeff s‖ * r ^ (k + 1)) ∧
      (∑' k : ℕ, ‖(P (k + 1)).coeff s‖ * r ^ (k + 1)) ≤
        C / (1 - σ) * (27 * (L : ℝ) / (1 - σ) ^ 3) ^ s * (s.factorial : ℝ) := fun s =>
    cubic_geometric_gevrey_majorant _ s hC.le (Nat.cast_nonneg L) hσ0 hσ
      (fun _ => by positivity) (hprof_point s)
  have hprof_full_summ : ∀ s : ℕ, Summable (fun m : ℕ => (P m).coeff s * u ^ m) := by
    intro s
    rw [← summable_nat_add_iff 1]
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      (hprof_summ s).1)
    rw [norm_mul, norm_pow]
    gcongr
  constructor
  · intro s
    cases s with
    | zero =>
      have h0 : ‖(P 0).coeff 0‖ ≤ C := by
        have hev : (P 0).eval ((1 / ((1 : ℕ) : ℝ) : ℝ) : ℂ) = (P 0).coeff 0 := by
          conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
          rw [Polynomial.eval_C]
        have hs0 := hsample 0 1 Nat.one_pos
        rw [hev, pow_zero, mul_one] at hs0
        exact hs0
      have hterm0 : ∀ m : ℕ, ‖(P m).coeff 0 * u ^ m‖ ≤ C * σ ^ m := by
        intro m
        cases m with
        | zero => simpa using h0
        | succ k =>
          have h1 := hprof_point 0 k
          simp only [pow_zero, mul_one, mul_zero, Nat.factorial_zero, Nat.cast_one, div_one,
            one_mul] at h1
          rw [norm_mul, norm_pow]
          exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) hu _)
            (norm_nonneg _)).trans h1
      have hgeom : Summable (fun m : ℕ => C * σ ^ m) :=
        (summable_geometric_of_lt_one hσ0 hσ).mul_left C
      have hns : Summable (fun m : ℕ => ‖(P m).coeff 0 * u ^ m‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm0 hgeom
      unfold complexReciprocalProfileSeries
      calc
        ‖∑' m : ℕ, (P m).coeff 0 * u ^ m‖
            ≤ ∑' m : ℕ, ‖(P m).coeff 0 * u ^ m‖ := norm_tsum_le_tsum_norm hns
        _ ≤ ∑' m : ℕ, C * σ ^ m := hns.tsum_le_tsum hterm0 hgeom
        _ = C * (1 - σ)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hσ0 hσ]
        _ = C / (1 - σ) * (27 * (L : ℝ) / (1 - σ) ^ 3) ^ 0 * ((0 : ℕ).factorial : ℝ) := by
            simp [div_eq_mul_inv]
    | succ s =>
      have hc0 : (P 0).coeff (s + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      unfold complexReciprocalProfileSeries
      rw [(hprof_full_summ (s + 1)).tsum_eq_zero_add, hc0, zero_mul, zero_add]
      have hns : Summable (fun k : ℕ => ‖(P (k + 1)).coeff (s + 1) * u ^ (k + 1)‖) := by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (hprof_summ (s + 1)).1
        rw [norm_mul, norm_pow]; gcongr
      calc
        ‖∑' k : ℕ, (P (k + 1)).coeff (s + 1) * u ^ (k + 1)‖
            ≤ ∑' k : ℕ, ‖(P (k + 1)).coeff (s + 1) * u ^ (k + 1)‖ := norm_tsum_le_tsum_norm hns
        _ ≤ ∑' k : ℕ, ‖(P (k + 1)).coeff (s + 1)‖ * r ^ (k + 1) := by
            refine hns.tsum_le_tsum (fun k => ?_) (hprof_summ (s + 1)).1
            rw [norm_mul, norm_pow]; gcongr
        _ ≤ C / (1 - σ) * (27 * (L : ℝ) / (1 - σ) ^ 3) ^ (s + 1) * ((s + 1).factorial : ℝ) :=
            (hprof_summ (s + 1)).2
  · intro n p hn hp
    have huR : ‖u‖ < R := hu.trans_lt hrR
    have hratio : ‖u‖ / R < 1 := (div_lt_one hR).2 huR
    have hs_full : Summable (fun m : ℕ => (P m).eval ((1 / (n : ℝ) : ℝ) : ℂ) * u ^ m) := by
      have hg := (summable_geometric_of_lt_one (div_nonneg (norm_nonneg u) hR.le) hratio).mul_left C
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hg)
      rw [norm_mul, norm_pow]
      calc
        ‖(P m).eval ((1 / (n : ℝ) : ℝ) : ℂ)‖ * ‖u‖ ^ m
            ≤ (C * (1 / R) ^ m) * ‖u‖ ^ m :=
          mul_le_mul_of_nonneg_right (hsample m n hn) (by positivity)
        _ = C * (‖u‖ / R) ^ m := by rw [div_pow, div_pow, one_pow]; ring
    have hP0_eval : (P 0).eval ((1 / (n : ℝ) : ℝ) : ℂ) = (P 0).coeff 0 := by
      conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
      rw [Polynomial.eval_C]
    have hP0_sum : (∑ s ∈ Finset.range p, (P 0).coeff s * ((1 / (n : ℝ) : ℝ) : ℂ) ^ s) =
        (P 0).coeff 0 := by
      obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
      rw [Finset.sum_range_succ']
      have hrest : (∑ s ∈ Finset.range q,
          (P 0).coeff (s + 1) * ((1 / (n : ℝ) : ℝ) : ℂ) ^ (s + 1)) = 0 := by
        refine Finset.sum_eq_zero fun s _ => ?_
        have hc : (P 0).coeff (s + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [hc]
      rw [hrest, zero_add, pow_zero, mul_one]
    have hf (s : ℕ) (_hs : s ∈ Finset.range p) :=
      (hprof_full_summ s).mul_right (((1 / (n : ℝ) : ℝ) : ℂ) ^ s)
    have hdiff_eq :
        complexReciprocalSampledSeries P n u - complexReciprocalProfileExpansion P n p u =
          ∑' k : ℕ, ((P (k + 1)).eval ((1 / (n : ℝ) : ℝ) : ℂ) -
            ∑ s ∈ Finset.range p, (P (k + 1)).coeff s * ((1 / (n : ℝ) : ℝ) : ℂ) ^ s) *
              u ^ (k + 1) := by
      have hexch :
          complexReciprocalProfileExpansion P n p u =
            ∑' m : ℕ, ∑ s ∈ Finset.range p,
              (P m).coeff s * u ^ m * ((1 / (n : ℝ) : ℝ) : ℂ) ^ s := by
        unfold complexReciprocalProfileExpansion complexReciprocalProfileSeries
        rw [Summable.tsum_finsetSum hf]
        refine Finset.sum_congr rfl fun s _ => (tsum_mul_right).symm
      have hsub_full :
          complexReciprocalSampledSeries P n u - complexReciprocalProfileExpansion P n p u =
            ∑' m : ℕ, ((P m).eval ((1 / (n : ℝ) : ℝ) : ℂ) -
              ∑ s ∈ Finset.range p, (P m).coeff s * ((1 / (n : ℝ) : ℝ) : ℂ) ^ s) * u ^ m := by
        rw [hexch]
        unfold complexReciprocalSampledSeries
        rw [← hs_full.tsum_sub (summable_sum hf)]
        refine tsum_congr fun m => ?_
        rw [sub_mul, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun s _ => by ring
      have hterm_summ :
          Summable (fun m : ℕ => ((P m).eval ((1 / (n : ℝ) : ℝ) : ℂ) -
            ∑ s ∈ Finset.range p, (P m).coeff s * ((1 / (n : ℝ) : ℝ) : ℂ) ^ s) * u ^ m) := by
        refine (hs_full.sub (summable_sum hf)).congr fun m => ?_
        rw [sub_mul, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun s _ => by ring
      rw [hsub_full, hterm_summ.tsum_eq_zero_add, hP0_eval, hP0_sum, sub_self, zero_mul, zero_add]
    obtain ⟨hmaj_sum, hmaj_le⟩ :=
      reciprocalRemainderMajorant_summable_and_le L n p hC hR hr hn hp hσ
    have hterm_bnd (k : ℕ) :
        ‖((P (k + 1)).eval ((1 / (n : ℝ) : ℝ) : ℂ) -
            ∑ s ∈ Finset.range p, (P (k + 1)).coeff s * ((1 / (n : ℝ) : ℝ) : ℂ) ^ s) *
              u ^ (k + 1)‖ ≤
          reciprocalRemainderMajorant C R r L n p k := by
      rw [norm_mul, norm_pow]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) hu _)
        (norm_nonneg _)).trans
        (complex_polynomial_reciprocal_remainder_le_majorant P L n p k hC hR hr hL hn hp
          (hdegree (k + 1)) (hsample (k + 1)))
    have hnorm_sum : Summable (fun k : ℕ =>
        ‖((P (k + 1)).eval ((1 / (n : ℝ) : ℝ) : ℂ) -
            ∑ s ∈ Finset.range p, (P (k + 1)).coeff s * ((1 / (n : ℝ) : ℝ) : ℂ) ^ s) *
              u ^ (k + 1)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_bnd hmaj_sum
    rw [hdiff_eq]
    exact (norm_tsum_le_tsum_norm hnorm_sum).trans
      ((hnorm_sum.tsum_le_tsum hterm_bnd hmaj_sum).trans hmaj_le)

/-- **100% Lossless Complex Polynomial Family Gevrey-1 Theorem (zero `√2` loss):**
for any complex polynomial family `P : ℕ → Polynomial ℂ` with `(P m).natDegree ≤ m` and
`‖(P m).eval (1/k)‖ ≤ C * (1/R)^m` (`m ≥ 0`, `k ≥ 1`), every profile
`A_s(u) = ∑' m, ([X^s] P m) * u^m` is holomorphic on `‖u‖ < R`, and on every `‖u‖ ≤ r < R`
both the exact profile bound `(C / d) * (27 * L / d^3)^s * s!` and the exact remainder bound
`(7 * C / (6 * d)) * (27 * L / d^3)^p * p! / n^p` hold verbatim with zero loss in constants. -/
theorem polynomial_reciprocal_gevrey_expansion_complex
    (P : ℕ → Polynomial ℂ) {C R : ℝ}
    (hC : 0 < C) (hR : 0 < R)
    (hdegree : ∀ m, (P m).natDegree ≤ m)
    (hsample : ∀ m, ∀ k : ℕ, 0 < k →
      ‖(P m).eval ((1 / (k : ℝ) : ℝ) : ℂ)‖ ≤ C * (1 / R) ^ m) :
    (∀ s : ℕ, DifferentiableOn ℂ (complexReciprocalProfileSeries P s) {u : ℂ | ‖u‖ < R}) ∧
    ∀ r : ℝ, 0 ≤ r → r < R → ∃ L : ℕ, 0 < L ∧
      (r / R) * Real.exp (2 / Real.sqrt (L : ℝ)) < 1 ∧
      (∀ s : ℕ, ∀ u : ℂ, ‖u‖ ≤ r →
        ‖complexReciprocalProfileSeries P s u‖ ≤
          C / (1 - (r / R) * Real.exp (2 / Real.sqrt (L : ℝ))) *
            (27 * (L : ℝ) /
              (1 - (r / R) * Real.exp (2 / Real.sqrt (L : ℝ))) ^ 3) ^ s *
            (s.factorial : ℝ)) ∧
      ∀ n p : ℕ, 0 < n → 0 < p → ∀ u : ℂ, ‖u‖ ≤ r →
        ‖complexReciprocalSampledSeries P n u - complexReciprocalProfileExpansion P n p u‖ ≤
          7 * C / (6 * (1 - (r / R) * Real.exp (2 / Real.sqrt (L : ℝ)))) *
            (27 * (L : ℝ) /
              (1 - (r / R) * Real.exp (2 / Real.sqrt (L : ℝ))) ^ 3) ^ p *
            (p.factorial : ℝ) / (n : ℝ) ^ p := by
  let Pre : ℕ → Polynomial ℝ := fun m => realPartPoly (P m)
  let Pim : ℕ → Polynomial ℝ := fun m => imagPartPoly (P m)
  have hdeg_re : ∀ m, (Pre m).natDegree ≤ m := fun m =>
    (realPartPoly_natDegree_le (P m)).trans (hdegree m)
  have hdeg_im : ∀ m, (Pim m).natDegree ≤ m := fun m =>
    (imagPartPoly_natDegree_le (P m)).trans (hdegree m)
  have hdeg_re_pos : ∀ m, 0 < m → (Pre m).natDegree ≤ m := fun m _ => hdeg_re m
  have hdeg_im_pos : ∀ m, 0 < m → (Pim m).natDegree ≤ m := fun m _ => hdeg_im m
  have hsamp_re : ∀ m, 0 < m → ∀ k : ℕ, 0 < k → |(Pre m).eval (1 / (k : ℝ))| ≤ C * (1 / R) ^ m := by
    intro m _ k hk
    rw [realPartPoly_eval]
    exact (Complex.abs_re_le_norm _).trans (hsample m k hk)
  have hsamp_im : ∀ m, 0 < m → ∀ k : ℕ, 0 < k → |(Pim m).eval (1 / (k : ℝ))| ≤ C * (1 / R) ^ m := by
    intro m _ k hk
    rw [imagPartPoly_eval]
    exact (Complex.abs_im_le_norm _).trans (hsample m k hk)
  have hprof_split : ∀ s : ℕ, ∀ u : ℂ, ‖u‖ < R →
      complexReciprocalProfileSeries P s u =
        reciprocalProfileSeries Pre s u + Complex.I * reciprocalProfileSeries Pim s u := by
    intro s u hu
    obtain ⟨L, hL, hσ, hall_re⟩ :=
      polynomial_reciprocal_profiles_all_radii Pre hC hR hdeg_re_pos hsamp_re ‖u‖ (norm_nonneg u) hu
    have hre_pos := ((hall_re s).1 u le_rfl).2.1
    have him_pos := ((reciprocalProfile_of_summable Pim s
      (polynomial_reciprocal_family_gevrey Pim s L hC hR (norm_nonneg u) hL hdeg_im_pos hsamp_im hσ).1
      (polynomial_reciprocal_family_gevrey Pim s L hC hR (norm_nonneg u) hL hdeg_im_pos hsamp_im hσ).2).1
      u le_rfl).2.1
    have hre_full : Summable (fun m : ℕ => (((Pre m).coeff s : ℝ) : ℂ) * u ^ m) := by
      rw [← summable_nat_add_iff 1]
      exact hre_pos.congr fun k => by simp [reciprocalProfileTerm, reciprocal_normalized_derivative_coeff]
    have him_full : Summable (fun m : ℕ => (((Pim m).coeff s : ℝ) : ℂ) * u ^ m) := by
      rw [← summable_nat_add_iff 1]
      exact him_pos.congr fun k => by simp [reciprocalProfileTerm, reciprocal_normalized_derivative_coeff]
    unfold complexReciprocalProfileSeries reciprocalProfileSeries
    rw [← tsum_mul_left, ← hre_full.tsum_add (him_full.mul_left Complex.I)]
    refine tsum_congr fun m => ?_
    have hcoeff : (P m).coeff s = (((Pre m).coeff s : ℝ) : ℂ) + Complex.I * (((Pim m).coeff s : ℝ) : ℂ) := by
      dsimp [Pre, Pim]
      rw [realPartPoly_coeff, imagPartPoly_coeff]
      simpa [mul_comm] using (Complex.re_add_im ((P m).coeff s)).symm
    rw [hcoeff]
    ring
  constructor
  · intro s
    have hre := (polynomial_reciprocal_gevrey_expansion_zero_indexed Pre hC hR hdeg_re hsamp_re).1 s
    have him := (polynomial_reciprocal_gevrey_expansion_zero_indexed Pim hC hR hdeg_im hsamp_im).1 s
    exact (hre.add (him.const_mul Complex.I)).congr fun u hu => hprof_split s u hu
  · intro r hr hrR
    obtain ⟨L, hL, hσ⟩ := exists_reciprocal_gevrey_parameter hR hr hrR
    refine ⟨L, hL, hσ, ?_, ?_⟩
    · intro s u hu
      exact (polynomial_reciprocal_gevrey_expansion_complex_of_param P L hC hR hr hrR hL
        hdegree hsample hσ hu).1 s
    · intro n p hn hp u hu
      exact (polynomial_reciprocal_gevrey_expansion_complex_of_param P L hC hR hr hrR hL
        hdegree hsample hσ hu).2 n p hn hp

end ComplexPolynomialFamily

section ExplicitRateCorollary

/-- Elementary inequality `(1 - δ) * exp (2 * δ / 5) ≤ 1 - 3 * δ / 5` for `δ ∈ [0, 1]`. -/
private lemma one_sub_mul_exp_two_fifths_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (1 - δ) * Real.exp (2 * δ / 5) ≤ 1 - 3 * δ / 5 := by
  have hden : 0 < 1 - 2 * δ / 5 := by linarith
  have hexp_neg : 1 - 2 * δ / 5 ≤ Real.exp (-(2 * δ / 5)) := by
    linarith [Real.add_one_le_exp (-(2 * δ / 5))]
  have hexp_pos : Real.exp (2 * δ / 5) ≤ (1 - 2 * δ / 5)⁻¹ := by
    have h := inv_anti₀ hden hexp_neg
    rwa [← Real.exp_neg, neg_neg] at h
  have hrat : (1 - δ) * (1 - 2 * δ / 5)⁻¹ ≤ 1 - 3 * δ / 5 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hden]
    nlinarith
  exact (mul_le_mul_of_nonneg_left hexp_pos (by linarith)).trans hrat

/-- Parameter optimization `L = ⌈25 / δ^2⌉₊` yielding the exact sharp constants
`5 / 3`, `3250`, and `35 / 18` in terms of `δ = 1 - r / R` (matching profile and
remainder base `3250 / δ^5` identically!). -/
private lemma explicit_L_paper_bounds {C R r : ℝ}
    (hC : 0 < C) (hR : 0 < R) (hr : 0 ≤ r) (hrR : r < R) :
    let δ : ℝ := 1 - r / R
    let L : ℕ := Nat.ceil (25 / δ ^ 2)
    let σ : ℝ := (r / R) * Real.exp (2 / Real.sqrt (L : ℝ))
    0 < L ∧ σ < 1 ∧
      C / (1 - σ) ≤ 5 * C / (3 * δ) ∧
      27 * (L : ℝ) / (1 - σ) ^ 3 ≤ 3250 / δ ^ 5 ∧
      7 * C / (6 * (1 - σ)) ≤ 35 * C / (18 * δ) := by
  intro δ L σ
  have hδ_pos : 0 < δ := sub_pos.mpr ((div_lt_one hR).2 hrR)
  have hδ_le : δ ≤ 1 := by
    have : 0 ≤ r / R := div_nonneg hr hR.le
    dsimp [δ]; linarith
  have hL_ge : 25 / δ ^ 2 ≤ (L : ℝ) := Nat.le_ceil (25 / δ ^ 2)
  have hL_pos_real : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le (by positivity) hL_ge
  have hL_pos : 0 < L := by exact_mod_cast hL_pos_real
  have hsqrtL_ge : 5 / δ ≤ Real.sqrt (L : ℝ) := by
    have hsq : Real.sqrt (25 / δ ^ 2) = 5 / δ := by
      have : (25 : ℝ) / δ ^ 2 = (5 / δ) ^ 2 := by rw [div_pow]; norm_num
      rw [this, Real.sqrt_sq (by positivity)]
    rw [← hsq]
    exact Real.sqrt_le_sqrt hL_ge
  have hsqrtL_pos : 0 < Real.sqrt (L : ℝ) := lt_of_lt_of_le (by positivity) hsqrtL_ge
  have h2_div : 2 / Real.sqrt (L : ℝ) ≤ 2 * δ / 5 := by
    rw [div_le_iff₀ hsqrtL_pos]
    have hmul : (5 / δ) * (2 * δ / 5) = 2 := by field_simp [hδ_pos.ne']
    have hle := mul_le_mul_of_nonneg_right hsqrtL_ge (show (0 : ℝ) ≤ 2 * δ / 5 by positivity)
    linarith
  have hrR_eq : r / R = 1 - δ := by dsimp [δ]; ring
  have hσ_le : σ ≤ 1 - 3 * δ / 5 := by
    calc
      σ = (1 - δ) * Real.exp (2 / Real.sqrt (L : ℝ)) := by dsimp [σ]; rw [hrR_eq]
      _ ≤ (1 - δ) * Real.exp (2 * δ / 5) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2_div) (by linarith)
      _ ≤ 1 - 3 * δ / 5 := one_sub_mul_exp_two_fifths_le hδ_pos.le hδ_le
  have hσ_lt : σ < 1 := by linarith
  have hd_ge : 3 * δ / 5 ≤ 1 - σ := by linarith
  have hL_le : (L : ℝ) ≤ 26 / δ ^ 2 := by
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 25 / δ ^ 2 by positivity)
    have hδ2_le : δ ^ 2 ≤ 1 := by nlinarith
    have h1δ2 : (1 : ℝ) ≤ 1 / δ ^ 2 := (le_div_iff₀ (sq_pos_of_pos hδ_pos)).2 (by linarith)
    have h2526 : 25 / δ ^ 2 + 1 / δ ^ 2 = 26 / δ ^ 2 := by ring
    linarith
  have hd3 : (3 * δ / 5) ^ 3 ≤ (1 - σ) ^ 3 := pow_le_pow_left₀ (by positivity) hd_ge 3
  have hprof_pref : C / (1 - σ) ≤ 5 * C / (3 * δ) := by
    calc
      C / (1 - σ) ≤ C / (3 * δ / 5) :=
        div_le_div_of_nonneg_left hC.le (by positivity) hd_ge
      _ = 5 * C / (3 * δ) := by field_simp [hδ_pos.ne']
  have hprof_base : 27 * (L : ℝ) / (1 - σ) ^ 3 ≤ 3250 / δ ^ 5 := by
    calc
      27 * (L : ℝ) / (1 - σ) ^ 3
          ≤ 27 * (26 / δ ^ 2) / (3 * δ / 5) ^ 3 :=
        div_le_div₀ (by positivity) (by gcongr) (by positivity) hd3
      _ = 3250 / δ ^ 5 := by
        rw [div_pow, mul_pow]
        field_simp [hδ_pos.ne']
        norm_num
  have hrem_pref : 7 * C / (6 * (1 - σ)) ≤ 35 * C / (18 * δ) := by
    calc
      7 * C / (6 * (1 - σ)) ≤ 7 * C / (6 * (3 * δ / 5)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = 35 * C / (18 * δ) := by field_simp [hδ_pos.ne']; ring
  exact ⟨hL_pos, hσ_lt, hprof_pref, hprof_base, hrem_pref⟩

/-- **Explicit-Rate Reciprocal Gevrey-1 Corollary (exact sharp constants, no existential `∃ L`):**
with `δ = 1 - r / R ∈ (0, 1]`, selecting `L = ⌈25 / δ^2⌉₊` yields the exact sharp bounds
`‖A_s(u)‖ ≤ (5 * C / (3 * δ)) * (3250 / δ^5)^s * s!` and
`‖q_n(u) - ∑_{s < p} A_s(u) n^{-s}‖ ≤ (35 * C / (18 * δ)) * (3250 / δ^5)^p * p! / n^p`
for all `n, p ≥ 1`, `s ≥ 0`, and `‖u‖ ≤ r < R`. -/
theorem polynomial_reciprocal_gevrey_expansion_explicit
    (P : ℕ → Polynomial ℝ) {C R r : ℝ}
    (hC : 0 < C) (hR : 0 < R) (hr : 0 ≤ r) (hrR : r < R)
    (hdegree : ∀ m, 0 < m → (P m).natDegree ≤ m)
    (hsample : ∀ m, 0 < m → ∀ k : ℕ, 0 < k →
      |(P m).eval (1 / (k : ℝ))| ≤ C * (1 / R) ^ m)
    {n p : ℕ} (hn : 0 < n) (hp : 0 < p) {u : ℂ} (hu : ‖u‖ ≤ r) :
    (∀ s : ℕ, ‖reciprocalCoefficientProfile P s u‖ ≤
      5 * C / (3 * (1 - r / R)) * (3250 / (1 - r / R) ^ 5) ^ s * (s.factorial : ℝ)) ∧
    ‖reciprocalSampledFunction P n u - reciprocalProfileExpansion P n p u‖ ≤
      35 * C / (18 * (1 - r / R)) *
        (3250 / (1 - r / R) ^ 5) ^ p * (p.factorial : ℝ) / (n : ℝ) ^ p := by
  let δ : ℝ := 1 - r / R
  let L : ℕ := Nat.ceil (25 / δ ^ 2)
  let σ : ℝ := (r / R) * Real.exp (2 / Real.sqrt (L : ℝ))
  obtain ⟨hL_pos, hσ_lt, hprof_pref, hprof_base, hrem_pref⟩ :=
    explicit_L_paper_bounds hC hR hr hrR
  have hδ_pos : 0 < δ := sub_pos.mpr ((div_lt_one hR).2 hrR)
  have hd_pos : 0 < 1 - σ := sub_pos.mpr hσ_lt
  constructor
  · intro s
    have hg := polynomial_reciprocal_family_gevrey P s L hC hR hr hL_pos hdegree hsample hσ_lt
    have hprof := ((reciprocalProfile_of_summable P s hg.1 hg.2).1 u hu).2.2
    refine hprof.trans ?_
    change C / (1 - σ) * (27 * (L : ℝ) / (1 - σ) ^ 3) ^ s * (s.factorial : ℝ) ≤
      5 * C / (3 * δ) * (3250 / δ ^ 5) ^ s * (s.factorial : ℝ)
    gcongr
  · have hmain := (polynomial_reciprocal_gevrey_expansion_of_param
      P L hC hR hr hrR hL_pos hdegree hsample hσ_lt hn hp hu).2.2
    refine hmain.trans ?_
    change 7 * C / (6 * (1 - σ)) * (27 * (L : ℝ) / (1 - σ) ^ 3) ^ p * (p.factorial : ℝ) / (n : ℝ) ^ p ≤
      35 * C / (18 * δ) * (3250 / δ ^ 5) ^ p * (p.factorial : ℝ) / (n : ℝ) ^ p
    gcongr

/-- **Explicit-Rate Complex Reciprocal Gevrey-1 Corollary (100% lossless, exact sharp constants):**
for any complex polynomial family `P : ℕ → Polynomial ℂ` with `(P m).natDegree ≤ m` and
`‖(P m).eval (1/k)‖ ≤ C * (1/R)^m` (`m ≥ 0`, `k ≥ 1`), with `δ = 1 - r / R ∈ (0, 1]` and
`‖u‖ ≤ r < R`,
`‖A_s(u)‖ ≤ (5 * C / (3 * δ)) * (3250 / δ^5)^s * s!` and
`‖q_n(u) - ∑_{s < p} A_s(u) n^{-s}‖ ≤ (35 * C / (18 * δ)) * (3250 / δ^5)^p * p! / n^p`. -/
theorem polynomial_reciprocal_gevrey_expansion_complex_explicit
    (P : ℕ → Polynomial ℂ) {C R r : ℝ}
    (hC : 0 < C) (hR : 0 < R) (hr : 0 ≤ r) (hrR : r < R)
    (hdegree : ∀ m, (P m).natDegree ≤ m)
    (hsample : ∀ m, ∀ k : ℕ, 0 < k →
      ‖(P m).eval ((1 / (k : ℝ) : ℝ) : ℂ)‖ ≤ C * (1 / R) ^ m)
    {n p : ℕ} (hn : 0 < n) (hp : 0 < p) {u : ℂ} (hu : ‖u‖ ≤ r) :
    (∀ s : ℕ, ‖complexReciprocalProfileSeries P s u‖ ≤
      5 * C / (3 * (1 - r / R)) * (3250 / (1 - r / R) ^ 5) ^ s * (s.factorial : ℝ)) ∧
    ‖complexReciprocalSampledSeries P n u - complexReciprocalProfileExpansion P n p u‖ ≤
      35 * C / (18 * (1 - r / R)) *
        (3250 / (1 - r / R) ^ 5) ^ p * (p.factorial : ℝ) / (n : ℝ) ^ p := by
  let δ : ℝ := 1 - r / R
  let L : ℕ := Nat.ceil (25 / δ ^ 2)
  let σ : ℝ := (r / R) * Real.exp (2 / Real.sqrt (L : ℝ))
  obtain ⟨hL_pos, hσ_lt, hprof_pref, hprof_base, hrem_pref⟩ :=
    explicit_L_paper_bounds hC hR hr hrR
  have hδ_pos : 0 < δ := sub_pos.mpr ((div_lt_one hR).2 hrR)
  have hd_pos : 0 < 1 - σ := sub_pos.mpr hσ_lt
  obtain ⟨hprof_all, hrem_all⟩ :=
    polynomial_reciprocal_gevrey_expansion_complex_of_param P L hC hR hr hrR hL_pos
      hdegree hsample hσ_lt hu
  constructor
  · intro s
    refine (hprof_all s).trans ?_
    change C / (1 - σ) * (27 * (L : ℝ) / (1 - σ) ^ 3) ^ s * (s.factorial : ℝ) ≤
      5 * C / (3 * δ) * (3250 / δ ^ 5) ^ s * (s.factorial : ℝ)
    gcongr
  · refine (hrem_all n p hn hp).trans ?_
    change 7 * C / (6 * (1 - σ)) * (27 * (L : ℝ) / (1 - σ) ^ 3) ^ p * (p.factorial : ℝ) / (n : ℝ) ^ p ≤
      35 * C / (18 * δ) * (3250 / δ ^ 5) ^ p * (p.factorial : ℝ) / (n : ℝ) ^ p
    gcongr

end ExplicitRateCorollary

end Mathematics212
