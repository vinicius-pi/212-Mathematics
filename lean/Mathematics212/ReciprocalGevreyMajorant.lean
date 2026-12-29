import Mathematics212.GevreyMomentFactorial
import Mathematics212.RemezInequality
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Cubic geometric majorants for reciprocal Gevrey-1

Fixed-order analytic summation step, independent of polynomial representation,
using the sharp `4 * L` endpoint Markov bound at `x = 0` and the tight binomial
factor `(3s)! / (2s)! ≤ (27 / 4)^s s!`, yielding the tightened profile constant
`27 * L / (1 - σ)^3` (and `54 * L / (1 - σ)^3` for the `8 * L` interior scale).
-/

namespace Mathematics212

/-- General scaled cubic geometric majorant using the tight binomial bound
`(3s)! / (2s)! ≤ (27 / 4)^s * s!`. For scale `κ = 4` (endpoint) this gives `27 * L`;
for scale `κ = 8` (half-interval interior) this gives `54 * L`. -/
theorem cubic_geometric_gevrey_majorant_of_scale
    (a : ℕ → ℝ) (s : ℕ) {C κ L σ : ℝ}
    (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hL : 0 ≤ L) (hσ : 0 ≤ σ) (hσ1 : σ < 1)
    (ha : ∀ n, 0 ≤ a n)
    (hbound : ∀ n, a n ≤
      (C * (κ * L) ^ s / ((2 * s).factorial : ℝ)) *
        (((n + 1 : ℕ) : ℝ) ^ (3 * s) * σ ^ (n + 1))) :
    Summable a ∧ (∑' n, a n) ≤
      C / (1 - σ) * (((27 / 4) * κ * L) / (1 - σ) ^ 3) ^ s * (s.factorial : ℝ) := by
  have hd : 0 < 1 - σ := sub_pos.mpr hσ1
  let K : ℝ := C * (κ * L) ^ s / ((2 * s).factorial : ℝ)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨hm, hmoment⟩ := geometric_power_moment (3 * s) hσ hσ1
  have hmajor := hm.mul_left K
  have hsum : Summable a := Summable.of_nonneg_of_le ha hbound hmajor
  refine ⟨hsum, ?_⟩
  calc
    (∑' n, a n) ≤ ∑' n : ℕ,
        K * (((n + 1 : ℕ) : ℝ) ^ (3 * s) * σ ^ (n + 1)) :=
      hsum.tsum_le_tsum hbound hmajor
    _ = K * (∑' n : ℕ,
        ((n + 1 : ℕ) : ℝ) ^ (3 * s) * σ ^ (n + 1)) := by rw [tsum_mul_left]
    _ ≤ K * ((Nat.factorial (3 * s) : ℝ) / (1 - σ) ^ (3 * s + 1)) :=
      mul_le_mul_of_nonneg_left hmoment hK
    _ = (C / (1 - σ) * (κ * L / (1 - σ) ^ 3) ^ s) *
        ((Nat.factorial (3 * s) : ℝ) / ((2 * s).factorial : ℝ)) := by
      dsimp [K]
      rw [div_pow, pow_succ, pow_mul]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ (C / (1 - σ) * (κ * L / (1 - σ) ^ 3) ^ s) *
        ((27 / 4 : ℝ) ^ s * (s.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left (factorial_three_div_two_le_tight s) (by positivity)
    _ = C / (1 - σ) * (((27 / 4) * κ * L) / (1 - σ) ^ 3) ^ s *
        (s.factorial : ℝ) := by
      have hp : (κ * L / (1 - σ) ^ 3) ^ s * (27 / 4 : ℝ) ^ s =
          (((27 / 4) * κ * L) / (1 - σ) ^ 3) ^ s := by
        rw [← mul_pow]
        congr 1
        ring
      calc
        _ = C / (1 - σ) *
            ((κ * L / (1 - σ) ^ 3) ^ s * (27 / 4 : ℝ) ^ s) *
            (s.factorial : ℝ) := by ring
        _ = _ := by rw [hp]

/-- A nonnegative sequence dominated by the sharp endpoint (`4 * L`) reciprocal
cubic-degree majorant is summable, with tightened Gevrey-1 constant `27 * L / (1 - σ)^3`. -/
theorem cubic_geometric_gevrey_majorant
    (a : ℕ → ℝ) (s : ℕ) {C L σ : ℝ}
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hσ : 0 ≤ σ) (hσ1 : σ < 1)
    (ha : ∀ n, 0 ≤ a n)
    (hbound : ∀ n, a n ≤
      (C * (4 * L) ^ s / ((2 * s).factorial : ℝ)) *
        (((n + 1 : ℕ) : ℝ) ^ (3 * s) * σ ^ (n + 1))) :
    Summable a ∧ (∑' n, a n) ≤
      C / (1 - σ) * (27 * L / (1 - σ) ^ 3) ^ s * (s.factorial : ℝ) := by
  have h := cubic_geometric_gevrey_majorant_of_scale a s hC (by norm_num : (0 : ℝ) ≤ 4)
    hL hσ hσ1 ha hbound
  simpa only [show (27 / 4 : ℝ) * 4 * L = 27 * L by ring] using h

/-- Exact finite geometric sum bound for ratio `b > 1`: `∑_{s < p} b^s ≤ b^p / (b - 1)`. -/
lemma finite_geometric_sum_le_div {b : ℝ} (hb : 1 < b) (p : ℕ) :
    (∑ s ∈ Finset.range p, b ^ s) ≤ b ^ p / (b - 1) := by
  have hsub : 0 < b - 1 := sub_pos.mpr hb
  rw [le_div_iff₀ hsub, geom_sum_mul b p]
  linarith

/-- Tight finite Taylor-order summation for `b = 9 / d^2 ≥ 9` (`0 < d ≤ 1`):
`∑_{s < p} 9^s / d^(p + 2s + 1) ≤ (1 / (8 * d)) * (9 / d^3)^p`. -/
lemma finite_mixed_geometric_bound_tight (p : ℕ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    (∑ s ∈ Finset.range p,
      (9 : ℝ) ^ s / (1 - σ) ^ (p + 2 * s + 1)) ≤
        1 / (8 * (1 - σ)) * (9 / (1 - σ) ^ 3) ^ p := by
  let d : ℝ := 1 - σ
  have hd : 0 < d := sub_pos.mpr hσ1
  have hd1 : d ≤ 1 := by dsimp [d]; linarith
  have hd2 : d ^ 2 ≤ 1 := by nlinarith
  have hb_ge : (9 : ℝ) ≤ 9 / d ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hd)]
    nlinarith
  have hb_gt : (1 : ℝ) < 9 / d ^ 2 := by linarith
  have hbm1 : (8 : ℝ) ≤ 9 / d ^ 2 - 1 := by linarith
  have heq (s : ℕ) : (9 : ℝ) ^ s / d ^ (p + 2 * s + 1) =
      (1 / d ^ (p + 1)) * (9 / d ^ 2) ^ s := by
    rw [div_pow, ← pow_mul]
    have hexp : p + 2 * s + 1 = (p + 1) + 2 * s := by omega
    rw [hexp, pow_add]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  change (∑ s ∈ Finset.range p, (9 : ℝ) ^ s / d ^ (p + 2 * s + 1)) ≤ _
  calc
    _ = (1 / d ^ (p + 1)) * ∑ s ∈ Finset.range p, (9 / d ^ 2) ^ s := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun s _ => heq s)
    _ ≤ (1 / d ^ (p + 1)) * ((9 / d ^ 2) ^ p / (9 / d ^ 2 - 1)) :=
      mul_le_mul_of_nonneg_left (finite_geometric_sum_le_div hb_gt p) (by positivity)
    _ ≤ (1 / d ^ (p + 1)) * ((9 / d ^ 2) ^ p / 8) := by
      gcongr
    _ = 1 / (8 * d) * (9 / d ^ 3) ^ p := by
      rw [div_pow, div_pow, ← pow_mul, ← pow_mul, pow_succ]
      have h3p : 3 * p = p + 2 * p := by omega
      rw [h3p, pow_add]
      field_simp [hd.ne']

/-- Tight mixed moments for the large-degree regime using `(p + 2s)! / (2s)! ≤ 3^p (9/4)^s p!`. -/
theorem mixed_geometric_gevrey_moment (p s : ℕ)
    {σ : ℝ} (hσ : 0 ≤ σ) (hσ1 : σ < 1) :
    Summable (fun k : ℕ =>
      (((k + 1 : ℕ) : ℝ) ^ (p + 2 * s) * σ ^ (k + 1)) /
        ((2 * s).factorial : ℝ)) ∧
    (∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ (p + 2 * s) * σ ^ (k + 1)) /
      ((2 * s).factorial : ℝ)) ≤
        (3 : ℝ) ^ p * (9 / 4 : ℝ) ^ s * (p.factorial : ℝ) / (1 - σ) ^ (p + 2 * s + 1) := by
  obtain ⟨hm, hb⟩ := geometric_power_moment (p + 2 * s) hσ hσ1
  have hsum := hm.div_const ((2 * s).factorial : ℝ)
  refine ⟨hsum, ?_⟩
  rw [tsum_div_const]
  calc
    _ ≤ (((p + 2 * s).factorial : ℝ) / (1 - σ) ^ (p + 2 * s + 1)) /
        ((2 * s).factorial : ℝ) := div_le_div_of_nonneg_right hb (by positivity)
    _ = (((p + 2 * s).factorial : ℝ) / ((2 * s).factorial : ℝ)) /
        (1 - σ) ^ (p + 2 * s + 1) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (factorial_mixed_le_tight p s) (by positivity)

/-- Normalize the exponential degree loss before summing over a family. -/
theorem reciprocal_exponential_weight (m : ℕ) (r R L : ℝ) :
    Real.exp (2 * (m : ℝ) / Real.sqrt L) * (1 / R) ^ m * r ^ m =
      ((r / R) * Real.exp (2 / Real.sqrt L)) ^ m := by
  have he : Real.exp (2 * (m : ℝ) / Real.sqrt L) =
      Real.exp (2 / Real.sqrt L) ^ m := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [he, ← mul_pow, ← mul_pow]
  congr 1
  ring

/-- Sharp endpoint sampled polynomial estimate at `x = 0` (`4 * L` via
`polynomial_reciprocal_endpoint_factorial_bound`), including derivative orders above the degree. -/
theorem polynomial_reciprocal_family_pointwise
    (P : ℕ → Polynomial ℝ) (m s L : ℕ) {C R r : ℝ}
    (hC : 0 < C) (hR : 0 < R) (hr : 0 ≤ r) (hL : 0 < L)
    (hm : 0 < m) (hdegree : (P m).natDegree ≤ m)
    (hsample : ∀ k : ℕ, 0 < k →
      |(P m).eval (1 / (k : ℝ))| ≤ C * (1 / R) ^ m) :
    |((Polynomial.derivative^[s]) (P m)).eval 0| / (s.factorial : ℝ) * r ^ m ≤
      (C * (4 * (L : ℝ)) ^ s / ((2 * s).factorial : ℝ)) *
        ((m : ℝ) ^ (3 * s) * ((r / R) * Real.exp (2 / Real.sqrt (L : ℝ))) ^ m) := by
  by_cases hs : s ≤ m
  · have hb := polynomial_reciprocal_endpoint_factorial_bound
      (P m) (C * (1 / R) ^ m) L m s (by positivity) hL hm hs hdegree hsample
    have hw := mul_le_mul_of_nonneg_right hb (pow_nonneg hr m)
    refine hw.trans_eq ?_
    calc
      _ = (C * (4 * (L : ℝ)) ^ s / ((2 * s).factorial : ℝ)) *
          ((m : ℝ) ^ (3 * s) *
            (Real.exp (2 * (m : ℝ) / Real.sqrt (L : ℝ)) * (1 / R) ^ m * r ^ m)) := by ring
      _ = _ := by rw [reciprocal_exponential_weight]
  · have hz : (Polynomial.derivative^[s]) (P m) = 0 :=
      Polynomial.iterate_derivative_eq_zero (hdegree.trans_lt (Nat.lt_of_not_ge hs))
    rw [hz]
    simp only [Polynomial.eval_zero, abs_zero, zero_div, zero_mul]
    positivity

/-- Reciprocal samples for a degree-controlled polynomial family imply absolute
summability of every weighted Taylor order with tightened Gevrey-1 constant `27 * L / d^3`. -/
theorem polynomial_reciprocal_family_gevrey
    (P : ℕ → Polynomial ℝ) (s L : ℕ) {C R r : ℝ}
    (hC : 0 < C) (hR : 0 < R) (hr : 0 ≤ r) (hL : 0 < L)
    (hdegree : ∀ m, 0 < m → (P m).natDegree ≤ m)
    (hsample : ∀ m, 0 < m → ∀ k : ℕ, 0 < k →
      |(P m).eval (1 / (k : ℝ))| ≤ C * (1 / R) ^ m)
    (hσ : (r / R) * Real.exp (2 / Real.sqrt (L : ℝ)) < 1) :
    Summable (fun n : ℕ =>
      |((Polynomial.derivative^[s]) (P (n + 1))).eval 0| /
        (s.factorial : ℝ) * r ^ (n + 1)) ∧
      (∑' n : ℕ, |((Polynomial.derivative^[s]) (P (n + 1))).eval 0| /
        (s.factorial : ℝ) * r ^ (n + 1)) ≤
      C / (1 - (r / R) * Real.exp (2 / Real.sqrt (L : ℝ))) *
        (27 * (L : ℝ) /
          (1 - (r / R) * Real.exp (2 / Real.sqrt (L : ℝ))) ^ 3) ^ s *
        (s.factorial : ℝ) := by
  apply cubic_geometric_gevrey_majorant _ s hC.le (Nat.cast_nonneg L)
    (mul_nonneg (div_nonneg hr hR.le) (Real.exp_pos _).le) hσ
  · intro n
    positivity
  · intro n
    exact polynomial_reciprocal_family_pointwise P (n + 1) s L hC hR hr hL
      (Nat.succ_pos n) (hdegree _ (Nat.succ_pos n)) (hsample _ (Nat.succ_pos n))

/-- Every strict subradius admits a positive natural Remez parameter. The
parameter depends only on the radii, not on the derivative order or family. -/
theorem exists_reciprocal_gevrey_parameter {R r : ℝ}
    (hR : 0 < R) (hr : 0 ≤ r) (hrR : r < R) :
    ∃ L : ℕ, 0 < L ∧ (r / R) * Real.exp (2 / Real.sqrt (L : ℝ)) < 1 := by
  by_cases hr0 : r = 0
  · exact ⟨1, by norm_num, by simp [hr0]⟩
  have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
  have hratio : 1 < R / r := (one_lt_div hrp).2 hrR
  have hlog : 0 < Real.log (R / r) := Real.log_pos hratio
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / Real.log (R / r))
  have hNp : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hNnat : 0 < N := by exact_mod_cast hNp
  refine ⟨N ^ 2, pow_pos hNnat _, ?_⟩
  have hexponent : 2 / (N : ℝ) < Real.log (R / r) := by
    apply (div_lt_iff₀ hNp).2
    have := (div_lt_iff₀ hlog).1 hN
    nlinarith
  have he : Real.exp (2 / (N : ℝ)) < R / r := by
    rw [← Real.exp_log (div_pos hR hrp)]
    exact Real.exp_lt_exp.mpr hexponent
  rw [Nat.cast_pow, Real.sqrt_sq hNp.le]
  calc
    r / R * Real.exp (2 / (N : ℝ)) < r / R * (R / r) :=
      mul_lt_mul_of_pos_left he (div_pos hrp hR)
    _ = 1 := by field_simp [ne_of_gt hR, ne_of_gt hrp]

/-- All strict subradii, including zero, with one natural parameter working
simultaneously for every derivative order and tightened constant `27 * L / d^3`. -/
theorem polynomial_reciprocal_family_gevrey_all_radii
    (P : ℕ → Polynomial ℝ) {C R : ℝ}
    (hC : 0 < C) (hR : 0 < R)
    (hdegree : ∀ m, 0 < m → (P m).natDegree ≤ m)
    (hsample : ∀ m, 0 < m → ∀ k : ℕ, 0 < k →
      |(P m).eval (1 / (k : ℝ))| ≤ C * (1 / R) ^ m) :
    ∀ r : ℝ, 0 ≤ r → r < R → ∃ L : ℕ, 0 < L ∧
      (r / R) * Real.exp (2 / Real.sqrt (L : ℝ)) < 1 ∧ ∀ s : ℕ,
      Summable (fun n : ℕ =>
        |((Polynomial.derivative^[s]) (P (n + 1))).eval 0| /
          (s.factorial : ℝ) * r ^ (n + 1)) ∧
      (∑' n : ℕ, |((Polynomial.derivative^[s]) (P (n + 1))).eval 0| /
          (s.factorial : ℝ) * r ^ (n + 1)) ≤
        C / (1 - (r / R) * Real.exp (2 / Real.sqrt (L : ℝ))) *
          (27 * (L : ℝ) /
            (1 - (r / R) * Real.exp (2 / Real.sqrt (L : ℝ))) ^ 3) ^ s *
          (s.factorial : ℝ) := by
  intro r hr hrR
  obtain ⟨L, hL, hσ⟩ := exists_reciprocal_gevrey_parameter hR hr hrR
  exact ⟨L, hL, hσ, fun s => polynomial_reciprocal_family_gevrey
    P s L hC hR hr hL hdegree hsample hσ⟩

end Mathematics212
