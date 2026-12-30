import Mathematics212.Triangular.LagrangeExtremizer
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Sharp Lambert-W Radius Loss Under Triangular Finite Reciprocal Sampling

This module formalizes the sharp asymptotic growth of the worst-case shrinking-disk
norm `triangularMaxNorm m d` from `Mathematics212.Triangular.LagrangeExtremizer`:

1. Defines `triangularLossConst : ℝ` as the unique `w > 0` solving `w * exp w = exp (-1)`,
   and establishes `0.27 < w < 0.29`.
2. Proves the exact non-asymptotic saddle-point upper bound
   `triangularMaxNorm m 0 ≤ (triangularLossConst⁻¹) ^ (m + 1)` for all `m`.
3. Proves the sharp moving-node lower bound at `j_m = ⌊m / (1 + w)⌋₊ + 1` using the
   elementary factorial upper bound `n! ≤ e * n * (n / e)^n`, yielding
   `|L_{j_m}(0)| ^ (1 / m) → w⁻¹` and `B_m(0) ^ (1 / m) → w⁻¹`.
4. Extends the limit to every shrinking disk `d ≥ 0` via a monotone integral sandwich:
   `B_m(d) ^ (1 / m) → w⁻¹ * exp (∫ x in 0..1, log (1 + d * x))`.
5. Constructs the moving-node sharpness witness `P_m` whose fixed-rank evaluations
   all vanish eventually (`∀ j ≥ 1, ∀ᶠ m, P_m(1/j) = 0`) while `(|P_m(0)| / C0)^(1/m) → (R * w)⁻¹`.
-/

namespace Mathematics212

open Filter Topology Finset

/-! ### 1. The Lambert-W loss constant `w > 0` solving `w * exp w = exp (-1)` -/

private theorem strictMonoOn_mul_exp :
    StrictMonoOn (fun w : ℝ => w * Real.exp w) (Set.Ici 0) := by
  intro a ha b hb hab
  have ha0 : (0 : ℝ) ≤ a := ha
  have hb0 : (0 : ℝ) < b := lt_of_le_of_lt ha0 hab
  have hexp_lt : Real.exp a < Real.exp b := Real.exp_lt_exp.mpr hab
  have hexp_pos : 0 < Real.exp b := Real.exp_pos b
  calc
    a * Real.exp a ≤ a * Real.exp b := mul_le_mul_of_nonneg_left hexp_lt.le ha0
    _ < b * Real.exp b := mul_lt_mul_of_pos_right hab hexp_pos

private theorem existsUnique_triangularLossConst :
    ∃! w : ℝ, 0 < w ∧ w * Real.exp w = Real.exp (-1) := by
  have hcont : ContinuousOn (fun w : ℝ => w * Real.exp w) (Set.Icc 0 1) :=
    (continuous_id.mul Real.continuous_exp).continuousOn
  have hmem : Real.exp (-1) ∈ Set.Icc ((0 : ℝ) * Real.exp 0) ((1 : ℝ) * Real.exp 1) := by
    refine ⟨?_, ?_⟩
    · simp [(Real.exp_pos (-1 : ℝ)).le]
    · simp [Real.exp_le_exp.mpr (by norm_num : (-1 : ℝ) ≤ 1)]
  rcases intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont hmem with ⟨w, hwIcc, hweq⟩
  have hw_pos : 0 < w := by
    rcases eq_or_lt_of_le hwIcc.1 with rfl | hlt
    · simp at hweq
      exact absurd hweq.symm (Real.exp_pos (-1)).ne'
    · exact hlt
  refine ⟨w, ⟨hw_pos, hweq⟩, ?_⟩
  intro w' ⟨hw'_pos, hw'_eq⟩
  exact strictMonoOn_mul_exp.injOn hw'_pos.le hw_pos.le (hw'_eq.trans hweq.symm)

/-- The unique positive solution `w > 0` of `w * exp w = exp (-1)` (`w ≈ 0.2784645...`). -/
noncomputable def triangularLossConst : ℝ :=
  Classical.choose existsUnique_triangularLossConst

theorem triangularLossConst_pos : 0 < triangularLossConst :=
  (Classical.choose_spec existsUnique_triangularLossConst).1.1

theorem triangularLossConst_eq :
    triangularLossConst * Real.exp triangularLossConst = Real.exp (-1) :=
  (Classical.choose_spec existsUnique_triangularLossConst).1.2

theorem triangularLossConst_unique {w : ℝ} (hw : 0 < w)
    (heq : w * Real.exp w = Real.exp (-1)) :
    w = triangularLossConst :=
  (Classical.choose_spec existsUnique_triangularLossConst).2 w ⟨hw, heq⟩

theorem exp_one_add_triangularLossConst :
    Real.exp (1 + triangularLossConst) = triangularLossConst⁻¹ := by
  have hw0 : triangularLossConst ≠ 0 := triangularLossConst_pos.ne'
  rw [Real.exp_add]
  have h1 : triangularLossConst * (Real.exp 1 * Real.exp triangularLossConst) = 1 := by
    calc
      triangularLossConst * (Real.exp 1 * Real.exp triangularLossConst)
          = Real.exp 1 * (triangularLossConst * Real.exp triangularLossConst) := by ring
      _ = Real.exp 1 * Real.exp (-1) := by rw [triangularLossConst_eq]
      _ = Real.exp (1 + (-1)) := by rw [← Real.exp_add]
      _ = 1 := by simp
  exact eq_inv_of_mul_eq_one_right h1

theorem log_triangularLossConst :
    Real.log triangularLossConst = -(1 + triangularLossConst) := by
  have h := congrArg Real.log exp_one_add_triangularLossConst
  rw [Real.log_exp, Real.log_inv] at h
  linarith

theorem one_add_exp_div_one_add_triangularLossConst :
    (1 + Real.exp (1 + triangularLossConst)) / (1 + triangularLossConst) =
      triangularLossConst⁻¹ := by
  rw [exp_one_add_triangularLossConst]
  have hw0 : triangularLossConst ≠ 0 := triangularLossConst_pos.ne'
  have h1w : 1 + triangularLossConst ≠ 0 := by linarith [triangularLossConst_pos]
  field_simp
  ring

/-- Numerical enclosure `0.27 < triangularLossConst < 0.29`. -/
theorem triangularLossConst_bounds :
    (0.27 : ℝ) < triangularLossConst ∧ triangularLossConst < (0.29 : ℝ) := by
  have h_lower : (0.27 : ℝ) * Real.exp (0.27 : ℝ) < Real.exp (-1) := by
    have hneg : (0.865 : ℝ) ≤ Real.exp (-0.135 : ℝ) := by
      have := Real.add_one_le_exp (-0.135 : ℝ)
      linarith
    have hexp_half : Real.exp (0.135 : ℝ) ≤ (0.865 : ℝ)⁻¹ := by
      have hmul : Real.exp (0.135 : ℝ) * (0.865 : ℝ) ≤ 1 := by
        calc
          Real.exp (0.135 : ℝ) * (0.865 : ℝ)
              ≤ Real.exp (0.135 : ℝ) * Real.exp (-0.135 : ℝ) :=
            mul_le_mul_of_nonneg_left hneg (Real.exp_pos _).le
          _ = Real.exp (0.135 + -0.135) := by rw [← Real.exp_add]
          _ = 1 := by norm_num
      have hle : Real.exp (0.135 : ℝ) ≤ 1 / (0.865 : ℝ) :=
        (le_div_iff₀ (by norm_num : (0 : ℝ) < 0.865)).mpr hmul
      simpa [one_div] using hle
    have hexp_27 : Real.exp (0.27 : ℝ) ≤ ((0.865 : ℝ)⁻¹) ^ 2 := by
      have hsplit : Real.exp (0.27 : ℝ) = (Real.exp (0.135 : ℝ)) ^ 2 := by
        rw [sq, ← Real.exp_add]
        norm_num
      rw [hsplit]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hexp_half 2
    have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have hprod : (0.27 : ℝ) * Real.exp (0.27 : ℝ) * Real.exp 1 < 1 := by
      have h1 : (0.27 : ℝ) * Real.exp (0.27 : ℝ) ≤ (0.27 : ℝ) * ((0.865 : ℝ)⁻¹) ^ 2 := by
        nlinarith
      have h2 : (0.27 : ℝ) * ((0.865 : ℝ)⁻¹) ^ 2 * 2.7182818286 < 1 := by norm_num
      have hpos : 0 < (0.27 : ℝ) * Real.exp (0.27 : ℝ) := by positivity
      calc
        (0.27 : ℝ) * Real.exp (0.27 : ℝ) * Real.exp 1
            < (0.27 : ℝ) * Real.exp (0.27 : ℝ) * 2.7182818286 :=
          mul_lt_mul_of_pos_left he1 hpos
        _ ≤ (0.27 : ℝ) * ((0.865 : ℝ)⁻¹) ^ 2 * 2.7182818286 :=
          mul_le_mul_of_nonneg_right h1 (by norm_num)
        _ < 1 := h2
    have hdiv : Real.exp (-1 : ℝ) = 1 / Real.exp 1 := by rw [Real.exp_neg, one_div]
    rw [hdiv]
    exact (lt_div_iff₀ (Real.exp_pos 1)).mpr hprod
  have h_upper : Real.exp (-1) < (0.29 : ℝ) * Real.exp (0.29 : ℝ) := by
    have h29 : (1.29 : ℝ) ≤ Real.exp (0.29 : ℝ) := by
      have := Real.add_one_le_exp (0.29 : ℝ)
      linarith
    have he1 : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
    have hprod : (1 : ℝ) < (0.29 : ℝ) * Real.exp (0.29 : ℝ) * Real.exp 1 := by
      calc
        (1 : ℝ) < (0.29 : ℝ) * 1.29 * 2.7182818283 := by norm_num
        _ ≤ (0.29 : ℝ) * Real.exp (0.29 : ℝ) * 2.7182818283 := by nlinarith
        _ < (0.29 : ℝ) * Real.exp (0.29 : ℝ) * Real.exp 1 := by
          have hpos : 0 < (0.29 : ℝ) * Real.exp (0.29 : ℝ) := by positivity
          exact mul_lt_mul_of_pos_left he1 hpos
    have hdiv : Real.exp (-1 : ℝ) = (Real.exp 1)⁻¹ := Real.exp_neg 1
    rw [hdiv]
    exact (inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)).mpr (by linarith)
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    have hmono := strictMonoOn_mul_exp.monotoneOn triangularLossConst_pos.le (by norm_num) hle
    rw [triangularLossConst_eq] at hmono
    linarith
  · by_contra hle
    push Not at hle
    have hmono := strictMonoOn_mul_exp.monotoneOn (by norm_num) triangularLossConst_pos.le hle
    rw [triangularLossConst_eq] at hmono
    linarith

/-! ### 2. Non-asymptotic saddle-point upper bound -/

/-- Exact non-asymptotic saddle-point upper bound: for every `m`,
`triangularMaxNorm m 0 ≤ (triangularLossConst⁻¹) ^ (m + 1)`. -/
theorem triangularMaxNorm_zero_le (m : ℕ) :
    triangularMaxNorm m 0 ≤ (triangularLossConst⁻¹) ^ (m + 1) := by
  set w : ℝ := triangularLossConst
  set r : ℝ := 1 + w
  have hw_pos : 0 < w := triangularLossConst_pos
  have hr_pos : 0 < r := by linarith
  have hexp_r : Real.exp r = w⁻¹ := exp_one_add_triangularLossConst
  have hratio : (1 + Real.exp r) / r = w⁻¹ := one_add_exp_div_one_add_triangularLossConst
  unfold triangularMaxNorm
  simp only [neg_zero, zero_div]
  have hstep1 :
      ∑ j ∈ Finset.Icc 2 (m + 1), |(triangularLagrangePolyReal m j).eval 0| =
        ∑ j ∈ Finset.Icc 2 (m + 1),
          (m.choose (j - 1) : ℝ) * ((j : ℝ) ^ m / (m.factorial : ℝ)) := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    simp only [Finset.mem_Icc] at hj
    exact triangularLagrangePolyReal_eval_zero_abs_eq_choose (by omega) hj.2
  rw [hstep1]
  have hreindex :
      ∑ j ∈ Finset.Icc 2 (m + 1),
          (m.choose (j - 1) : ℝ) * ((j : ℝ) ^ m / (m.factorial : ℝ)) =
        ∑ i ∈ Finset.Icc 1 m,
          (m.choose i : ℝ) * (((i + 1 : ℕ) : ℝ) ^ m / (m.factorial : ℝ)) := by
    refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Icc] at hj ⊢
      omega
    · intro j1 hj1 j2 hj2 heq
      simp only [Finset.mem_Icc] at hj1 hj2
      omega
    · intro i hi
      refine ⟨i + 1, ?_, by omega⟩
      simp only [Finset.mem_Icc] at hi ⊢
      omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      have hsub : j - 1 + 1 = j := by omega
      rw [hsub]
  rw [hreindex]
  have hsub_range : Finset.Icc 1 m ⊆ Finset.range (m + 1) := by
    intro i hi
    simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢
    omega
  have hstep2 :
      ∑ i ∈ Finset.Icc 1 m,
          (m.choose i : ℝ) * (((i + 1 : ℕ) : ℝ) ^ m / (m.factorial : ℝ)) ≤
        ∑ i ∈ Finset.range (m + 1),
          (m.choose i : ℝ) * (((i + 1 : ℕ) : ℝ) ^ m / (m.factorial : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_range (fun _ _ _ => by positivity)
  have hstep3 :
      ∑ i ∈ Finset.range (m + 1),
          (m.choose i : ℝ) * (((i + 1 : ℕ) : ℝ) ^ m / (m.factorial : ℝ)) ≤
        ∑ i ∈ Finset.range (m + 1),
          (Real.exp r / r ^ m) * ((Real.exp r) ^ i * (1 : ℝ) ^ (m - i) * (m.choose i : ℝ)) := by
    refine Finset.sum_le_sum ?_
    intro i _
    have hpow_le :
        (r * ((i + 1 : ℕ) : ℝ)) ^ m / (m.factorial : ℝ) ≤ Real.exp (r * ((i + 1 : ℕ) : ℝ)) :=
      Real.pow_div_factorial_le_exp (x := r * ((i + 1 : ℕ) : ℝ)) (by positivity) m
    have hexp_mul : Real.exp (r * ((i + 1 : ℕ) : ℝ)) = (Real.exp r) ^ (i + 1) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hexp_mul, mul_pow, mul_div_assoc] at hpow_le
    have hdiv_le :
        ((i + 1 : ℕ) : ℝ) ^ m / (m.factorial : ℝ) ≤ (Real.exp r) ^ (i + 1) / r ^ m := by
      rw [le_div_iff₀ (pow_pos hr_pos m)]
      linarith
    have hchoose_nn : (0 : ℝ) ≤ (m.choose i : ℝ) := Nat.cast_nonneg _
    calc
      (m.choose i : ℝ) * (((i + 1 : ℕ) : ℝ) ^ m / (m.factorial : ℝ))
          ≤ (m.choose i : ℝ) * ((Real.exp r) ^ (i + 1) / r ^ m) :=
        mul_le_mul_of_nonneg_left hdiv_le hchoose_nn
      _ = (Real.exp r / r ^ m) * ((Real.exp r) ^ i * (1 : ℝ) ^ (m - i) * (m.choose i : ℝ)) := by
        rw [pow_succ, one_pow]
        ring
  have hstep4 :
      ∑ i ∈ Finset.range (m + 1),
          (Real.exp r / r ^ m) * ((Real.exp r) ^ i * (1 : ℝ) ^ (m - i) * (m.choose i : ℝ)) =
        (w⁻¹) ^ (m + 1) := by
    rw [← Finset.mul_sum, ← add_pow (Real.exp r) 1 m]
    calc
      Real.exp r / r ^ m * (Real.exp r + 1) ^ m
          = Real.exp r * (((1 + Real.exp r) / r) ^ m) := by
        rw [div_pow, add_comm (Real.exp r) 1]
        ring
      _ = w⁻¹ * (w⁻¹) ^ m := by rw [hratio, hexp_r]
      _ = (w⁻¹) ^ (m + 1) := by rw [pow_succ']
  exact hstep2.trans (hstep3.trans hstep4.le)

/-! ### 3. Elementary factorial upper bound and moving-node lower bound -/

/-- Elementary factorial upper bound `n! ≤ e * n * (n / e)^n` for all `n ≥ 1`. -/
private theorem factorial_le_exp_mul_self_mul_div_exp_pow {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) ≤ Real.exp 1 * (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      simp only [zero_add, Nat.factorial_one, Nat.cast_one, pow_one, mul_one]
      rw [mul_div_cancel₀ _ he]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
      have hih := ih hk1
      have hlog : Real.log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ -(1 / ((k + 1 : ℕ) : ℝ)) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
        have hsub : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
          push_cast
          field_simp
          ring
        linarith
      have hlog_inv : 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
        rw [Real.log_div hk1_pos.ne' hk_pos.ne']
        rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
        linarith
      have h1_le : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hlog_inv hk1_pos.le
        rw [mul_one_div_cancel hk1_pos.ne'] at this
        exact this
      have hexp_le : Real.exp 1 ≤ (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k + 1) := by
        calc
          Real.exp 1 ≤ Real.exp (((k + 1 : ℕ) : ℝ) * Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ))) :=
            Real.exp_le_exp.mpr h1_le
          _ = (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k + 1) := by
            rw [mul_comm, ← Real.rpow_def_of_pos (div_pos hk1_pos hk_pos), Real.rpow_natCast]
      have hkey :
          (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k ≤
            (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) := by
        have h1 : Real.exp 1 * (k : ℝ) ^ (k + 1) ≤ ((k + 1 : ℕ) : ℝ) ^ (k + 1) := by
          rw [div_pow] at hexp_le
          exact (le_div_iff₀ (pow_pos hk_pos (k + 1))).mp hexp_le
        have h2 :
            (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k =
              (Real.exp 1 * (k : ℝ) ^ (k + 1)) / (Real.exp 1) ^ (k + 1) := by
          rw [div_pow, pow_succ', pow_succ']
          field_simp
        rw [h2, div_pow]
        exact div_le_div_of_nonneg_right h1 (pow_pos he_pos (k + 1)).le
      rw [Nat.factorial_succ]
      push_cast
      calc
        ((k : ℝ) + 1) * (k.factorial : ℝ)
            ≤ ((k : ℝ) + 1) * (Real.exp 1 * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) :=
          mul_le_mul_of_nonneg_left hih (by positivity)
        _ = Real.exp 1 * ((k : ℝ) + 1) * ((k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) := by ring
        _ ≤ Real.exp 1 * ((k : ℝ) + 1) * (((k : ℝ) + 1) / Real.exp 1) ^ (k + 1) := by
          have hkey' :
              (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k ≤ (((k : ℝ) + 1) / Real.exp 1) ^ (k + 1) := by
            simpa [Nat.cast_add, Nat.cast_one] using hkey
          exact mul_le_mul_of_nonneg_left hkey' (by positivity)

private theorem tendsto_one_div_nat :
    Tendsto (fun m : ℕ => (1 : ℝ) / (m : ℝ)) atTop (nhds 0) :=
  tendsto_one_div_atTop_nhds_zero_nat

/-- `log m / m → 0` as `m → ∞`. -/
private theorem tendsto_log_nat_div_self :
    Tendsto (fun m : ℕ => Real.log (m : ℝ) / (m : ℝ)) atTop (nhds 0) := by
  have hsqrt_top : Tendsto (fun m : ℕ => Real.sqrt (m : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hupper : Tendsto (fun m : ℕ => (2 : ℝ) / Real.sqrt (m : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsqrt_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    exact div_nonneg (Real.log_nonneg hm1) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hm)
    have hs_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hlog_sq : Real.log (m : ℝ) = 2 * Real.log (Real.sqrt (m : ℝ)) := by
      have hsq : (m : ℝ) = (Real.sqrt (m : ℝ)) ^ 2 := (Real.sq_sqrt hm_pos.le).symm
      conv_lhs => rw [hsq]
      rw [Real.log_pow]
      ring
    have hlog_le : Real.log (Real.sqrt (m : ℝ)) ≤ Real.sqrt (m : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hs_pos]
    calc
      Real.log (m : ℝ) / (m : ℝ)
          = 2 * Real.log (Real.sqrt (m : ℝ)) / (m : ℝ) := by rw [hlog_sq]
      _ ≤ 2 * Real.sqrt (m : ℝ) / (m : ℝ) := by
        exact div_le_div_of_nonneg_right (by linarith) hm_pos.le
      _ = 2 * Real.sqrt (m : ℝ) / (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) := by
        rw [Real.mul_self_sqrt hm_pos.le]
      _ = 2 / Real.sqrt (m : ℝ) := by
        field_simp [hs_pos.ne']

/-- For any `c > 0`, `c ^ (1 / m) → 1` as `m → ∞`. -/
private theorem tendsto_rpow_one_div_nat {c : ℝ} (hc : 0 < c) :
    Tendsto (fun m : ℕ => c ^ (1 / (m : ℝ))) atTop (nhds 1) := by
  have h1 : Tendsto (fun m : ℕ => Real.log c * (1 / (m : ℝ))) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul tendsto_one_div_nat
  have h2 : Tendsto (fun m : ℕ => Real.exp (Real.log c * (1 / (m : ℝ)))) atTop (nhds 1) := by
    have hcomp := (Real.continuous_exp.tendsto 0).comp h1
    simpa only [Function.comp_def, Real.exp_zero] using hcomp
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m _
  rw [Real.rpow_def_of_pos hc]

/-- For any `c > 0`, `(c ^ (m + 1)) ^ (1 / m) → c` as `m → ∞`. -/
private theorem tendsto_pow_succ_rpow_one_div {c : ℝ} (hc : 0 < c) :
    Tendsto (fun m : ℕ => (c ^ (m + 1)) ^ (1 / (m : ℝ))) atTop (nhds c) := by
  have h1 : Tendsto (fun m : ℕ => Real.log c * (1 + 1 / (m : ℝ))) atTop (nhds (Real.log c)) := by
    have hadd : Tendsto (fun m : ℕ => (1 : ℝ) + 1 / (m : ℝ)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add tendsto_one_div_nat
    simpa using tendsto_const_nhds.mul hadd
  have h2 : Tendsto (fun m : ℕ => Real.exp (Real.log c * (1 + 1 / (m : ℝ)))) atTop (nhds c) := by
    have hcomp := (Real.continuous_exp.tendsto (Real.log c)).comp h1
    simpa only [Function.comp_def, Real.exp_log hc] using hcomp
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hm)
  rw [← Real.rpow_natCast c (m + 1), ← Real.rpow_mul hc.le, Real.rpow_def_of_pos hc]
  congr 2
  push_cast
  field_simp

/-- The asymptotically optimal moving node `j_m = ⌊m / (1 + w)⌋₊ + 1`. -/
noncomputable def triangularMovingNode (m : ℕ) : ℕ :=
  Nat.floor ((m : ℝ) / (1 + triangularLossConst)) + 1

theorem triangularMovingNode_mem_Icc (m : ℕ) :
    triangularMovingNode m ∈ Finset.Icc 1 (m + 1) := by
  unfold triangularMovingNode
  simp only [Finset.mem_Icc]
  refine ⟨by omega, ?_⟩
  have h1w : (1 : ℝ) < 1 + triangularLossConst := by linarith [triangularLossConst_pos]
  have hdiv : (m : ℝ) / (1 + triangularLossConst) ≤ (m : ℝ) :=
    div_le_self (Nat.cast_nonneg m) h1w.le
  have hfloor : Nat.floor ((m : ℝ) / (1 + triangularLossConst)) ≤ m := by
    simpa [Nat.floor_natCast] using Nat.floor_mono hdiv
  omega

theorem two_le_triangularMovingNode {m : ℕ} (hm : 2 ≤ m) :
    2 ≤ triangularMovingNode m := by
  unfold triangularMovingNode
  have hw := triangularLossConst_bounds.2
  have h1 : ((1 : ℕ) : ℝ) ≤ (m : ℝ) / (1 + triangularLossConst) := by
    rw [Nat.cast_one, le_div_iff₀ (by linarith [triangularLossConst_pos])]
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hfl : 1 ≤ Nat.floor ((m : ℝ) / (1 + triangularLossConst)) :=
    (Nat.le_floor_iff (by positivity)).mpr h1
  omega

theorem triangularMovingNode_le_self {m : ℕ} (hm : 1 ≤ m) :
    triangularMovingNode m ≤ m := by
  unfold triangularMovingNode
  have hw := triangularLossConst_pos
  have hlt : (m : ℝ) / (1 + triangularLossConst) < (m : ℝ) := by
    rw [div_lt_iff₀ (by linarith)]
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hm)
    nlinarith
  have hfl : Nat.floor ((m : ℝ) / (1 + triangularLossConst)) < m :=
    (Nat.floor_lt (by positivity)).mpr hlt
  omega

/-- Sharp moving-node asymptotic limit:
`|L_{j_m}(0)| ^ (1 / m) → triangularLossConst⁻¹` for `j_m = ⌊m / (1 + w)⌋₊ + 1`. -/
theorem triangularLagrangePolyReal_moving_node_root_tendsto :
    Tendsto
      (fun m : ℕ =>
        |(triangularLagrangePolyReal m (Nat.floor ((m : ℝ) / (1 + triangularLossConst)) + 1)).eval
            0| ^
          (1 / (m : ℝ)))
      atTop
      (nhds triangularLossConst⁻¹) := by
  set w : ℝ := triangularLossConst
  set r : ℝ := 1 + w
  have hw_pos : 0 < w := triangularLossConst_pos
  have hr_pos : 0 < r := by linarith
  have hinv_pos : 0 < w⁻¹ := inv_pos.mpr hw_pos
  -- Upper bound sequence: ((w⁻¹)^(m+1))^(1/m) → w⁻¹
  have hupper_lim : Tendsto (fun m : ℕ => ((w⁻¹) ^ (m + 1)) ^ (1 / (m : ℝ))) atTop (nhds w⁻¹) :=
    tendsto_pow_succ_rpow_one_div hinv_pos
  -- Lower bound sequence via x_m = ⌊m / r⌋₊ / m
  let x : ℕ → ℝ := fun m => (Nat.floor ((m : ℝ) / r) : ℝ) / (m : ℝ)
  have hx_tendsto : Tendsto x atTop (nhds (1 / r)) := by
    have hlow : Tendsto (fun m : ℕ => 1 / r - 1 / (m : ℝ)) atTop (nhds (1 / r)) := by
      simpa using tendsto_const_nhds.sub tendsto_one_div_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hm)
      have hlt := Nat.sub_one_lt_floor ((m : ℝ) / r)
      dsimp only [x]
      rw [le_div_iff₀ hm_pos]
      have hrew : (1 / r - 1 / (m : ℝ)) * (m : ℝ) = (m : ℝ) / r - 1 := by
        field_simp
      linarith
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hm)
      have hle := Nat.floor_le (by positivity : (0 : ℝ) ≤ (m : ℝ) / r)
      dsimp only [x]
      rw [div_le_iff₀ hm_pos]
      have hrew : 1 / r * (m : ℝ) = (m : ℝ) / r := by ring
      linarith
  let g : ℕ → ℝ := fun m =>
    1 + Real.log (x m) - x m * Real.log (x m) - (1 - x m) * Real.log (1 - x m) -
      (2 + 2 * Real.log (m : ℝ)) / (m : ℝ)
  have hx0_pos : (0 : ℝ) < 1 / r := div_pos one_pos hr_pos
  have h1x0_pos : (0 : ℝ) < 1 - 1 / r := by
    have : 1 - 1 / r = w / r := by
      field_simp [hr_pos.ne']
      ring
    rw [this]
    exact div_pos hw_pos hr_pos
  have hval_limit :
      1 + Real.log (1 / r) - (1 / r) * Real.log (1 / r) -
          (1 - 1 / r) * Real.log (1 - 1 / r) =
        Real.log w⁻¹ := by
    have h1sub : 1 - 1 / r = w / r := by
      field_simp [hr_pos.ne']
      ring
    rw [h1sub, Real.log_div one_pos.ne' hr_pos.ne', Real.log_one, zero_sub,
      Real.log_div hw_pos.ne' hr_pos.ne', Real.log_inv, log_triangularLossConst]
    change 1 + -Real.log r - 1 / r * -Real.log r - w / r * (-(1 + w) - Real.log r) = -(-(1 + w))
    have hdef : r = 1 + w := rfl
    field_simp [hr_pos.ne']
    rw [hdef]
    ring
  have hg_tendsto : Tendsto g atTop (nhds (Real.log w⁻¹)) := by
    have hlogx : Tendsto (fun m => Real.log (x m)) atTop (nhds (Real.log (1 / r))) :=
      (Real.continuousAt_log hx0_pos.ne').tendsto.comp hx_tendsto
    have h1mx : Tendsto (fun m => 1 - x m) atTop (nhds (1 - 1 / r)) :=
      tendsto_const_nhds.sub hx_tendsto
    have hlog1mx : Tendsto (fun m => Real.log (1 - x m)) atTop (nhds (Real.log (1 - 1 / r))) :=
      (Real.continuousAt_log h1x0_pos.ne').tendsto.comp h1mx
    have herr : Tendsto (fun m : ℕ => (2 + 2 * Real.log (m : ℝ)) / (m : ℝ)) atTop (nhds 0) := by
      have h1 : Tendsto (fun m : ℕ => 2 * (1 / (m : ℝ)) + 2 * (Real.log (m : ℝ) / (m : ℝ)))
          atTop (nhds 0) := by
        simpa using (tendsto_const_nhds.mul tendsto_one_div_nat).add
          (tendsto_const_nhds.mul tendsto_log_nat_div_self)
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m _
      ring
    have hmain :=
      ((((tendsto_const_nhds (x := (1 : ℝ))).add hlogx).sub (hx_tendsto.mul hlogx)).sub
        (h1mx.mul hlog1mx)).sub herr
    rw [sub_zero, hval_limit] at hmain
    exact hmain
  have hlower_lim : Tendsto (fun m => Real.exp (g m)) atTop (nhds w⁻¹) := by
    have hcomp := (Real.continuous_exp.tendsto (Real.log w⁻¹)).comp hg_tendsto
    simpa only [Function.comp_def, Real.exp_log hinv_pos] using hcomp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim hupper_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with m hm
    set i : ℕ := Nat.floor ((m : ℝ) / r)
    set j : ℕ := i + 1
    set k : ℕ := m - i
    have hj2 : 2 ≤ j := two_le_triangularMovingNode hm
    have hjm : j ≤ m := triangularMovingNode_le_self (by omega)
    have hi1 : 1 ≤ i := by omega
    have hk1 : 1 ≤ k := by omega
    have hik : i + k = m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hA_eq :
        |(triangularLagrangePolyReal m j).eval 0| =
          (j : ℝ) ^ m / ((i.factorial : ℝ) * (k.factorial : ℝ)) := by
      rw [triangularLagrangePolyReal_eval_zero_abs]
      have h1 : j - 1 = i := by omega
      have h2 : m + 1 - j = k := by omega
      rw [h1, h2]
    have hA_pos : 0 < |(triangularLagrangePolyReal m j).eval 0| := by
      rw [hA_eq]
      positivity
    rw [Real.rpow_def_of_pos hA_pos]
    refine Real.exp_le_exp.mpr ?_
    have hfi := factorial_le_exp_mul_self_mul_div_exp_pow hi1
    have hfk := factorial_le_exp_mul_self_mul_div_exp_pow hk1
    have hlog_fi : Real.log (i.factorial : ℝ) ≤ 1 + Real.log (i : ℝ) + (i : ℝ) * (Real.log (i : ℝ) - 1) := by
      have h1 := Real.log_le_log (by positivity) hfi
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (Real.exp_pos 1).ne' hi_pos.ne', Real.log_exp, Real.log_pow,
        Real.log_div hi_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at h1
      linarith
    have hlog_fk : Real.log (k.factorial : ℝ) ≤ 1 + Real.log (k : ℝ) + (k : ℝ) * (Real.log (k : ℝ) - 1) := by
      have h1 := Real.log_le_log (by positivity) hfk
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (Real.exp_pos 1).ne' hk_pos.ne', Real.log_exp, Real.log_pow,
        Real.log_div hk_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at h1
      linarith
    have hlog_A :
        Real.log |(triangularLagrangePolyReal m j).eval 0| ≥
          (m : ℝ) * Real.log (i : ℝ) - Real.log (i.factorial : ℝ) - Real.log (k.factorial : ℝ) := by
      rw [hA_eq, Real.log_div (pow_pos hj_pos m).ne' (by positivity), Real.log_pow,
        Real.log_mul (by positivity) (by positivity)]
      have hji : Real.log (i : ℝ) ≤ Real.log (j : ℝ) :=
        Real.log_le_log hi_pos (by exact_mod_cast (by omega : i ≤ j))
      nlinarith
    have hx_eq : x m = (i : ℝ) / (m : ℝ) := rfl
    have h1mx_eq : 1 - x m = (k : ℝ) / (m : ℝ) := by
      rw [hx_eq]
      have hikR : (i : ℝ) + (k : ℝ) = (m : ℝ) := by exact_mod_cast hik
      field_simp [hm_pos.ne']
      linarith
    have hlog_i : Real.log (i : ℝ) = Real.log (x m) + Real.log (m : ℝ) := by
      rw [hx_eq, Real.log_div hi_pos.ne' hm_pos.ne']
      ring
    have hlog_k : Real.log (k : ℝ) = Real.log (1 - x m) + Real.log (m : ℝ) := by
      rw [h1mx_eq, Real.log_div hk_pos.ne' hm_pos.ne']
      ring
    have hlog_i_le : Real.log (i : ℝ) ≤ Real.log (m : ℝ) :=
      Real.log_le_log hi_pos (by exact_mod_cast (by omega : i ≤ m))
    have hlog_k_le : Real.log (k : ℝ) ≤ Real.log (m : ℝ) :=
      Real.log_le_log hk_pos (by exact_mod_cast (by omega : k ≤ m))
    have hikR : (i : ℝ) + (k : ℝ) = (m : ℝ) := by exact_mod_cast hik
    have hcomb :
        (m : ℝ) * g m ≤ Real.log |(triangularLagrangePolyReal m j).eval 0| := by
      dsimp only [g]
      have hmul_g :
          (m : ℝ) *
              (1 + Real.log (x m) - x m * Real.log (x m) - (1 - x m) * Real.log (1 - x m) -
                (2 + 2 * Real.log (m : ℝ)) / (m : ℝ)) =
            (m : ℝ) + (m : ℝ) * Real.log (x m) - (i : ℝ) * Real.log (x m) -
              (k : ℝ) * Real.log (1 - x m) - 2 - 2 * Real.log (m : ℝ) := by
        rw [hx_eq, h1mx_eq]
        field_simp [hm_pos.ne']
        ring
      rw [hmul_g]
      have halg :
          (m : ℝ) * Real.log (i : ℝ) -
              (1 + Real.log (i : ℝ) + (i : ℝ) * (Real.log (i : ℝ) - 1)) -
              (1 + Real.log (k : ℝ) + (k : ℝ) * (Real.log (k : ℝ) - 1)) =
            (m : ℝ) + (m : ℝ) * Real.log (x m) - (i : ℝ) * Real.log (x m) -
              (k : ℝ) * Real.log (1 - x m) - 2 - Real.log (i : ℝ) - Real.log (k : ℝ) := by
        rw [hlog_i, hlog_k]
        linear_combination (Real.log (m : ℝ) - 1) * hikR.symm
      linarith
    have hdiv := (div_le_div_of_nonneg_right hcomb hm_pos.le)
    rw [mul_div_cancel_left₀ _ hm_pos.ne'] at hdiv
    simpa [div_eq_mul_inv] using hdiv
  · filter_upwards [eventually_ge_atTop 2] with m hm
    have hmem : Nat.floor ((m : ℝ) / r) + 1 ∈ Finset.Icc 2 (m + 1) := by
      have h1 := two_le_triangularMovingNode hm
      have h2 := triangularMovingNode_mem_Icc m
      simp only [triangularMovingNode, Finset.mem_Icc] at h1 h2 ⊢
      exact ⟨h1, h2.2⟩
    have hterm_le :
        |(triangularLagrangePolyReal m (Nat.floor ((m : ℝ) / r) + 1)).eval 0| ≤
          triangularMaxNorm m 0 := by
      unfold triangularMaxNorm
      simp only [neg_zero, zero_div]
      exact Finset.single_le_sum (f := fun j => |(triangularLagrangePolyReal m j).eval 0|)
        (fun _ _ => abs_nonneg _) hmem
    have hle_pow :
        |(triangularLagrangePolyReal m (Nat.floor ((m : ℝ) / r) + 1)).eval 0| ≤
          (w⁻¹) ^ (m + 1) :=
      hterm_le.trans (triangularMaxNorm_zero_le m)
    exact Real.rpow_le_rpow (abs_nonneg _) hle_pow (by positivity)

/-- Center (`d = 0`) root limit: `triangularMaxNorm m 0 ^ (1 / m) → triangularLossConst⁻¹`. -/
theorem triangularMaxNorm_zero_root_tendsto :
    Tendsto
      (fun m : ℕ => (triangularMaxNorm m 0) ^ (1 / (m : ℝ)))
      atTop
      (nhds triangularLossConst⁻¹) := by
  have hupper :
      Tendsto (fun m : ℕ => ((triangularLossConst⁻¹) ^ (m + 1)) ^ (1 / (m : ℝ)))
        atTop (nhds triangularLossConst⁻¹) :=
    tendsto_pow_succ_rpow_one_div (inv_pos.mpr triangularLossConst_pos)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    triangularLagrangePolyReal_moving_node_root_tendsto hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with m hm
    have hmem : Nat.floor ((m : ℝ) / (1 + triangularLossConst)) + 1 ∈ Finset.Icc 2 (m + 1) := by
      have h1 := two_le_triangularMovingNode hm
      have h2 := triangularMovingNode_mem_Icc m
      simp only [triangularMovingNode, Finset.mem_Icc] at h1 h2 ⊢
      exact ⟨h1, h2.2⟩
    have hle :
        |(triangularLagrangePolyReal m (Nat.floor ((m : ℝ) / (1 + triangularLossConst)) + 1)).eval
            0| ≤
          triangularMaxNorm m 0 := by
      unfold triangularMaxNorm
      simp only [neg_zero, zero_div]
      exact Finset.single_le_sum (f := fun j => |(triangularLagrangePolyReal m j).eval 0|)
        (fun _ _ => abs_nonneg _) hmem
    exact Real.rpow_le_rpow (abs_nonneg _) hle (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with m _
    exact Real.rpow_le_rpow (triangularMaxNorm_nonneg m 0) (triangularMaxNorm_zero_le m)
      (by positivity)

/-! ### 4. Shrinking-disk limit via monotone integral sandwich -/

/-- Monotone integral sandwich for the Riemann sum `(1 / m) * ∑_{h=1}^m log (1 + h d / m)`. -/
private theorem tendsto_riemann_sum_log_one_add_mul {d : ℝ} (hd : 0 ≤ d) :
    Tendsto
      (fun m : ℕ =>
        (1 / (m : ℝ)) * ∑ h ∈ Finset.Icc 1 m, Real.log (1 + (h : ℝ) * d / (m : ℝ)))
      atTop
      (nhds (∫ x in (0 : ℝ)..1, Real.log (1 + d * x))) := by
  let f : ℝ → ℝ := fun x => Real.log (1 + d * x)
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := by
    refine ContinuousOn.log (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) ?_
    intro x hx
    have : 0 ≤ d * x := mul_nonneg hd hx.1
    linarith
  have hf_mono : MonotoneOn f (Set.Icc 0 1) := by
    intro a ha b hb hab
    have ha_pos : 0 < 1 + d * a := by nlinarith [ha.1]
    exact Real.log_le_log ha_pos (by nlinarith)
  have hupper_lim :
      Tendsto (fun m : ℕ => (∫ x in (0 : ℝ)..1, f x) + Real.log (1 + d) / (m : ℝ))
        atTop (nhds (∫ x in (0 : ℝ)..1, f x)) := by
    have h0 : Tendsto (fun m : ℕ => Real.log (1 + d) * (1 / (m : ℝ))) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul tendsto_one_div_nat
    have h0' : Tendsto (fun m : ℕ => Real.log (1 + d) / (m : ℝ)) atTop (nhds 0) :=
      h0.congr (fun m => by ring)
    simpa using tendsto_const_nhds.add h0'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hm)
    let a : ℕ → ℝ := fun k => (k : ℝ) / (m : ℝ)
    have hint : ∀ k < m, IntervalIntegrable f MeasureTheory.volume (a k) (a (k + 1)) := by
      intro k hk
      refine (hf_cont.mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le]
      · intro x hx
        refine ⟨le_trans (by positivity) hx.1, hx.2.trans ?_⟩
        dsimp only [a]
        rw [div_le_one hm_pos]
        exact_mod_cast hk
      · dsimp only [a]
        exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hm_pos.le
    have htel := intervalIntegral.sum_integral_adjacent_intervals hint
    have ha0 : a 0 = 0 := by simp [a]
    have ham : a m = 1 := by simp [a, div_self hm_pos.ne']
    rw [ha0, ham] at htel
    rw [← htel]
    have hsum_eq :
        (1 / (m : ℝ)) * ∑ h ∈ Finset.Icc 1 m, Real.log (1 + (h : ℝ) * d / (m : ℝ)) =
          ∑ k ∈ Finset.range m, (a (k + 1) - a k) * f (a (k + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun h _ => h - 1) ?_ ?_ ?_ ?_
      · intro h hh
        simp only [Finset.mem_Icc, Finset.mem_range] at hh ⊢
        omega
      · intro h1 hh1 h2 hh2 heq
        simp only [Finset.mem_Icc] at hh1 hh2
        omega
      · intro k hk
        refine ⟨k + 1, ?_, by omega⟩
        simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
        omega
      · intro h hh
        simp only [Finset.mem_Icc] at hh
        have hsub : h - 1 + 1 = h := by omega
        rw [hsub]
        dsimp only [a, f]
        have hdiff : (h : ℝ) / (m : ℝ) - ((h - 1 : ℕ) : ℝ) / (m : ℝ) = 1 / (m : ℝ) := by
          have hcast : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
            rw [Nat.cast_sub hh.1, Nat.cast_one]
          rw [hcast]
          ring
        rw [hdiff]
        congr 2
        ring
    rw [hsum_eq]
    refine Finset.sum_le_sum ?_
    intro k hk
    rw [Finset.mem_range] at hk
    have hle_a : a k ≤ a (k + 1) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hm_pos.le
    have hconst :
        ∫ _x in a k..a (k + 1), f (a (k + 1)) = (a (k + 1) - a k) * f (a (k + 1)) := by
      simp [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hle_a (hint k hk) intervalIntegrable_const ?_
    intro x hx
    refine hf_mono ?_ ?_ hx.2
    · refine ⟨le_trans (by positivity) hx.1, hx.2.trans ?_⟩
      dsimp only [a]
      rw [div_le_one hm_pos]
      exact_mod_cast hk
    · refine ⟨by positivity, ?_⟩
      dsimp only [a]
      rw [div_le_one hm_pos]
      exact_mod_cast hk
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hm)
    let a : ℕ → ℝ := fun k => (k : ℝ) / (m : ℝ)
    have hint : ∀ k < m, IntervalIntegrable f MeasureTheory.volume (a k) (a (k + 1)) := by
      intro k hk
      refine (hf_cont.mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le]
      · intro x hx
        refine ⟨le_trans (by positivity) hx.1, hx.2.trans ?_⟩
        dsimp only [a]
        rw [div_le_one hm_pos]
        exact_mod_cast hk
      · dsimp only [a]
        exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hm_pos.le
    have htel := intervalIntegral.sum_integral_adjacent_intervals hint
    have ha0 : a 0 = 0 := by simp [a]
    have ham : a m = 1 := by simp [a, div_self hm_pos.ne']
    rw [ha0, ham] at htel
    have hleft_le :
        (1 / (m : ℝ)) * ∑ k ∈ Finset.range m, f (a k) ≤ ∫ x in (0 : ℝ)..1, f x := by
      rw [← htel, Finset.mul_sum]
      refine Finset.sum_le_sum ?_
      intro k hk
      rw [Finset.mem_range] at hk
      have hle_a : a k ≤ a (k + 1) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hm_pos.le
      have hdiff : a (k + 1) - a k = 1 / (m : ℝ) := by
        dsimp only [a]
        push_cast
        ring
      have hconst : ∫ _x in a k..a (k + 1), f (a k) = (1 / (m : ℝ)) * f (a k) := by
        simp [intervalIntegral.integral_const, smul_eq_mul, hdiff]
      rw [← hconst]
      refine intervalIntegral.integral_mono_on hle_a intervalIntegrable_const (hint k hk) ?_
      intro x hx
      refine hf_mono ?_ ?_ hx.1
      · refine ⟨by positivity, ?_⟩
        dsimp only [a]
        rw [div_le_one hm_pos]
        exact_mod_cast (le_of_lt hk)
      · refine ⟨le_trans (by positivity) hx.1, hx.2.trans ?_⟩
        dsimp only [a]
        rw [div_le_one hm_pos]
        exact_mod_cast hk
    have hshift :
        ∑ h ∈ Finset.Icc 1 m, Real.log (1 + (h : ℝ) * d / (m : ℝ)) =
          ∑ k ∈ Finset.range m, f (a (k + 1)) := by
      refine Finset.sum_bij (fun h _ => h - 1) ?_ ?_ ?_ ?_
      · intro h hh
        simp only [Finset.mem_Icc, Finset.mem_range] at hh ⊢
        omega
      · intro h1 hh1 h2 hh2 heq
        simp only [Finset.mem_Icc] at hh1 hh2
        omega
      · intro k hk
        refine ⟨k + 1, ?_, by omega⟩
        simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
        omega
      · intro h hh
        simp only [Finset.mem_Icc] at hh
        have hsub : h - 1 + 1 = h := by omega
        rw [hsub]
        dsimp only [a, f]
        congr 2
        ring
    have hteles :
        ∑ k ∈ Finset.range m, f (a (k + 1)) - ∑ k ∈ Finset.range m, f (a k) =
          Real.log (1 + d) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_range_sub (fun k => f (a k)) m, ha0, ham]
      simp [f]
    rw [hshift]
    have heq_sum :
        (1 / (m : ℝ)) * ∑ k ∈ Finset.range m, f (a (k + 1)) =
          (1 / (m : ℝ)) * ∑ k ∈ Finset.range m, f (a k) + Real.log (1 + d) / (m : ℝ) := by
      have := congrArg (fun z => (1 / (m : ℝ)) * z) hteles
      linarith [this, show (1 / (m : ℝ)) * Real.log (1 + d) = Real.log (1 + d) / (m : ℝ) by ring]
    linarith

/-- Product asymptotic limit for `diskProd_m(d) = ∏_{h=1}^{m+1} (1 + h d / m)`. -/
private theorem tendsto_disk_factor_root {d : ℝ} (hd : 0 ≤ d) :
    Tendsto
      (fun m : ℕ =>
        (∏ h ∈ Finset.Icc 1 (m + 1), (1 + (h : ℝ) * d / (m : ℝ))) ^ (1 / (m : ℝ)))
      atTop
      (nhds (Real.exp (∫ x in (0 : ℝ)..1, Real.log (1 + d * x)))) := by
  have hextra :
      Tendsto (fun m : ℕ => (1 / (m : ℝ)) * Real.log (1 + ((m + 1 : ℕ) : ℝ) * d / (m : ℝ)))
        atTop (nhds 0) := by
    have hupper : Tendsto (fun m : ℕ => Real.log (1 + 2 * d) * (1 / (m : ℝ))) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul tendsto_one_div_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hm)
      refine mul_nonneg (by positivity) (Real.log_nonneg ?_)
      have : 0 ≤ ((m + 1 : ℕ) : ℝ) * d / (m : ℝ) := by positivity
      linarith
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hm)
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have harg_le : 1 + ((m + 1 : ℕ) : ℝ) * d / (m : ℝ) ≤ 1 + 2 * d := by
        have h1 : ((m + 1 : ℕ) : ℝ) * d / (m : ℝ) ≤ 2 * d := by
          rw [div_le_iff₀ hm_pos]
          push_cast
          nlinarith
        linarith
      have hlog_le :
          Real.log (1 + ((m + 1 : ℕ) : ℝ) * d / (m : ℝ)) ≤ Real.log (1 + 2 * d) :=
        Real.log_le_log (by positivity) harg_le
      calc
        (1 / (m : ℝ)) * Real.log (1 + ((m + 1 : ℕ) : ℝ) * d / (m : ℝ))
            ≤ (1 / (m : ℝ)) * Real.log (1 + 2 * d) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = Real.log (1 + 2 * d) * (1 / (m : ℝ)) := by ring
  have hlog_tendsto :
      Tendsto
        (fun m : ℕ =>
          (1 / (m : ℝ)) * ∑ h ∈ Finset.Icc 1 m, Real.log (1 + (h : ℝ) * d / (m : ℝ)) +
            (1 / (m : ℝ)) * Real.log (1 + ((m + 1 : ℕ) : ℝ) * d / (m : ℝ)))
        atTop
        (nhds (∫ x in (0 : ℝ)..1, Real.log (1 + d * x))) := by
    simpa using (tendsto_riemann_sum_log_one_add_mul hd).add hextra
  have hexp_tendsto :
      Tendsto
        (fun m : ℕ =>
          Real.exp
            ((1 / (m : ℝ)) * ∑ h ∈ Finset.Icc 1 m, Real.log (1 + (h : ℝ) * d / (m : ℝ)) +
              (1 / (m : ℝ)) * Real.log (1 + ((m + 1 : ℕ) : ℝ) * d / (m : ℝ))))
        atTop
        (nhds (Real.exp (∫ x in (0 : ℝ)..1, Real.log (1 + d * x)))) :=
    (Real.continuous_exp.tendsto (∫ x in (0 : ℝ)..1, Real.log (1 + d * x))).comp hlog_tendsto
  refine hexp_tendsto.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hm)
  have hprod_pos : 0 < ∏ h ∈ Finset.Icc 1 (m + 1), (1 + (h : ℝ) * d / (m : ℝ)) := by
    refine Finset.prod_pos ?_
    intro h _
    have : 0 ≤ (h : ℝ) * d / (m : ℝ) := by positivity
    linarith
  rw [Real.rpow_def_of_pos hprod_pos]
  congr 1
  have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext h
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit, Finset.prod_insert (by simp)]
  have hprod_pos' : 0 < ∏ h ∈ Finset.Icc 1 m, (1 + (h : ℝ) * d / (m : ℝ)) := by
    refine Finset.prod_pos ?_
    intro h _
    have : 0 ≤ (h : ℝ) * d / (m : ℝ) := by positivity
    linarith
  have hlast_pos : 0 < 1 + ((m + 1 : ℕ) : ℝ) * d / (m : ℝ) := by
    have : 0 ≤ ((m + 1 : ℕ) : ℝ) * d / (m : ℝ) := by positivity
    linarith
  rw [Real.log_mul hlast_pos.ne' hprod_pos'.ne',
    Real.log_prod (fun h _ => by
      have : 0 ≤ (h : ℝ) * d / (m : ℝ) := by positivity
      linarith)]
  ring

/-- Sharp shrinking-disk root limit for every `d ≥ 0`:
`B_m(d) ^ (1 / m) → w⁻¹ * exp (∫ x in 0..1, log (1 + d * x))`. -/
theorem triangularMaxNorm_root_tendsto {d : ℝ} (hd : 0 ≤ d) :
    Tendsto
      (fun m : ℕ => (triangularMaxNorm m d) ^ (1 / (m : ℝ)))
      atTop
      (nhds (triangularLossConst⁻¹ * Real.exp (∫ x in (0 : ℝ)..1, Real.log (1 + d * x)))) := by
  let diskProd : ℕ → ℝ := fun m => ∏ h ∈ Finset.Icc 1 (m + 1), (1 + (h : ℝ) * d / (m : ℝ))
  have hP_lim :
      Tendsto (fun m : ℕ => (diskProd m) ^ (1 / (m : ℝ))) atTop
        (nhds (Real.exp (∫ x in (0 : ℝ)..1, Real.log (1 + d * x)))) :=
    tendsto_disk_factor_root hd
  have h12d_pos : 0 < (1 + 2 * d)⁻¹ := inv_pos.mpr (by linarith)
  have hlow_lim :
      Tendsto
        (fun m : ℕ =>
          ((1 + 2 * d)⁻¹) ^ (1 / (m : ℝ)) *
            ((diskProd m) ^ (1 / (m : ℝ)) * (triangularMaxNorm m 0) ^ (1 / (m : ℝ))))
        atTop
        (nhds (triangularLossConst⁻¹ * Real.exp (∫ x in (0 : ℝ)..1, Real.log (1 + d * x)))) := by
    have h := (tendsto_rpow_one_div_nat h12d_pos).mul
      (hP_lim.mul triangularMaxNorm_zero_root_tendsto)
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
  have hup_lim :
      Tendsto
        (fun m : ℕ => (diskProd m) ^ (1 / (m : ℝ)) * (triangularMaxNorm m 0) ^ (1 / (m : ℝ)))
        atTop
        (nhds (triangularLossConst⁻¹ * Real.exp (∫ x in (0 : ℝ)..1, Real.log (1 + d * x)))) := by
    simpa [mul_comm] using hP_lim.mul triangularMaxNorm_zero_root_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hup_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hm)
    have hP_nn : 0 ≤ diskProd m := Finset.prod_nonneg (fun _ _ => by positivity)
    have hB0_nn : 0 ≤ triangularMaxNorm m 0 := triangularMaxNorm_nonneg m 0
    have hsand : (1 + 2 * d)⁻¹ * (diskProd m * triangularMaxNorm m 0) ≤ triangularMaxNorm m d := by
      unfold triangularMaxNorm
      simp only [neg_zero, zero_div]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum ?_
      intro j hj
      simp only [Finset.mem_Icc] at hj
      have hj_mem : j ∈ Finset.Icc 1 (m + 1) := Finset.mem_Icc.mpr ⟨by omega, hj.2⟩
      rw [triangularLagrangePolyReal_eval_neg_div_abs (by omega) hd,
        triangularLagrangePolyReal_eval_zero_abs]
      have hsplitP :
          diskProd m = (1 + (j : ℝ) * d / (m : ℝ)) *
            ∏ h ∈ (Finset.Icc 1 (m + 1)).erase j, (1 + (h : ℝ) * d / (m : ℝ)) := by
        dsimp only [diskProd]
        exact (Finset.mul_prod_erase _ _ hj_mem).symm
      have hj_le : 1 + (j : ℝ) * d / (m : ℝ) ≤ 1 + 2 * d := by
        have h1 : (j : ℝ) * d / (m : ℝ) ≤ 2 * d := by
          rw [div_le_iff₀ hm_pos]
          have hjm : (j : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hj.2
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          nlinarith
        linarith
      have hfactor : (1 + 2 * d)⁻¹ * (1 + (j : ℝ) * d / (m : ℝ)) ≤ 1 := by
        rw [inv_mul_le_iff₀ (by linarith)]
        linarith
      rw [hsplitP]
      have hrest_nn :
          0 ≤ ((j : ℝ) ^ m / (((j - 1).factorial : ℝ) * ((m + 1 - j).factorial : ℝ))) *
            ∏ h ∈ (Finset.Icc 1 (m + 1)).erase j, (1 + (h : ℝ) * d / (m : ℝ)) :=
        mul_nonneg (by positivity) (Finset.prod_nonneg (fun _ _ => by positivity))
      calc
        (1 + 2 * d)⁻¹ *
            ((1 + (j : ℝ) * d / (m : ℝ)) *
              (∏ h ∈ (Finset.Icc 1 (m + 1)).erase j, (1 + (h : ℝ) * d / (m : ℝ))) *
              ((j : ℝ) ^ m / (((j - 1).factorial : ℝ) * ((m + 1 - j).factorial : ℝ))))
            = ((1 + 2 * d)⁻¹ * (1 + (j : ℝ) * d / (m : ℝ))) *
              (((j : ℝ) ^ m / (((j - 1).factorial : ℝ) * ((m + 1 - j).factorial : ℝ))) *
                ∏ h ∈ (Finset.Icc 1 (m + 1)).erase j, (1 + (h : ℝ) * d / (m : ℝ))) := by ring
        _ ≤ 1 *
              (((j : ℝ) ^ m / (((j - 1).factorial : ℝ) * ((m + 1 - j).factorial : ℝ))) *
                ∏ h ∈ (Finset.Icc 1 (m + 1)).erase j, (1 + (h : ℝ) * d / (m : ℝ))) :=
          mul_le_mul_of_nonneg_right hfactor hrest_nn
        _ = ((j : ℝ) ^ m / (((j - 1).factorial : ℝ) * ((m + 1 - j).factorial : ℝ))) *
              ∏ h ∈ (Finset.Icc 1 (m + 1)).erase j, (1 + (h : ℝ) * d / (m : ℝ)) := one_mul _
    calc
      ((1 + 2 * d)⁻¹) ^ (1 / (m : ℝ)) *
          ((diskProd m) ^ (1 / (m : ℝ)) * (triangularMaxNorm m 0) ^ (1 / (m : ℝ)))
          = ((1 + 2 * d)⁻¹ * (diskProd m * triangularMaxNorm m 0)) ^ (1 / (m : ℝ)) := by
        rw [Real.mul_rpow h12d_pos.le (mul_nonneg hP_nn hB0_nn), Real.mul_rpow hP_nn hB0_nn]
      _ ≤ (triangularMaxNorm m d) ^ (1 / (m : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hsand (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hm)
    have hP_nn : 0 ≤ diskProd m := Finset.prod_nonneg (fun _ _ => by positivity)
    have hB0_nn : 0 ≤ triangularMaxNorm m 0 := triangularMaxNorm_nonneg m 0
    have hsand : triangularMaxNorm m d ≤ diskProd m * triangularMaxNorm m 0 := by
      unfold triangularMaxNorm
      simp only [neg_zero, zero_div]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum ?_
      intro j hj
      simp only [Finset.mem_Icc] at hj
      have hj_mem : j ∈ Finset.Icc 1 (m + 1) := Finset.mem_Icc.mpr ⟨by omega, hj.2⟩
      rw [triangularLagrangePolyReal_eval_neg_div_abs (by omega) hd,
        triangularLagrangePolyReal_eval_zero_abs]
      have hsplitP :
          diskProd m = (1 + (j : ℝ) * d / (m : ℝ)) *
            ∏ h ∈ (Finset.Icc 1 (m + 1)).erase j, (1 + (h : ℝ) * d / (m : ℝ)) := by
        dsimp only [diskProd]
        exact (Finset.mul_prod_erase _ _ hj_mem).symm
      rw [hsplitP]
      have hge1 : 1 ≤ 1 + (j : ℝ) * d / (m : ℝ) := by
        have : 0 ≤ (j : ℝ) * d / (m : ℝ) := by positivity
        linarith
      have hrest_nn :
          0 ≤ ((j : ℝ) ^ m / (((j - 1).factorial : ℝ) * ((m + 1 - j).factorial : ℝ))) *
            ∏ h ∈ (Finset.Icc 1 (m + 1)).erase j, (1 + (h : ℝ) * d / (m : ℝ)) :=
        mul_nonneg (by positivity) (Finset.prod_nonneg (fun _ _ => by positivity))
      calc
        ((j : ℝ) ^ m / (((j - 1).factorial : ℝ) * ((m + 1 - j).factorial : ℝ))) *
            ∏ h ∈ (Finset.Icc 1 (m + 1)).erase j, (1 + (h : ℝ) * d / (m : ℝ))
            = 1 * (((j : ℝ) ^ m / (((j - 1).factorial : ℝ) * ((m + 1 - j).factorial : ℝ))) *
              ∏ h ∈ (Finset.Icc 1 (m + 1)).erase j, (1 + (h : ℝ) * d / (m : ℝ))) := (one_mul _).symm
        _ ≤ (1 + (j : ℝ) * d / (m : ℝ)) *
            (((j : ℝ) ^ m / (((j - 1).factorial : ℝ) * ((m + 1 - j).factorial : ℝ))) *
              ∏ h ∈ (Finset.Icc 1 (m + 1)).erase j, (1 + (h : ℝ) * d / (m : ℝ))) :=
          mul_le_mul_of_nonneg_right hge1 hrest_nn
        _ = (1 + (j : ℝ) * d / (m : ℝ)) *
            (∏ h ∈ (Finset.Icc 1 (m + 1)).erase j, (1 + (h : ℝ) * d / (m : ℝ))) *
            ((j : ℝ) ^ m / (((j - 1).factorial : ℝ) * ((m + 1 - j).factorial : ℝ))) := by ring
    calc
      (triangularMaxNorm m d) ^ (1 / (m : ℝ))
          ≤ (diskProd m * triangularMaxNorm m 0) ^ (1 / (m : ℝ)) :=
        Real.rpow_le_rpow (triangularMaxNorm_nonneg m d) hsand (by positivity)
      _ = (diskProd m) ^ (1 / (m : ℝ)) * (triangularMaxNorm m 0) ^ (1 / (m : ℝ)) :=
        Real.mul_rpow hP_nn hB0_nn

/-- Elementary lower bound `1 ≤ triangularMaxNorm m d` for all `m ≥ 1` and `d ≥ 0`
(via the single `j = m + 1` node). -/
private theorem one_le_triangularMaxNorm {m : ℕ} {d : ℝ} (hm : 1 ≤ m) (hd : 0 ≤ d) :
    1 ≤ triangularMaxNorm m d := by
  have hm_pos : 0 < m := by omega
  have hmem : m + 1 ∈ Finset.Icc 2 (m + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hsingle :
      |(triangularLagrangePolyReal m (m + 1)).eval (-d / (m : ℝ))| ≤ triangularMaxNorm m d := by
    unfold triangularMaxNorm
    exact Finset.single_le_sum
      (f := fun j => |(triangularLagrangePolyReal m j).eval (-d / (m : ℝ))|)
      (fun _ _ => abs_nonneg _) hmem
  rw [triangularLagrangePolyReal_eval_neg_div_abs hm_pos hd] at hsingle
  have hprod_ge1 :
      1 ≤ ∏ h ∈ (Finset.Icc 1 (m + 1)).erase (m + 1), (1 + (h : ℝ) * d / (m : ℝ)) := by
    calc
      (1 : ℝ) = ∏ _h ∈ (Finset.Icc 1 (m + 1)).erase (m + 1), (1 : ℝ) := by simp
      _ ≤ ∏ h ∈ (Finset.Icc 1 (m + 1)).erase (m + 1), (1 + (h : ℝ) * d / (m : ℝ)) := by
        refine Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun h _ => ?_
        have : 0 ≤ (h : ℝ) * d / (m : ℝ) := by positivity
        linarith
  have hfac_le : (m.factorial : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ m := by
    have hnat : m.factorial ≤ (m + 1) ^ m :=
      (Nat.factorial_le_pow m).trans (Nat.pow_le_pow_left (Nat.le_succ m) m)
    exact_mod_cast hnat
  have hratio_ge1 :
      1 ≤ ((m + 1 : ℕ) : ℝ) ^ m /
        (((m + 1 - 1).factorial : ℝ) * ((m + 1 - (m + 1)).factorial : ℝ)) := by
    simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one]
    exact (one_le_div (by positivity)).mpr hfac_le
  have hmul_ge1 :
      1 ≤ ((m + 1 : ℕ) : ℝ) ^ m /
          (((m + 1 - 1).factorial : ℝ) * ((m + 1 - (m + 1)).factorial : ℝ)) *
        ∏ h ∈ (Finset.Icc 1 (m + 1)).erase (m + 1), (1 + (h : ℝ) * d / (m : ℝ)) :=
    one_le_mul_of_one_le_of_one_le hratio_ge1 hprod_ge1
  exact hmul_ge1.trans hsingle

/-- Sharp unconstrained shrinking-disk root limit for every `d ≥ 0` (no `P(1) = 0` hypothesis):
`B_m^{\mathrm{full}}(d) ^ (1 / m) → w⁻¹ * exp (∫ x in 0..1, log (1 + d * x))`. -/
theorem triangularMaxNormFull_root_tendsto {d : ℝ} (hd : 0 ≤ d) :
    Tendsto
      (fun m : ℕ => (triangularMaxNormFull m d) ^ (1 / (m : ℝ)))
      atTop
      (nhds (triangularLossConst⁻¹ * Real.exp (∫ x in (0 : ℝ)..1, Real.log (1 + d * x)))) := by
  let C : ℝ := 1 + Real.exp (1 + 2 * d)
  have hC_pos : 0 < C := by positivity
  have hlow := triangularMaxNorm_root_tendsto hd
  have hup :
      Tendsto
        (fun m : ℕ => C ^ (1 / (m : ℝ)) * (triangularMaxNorm m d) ^ (1 / (m : ℝ)))
        atTop
        (nhds (triangularLossConst⁻¹ * Real.exp (∫ x in (0 : ℝ)..1, Real.log (1 + d * x)))) := by
    simpa using (tendsto_rpow_one_div_nat hC_pos).mul hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m _
    have hle : triangularMaxNorm m d ≤ triangularMaxNormFull m d := by
      rw [triangularMaxNormFull_eq_add]
      linarith [abs_nonneg ((triangularLagrangePolyReal m 1).eval (-d / (m : ℝ)))]
    exact Real.rpow_le_rpow (triangularMaxNorm_nonneg m d) hle (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hL1_le :
        |(triangularLagrangePolyReal m 1).eval (-d / (m : ℝ))| ≤ Real.exp (1 + 2 * d) :=
      (triangularLagrangePolyReal_one_eval_neg_div_abs_le (by omega) hd).trans
        (Real.pow_div_factorial_le_exp (1 + 2 * d) (by positivity) m)
    have hB_ge1 : 1 ≤ triangularMaxNorm m d := one_le_triangularMaxNorm hm hd
    have hle : triangularMaxNormFull m d ≤ C * triangularMaxNorm m d := by
      rw [triangularMaxNormFull_eq_add]
      have hmul : Real.exp (1 + 2 * d) ≤ Real.exp (1 + 2 * d) * triangularMaxNorm m d :=
        le_mul_of_one_le_right (Real.exp_pos _).le hB_ge1
      dsimp only [C]
      linarith
    calc
      (triangularMaxNormFull m d) ^ (1 / (m : ℝ))
          ≤ (C * triangularMaxNorm m d) ^ (1 / (m : ℝ)) :=
        Real.rpow_le_rpow (triangularMaxNormFull_nonneg m d) hle (by positivity)
      _ = C ^ (1 / (m : ℝ)) * (triangularMaxNorm m d) ^ (1 / (m : ℝ)) :=
        Real.mul_rpow hC_pos.le (triangularMaxNorm_nonneg m d)

/-! ### 5. Moving-node sharpness witness -/

/-- The moving-node sharpness witness polynomial:
`P_m = C (C0 * R⁻¹ ^ m) * triangularLagrangePolyReal m (⌊m / (1 + w)⌋₊ + 1)`
(and `0` for the finitely many `m` with `j_m ≤ 1` so `P_m(1) = 0` holds for all `m`). -/
noncomputable def triangularMovingWitness (C0 R : ℝ) (m : ℕ) : Polynomial ℝ :=
  if triangularMovingNode m ≤ 1 then 0
  else Polynomial.C (C0 * R⁻¹ ^ m) * triangularLagrangePolyReal m (triangularMovingNode m)

/-- Moving-node sharpness witness theorem:
the explicit polynomial family `P_m = triangularMovingWitness C0 R m` satisfies:
1. `deg P_m ≤ m` for all `m`,
2. `P_m(1) = 0` for all `m`,
3. `|P_m(1/j)| ≤ C0 * R⁻¹ ^ m` for all `1 ≤ j ≤ m + 1`,
4. for every fixed rank `j ≥ 1`, `P_m(1/j) = 0` eventually as `m → ∞`, and
5. `(|P_m(0)| / C0) ^ (1 / m) → (R * triangularLossConst)⁻¹`. -/
theorem moving_node_sharpness_witness {C0 R : ℝ} (hC0 : 0 < C0) (hR : 0 < R) :
    let P := triangularMovingWitness C0 R
    (∀ m : ℕ, (P m).natDegree ≤ m) ∧
      (∀ m : ℕ, (P m).eval 1 = 0) ∧
      (∀ m : ℕ, ∀ j ∈ Finset.Icc 1 (m + 1), |(P m).eval (1 / (j : ℝ))| ≤ C0 * R⁻¹ ^ m) ∧
      (∀ j : ℕ, 1 ≤ j → ∀ᶠ m in atTop, (P m).eval (1 / (j : ℝ)) = 0) ∧
      Tendsto (fun m : ℕ => (|(P m).eval 0| / C0) ^ (1 / (m : ℝ)))
        atTop (nhds ((R * triangularLossConst)⁻¹)) := by
  intro P
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m
    dsimp only [P, triangularMovingWitness]
    split_ifs
    · simp
    · have hmem := triangularMovingNode_mem_Icc m
      simp only [Finset.mem_Icc] at hmem
      exact (Polynomial.natDegree_C_mul_le _ _).trans
        (triangularLagrangePolyReal_natDegree_le hmem.1 hmem.2)
  · intro m
    dsimp only [P, triangularMovingWitness]
    split_ifs with hle
    · simp
    · have hone : (1 : ℝ) = 1 / ((1 : ℕ) : ℝ) := by norm_num
      rw [hone, Polynomial.eval_mul, Polynomial.eval_C,
        triangularLagrangePolyReal_eval_ne (by omega) (by omega) (by omega), mul_zero]
  · intro m j hj
    simp only [Finset.mem_Icc] at hj
    dsimp only [P, triangularMovingWitness]
    split_ifs
    · simp only [Polynomial.eval_zero, abs_zero]
      positivity
    · rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul,
        triangularLagrangePolyReal_eval_reciprocal hj.1 hj.2]
      rw [abs_of_nonneg (by positivity : 0 ≤ C0 * R⁻¹ ^ m)]
      split_ifs
      · simp
      · simp only [abs_zero, mul_zero]
        positivity
  · intro j hj1
    have hM : ∃ M : ℕ, (j : ℝ) * (1 + triangularLossConst) ≤ (M : ℝ) :=
      exists_nat_ge ((j : ℝ) * (1 + triangularLossConst))
    rcases hM with ⟨M, hM⟩
    filter_upwards [eventually_ge_atTop (max M (j + 1))] with m hm
    have hmM : M ≤ m := le_trans (le_max_left _ _) hm
    have hmj : j + 1 ≤ m := le_trans (le_max_right _ _) hm
    have h1w : (0 : ℝ) < 1 + triangularLossConst := by linarith [triangularLossConst_pos]
    have hdiv : (j : ℝ) ≤ (m : ℝ) / (1 + triangularLossConst) := by
      rw [le_div_iff₀ h1w]
      exact hM.trans (by exact_mod_cast hmM)
    have hfl : j ≤ Nat.floor ((m : ℝ) / (1 + triangularLossConst)) :=
      (Nat.le_floor_iff (by positivity)).mpr hdiv
    have hjlt : j < triangularMovingNode m := by
      unfold triangularMovingNode
      omega
    dsimp only [P, triangularMovingWitness]
    split_ifs
    · simp
    · rw [Polynomial.eval_mul, Polynomial.eval_C,
        triangularLagrangePolyReal_eval_ne hj1 (by omega) (by omega), mul_zero]
  · have hlim :
        Tendsto
          (fun m : ℕ =>
            R⁻¹ *
              |(triangularLagrangePolyReal m
                  (Nat.floor ((m : ℝ) / (1 + triangularLossConst)) + 1)).eval 0| ^
                (1 / (m : ℝ)))
          atTop
          (nhds ((R * triangularLossConst)⁻¹)) := by
      have h := (tendsto_const_nhds (x := R⁻¹)).mul triangularLagrangePolyReal_moving_node_root_tendsto
      simpa [mul_inv, mul_comm] using h
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hge2 : 2 ≤ triangularMovingNode m := two_le_triangularMovingNode hm
    have hnotle : ¬ triangularMovingNode m ≤ 1 := by omega
    dsimp only [P, triangularMovingWitness]
    simp only [hnotle, ↓reduceIte]
    rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ C0 * R⁻¹ ^ m)]
    have hcancel :
        C0 * R⁻¹ ^ m * |(triangularLagrangePolyReal m (triangularMovingNode m)).eval 0| / C0 =
          R⁻¹ ^ m * |(triangularLagrangePolyReal m (triangularMovingNode m)).eval 0| := by
      field_simp [hC0.ne']
    rw [hcancel, Real.mul_rpow (by positivity) (abs_nonneg _)]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hRpow : (R⁻¹ ^ m) ^ (1 / (m : ℝ)) = R⁻¹ := by
      rw [← Real.rpow_natCast R⁻¹ m, ← Real.rpow_mul (inv_pos.mpr hR).le]
      simp [hm_pos.ne']
    rw [hRpow]
    rfl

end Mathematics212
