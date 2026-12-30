import Mathematics212.Grid.AntitoneGapRemez
import Mathematics212.Gevrey.Moments
import Mathematics212.Gevrey.ReciprocalExpansion
import Mathematics212.Markov.HigherInterior
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# Full Fractional Gevrey-α Expansion for All `α > 0`

Closes Open Question 6.1 unconditionally for **every** `α > 0`:
if `P : ℕ → Polynomial ℝ` satisfies `(P m).natDegree ≤ m` and
`|(P m).eval (k^(-α))| ≤ C * (1 / R)^m` for all `m, k ≥ 1`, then:

1. Every coefficient profile `A_s(u) = ∑' n, ([X^s] P (n + 1)) * u^(n + 1)`
   converges uniformly on every closed subdisk `‖u‖ ≤ r < R`, is **holomorphic**
   on the full open disk `{u : ℂ | ‖u‖ < R}`, and obeys the Gevrey-`α` profile
   bound `‖A_s(u)‖ ≤ K_prof * B_prof^s * Γ(α * s + 1)`.
2. For every `0 ≤ r < R`, there exist explicit constants `K_r, H_r > 0` (with
   `H_r = B_prof` identically via V. A. Markov's sharp 1892 interior bound and
   `K_r = (19 * C / (12 * d)) * ((2 + α) / (α * d))`) such that for all
   `n, p ≥ 1` and all `u : ℂ` with `‖u‖ ≤ r`,
   `‖q_n(u) - ∑_{s < p} A_s(u) * n^(-α * s)‖ ≤ K_r * H_r^p * Γ(α * p + 1) / n^(α * p)`.

The proof combines:
* `polynomial_fractional_remez_exponential_all_pos` from `AntitoneGapRemez.lean`,
* V. A. Markov's sharp `[0, Δ]` interior derivative bound `markov_zero_interval_sharp_factorial_bound`
  from `MarkovHigherInterior.lean` (achieving `4 * L^α` uniformly on `[0, (L * m)^(-α)]`),
* ceiling-index reduction `k = ⌈α * p⌉₊` with Stirling-exact binomial bound
  `C(k + 2*s, k) ≤ ((2 + α) / α)^k * ((2 + α) / 2)^(2*s)`, and
* Gamma monotonicity on `[2, ∞)` via `Real.convexOn_log_Gamma`, giving
  `(⌈x⌉₊)! ≤ (x + 1) * Γ(x + 1) ≤ Real.exp x * Γ(x + 1)` for all `x ≥ 0`.
-/

noncomputable section

namespace Mathematics212

open Polynomial Real Set

section GammaAndBinomialHelpers

/-- `Real.Gamma` is monotone nondecreasing on `[2, ∞)`, deduced in a few lines from
logarithmic convexity `Real.convexOn_log_Gamma` and `Γ(1) = Γ(2) = 1`. -/
theorem gamma_mono_on_two_le {u v : ℝ} (hu : 2 ≤ u) (huv : u ≤ v) :
    Real.Gamma u ≤ Real.Gamma v := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · exact le_rfl
  have hu_pos : 0 < u := by linarith
  have hv_pos : 0 < v := by linarith
  have hconv := Real.convexOn_log_Gamma
  have h1_mem : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
  have h2_mem : (2 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
  have hu_mem : u ∈ Set.Ioi (0 : ℝ) := hu_pos
  have hv_mem : v ∈ Set.Ioi (0 : ℝ) := hv_pos
  have hlog1 : (Real.log ∘ Real.Gamma) 1 = 0 := by simp [Real.Gamma_one]
  have hlog2 : (Real.log ∘ Real.Gamma) 2 = 0 := by simp
  have hslope_ge0 : 0 ≤ ((Real.log ∘ Real.Gamma) u - (Real.log ∘ Real.Gamma) 1) / (u - 1) := by
    rcases eq_or_lt_of_le hu with rfl | h2u
    · simp
    · have hs := hconv.secant_mono h1_mem h2_mem hu_mem (by norm_num) (by linarith) h2u.le
      rw [hlog1, hlog2] at hs
      simpa using hs
  have hslope_uv : ((Real.log ∘ Real.Gamma) u - (Real.log ∘ Real.Gamma) 1) / (u - 1) ≤
      ((Real.log ∘ Real.Gamma) v - (Real.log ∘ Real.Gamma) u) / (v - u) := by
    have h1 := hconv.secant_mono h1_mem hu_mem hv_mem (by linarith) (by linarith) hlt.le
    have h2 := hconv.secant_mono hv_mem h1_mem hu_mem (by linarith) (by linarith) (by linarith)
    have h12 : ((Real.log ∘ Real.Gamma) v - (Real.log ∘ Real.Gamma) 1) / (v - 1) =
        ((Real.log ∘ Real.Gamma) 1 - (Real.log ∘ Real.Gamma) v) / (1 - v) := by
      have hv1 : v - 1 ≠ 0 := by linarith
      have h1v : 1 - v ≠ 0 := by linarith
      field_simp [hv1, h1v]; ring
    have huv_sym : ((Real.log ∘ Real.Gamma) v - (Real.log ∘ Real.Gamma) u) / (v - u) =
        ((Real.log ∘ Real.Gamma) u - (Real.log ∘ Real.Gamma) v) / (u - v) := by
      have hvu : v - u ≠ 0 := by linarith
      have huv' : u - v ≠ 0 := by linarith
      field_simp [hvu, huv']; ring
    rw [h12] at h1
    rw [huv_sym]
    exact h1.trans h2
  have hvu_pos : 0 < v - u := sub_pos.mpr hlt
  have hlog_le : Real.log (Real.Gamma u) ≤ Real.log (Real.Gamma v) := by
    have hdiv : 0 ≤ (Real.log (Real.Gamma v) - Real.log (Real.Gamma u)) / (v - u) :=
      hslope_ge0.trans hslope_uv
    have hnum : 0 ≤ Real.log (Real.Gamma v) - Real.log (Real.Gamma u) :=
      (div_nonneg_iff.mp hdiv).resolve_right (fun h => by linarith) |>.1
    linarith
  exact (Real.log_le_log_iff (Real.Gamma_pos_of_pos hu_pos) (Real.Gamma_pos_of_pos hv_pos)).mp hlog_le

/-- Exact ceiling-factorial to Gamma comparison for all `x ≥ 0`:
`(⌈x⌉₊)! ≤ (x + 1) * Γ(x + 1)`. -/
theorem ceil_factorial_le_add_one_mul_gamma {x : ℝ} (hx : 0 ≤ x) :
    ((Nat.ceil x).factorial : ℝ) ≤ (x + 1) * Real.Gamma (x + 1) := by
  have hx1_ne : x + 1 ≠ 0 := by linarith
  have hrec : (x + 1) * Real.Gamma (x + 1) = Real.Gamma (x + 2) := by
    rw [show x + 2 = (x + 1) + 1 by ring, Real.Gamma_add_one hx1_ne]
  rw [hrec]
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · by_cases hx1 : x ≤ 1
    · have hceil : Nat.ceil x = 1 := le_antisymm (Nat.ceil_le.mpr (by exact_mod_cast hx1))
        (Nat.one_le_iff_ne_zero.mpr fun h => by
          have := Nat.le_ceil x
          rw [h, Nat.cast_zero] at this
          linarith)
      rw [hceil, Nat.factorial_one, Nat.cast_one, ← Real.Gamma_two]
      exact gamma_mono_on_two_le le_rfl (by linarith)
    · have hx_gt : 1 < x := lt_of_not_ge hx1
      have hceil_lt : (Nat.ceil x : ℝ) < x + 1 := Nat.ceil_lt_add_one hx
      have hceil_ge2 : (2 : ℝ) ≤ (Nat.ceil x : ℝ) + 1 := by
        have : (1 : ℝ) < (Nat.ceil x : ℝ) := lt_of_lt_of_le hx_gt (Nat.le_ceil x)
        linarith
      rw [← Real.Gamma_nat_eq_factorial (Nat.ceil x)]
      exact gamma_mono_on_two_le hceil_ge2 (by linarith)

/-- Standard factor-`2` form of the ceiling-factorial to Gamma comparison:
`(⌈x⌉₊)! ≤ 2 * (x + 1) * Γ(x + 1)` for all `x ≥ 0`. -/
theorem ceil_factorial_le_two_mul_gamma {x : ℝ} (hx : 0 ≤ x) :
    ((Nat.ceil x).factorial : ℝ) ≤ 2 * (x + 1) * Real.Gamma (x + 1) := by
  have h := ceil_factorial_le_add_one_mul_gamma hx
  have hnn : 0 ≤ (x + 1) * Real.Gamma (x + 1) :=
    mul_nonneg (by linarith) (Real.Gamma_pos_of_pos (by linarith)).le
  linarith

/-- Exponential absorption of the ceiling factorial into Gamma:
`(⌈x⌉₊)! ≤ Real.exp x * Γ(x + 1)` for all `x ≥ 0`. -/
theorem ceil_factorial_le_exp_mul_gamma {x : ℝ} (hx : 0 ≤ x) :
    ((Nat.ceil x).factorial : ℝ) ≤ Real.exp x * Real.Gamma (x + 1) := by
  refine (ceil_factorial_le_add_one_mul_gamma hx).trans ?_
  exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.Gamma_pos_of_pos (by linarith)).le

/-- Stirling-exact binomial bound specialized to `t = α / 2`:
`C(k + 2*s, k) ≤ ((2 + α) / α)^k * ((2 + α) / 2)^(2*s)` for all `α > 0`. -/
theorem choose_add_two_mul_le_fractional (k s : ℕ) {α : ℝ} (hα : 0 < α) :
    ((k + 2 * s).choose k : ℝ) ≤ ((2 + α) / α) ^ k * ((2 + α) / 2) ^ (2 * s) := by
  have h := choose_add_le_weighted k (2 * s) (t := α / 2) (half_pos hα)
  refine h.trans_eq ?_
  have h1 : (1 + α / 2) / (α / 2) = (2 + α) / α := by field_simp [hα.ne']
  have h2 : 1 + α / 2 = (2 + α) / 2 := by ring
  rw [h1, h2]

/-- Stirling-exact factorial ratio for general `α > 0`:
`(k + 2*s)! / (2*s)! ≤ ((2 + α) / α)^k * ((2 + α) / 2)^(2*s) * k!`. -/
theorem factorial_add_two_mul_div_le_fractional (k s : ℕ) {α : ℝ} (hα : 0 < α) :
    ((k + 2 * s).factorial : ℝ) / ((2 * s).factorial : ℝ) ≤
      ((2 + α) / α) ^ k * ((2 + α) / 2) ^ (2 * s) * (k.factorial : ℝ) := by
  have hchoose := choose_add_two_mul_le_fractional k s hα
  have hfact : ((k + 2 * s).factorial : ℝ) =
      ((k + 2 * s).choose k : ℝ) * (k.factorial : ℝ) * ((2 * s).factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ k + 2 * s by omega)
    have hsub : k + 2 * s - k = 2 * s := by omega
    rw [hsub] at h
    exact_mod_cast h.symm
  have h2s : (0 : ℝ) < ((2 * s).factorial : ℝ) := by positivity
  rw [hfact, mul_div_cancel_right₀ _ h2s.ne']
  calc
    ((k + 2 * s).choose k : ℝ) * (k.factorial : ℝ)
        ≤ (((2 + α) / α) ^ k * ((2 + α) / 2) ^ (2 * s)) * (k.factorial : ℝ) :=
      mul_le_mul_of_nonneg_right hchoose (by positivity)
    _ = ((2 + α) / α) ^ k * ((2 + α) / 2) ^ (2 * s) * (k.factorial : ℝ) := by ring

/-- Parameter selection for the `{n^(-α)}` Remez envelope: for any `α > 0` and
`0 ≤ r < R`, there exists `L ≥ 1` with `α ≤ L` and
`(r / R) * exp(2 * √(2 * α / L)) < 1`. -/
theorem exists_fractional_gevrey_parameter {α R r : ℝ}
    (hα : 0 < α) (hR : 0 < R) (hr : 0 ≤ r) (hrR : r < R) :
    ∃ L : ℕ, 0 < L ∧ α ≤ (L : ℝ) ∧
      (r / R) * Real.exp (2 * Real.sqrt (2 * α / (L : ℝ))) < 1 := by
  by_cases hr0 : r = 0
  · let L : ℕ := max 1 (Nat.ceil α)
    refine ⟨L, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _), ?_, by simp [hr0]⟩
    exact (Nat.le_ceil α).trans (by exact_mod_cast le_max_right 1 (Nat.ceil α))
  · have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    have hlog : 0 < Real.log (R / r) := Real.log_pos ((one_lt_div hrp).2 hrR)
    obtain ⟨N, hN⟩ := exists_nat_gt (max α (8 * α / (Real.log (R / r)) ^ 2))
    have hN_α : α < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
    have hN_log : 8 * α / (Real.log (R / r)) ^ 2 < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
    have hN_pos_real : (0 : ℝ) < N := lt_trans hα hN_α
    have hN_pos : 0 < N := by exact_mod_cast hN_pos_real
    refine ⟨N, hN_pos, hN_α.le, ?_⟩
    have hsq_lt : 4 * (2 * α / (N : ℝ)) < (Real.log (R / r)) ^ 2 := by
      have h1 : 8 * α < (N : ℝ) * (Real.log (R / r)) ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hlog)).1 hN_log
      rw [show 4 * (2 * α / (N : ℝ)) = 8 * α / (N : ℝ) by ring, div_lt_iff₀ hN_pos_real]
      linarith
    have h2sqrt : 2 * Real.sqrt (2 * α / (N : ℝ)) < Real.log (R / r) := by
      have hsq_eq : (2 * Real.sqrt (2 * α / (N : ℝ))) ^ 2 = 4 * (2 * α / (N : ℝ)) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      nlinarith [Real.sqrt_nonneg (2 * α / (N : ℝ)), hsq_lt, hsq_eq]
    have hexp_lt : Real.exp (2 * Real.sqrt (2 * α / (N : ℝ))) < R / r := by
      rw [← Real.exp_log (div_pos hR hrp)]
      exact Real.exp_lt_exp.mpr h2sqrt
    calc
      (r / R) * Real.exp (2 * Real.sqrt (2 * α / (N : ℝ)))
          < (r / R) * (R / r) := mul_lt_mul_of_pos_left hexp_lt (div_pos hrp hR)
      _ = 1 := by field_simp [hR.ne', hrp.ne']

end GammaAndBinomialHelpers

section FractionalMarkovAndProfiles

private lemma fractional_exp_weight (α : ℝ) (m : ℕ) (r R L : ℝ) :
    Real.exp (2 * (m : ℝ) * Real.sqrt (2 * α / L)) * (1 / R) ^ m * r ^ m =
      ((r / R) * Real.exp (2 * Real.sqrt (2 * α / L))) ^ m := by
  have he : Real.exp (2 * (m : ℝ) * Real.sqrt (2 * α / L)) =
      Real.exp (2 * Real.sqrt (2 * α / L)) ^ m := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [he, ← mul_pow, ← mul_pow]
  congr 1
  ring

private lemma inv_rpow_neg_eq {x α : ℝ} (hx : 0 < x) :
    1 / x ^ (-α) = x ^ α := by
  rw [one_div, Real.rpow_neg hx.le, inv_inv]

/-- Sharp endpoint (`4 * L^α`) coefficient bound at `x = 0` from `{k^(-α)}` samples
for all `α > 0` and `L ≥ α`. -/
theorem polynomial_fractional_coeff_bound
    (P : Polynomial ℝ) (B : ℝ) (L m s : ℕ) {α : ℝ}
    (hB : 0 ≤ B) (hL : 0 < L) (hm : 0 < m) (hα : 0 < α) (hαL : α ≤ (L : ℝ))
    (hdeg : P.natDegree ≤ m)
    (hsample : ∀ k : ℕ, 0 < k → |P.eval ((k : ℝ) ^ (-α))| ≤ B) :
    |P.coeff s| ≤
      (Real.exp (2 * (m : ℝ) * Real.sqrt (2 * α / (L : ℝ))) * B) *
        (((4 * (L : ℝ) ^ α) ^ s * ((m : ℝ) ^ (2 * s) * (m : ℝ) ^ (α * (s : ℝ)))) /
          ((2 * s).factorial : ℝ)) := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  by_cases hs : s ≤ m
  · have hrem := polynomial_fractional_remez_exponential_all_pos P B L m hB hL hm hα hαL hdeg
      (fun n hn => hsample n (lt_of_lt_of_le (Nat.mul_pos hL hm) hn))
    have hdeg' : P.degree ≤ m := le_trans Polynomial.degree_le_natDegree (by exact_mod_cast hdeg)
    let Δ : ℝ := ((L : ℝ) * (m : ℝ)) ^ (-α)
    have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
    have hmarkov := markov_zero_interval_endpoint_factorial_bound P m s hs hΔ_pos
      (mul_nonneg (Real.exp_pos _).le hB) hdeg' hrem
    rw [← reciprocal_normalized_derivative_coeff P s, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < (s.factorial : ℝ))]
    refine hmarkov.trans_eq ?_
    have h4Δ : 4 / Δ = (4 * (L : ℝ) ^ α) * (m : ℝ) ^ α := by
      dsimp [Δ]
      rw [div_eq_mul_one_div, inv_rpow_neg_eq (mul_pos hLpos hmpos),
        Real.mul_rpow hLpos.le hmpos.le]
      ring
    have hm_rpow : ((m : ℝ) ^ α) ^ s = (m : ℝ) ^ (α * (s : ℝ)) := by
      rw [← Real.rpow_natCast ((m : ℝ) ^ α) s, ← Real.rpow_mul hmpos.le]
    rw [h4Δ, mul_pow, hm_rpow]
    ring
  · have hc0 : P.coeff s = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (Nat.lt_of_not_ge hs))
    rw [hc0, abs_zero]
    positivity

/-- Sharp uniform interior (`4 * L^α`) derivative bound on ALL of `[0, (L * m)^(-α)]`
from `{k^(-α)}` samples for all `α > 0` and `L ≥ α` via V. A. Markov's 1892 theorem. -/
theorem polynomial_fractional_interior_derivative_bound
    (P : Polynomial ℝ) (B : ℝ) (L m p : ℕ) {α : ℝ}
    (hB : 0 ≤ B) (hL : 0 < L) (hm : 0 < m) (_hp : p ≤ m) (hα : 0 < α) (hαL : α ≤ (L : ℝ))
    (hdeg : P.natDegree ≤ m)
    (hsample : ∀ k : ℕ, 0 < k → |P.eval ((k : ℝ) ^ (-α))| ≤ B)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) (((L : ℝ) * (m : ℝ)) ^ (-α))) :
    |((Polynomial.derivative^[p]) P).eval y| / (p.factorial : ℝ) ≤
      (Real.exp (2 * (m : ℝ) * Real.sqrt (2 * α / (L : ℝ))) * B) *
        (((4 * (L : ℝ) ^ α) ^ p * ((m : ℝ) ^ (2 * p) * (m : ℝ) ^ (α * (p : ℝ)))) /
          ((2 * p).factorial : ℝ)) := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hrem := polynomial_fractional_remez_exponential_all_pos P B L m hB hL hm hα hαL hdeg
    (fun n hn => hsample n (lt_of_lt_of_le (Nat.mul_pos hL hm) hn))
  let Δ : ℝ := ((L : ℝ) * (m : ℝ)) ^ (-α)
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hmarkov := markov_zero_interval_sharp_factorial_bound P m p hΔ_pos hm
    (mul_nonneg (Real.exp_pos _).le hB) hdeg hrem y hy
  refine hmarkov.trans_eq ?_
  have h4Δ : 4 / Δ = (4 * (L : ℝ) ^ α) * (m : ℝ) ^ α := by
    dsimp [Δ]
    rw [div_eq_mul_one_div, inv_rpow_neg_eq (mul_pos hLpos hmpos),
      Real.mul_rpow hLpos.le hmpos.le]
    ring
  have hm_rpow : ((m : ℝ) ^ α) ^ p = (m : ℝ) ^ (α * (p : ℝ)) := by
    rw [← Real.rpow_natCast ((m : ℝ) ^ α) p, ← Real.rpow_mul hmpos.le]
  rw [h4Δ, mul_pow, hm_rpow]
  ring

/-- Sampled series on `{n^(-α)}` (`m ≥ 1`). -/
def fractionalSampledFunction (α : ℝ) (P : ℕ → Polynomial ℝ) (n : ℕ) (u : ℂ) : ℂ :=
  ∑' k : ℕ, (((P (k + 1)).eval ((n : ℝ) ^ (-α)) : ℝ) : ℂ) * u ^ (k + 1)

/-- Coefficient profile `A_s(u) = ∑' k, ([X^s] P (k + 1)) * u^(k + 1)`. -/
def fractionalProfileTerm (P : ℕ → Polynomial ℝ) (s k : ℕ) (u : ℂ) : ℂ :=
  (((P (k + 1)).coeff s : ℝ) : ℂ) * u ^ (k + 1)

/-- Coefficient profile sum `A_s(u)`. -/
def fractionalCoefficientProfile (P : ℕ → Polynomial ℝ) (s : ℕ) (u : ℂ) : ℂ :=
  ∑' k : ℕ, fractionalProfileTerm P s k u

/-- Truncated fractional-grid expansion `∑_{s < p} A_s(u) * n^(-α * s)`. -/
def fractionalProfileExpansion (α : ℝ) (P : ℕ → Polynomial ℝ) (n p : ℕ) (u : ℂ) : ℂ :=
  ∑ s ∈ Finset.range p,
    fractionalCoefficientProfile P s u * (((n : ℝ) ^ (-α) : ℝ) : ℂ) ^ s

/-- Radial Gevrey-`α` majorant for every coefficient order `s : ℕ` for ALL `α > 0`. -/
theorem polynomial_fractional_family_profile_bound
    (P : ℕ → Polynomial ℝ) (s L : ℕ) {α C R r : ℝ}
    (hα : 0 < α) (hC : 0 < C) (hR : 0 < R) (hr : 0 ≤ r) (hL : 0 < L) (hαL : α ≤ (L : ℝ))
    (hdegree : ∀ m, 0 < m → (P m).natDegree ≤ m)
    (hsample : ∀ m, 0 < m → ∀ k : ℕ, 0 < k →
      |(P m).eval ((k : ℝ) ^ (-α))| ≤ C * (1 / R) ^ m)
    (hσ : (r / R) * Real.exp (2 * Real.sqrt (2 * α / (L : ℝ))) < 1) :
    let σ := (r / R) * Real.exp (2 * Real.sqrt (2 * α / (L : ℝ)))
    let d := 1 - σ
    let K_prof := (C / d) * ((2 + α) / (α * d))
    let B_prof := ((2 + α) ^ 2 * (L : ℝ) ^ α / d ^ 2) * (((2 + α) / (α * d)) ^ α) * Real.exp α
    Summable (fun j : ℕ => |(P (j + 1)).coeff s| * r ^ (j + 1)) ∧
    (∑' j : ℕ, |(P (j + 1)).coeff s| * r ^ (j + 1)) ≤
      K_prof * B_prof ^ s * Real.Gamma (α * (s : ℝ) + 1) := by
  dsimp only
  let σ := (r / R) * Real.exp (2 * Real.sqrt (2 * α / (L : ℝ)))
  let d := 1 - σ
  have hσ0 : 0 ≤ σ := by dsimp [σ]; positivity
  have hd : 0 < d := sub_pos.mpr hσ
  have hd1 : d ≤ 1 := by dsimp [d]; linarith
  let k : ℕ := Nat.ceil (α * (s : ℝ))
  have hk_ge : α * (s : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  have hk_lt : (k : ℝ) < α * (s : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  let M : ℝ := C * (4 * (L : ℝ) ^ α) ^ s / ((2 * s).factorial : ℝ)
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  have hpt (j : ℕ) : |(P (j + 1)).coeff s| * r ^ (j + 1) ≤
      M * (((j + 1 : ℕ) : ℝ) ^ (k + 2 * s) * σ ^ (j + 1)) := by
    have hm : 0 < j + 1 := Nat.succ_pos j
    have hm1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast hm
    have hc := polynomial_fractional_coeff_bound (P (j + 1)) (C * (1 / R) ^ (j + 1)) L (j + 1) s
      (by positivity) hL hm hα hαL (hdegree _ hm) (hsample _ hm)
    have hrpow_le : ((j + 1 : ℕ) : ℝ) ^ (α * (s : ℝ)) ≤ ((j + 1 : ℕ) : ℝ) ^ k := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hm1 hk_ge
    have hpow_le : ((j + 1 : ℕ) : ℝ) ^ (2 * s) * ((j + 1 : ℕ) : ℝ) ^ (α * (s : ℝ)) ≤
        ((j + 1 : ℕ) : ℝ) ^ (k + 2 * s) := by
      rw [pow_add, mul_comm (((j + 1 : ℕ) : ℝ) ^ k)]
      exact mul_le_mul_of_nonneg_left hrpow_le (by positivity)
    have h1 := mul_le_mul_of_nonneg_right hc (pow_nonneg hr (j + 1))
    calc
      |(P (j + 1)).coeff s| * r ^ (j + 1)
          ≤ (Real.exp (2 * ((j + 1 : ℕ) : ℝ) * Real.sqrt (2 * α / (L : ℝ))) *
              (C * (1 / R) ^ (j + 1))) *
              (((4 * (L : ℝ) ^ α) ^ s *
                (((j + 1 : ℕ) : ℝ) ^ (2 * s) * ((j + 1 : ℕ) : ℝ) ^ (α * (s : ℝ)))) /
                  ((2 * s).factorial : ℝ)) * r ^ (j + 1) := h1
      _ = M * ((((j + 1 : ℕ) : ℝ) ^ (2 * s) * ((j + 1 : ℕ) : ℝ) ^ (α * (s : ℝ))) *
            (Real.exp (2 * ((j + 1 : ℕ) : ℝ) * Real.sqrt (2 * α / (L : ℝ))) *
              (1 / R) ^ (j + 1) * r ^ (j + 1))) := by dsimp [M]; ring
      _ = M * ((((j + 1 : ℕ) : ℝ) ^ (2 * s) * ((j + 1 : ℕ) : ℝ) ^ (α * (s : ℝ))) * σ ^ (j + 1)) := by
        rw [fractional_exp_weight]
      _ ≤ M * (((j + 1 : ℕ) : ℝ) ^ (k + 2 * s) * σ ^ (j + 1)) := by
        gcongr
  obtain ⟨hgm, bgm⟩ := geometric_power_moment (k + 2 * s) hσ0 hσ
  have hsum := Summable.of_nonneg_of_le (fun _ => by positivity) hpt (hgm.mul_left M)
  refine ⟨hsum, ?_⟩
  have hbase_ge1 : (1 : ℝ) ≤ (2 + α) / (α * d) := by
    rw [one_le_div (mul_pos hα hd)]
    nlinarith
  have hk_pow : ((2 + α) / (α * d)) ^ k ≤
      ((2 + α) / (α * d)) * (((2 + α) / (α * d)) ^ α) ^ s := by
    have h1 : ((2 + α) / (α * d)) ^ k ≤ ((2 + α) / (α * d)) ^ (α * (s : ℝ) + 1) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hbase_ge1 hk_lt.le
    refine h1.trans_eq ?_
    rw [Real.rpow_add (by positivity), Real.rpow_one, Real.rpow_mul (by positivity),
      Real.rpow_natCast, mul_comm]
  have hk_gamma : (k.factorial : ℝ) ≤ (Real.exp α) ^ s * Real.Gamma (α * (s : ℝ) + 1) := by
    have h := ceil_factorial_le_exp_mul_gamma (show 0 ≤ α * (s : ℝ) by positivity)
    have hexp : Real.exp (α * (s : ℝ)) = (Real.exp α) ^ s := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    simpa only [k, hexp] using h
  calc
    (∑' j : ℕ, |(P (j + 1)).coeff s| * r ^ (j + 1))
        ≤ ∑' j : ℕ, M * (((j + 1 : ℕ) : ℝ) ^ (k + 2 * s) * σ ^ (j + 1)) :=
      hsum.tsum_le_tsum hpt (hgm.mul_left M)
    _ = M * ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (k + 2 * s) * σ ^ (j + 1) := tsum_mul_left
    _ ≤ M * (((k + 2 * s).factorial : ℝ) / d ^ (k + 2 * s + 1)) :=
      mul_le_mul_of_nonneg_left bgm hM_nn
    _ = (C / d) * ((4 * (L : ℝ) ^ α) ^ s / d ^ (k + 2 * s)) *
          (((k + 2 * s).factorial : ℝ) / ((2 * s).factorial : ℝ)) := by
      dsimp [M]; rw [pow_succ]; field_simp [hd.ne']
    _ ≤ (C / d) * ((4 * (L : ℝ) ^ α) ^ s / d ^ (k + 2 * s)) *
          (((2 + α) / α) ^ k * ((2 + α) / 2) ^ (2 * s) * (k.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left (factorial_add_two_mul_div_le_fractional k s hα) (by positivity)
    _ = (C / d) * (((2 + α) ^ 2 * (L : ℝ) ^ α / d ^ 2) ^ s) *
          (((2 + α) / (α * d)) ^ k * (k.factorial : ℝ)) := by
      rw [pow_add, pow_mul d 2 s]
      simp only [mul_pow, div_pow]
      field_simp [hd.ne', hα.ne']
      rw [pow_mul (2 + α) 2 s, pow_mul (2 : ℝ) 2 s]
      norm_num
    _ ≤ (C / d) * (((2 + α) ^ 2 * (L : ℝ) ^ α / d ^ 2) ^ s) *
          ((((2 + α) / (α * d)) * (((2 + α) / (α * d)) ^ α) ^ s) *
            ((Real.exp α) ^ s * Real.Gamma (α * (s : ℝ) + 1))) := by
      gcongr
    _ = ((C / d) * ((2 + α) / (α * d))) *
          (((2 + α) ^ 2 * (L : ℝ) ^ α / d ^ 2) * (((2 + α) / (α * d)) ^ α) * Real.exp α) ^ s *
          Real.Gamma (α * (s : ℝ) + 1) := by
      rw [mul_pow, mul_pow]; ring

/-- Every fractional-grid coefficient profile `A_s` is holomorphic on `{u : ℂ | ‖u‖ < R}`
for **all** `α > 0`. -/
theorem polynomial_fractional_profiles_holomorphic
    (P : ℕ → Polynomial ℝ) {α C R : ℝ}
    (hα : 0 < α) (hC : 0 < C) (hR : 0 < R)
    (hdegree : ∀ m, 0 < m → (P m).natDegree ≤ m)
    (hsample : ∀ m, 0 < m → ∀ k : ℕ, 0 < k →
      |(P m).eval ((k : ℝ) ^ (-α))| ≤ C * (1 / R) ^ m) :
    ∀ s : ℕ, DifferentiableOn ℂ (fractionalCoefficientProfile P s) {u : ℂ | ‖u‖ < R} := by
  intro s
  have huniform : ∀ r : ℝ, 0 ≤ r → r < R →
      TendstoUniformlyOn
        (fun N u => ∑ k ∈ Finset.range N, fractionalProfileTerm P s k u)
        (fractionalCoefficientProfile P s) Filter.atTop {u : ℂ | ‖u‖ ≤ r} := by
    intro r hr hrR
    obtain ⟨L, hL, hαL, hσ⟩ := exists_fractional_gevrey_parameter hα hR hr hrR
    have hsum := (polynomial_fractional_family_profile_bound
      P s L hα hC hR hr hL hαL hdegree hsample hσ).1
    refine tendstoUniformlyOn_tsum_nat hsum fun k u hu => ?_
    change ‖u‖ ≤ r at hu
    simp only [fractionalProfileTerm, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    gcongr
  have hlocal : TendstoLocallyUniformlyOn
      (fun N u => ∑ k ∈ Finset.range N, fractionalProfileTerm P s k u)
      (fractionalCoefficientProfile P s) Filter.atTop {u : ℂ | ‖u‖ < R} := by
    apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
    intro u hu
    change ‖u‖ < R at hu
    obtain ⟨r, hur, hrR⟩ := exists_between hu
    refine ⟨{v : ℂ | ‖v‖ ≤ r}, ?_, huniform r ((norm_nonneg u).trans hur.le) hrR⟩
    apply nhdsWithin_le_nhds
    exact Filter.mem_of_superset
      ((isOpen_lt continuous_norm continuous_const).mem_nhds hur)
      (fun v (hv : ‖v‖ < r) => (show ‖v‖ ≤ r from hv.le))
  apply hlocal.differentiableOn
    (Filter.Eventually.of_forall fun N => ?_) (isOpen_lt continuous_norm continuous_const)
  exact DifferentiableOn.fun_sum fun k _ =>
    (show Differentiable ℂ (fractionalProfileTerm P s k) from
      (differentiable_id.pow (k + 1)).const_mul _).differentiableOn

end FractionalMarkovAndProfiles

section FractionalRemainderTheorem

private lemma fractional_sampled_summable
    (α : ℝ) (P : ℕ → Polynomial ℝ) (n : ℕ) {C R : ℝ} {u : ℂ}
    (hR : 0 < R) (hn : 0 < n) (hu : ‖u‖ < R)
    (hsample : ∀ m, 0 < m → ∀ k : ℕ, 0 < k →
      |(P m).eval ((k : ℝ) ^ (-α))| ≤ C * (1 / R) ^ m) :
    Summable (fun k : ℕ =>
      ‖(((P (k + 1)).eval ((n : ℝ) ^ (-α)) : ℝ) : ℂ) * u ^ (k + 1)‖) := by
  have hratio : ‖u‖ / R < 1 := (div_lt_one hR).2 hu
  have hg := (geometric_power_moment 0 (div_nonneg (norm_nonneg u) hR.le) hratio).1
  simp only [pow_zero, one_mul] at hg
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (hg.mul_left C)
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ (C * (1 / R) ^ (k + 1)) * ‖u‖ ^ (k + 1) :=
      mul_le_mul_of_nonneg_right (hsample (k + 1) (Nat.succ_pos k) n hn) (by positivity)
    _ = C * (‖u‖ / R) ^ (k + 1) := by
      simp only [div_eq_mul_inv, mul_pow, one_mul]; ring

private lemma fractional_remainder_identity
    (α : ℝ) (P : ℕ → Polynomial ℝ) (n p : ℕ) (u : ℂ)
    (hsample : Summable (fun k : ℕ =>
      (((P (k + 1)).eval ((n : ℝ) ^ (-α)) : ℝ) : ℂ) * u ^ (k + 1)))
    (hprofile : ∀ s, Summable (fun k => fractionalProfileTerm P s k u)) :
    fractionalSampledFunction α P n u - fractionalProfileExpansion α P n p u =
      ∑' k : ℕ, (((P (k + 1)).eval ((n : ℝ) ^ (-α)) -
        ∑ s ∈ Finset.range p, (P (k + 1)).coeff s * ((n : ℝ) ^ (-α)) ^ s : ℝ) : ℂ) *
          u ^ (k + 1) := by
  have hf (s : ℕ) (_hs : s ∈ Finset.range p) :=
    (hprofile s).mul_right ((((n : ℝ) ^ (-α) : ℝ) : ℂ) ^ s)
  have hfinite := summable_sum hf
  have hexchange :
      (∑' k : ℕ, ∑ s ∈ Finset.range p,
        fractionalProfileTerm P s k u * ((((n : ℝ) ^ (-α) : ℝ) : ℂ) ^ s)) =
      ∑ s ∈ Finset.range p,
        fractionalCoefficientProfile P s u * ((((n : ℝ) ^ (-α) : ℝ) : ℂ) ^ s) := by
    rw [Summable.tsum_finsetSum hf]
    simp only [tsum_mul_right, fractionalCoefficientProfile]
  calc
    fractionalSampledFunction α P n u - fractionalProfileExpansion α P n p u
        = (∑' k : ℕ, (((P (k + 1)).eval ((n : ℝ) ^ (-α)) : ℝ) : ℂ) * u ^ (k + 1)) -
          (∑' k : ℕ, ∑ s ∈ Finset.range p,
            fractionalProfileTerm P s k u * ((((n : ℝ) ^ (-α) : ℝ) : ℂ) ^ s)) := by
      rw [hexchange]; rfl
    _ = ∑' k : ℕ, ((((P (k + 1)).eval ((n : ℝ) ^ (-α)) : ℝ) : ℂ) * u ^ (k + 1) -
          ∑ s ∈ Finset.range p,
            fractionalProfileTerm P s k u * ((((n : ℝ) ^ (-α) : ℝ) : ℂ) ^ s)) :=
      (hsample.tsum_sub hfinite).symm
    _ = _ := by
      refine tsum_congr fun k => ?_
      simp only [fractionalProfileTerm]
      push_cast
      simp only [sub_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun s _ => by ring

/-- **Parameterized Sharp Gevrey-`α` Remainder Bound for ALL `α > 0`:**
using V. A. Markov's sharp 1892 interior derivative bound (`4 * L^α`), the remainder
base `H_r = ((2 + α)^2 * L^α / d^2) * ((2 + α) / (α * d))^α * exp α` matches the
coefficient-profile base `B_prof` identically (eliminating the factor of `2`), with
prefactor `K_r = (19 * C / (12 * d)) * ((2 + α) / (α * d))` (`1 + 1/4 + 1/3 = 19/12`). -/
theorem polynomial_fractional_gevrey_expansion_of_param
    (P : ℕ → Polynomial ℝ) (L : ℕ) {α C R r : ℝ}
    (hα : 0 < α) (hC : 0 < C) (hR : 0 < R) (hr : 0 ≤ r) (hrR : r < R)
    (hL : 0 < L) (hαL : α ≤ (L : ℝ))
    (hdegree : ∀ m, 0 < m → (P m).natDegree ≤ m)
    (hsample : ∀ m, 0 < m → ∀ k : ℕ, 0 < k →
      |(P m).eval ((k : ℝ) ^ (-α))| ≤ C * (1 / R) ^ m)
    (hσ : (r / R) * Real.exp (2 * Real.sqrt (2 * α / (L : ℝ))) < 1)
    {n p : ℕ} (hn : 0 < n) (hp : 0 < p) {u : ℂ} (hu : ‖u‖ ≤ r) :
    let σ : ℝ := (r / R) * Real.exp (2 * Real.sqrt (2 * α / (L : ℝ)))
    let d : ℝ := 1 - σ
    let K_r : ℝ := (19 * C / (12 * d)) * ((2 + α) / (α * d))
    let H_r : ℝ := ((2 + α) ^ 2 * (L : ℝ) ^ α / d ^ 2) *
      (((2 + α) / (α * d)) ^ α) * Real.exp α
    ‖fractionalSampledFunction α P n u - fractionalProfileExpansion α P n p u‖ ≤
      K_r * H_r ^ p * Real.Gamma (α * (p : ℝ) + 1) / (n : ℝ) ^ (α * (p : ℝ)) := by
  dsimp only
  let σ : ℝ := (r / R) * Real.exp (2 * Real.sqrt (2 * α / (L : ℝ)))
  let d : ℝ := 1 - σ
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hσ0 : 0 ≤ σ := by dsimp [σ]; positivity
  have hd : 0 < d := sub_pos.mpr hσ
  have hd1 : d ≤ 1 := by dsimp [d]; linarith
  have hd2 : d ^ 2 ≤ 1 := by nlinarith
  let K_r : ℝ := (19 * C / (12 * d)) * ((2 + α) / (α * d))
  let H_r : ℝ := ((2 + α) ^ 2 * (L : ℝ) ^ α / d ^ 2) *
    (((2 + α) / (α * d)) ^ α) * Real.exp α
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hnp_pos : 0 < (n : ℝ) ^ (α * (p : ℝ)) := Real.rpow_pos_of_pos hnpos _
  let k : ℕ := Nat.ceil (α * (p : ℝ))
  have hk_ge : α * (p : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  have hk_lt : (k : ℝ) < α * (p : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  -- Additive majorant S + T + U for `(n : ℝ)^(α * p) * |rem_{j+1}| * r^(j+1)`.
  let a : ℕ → ℝ := fun j => (n : ℝ) ^ (α * (p : ℝ)) *
    |(P (j + 1)).eval ((n : ℝ) ^ (-α)) -
      ∑ s ∈ Finset.range p, (P (j + 1)).coeff s * ((n : ℝ) ^ (-α)) ^ s| * r ^ (j + 1)
  let S : ℕ → ℝ := fun j => (C * (4 * (L : ℝ) ^ α) ^ p / ((2 * p).factorial : ℝ)) *
    (((j + 1 : ℕ) : ℝ) ^ (k + 2 * p) * σ ^ (j + 1))
  let T : ℕ → ℝ := fun j => C * ((L : ℝ) ^ α) ^ p *
    (((j + 1 : ℕ) : ℝ) ^ k * σ ^ (j + 1))
  let U : ℕ → ℝ := fun j => C * ((L : ℝ) ^ α) ^ p *
    ∑ s ∈ Finset.range p, (4 : ℝ) ^ s *
      ((((j + 1 : ℕ) : ℝ) ^ (k + 2 * s) * σ ^ (j + 1)) / ((2 * s).factorial : ℝ))
  have hpoint (j : ℕ) : a j ≤ S j + T j + U j := by
    let m : ℕ := j + 1
    have hm : 0 < m := Nat.succ_pos j
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hB : 0 ≤ C * (1 / R) ^ m := by positivity
    have hw := fractional_exp_weight α m r R (L : ℝ)
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp (2 * (m : ℝ) * Real.sqrt (2 * α / (L : ℝ))) :=
      Real.one_le_exp_iff.mpr (by positivity)
    have hweight : C * (1 / R) ^ m * r ^ m ≤ C * σ ^ m := by
      calc
        C * (1 / R) ^ m * r ^ m
            ≤ Real.exp (2 * (m : ℝ) * Real.sqrt (2 * α / (L : ℝ))) * (C * (1 / R) ^ m * r ^ m) :=
          le_mul_of_one_le_left (by positivity) hexp_ge1
        _ = C * σ ^ m := by dsimp [σ]; rw [← hw]; ring
    by_cases hsmall : L * m ≤ n
    · -- Small-degree regime: `n^(-α) ≤ (L * m)^(-α)`
      have hS_le : a j ≤ S j := by
        dsimp [a, S]
        by_cases hpm : p ≤ m
        · have hx_pos : (0 : ℝ) < (n : ℝ) ^ (-α) := by positivity
          obtain ⟨y, hy, heq⟩ := reciprocal_polynomial_lagrange (P m) p hp hx_pos
          have hcast : (L : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsmall
          have hy_mem : y ∈ Icc (0 : ℝ) (((L : ℝ) * (m : ℝ)) ^ (-α)) := by
            refine ⟨hy.1.le, hy.2.le.trans ?_⟩
            exact Real.rpow_le_rpow_of_nonpos (mul_pos hLpos hmpos) hcast (by linarith)
          have hderiv := polynomial_fractional_interior_derivative_bound (P m)
            (C * (1 / R) ^ m) L m p hB hL hm hpm hα hαL (hdegree m hm) (hsample m hm) hy_mem
          have hnp_cancel : (n : ℝ) ^ (α * (p : ℝ)) * (((n : ℝ) ^ (-α)) ^ p) = 1 := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ (-α)) p, ← Real.rpow_mul hnpos.le,
              ← Real.rpow_add hnpos]
            have : α * (p : ℝ) + -α * (p : ℝ) = 0 := by ring
            rw [this, Real.rpow_zero]
          have hrem_abs : (n : ℝ) ^ (α * (p : ℝ)) *
              |(P m).eval ((n : ℝ) ^ (-α)) -
                ∑ s ∈ Finset.range p, (P m).coeff s * ((n : ℝ) ^ (-α)) ^ s| =
              |((Polynomial.derivative^[p]) (P m)).eval y| / (p.factorial : ℝ) := by
            rw [heq, abs_mul, abs_div, abs_of_pos (pow_pos hx_pos p),
              abs_of_pos (by positivity : (0 : ℝ) < (p.factorial : ℝ))]
            calc
              (n : ℝ) ^ (α * (p : ℝ)) * (((n : ℝ) ^ (-α)) ^ p / (p.factorial : ℝ) *
                  |((Polynomial.derivative^[p]) (P m)).eval y|)
                  = ((n : ℝ) ^ (α * (p : ℝ)) * ((n : ℝ) ^ (-α)) ^ p) *
                      (|((Polynomial.derivative^[p]) (P m)).eval y| / (p.factorial : ℝ)) := by ring
              _ = _ := by rw [hnp_cancel, one_mul]
          rw [hrem_abs]
          have hpow_le : (m : ℝ) ^ (2 * p) * (m : ℝ) ^ (α * (p : ℝ)) ≤ (m : ℝ) ^ (k + 2 * p) := by
            rw [pow_add, mul_comm ((m : ℝ) ^ k)]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le hm1 hk_ge
          calc
            (|((Polynomial.derivative^[p]) (P m)).eval y| / (p.factorial : ℝ)) * r ^ m
                ≤ ((Real.exp (2 * (m : ℝ) * Real.sqrt (2 * α / (L : ℝ))) * (C * (1 / R) ^ m)) *
                    (((4 * (L : ℝ) ^ α) ^ p * ((m : ℝ) ^ (2 * p) * (m : ℝ) ^ (α * (p : ℝ)))) /
                      ((2 * p).factorial : ℝ))) * r ^ m :=
              mul_le_mul_of_nonneg_right hderiv (pow_nonneg hr m)
            _ = (C * (4 * (L : ℝ) ^ α) ^ p / ((2 * p).factorial : ℝ)) *
                  (((m : ℝ) ^ (2 * p) * (m : ℝ) ^ (α * (p : ℝ))) *
                    (Real.exp (2 * (m : ℝ) * Real.sqrt (2 * α / (L : ℝ))) * (1 / R) ^ m * r ^ m)) := by ring
            _ = (C * (4 * (L : ℝ) ^ α) ^ p / ((2 * p).factorial : ℝ)) *
                  (((m : ℝ) ^ (2 * p) * (m : ℝ) ^ (α * (p : ℝ))) * σ ^ m) := by rw [hw]
            _ ≤ (C * (4 * (L : ℝ) ^ α) ^ p / ((2 * p).factorial : ℝ)) *
                  ((m : ℝ) ^ (k + 2 * p) * σ ^ m) := by gcongr
        · rw [reciprocal_taylor_remainder_zero (P m) m p (hdegree m hm) (by omega) (by positivity),
            abs_zero, mul_zero, zero_mul]
          positivity
      have hT0 : 0 ≤ T j := by dsimp [T]; positivity
      have hU0 : 0 ≤ U j := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
      linarith
    · -- Large-degree regime: `n ≤ L * m`
      have hnm : (n : ℝ) ≤ (L : ℝ) * (m : ℝ) := by exact_mod_cast (show n ≤ L * m by omega)
      have hS0 : 0 ≤ S j := by dsimp [S]; positivity
      have htri : a j ≤ (n : ℝ) ^ (α * (p : ℝ)) * |(P m).eval ((n : ℝ) ^ (-α))| * r ^ m +
          ∑ s ∈ Finset.range p, (n : ℝ) ^ (α * (p : ℝ)) *
            |(P m).coeff s * ((n : ℝ) ^ (-α)) ^ s| * r ^ m := by
        dsimp [a, m]
        have hsub : |(P (j + 1)).eval ((n : ℝ) ^ (-α)) -
            ∑ s ∈ Finset.range p, (P (j + 1)).coeff s * ((n : ℝ) ^ (-α)) ^ s| ≤
            |(P (j + 1)).eval ((n : ℝ) ^ (-α))| +
            ∑ s ∈ Finset.range p, |(P (j + 1)).coeff s * ((n : ℝ) ^ (-α)) ^ s| :=
          (abs_sub _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
        have h1 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsub hnp_pos.le) (pow_nonneg hr (j + 1))
        refine h1.trans_eq ?_
        rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
      have hT_le : (n : ℝ) ^ (α * (p : ℝ)) * |(P m).eval ((n : ℝ) ^ (-α))| * r ^ m ≤ T j := by
        have hnp_le : (n : ℝ) ^ (α * (p : ℝ)) ≤ ((L : ℝ) ^ α) ^ p * (m : ℝ) ^ k := by
          calc
            (n : ℝ) ^ (α * (p : ℝ))
                ≤ ((L : ℝ) * (m : ℝ)) ^ (α * (p : ℝ)) :=
              Real.rpow_le_rpow hnpos.le hnm (by positivity)
            _ = (L : ℝ) ^ (α * (p : ℝ)) * (m : ℝ) ^ (α * (p : ℝ)) :=
              Real.mul_rpow hLpos.le hmpos.le
            _ = ((L : ℝ) ^ α) ^ p * (m : ℝ) ^ (α * (p : ℝ)) := by
              rw [Real.rpow_mul hLpos.le, Real.rpow_natCast]
            _ ≤ ((L : ℝ) ^ α) ^ p * (m : ℝ) ^ k := by
              gcongr
              rw [← Real.rpow_natCast]
              exact Real.rpow_le_rpow_of_exponent_le hm1 hk_ge
        calc
          (n : ℝ) ^ (α * (p : ℝ)) * |(P m).eval ((n : ℝ) ^ (-α))| * r ^ m
              ≤ (((L : ℝ) ^ α) ^ p * (m : ℝ) ^ k) * (C * (1 / R) ^ m) * r ^ m := by
            gcongr
            exact hsample m hm n hn
          _ = (((L : ℝ) ^ α) ^ p * (m : ℝ) ^ k) * (C * (1 / R) ^ m * r ^ m) := by ring
          _ ≤ (((L : ℝ) ^ α) ^ p * (m : ℝ) ^ k) * (C * σ ^ m) :=
            mul_le_mul_of_nonneg_left hweight (by positivity)
          _ = T j := by dsimp [T, m]; ring
      have hU_le : (∑ s ∈ Finset.range p, (n : ℝ) ^ (α * (p : ℝ)) *
          |(P m).coeff s * ((n : ℝ) ^ (-α)) ^ s| * r ^ m) ≤ U j := by
        dsimp [U]
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun s hs => ?_
        have hsp : s ≤ p := (Finset.mem_range.mp hs).le
        have hcoeff := polynomial_fractional_coeff_bound (P m) (C * (1 / R) ^ m) L m s
          hB hL hm hα hαL (hdegree m hm) (hsample m hm)
        have hns : (n : ℝ) ^ (α * (p : ℝ)) * ((n : ℝ) ^ (-α)) ^ s =
            (n : ℝ) ^ (α * ((p - s : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (-α)) s, ← Real.rpow_mul hnpos.le,
            ← Real.rpow_add hnpos]
          congr 1
          rw [Nat.cast_sub hsp]
          ring
        have hns_le : (n : ℝ) ^ (α * ((p - s : ℕ) : ℝ)) ≤
            ((L : ℝ) ^ α) ^ (p - s) * (m : ℝ) ^ (α * ((p - s : ℕ) : ℝ)) := by
          calc
            (n : ℝ) ^ (α * ((p - s : ℕ) : ℝ))
                ≤ ((L : ℝ) * (m : ℝ)) ^ (α * ((p - s : ℕ) : ℝ)) :=
              Real.rpow_le_rpow hnpos.le hnm (by positivity)
            _ = (L : ℝ) ^ (α * ((p - s : ℕ) : ℝ)) * (m : ℝ) ^ (α * ((p - s : ℕ) : ℝ)) :=
              Real.mul_rpow hLpos.le hmpos.le
            _ = ((L : ℝ) ^ α) ^ (p - s) * (m : ℝ) ^ (α * ((p - s : ℕ) : ℝ)) := by
              rw [Real.rpow_mul hLpos.le, Real.rpow_natCast]
        have hL_comb : ((L : ℝ) ^ α) ^ s * ((L : ℝ) ^ α) ^ (p - s) = ((L : ℝ) ^ α) ^ p := by
          rw [← pow_add, show s + (p - s) = p by omega]
        have hm_comb : (m : ℝ) ^ (α * (s : ℝ)) * (m : ℝ) ^ (α * ((p - s : ℕ) : ℝ)) =
            (m : ℝ) ^ (α * (p : ℝ)) := by
          rw [← Real.rpow_add hmpos]
          congr 1
          rw [Nat.cast_sub hsp]
          ring
        have hm_le : (m : ℝ) ^ (2 * s) * (m : ℝ) ^ (α * (p : ℝ)) ≤ (m : ℝ) ^ (k + 2 * s) := by
          rw [pow_add, mul_comm ((m : ℝ) ^ k)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hm1 hk_ge
        calc
          (n : ℝ) ^ (α * (p : ℝ)) * |(P m).coeff s * ((n : ℝ) ^ (-α)) ^ s| * r ^ m
              = |(P m).coeff s| * (n : ℝ) ^ (α * ((p - s : ℕ) : ℝ)) * r ^ m := by
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ) ^ (-α)) ^ s)]
            calc
              _ = |(P m).coeff s| * ((n : ℝ) ^ (α * (p : ℝ)) * ((n : ℝ) ^ (-α)) ^ s) * r ^ m := by ring
              _ = _ := by rw [hns]
          _ ≤ ((Real.exp (2 * (m : ℝ) * Real.sqrt (2 * α / (L : ℝ))) * (C * (1 / R) ^ m)) *
                (((4 * (L : ℝ) ^ α) ^ s * ((m : ℝ) ^ (2 * s) * (m : ℝ) ^ (α * (s : ℝ)))) /
                  ((2 * s).factorial : ℝ))) *
                (((L : ℝ) ^ α) ^ (p - s) * (m : ℝ) ^ (α * ((p - s : ℕ) : ℝ))) * r ^ m := by
            gcongr
          _ = C * (((L : ℝ) ^ α) ^ s * ((L : ℝ) ^ α) ^ (p - s)) * (4 : ℝ) ^ s *
                (((m : ℝ) ^ (2 * s) * ((m : ℝ) ^ (α * (s : ℝ)) * (m : ℝ) ^ (α * ((p - s : ℕ) : ℝ)))) *
                  (Real.exp (2 * (m : ℝ) * Real.sqrt (2 * α / (L : ℝ))) * (1 / R) ^ m * r ^ m) /
                    ((2 * s).factorial : ℝ)) := by
            rw [mul_pow (4 : ℝ) ((L : ℝ) ^ α) s]; ring
          _ = C * ((L : ℝ) ^ α) ^ p * ((4 : ℝ) ^ s *
                (((m : ℝ) ^ (2 * s) * (m : ℝ) ^ (α * (p : ℝ))) * σ ^ m / ((2 * s).factorial : ℝ))) := by
            rw [hL_comb, hm_comb, hw]; ring
          _ ≤ C * ((L : ℝ) ^ α) ^ p * ((4 : ℝ) ^ s *
                (((m : ℝ) ^ (k + 2 * s) * σ ^ m) / ((2 * s).factorial : ℝ))) := by
            dsimp [m]
            gcongr
      linarith
  -- Sum S, T, U and compare with sharp `H_k` (matching `B_prof`, no factor of 2!).
  let H_k : ℝ := (C / d) * ((2 + α) ^ 2 * (L : ℝ) ^ α / d ^ 2) ^ p *
    ((2 + α) / (α * d)) ^ k * (k.factorial : ℝ)
  have hH_k_nn : 0 ≤ H_k := by dsimp [H_k]; positivity
  -- Bound on `∑ S`: `≤ H_k`
  obtain ⟨hgmS, bgmS⟩ := geometric_power_moment (k + 2 * p) hσ0 hσ
  have hS_sum : Summable S := hgmS.mul_left _
  have bS : (∑' j, S j) ≤ H_k := by
    change (∑' j, (C * (4 * (L : ℝ) ^ α) ^ p / ((2 * p).factorial : ℝ)) * _) ≤ _
    rw [tsum_mul_left]
    calc
      _ ≤ (C * (4 * (L : ℝ) ^ α) ^ p / ((2 * p).factorial : ℝ)) *
            (((k + 2 * p).factorial : ℝ) / d ^ (k + 2 * p + 1)) :=
        mul_le_mul_of_nonneg_left bgmS (by positivity)
      _ = (C / d) * ((4 * (L : ℝ) ^ α) ^ p / d ^ (k + 2 * p)) *
            (((k + 2 * p).factorial : ℝ) / ((2 * p).factorial : ℝ)) := by
        rw [pow_succ]; field_simp [hd.ne']
      _ ≤ (C / d) * ((4 * (L : ℝ) ^ α) ^ p / d ^ (k + 2 * p)) *
            (((2 + α) / α) ^ k * ((2 + α) / 2) ^ (2 * p) * (k.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (factorial_add_two_mul_div_le_fractional k p hα) (by positivity)
      _ = H_k := by
        dsimp [H_k]
        rw [pow_add, pow_mul d 2 p]
        simp only [mul_pow, div_pow]
        field_simp [hd.ne', hα.ne']
        rw [pow_mul (2 + α) 2 p, pow_mul (2 : ℝ) 2 p]
        norm_num
  -- Bound on `∑ T`: `≤ (1 / 4) * H_k`
  obtain ⟨hgmT, bgmT⟩ := geometric_power_moment k hσ0 hσ
  have hT_sum : Summable T := hgmT.mul_left _
  have bT : (∑' j, T j) ≤ (1 / 4 : ℝ) * H_k := by
    change (∑' j, C * ((L : ℝ) ^ α) ^ p * _) ≤ _
    rw [tsum_mul_left]
    have hbase1 : (L : ℝ) ^ α ≤ (1 / 4 : ℝ) * ((2 + α) ^ 2 * (L : ℝ) ^ α / d ^ 2) := by
      have hfac : (4 : ℝ) ≤ (2 + α) ^ 2 / d ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hd)]
        have : d ^ 2 ≤ 1 := hd2
        nlinarith [sq_nonneg α, hα, this]
      calc
        (L : ℝ) ^ α = ((1 / 4 : ℝ) * 4) * (L : ℝ) ^ α := by ring
        _ ≤ ((1 / 4 : ℝ) * ((2 + α) ^ 2 / d ^ 2)) * (L : ℝ) ^ α :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac (by norm_num)) (by positivity)
        _ = (1 / 4 : ℝ) * ((2 + α) ^ 2 * (L : ℝ) ^ α / d ^ 2) := by ring
    have hpow4 : ((1 / 4 : ℝ) ^ p) ≤ 1 / 4 := by
      obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
      rw [pow_succ']
      exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
    have hbase2 : 1 / d ≤ (2 + α) / (α * d) := by
      rw [div_le_div_iff₀ hd (mul_pos hα hd)]
      nlinarith [hd, hα]
    calc
      _ ≤ C * ((L : ℝ) ^ α) ^ p * ((k.factorial : ℝ) / d ^ (k + 1)) :=
        mul_le_mul_of_nonneg_left bgmT (by positivity)
      _ = (C / d) * ((L : ℝ) ^ α) ^ p * (1 / d) ^ k * (k.factorial : ℝ) := by
        rw [div_pow, one_pow, pow_succ]; field_simp [hd.ne']
      _ ≤ (C / d) * ((1 / 4 : ℝ) * ((2 + α) ^ 2 * (L : ℝ) ^ α / d ^ 2)) ^ p *
            ((2 + α) / (α * d)) ^ k * (k.factorial : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine mul_le_mul ?_ (pow_le_pow_left₀ (by positivity) hbase2 k) (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase1 p) (by positivity)
      _ = (1 / 4 : ℝ) ^ p * H_k := by dsimp [H_k]; rw [mul_pow]; ring
      _ ≤ (1 / 4 : ℝ) * H_k := mul_le_mul_of_nonneg_right hpow4 hH_k_nn
  -- Bound on `∑ U`: `≤ (1 / 3) * H_k`
  have hU_term (s : ℕ) (_hs : s ∈ Finset.range p) :
      Summable (fun j : ℕ => (4 : ℝ) ^ s *
        ((((j + 1 : ℕ) : ℝ) ^ (k + 2 * s) * σ ^ (j + 1)) / ((2 * s).factorial : ℝ))) :=
    ((geometric_power_moment (k + 2 * s) hσ0 hσ).1.div_const _).mul_left _
  have hU_inner : Summable (fun j : ℕ => ∑ s ∈ Finset.range p, (4 : ℝ) ^ s *
      ((((j + 1 : ℕ) : ℝ) ^ (k + 2 * s) * σ ^ (j + 1)) / ((2 * s).factorial : ℝ))) :=
    summable_sum hU_term
  have hU_sum : Summable U := hU_inner.mul_left _
  have bU : (∑' j, U j) ≤ (1 / 3 : ℝ) * H_k := by
    change (∑' j, C * ((L : ℝ) ^ α) ^ p * _) ≤ _
    rw [tsum_mul_left, Summable.tsum_finsetSum hU_term]
    have hratio_gt : (4 : ℝ) < (2 + α) ^ 2 / d ^ 2 := by
      rw [lt_div_iff₀ (sq_pos_of_pos hd)]
      have : d ^ 2 ≤ 1 := hd2
      nlinarith [sq_nonneg α, hα, this]
    have hbm1 : (3 : ℝ) ≤ (2 + α) ^ 2 / d ^ 2 - 1 := by linarith
    have hinner_le : (∑ s ∈ Finset.range p, ∑' j : ℕ, (4 : ℝ) ^ s *
          ((((j + 1 : ℕ) : ℝ) ^ (k + 2 * s) * σ ^ (j + 1)) / ((2 * s).factorial : ℝ))) ≤
        (1 / (3 * d)) * ((2 + α) ^ 2 / d ^ 2) ^ p * ((2 + α) / (α * d)) ^ k * (k.factorial : ℝ) := by
      calc
        _ ≤ ∑ s ∈ Finset.range p, (4 : ℝ) ^ s *
              ((((k + 2 * s).factorial : ℝ) / ((2 * s).factorial : ℝ)) / d ^ (k + 2 * s + 1)) := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [tsum_mul_left, tsum_div_const]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hgm := (geometric_power_moment (k + 2 * s) hσ0 hσ).2
          have h1 := div_le_div_of_nonneg_right hgm (by positivity : (0 : ℝ) ≤ ((2 * s).factorial : ℝ))
          refine h1.trans_eq (by ring)
        _ ≤ ∑ s ∈ Finset.range p, (4 : ℝ) ^ s *
              ((((2 + α) / α) ^ k * ((2 + α) / 2) ^ (2 * s) * (k.factorial : ℝ)) / d ^ (k + 2 * s + 1)) := by
          refine Finset.sum_le_sum fun s _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact div_le_div_of_nonneg_right (factorial_add_two_mul_div_le_fractional k s hα) (by positivity)
        _ = (1 / d * ((2 + α) / (α * d)) ^ k * (k.factorial : ℝ)) *
              ∑ s ∈ Finset.range p, ((2 + α) ^ 2 / d ^ 2) ^ s := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [pow_succ, pow_add, pow_mul d 2 s]
          simp only [div_pow, mul_pow]
          field_simp [hd.ne', hα.ne']
          rw [pow_mul (2 + α) 2 s, pow_mul (2 : ℝ) 2 s]
          norm_num
        _ ≤ (1 / d * ((2 + α) / (α * d)) ^ k * (k.factorial : ℝ)) *
              (((2 + α) ^ 2 / d ^ 2) ^ p / ((2 + α) ^ 2 / d ^ 2 - 1)) :=
          mul_le_mul_of_nonneg_left (finite_geometric_sum_le_div (by linarith) p) (by positivity)
        _ ≤ (1 / d * ((2 + α) / (α * d)) ^ k * (k.factorial : ℝ)) *
              (((2 + α) ^ 2 / d ^ 2) ^ p / 3) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hbm1
        _ = _ := by field_simp [hd.ne']
    calc
      C * ((L : ℝ) ^ α) ^ p * _
          ≤ C * ((L : ℝ) ^ α) ^ p *
              ((1 / (3 * d)) * ((2 + α) ^ 2 / d ^ 2) ^ p * ((2 + α) / (α * d)) ^ k * (k.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hinner_le (by positivity)
      _ = (1 / 3 : ℝ) * H_k := by
        dsimp [H_k]
        have hp_eq : ((L : ℝ) ^ α) ^ p * ((2 + α) ^ 2 / d ^ 2) ^ p =
            ((2 + α) ^ 2 * (L : ℝ) ^ α / d ^ 2) ^ p := by
          rw [← mul_pow]; congr 1; ring
        calc
          _ = (1 / 3 : ℝ) * ((C / d) * (((L : ℝ) ^ α) ^ p * ((2 + α) ^ 2 / d ^ 2) ^ p) *
                ((2 + α) / (α * d)) ^ k * (k.factorial : ℝ)) := by field_simp [hd.ne']
          _ = _ := by rw [hp_eq]
  -- Combine into the complex remainder estimate (`1 + 1/4 + 1/3 = 19/12`).
  have hmaj_sum : Summable (fun j => S j + T j + U j) := (hS_sum.add hT_sum).add hU_sum
  have ha_sum : Summable a := Summable.of_nonneg_of_le (fun _ => by dsimp [a]; positivity) hpoint hmaj_sum
  have ha_le : (∑' j, a j) ≤ (19 / 12 : ℝ) * H_k := by
    have h1 := ha_sum.tsum_le_tsum hpoint hmaj_sum
    rw [(hS_sum.add hT_sum).tsum_add hU_sum, hS_sum.tsum_add hT_sum] at h1
    linarith
  have hHk_to_gamma : (19 / 12 : ℝ) * H_k ≤ K_r * H_r ^ p * Real.Gamma (α * (p : ℝ) + 1) := by
    have hbase_ge1 : (1 : ℝ) ≤ (2 + α) / (α * d) := by
      rw [one_le_div (mul_pos hα hd)]
      have hαd : α * d ≤ α := mul_le_of_le_one_right hα.le hd1
      linarith
    have hk_pow : ((2 + α) / (α * d)) ^ k ≤
        ((2 + α) / (α * d)) * (((2 + α) / (α * d)) ^ α) ^ p := by
      have h1 : ((2 + α) / (α * d)) ^ k ≤ ((2 + α) / (α * d)) ^ (α * (p : ℝ) + 1) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hbase_ge1 hk_lt.le
      refine h1.trans_eq ?_
      rw [Real.rpow_add (by positivity), Real.rpow_one, Real.rpow_mul (by positivity),
        Real.rpow_natCast, mul_comm]
    have hk_gamma : (k.factorial : ℝ) ≤ (Real.exp α) ^ p * Real.Gamma (α * (p : ℝ) + 1) := by
      have h := ceil_factorial_le_exp_mul_gamma (show 0 ≤ α * (p : ℝ) by positivity)
      have hexp : Real.exp (α * (p : ℝ)) = (Real.exp α) ^ p := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      simpa only [k, hexp] using h
    have hprod_le : ((2 + α) / (α * d)) ^ k * (k.factorial : ℝ) ≤
        (((2 + α) / (α * d)) * (((2 + α) / (α * d)) ^ α) ^ p) *
          ((Real.exp α) ^ p * Real.Gamma (α * (p : ℝ) + 1)) :=
      mul_le_mul hk_pow hk_gamma (by positivity) (by positivity)
    dsimp only [H_k, K_r, H_r]
    have hstep1 :
        (19 / 12 : ℝ) * ((C / d) * ((2 + α) ^ 2 * (L : ℝ) ^ α / d ^ 2) ^ p *
            ((2 + α) / (α * d)) ^ k * (k.factorial : ℝ)) ≤
        ((19 / 12 : ℝ) * ((C / d) * ((2 + α) ^ 2 * (L : ℝ) ^ α / d ^ 2) ^ p)) *
            ((((2 + α) / (α * d)) * (((2 + α) / (α * d)) ^ α) ^ p) *
              ((Real.exp α) ^ p * Real.Gamma (α * (p : ℝ) + 1))) := by
      rw [show (19 / 12 : ℝ) * ((C / d) * ((2 + α) ^ 2 * (L : ℝ) ^ α / d ^ 2) ^ p *
            ((2 + α) / (α * d)) ^ k * (k.factorial : ℝ)) =
          ((19 / 12 : ℝ) * ((C / d) * ((2 + α) ^ 2 * (L : ℝ) ^ α / d ^ 2) ^ p)) *
            (((2 + α) / (α * d)) ^ k * (k.factorial : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_left hprod_le (by positivity)
    refine hstep1.trans_eq ?_
    rw [mul_pow, mul_pow]
    have h1912 : (19 / 12 : ℝ) * (C / d) = 19 * C / (12 * d) := by field_simp [hd.ne']
    calc
      ((19 / 12 : ℝ) * ((C / d) * ((2 + α) ^ 2 * (L : ℝ) ^ α / d ^ 2) ^ p)) *
          ((((2 + α) / (α * d)) * (((2 + α) / (α * d)) ^ α) ^ p) *
            ((Real.exp α) ^ p * Real.Gamma (α * (p : ℝ) + 1)))
          = ((19 / 12 : ℝ) * (C / d)) * ((2 + α) / (α * d)) *
              (((2 + α) ^ 2 * (L : ℝ) ^ α / d ^ 2) ^ p * (((2 + α) / (α * d)) ^ α) ^ p *
                (Real.exp α) ^ p) * Real.Gamma (α * (p : ℝ) + 1) := by ring
      _ = _ := by rw [h1912]
  -- Apply the complex remainder identity.
  have hs := fractional_sampled_summable α P n hR hn (hu.trans_lt hrR) hsample
  have hprof_sum (s : ℕ) : Summable (fun j => fractionalProfileTerm P s j u) := by
    have hreal := (polynomial_fractional_family_profile_bound
      P s L hα hC hR hr hL hαL hdegree hsample hσ).1
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) hreal)
    simp only [fractionalProfileTerm, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    gcongr
  rw [fractional_remainder_identity α P n p u hs.of_norm hprof_sum]
  have hdiv_sum : Summable (fun j : ℕ => a j / (n : ℝ) ^ (α * (p : ℝ))) :=
    ha_sum.div_const _
  have hnorm_le (j : ℕ) :
      ‖(((P (j + 1)).eval ((n : ℝ) ^ (-α)) -
        ∑ s ∈ Finset.range p, (P (j + 1)).coeff s * ((n : ℝ) ^ (-α)) ^ s : ℝ) : ℂ) * u ^ (j + 1)‖ ≤
      a j / (n : ℝ) ^ (α * (p : ℝ)) := by
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, a]
    rw [mul_assoc, mul_div_cancel_left₀ _ hnp_pos.ne']
    gcongr
  have hnorm_sum : Summable (fun j : ℕ =>
      ‖(((P (j + 1)).eval ((n : ℝ) ^ (-α)) -
        ∑ s ∈ Finset.range p, (P (j + 1)).coeff s * ((n : ℝ) ^ (-α)) ^ s : ℝ) : ℂ) * u ^ (j + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_le hdiv_sum
  calc
    ‖∑' j : ℕ, (((P (j + 1)).eval ((n : ℝ) ^ (-α)) -
          ∑ s ∈ Finset.range p, (P (j + 1)).coeff s * ((n : ℝ) ^ (-α)) ^ s : ℝ) : ℂ) * u ^ (j + 1)‖
        ≤ ∑' j : ℕ, ‖(((P (j + 1)).eval ((n : ℝ) ^ (-α)) -
          ∑ s ∈ Finset.range p, (P (j + 1)).coeff s * ((n : ℝ) ^ (-α)) ^ s : ℝ) : ℂ) * u ^ (j + 1)‖ :=
      norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' j : ℕ, a j / (n : ℝ) ^ (α * (p : ℝ)) :=
      hnorm_sum.tsum_le_tsum hnorm_le hdiv_sum
    _ = (∑' j : ℕ, a j) / (n : ℝ) ^ (α * (p : ℝ)) := tsum_div_const
    _ ≤ ((19 / 12 : ℝ) * H_k) / (n : ℝ) ^ (α * (p : ℝ)) :=
      div_le_div_of_nonneg_right ha_le hnp_pos.le
    _ ≤ (K_r * H_r ^ p * Real.Gamma (α * (p : ℝ) + 1)) / (n : ℝ) ^ (α * (p : ℝ)) :=
      div_le_div_of_nonneg_right hHk_to_gamma hnp_pos.le

/-- **Main Theorem (Closure of Open Question 6.1 — Full Gevrey-`α` Expansion for ALL `α > 0`):**
for any `α > 0`, `C > 0`, `R > 0`, and polynomial family `P : ℕ → Polynomial ℝ` satisfying
`(P m).natDegree ≤ m` and `|(P m).eval (k^(-α))| ≤ C * (1 / R)^m` (`m, k ≥ 1`):
1. Every coefficient profile `A_s` (`fractionalCoefficientProfile P s`) is holomorphic on the
   full open disk `{u : ℂ | ‖u‖ < R}`;
2. For every subradius `0 ≤ r < R`, there exist explicit `K_r, H_r > 0` (matching `B_prof`
   identically with prefactor `19 / 12` via V. A. Markov's 1892 sharp interior bound) such that
   for all `n, p ≥ 1` and all `u : ℂ` with `‖u‖ ≤ r`,
   `‖q_n(u) - ∑_{s < p} A_s(u) * n^(-α * s)‖ ≤ K_r * H_r^p * Real.Gamma (α * p + 1) / n^(α * p)`. -/
theorem polynomial_fractional_gevrey_expansion
    (P : ℕ → Polynomial ℝ) {α C R : ℝ}
    (hα : 0 < α) (hC : 0 < C) (hR : 0 < R)
    (hdegree : ∀ m, 0 < m → (P m).natDegree ≤ m)
    (hsample : ∀ m, 0 < m → ∀ k : ℕ, 0 < k →
      |(P m).eval ((k : ℝ) ^ (-α))| ≤ C * (1 / R) ^ m) :
    (∀ s : ℕ, DifferentiableOn ℂ (fractionalCoefficientProfile P s) {u : ℂ | ‖u‖ < R}) ∧
    ∀ r : ℝ, 0 ≤ r → r < R → ∃ K_r H_r : ℝ, 0 < K_r ∧ 0 < H_r ∧
      ∀ n p : ℕ, 0 < n → 0 < p → ∀ u : ℂ, ‖u‖ ≤ r →
        ‖fractionalSampledFunction α P n u - fractionalProfileExpansion α P n p u‖ ≤
          K_r * H_r ^ p * Real.Gamma (α * (p : ℝ) + 1) / (n : ℝ) ^ (α * (p : ℝ)) := by
  refine ⟨polynomial_fractional_profiles_holomorphic P hα hC hR hdegree hsample, ?_⟩
  intro r hr hrR
  obtain ⟨L, hL, hαL, hσ⟩ := exists_fractional_gevrey_parameter hα hR hr hrR
  let σ : ℝ := (r / R) * Real.exp (2 * Real.sqrt (2 * α / (L : ℝ)))
  let d : ℝ := 1 - σ
  have hd : 0 < d := sub_pos.mpr hσ
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  let K_r : ℝ := (19 * C / (12 * d)) * ((2 + α) / (α * d))
  let H_r : ℝ := ((2 + α) ^ 2 * (L : ℝ) ^ α / d ^ 2) *
    (((2 + α) / (α * d)) ^ α) * Real.exp α
  refine ⟨K_r, H_r, by dsimp [K_r]; positivity, by dsimp [H_r]; positivity, ?_⟩
  intro n p hn hp u hu
  exact polynomial_fractional_gevrey_expansion_of_param P L hα hC hR hr hrR hL hαL
    hdegree hsample hσ hn hp hu

end FractionalRemainderTheorem

end Mathematics212
