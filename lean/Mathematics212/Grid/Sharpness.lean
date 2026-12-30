import Mathematics212.Gevrey.Moments
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic

/-!
# Discrete-Grid Derivative Sharpness and Exact Gevrey-α Lower Bounds

Consolidates all explicit sharpness witnesses for discrete-grid polynomial sampling:
1. **Reciprocal grid `{1 / n}` cubic derivative witness** (`reciprocalAnnihilator`,
   `shiftedChebyshevFactor`, `reciprocalSharpnessWitness`):
   `deg P_{m,m} ≤ 2m`, `|P_{m,m}(1/n)| ≤ 1` for all `n ≥ 1`, yet
   `|P_{m,m}'(0)| = 2 m^3 + m(m + 1) / 2 ≥ 2 m^3 > m^2`.
2. **Square-root grid `{1 / √n}` derivative witness** (`sqrtSharpnessWitness`):
   `deg P_{m,m}^{(1/2)} ≤ 2m`, `|P_{m,m}^{(1/2)}(1/√n)| ≤ 1` for all `n ≥ 1`, yet
   `|(P_{m,m}^{(1/2)})'(0)| = 2 m^(5/2) + ∑_{j=1}^m √j ≥ 2 m^(5/2) > m^2`.
3. **Exact Gevrey-`α` sharpness witness for all `α > 0`** (`fractionalAnnihilator`,
   `gevreySharpnessPoly`):
   `deg P_m ≤ m`, `|P_m(k^(-α))| ≤ R⁻¹ ^ m` for all `k ≥ 1`, yet for every
   `0 < r < R` and `s ≥ 1`, `(r / R)^s * (s!)^α ≤ ‖∑' m, ([X^s] P_{m+1}) * r^(m+1)‖`.
-/

namespace Mathematics212

section ReciprocalWitness

open Polynomial Finset

/-- The reciprocal-grid annihilator polynomial `∏_{j=1}^k (1 - j*X)`. -/
noncomputable def reciprocalAnnihilator (k : ℕ) : Polynomial ℝ :=
  ∏ j ∈ Finset.Icc 1 k, (1 - Polynomial.C (j : ℝ) * Polynomial.X)

/-- The shifted Chebyshev extremal factor `T_ℓ(1 - 2*k*X)` on `[0, 1/k]`. -/
noncomputable def shiftedChebyshevFactor (k l : ℕ) : Polynomial ℝ :=
  (Polynomial.Chebyshev.T ℝ (l : ℤ)).comp (1 - Polynomial.C (2 * (k : ℝ)) * Polynomial.X)

/-- The composite witness `P_{k,ℓ}(t) = (∏_{j=1}^k (1 - j*t)) * T_ℓ(1 - 2*k*t)`. -/
noncomputable def reciprocalSharpnessWitness (k l : ℕ) : Polynomial ℝ :=
  reciprocalAnnihilator k * shiftedChebyshevFactor k l

theorem reciprocalAnnihilator_natDegree_le (k : ℕ) :
    (reciprocalAnnihilator k).natDegree ≤ k := by
  unfold reciprocalAnnihilator
  calc
    (∏ j ∈ Finset.Icc 1 k, (1 - Polynomial.C (j : ℝ) * Polynomial.X)).natDegree
        ≤ ∑ j ∈ Finset.Icc 1 k, (1 - Polynomial.C (j : ℝ) * Polynomial.X).natDegree :=
      Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _j ∈ Finset.Icc 1 k, 1 := by
      apply Finset.sum_le_sum
      intro j _
      calc
        (1 - Polynomial.C (j : ℝ) * Polynomial.X).natDegree
            ≤ max (1 : Polynomial ℝ).natDegree (Polynomial.C (j : ℝ) * Polynomial.X).natDegree :=
          Polynomial.natDegree_sub_le _ _
        _ ≤ 1 := by
          simp only [Polynomial.natDegree_one, max_le_iff, zero_le, true_and]
          exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    _ = k := by simp

theorem shiftedChebyshevFactor_natDegree_le (k l : ℕ) :
    (shiftedChebyshevFactor k l).natDegree ≤ l := by
  unfold shiftedChebyshevFactor
  calc
    ((Polynomial.Chebyshev.T ℝ (l : ℤ)).comp
        (1 - Polynomial.C (2 * (k : ℝ)) * Polynomial.X)).natDegree
        ≤ (Polynomial.Chebyshev.T ℝ (l : ℤ)).natDegree *
            (1 - Polynomial.C (2 * (k : ℝ)) * Polynomial.X).natDegree :=
      Polynomial.natDegree_comp_le
    _ ≤ l * 1 := by
      apply Nat.mul_le_mul
      · rw [Polynomial.Chebyshev.natDegree_T]
        exact Int.natAbs_natCast l |>.le
      · calc
          (1 - Polynomial.C (2 * (k : ℝ)) * Polynomial.X).natDegree
              ≤ max (1 : Polynomial ℝ).natDegree
                  (Polynomial.C (2 * (k : ℝ)) * Polynomial.X).natDegree :=
            Polynomial.natDegree_sub_le _ _
          _ ≤ 1 := by
            simp only [Polynomial.natDegree_one, max_le_iff, zero_le, true_and]
            exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    _ = l := Nat.mul_one l

theorem reciprocalSharpnessWitness_natDegree_le (k l : ℕ) :
    (reciprocalSharpnessWitness k l).natDegree ≤ k + l := by
  unfold reciprocalSharpnessWitness
  exact (Polynomial.natDegree_mul_le).trans
    (Nat.add_le_add (reciprocalAnnihilator_natDegree_le k)
      (shiftedChebyshevFactor_natDegree_le k l))

theorem reciprocalAnnihilator_eval (k : ℕ) (t : ℝ) :
    (reciprocalAnnihilator k).eval t = ∏ j ∈ Finset.Icc 1 k, (1 - (j : ℝ) * t) := by
  unfold reciprocalAnnihilator
  simp [Polynomial.eval_prod]

theorem reciprocalAnnihilator_eval_zero (k : ℕ) :
    (reciprocalAnnihilator k).eval 0 = 1 := by
  simp [reciprocalAnnihilator_eval]

theorem shiftedChebyshevFactor_eval_zero (k l : ℕ) :
    (shiftedChebyshevFactor k l).eval 0 = 1 := by
  unfold shiftedChebyshevFactor
  simp [Polynomial.eval_comp, Polynomial.Chebyshev.T_eval_one]

theorem reciprocalAnnihilator_eval_reciprocal_zero_of_le
    {k n : ℕ} (hn1 : 1 ≤ n) (hnk : n ≤ k) :
    (reciprocalAnnihilator k).eval (1 / (n : ℝ)) = 0 := by
  rw [reciprocalAnnihilator_eval]
  apply Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hn1, hnk⟩)
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp
  ring

private theorem finset_prod_abs_le_one {s : Finset ℕ} {g : ℕ → ℝ}
    (hg : ∀ j ∈ s, |g j| ≤ 1) : ∏ j ∈ s, |g j| ≤ 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha1 : |g a| ≤ 1 := hg a (Finset.mem_insert_self a s)
      have hs1 : ∏ j ∈ s, |g j| ≤ 1 := ih (fun j hj => hg j (Finset.mem_insert_of_mem hj))
      have hs0 : 0 ≤ ∏ j ∈ s, |g j| := Finset.prod_nonneg (fun _ _ => abs_nonneg _)
      calc
        |g a| * ∏ j ∈ s, |g j| ≤ 1 * ∏ j ∈ s, |g j| := mul_le_mul_of_nonneg_right ha1 hs0
        _ ≤ 1 := by linarith

theorem reciprocalAnnihilator_eval_reciprocal_abs_le_one
    (k n : ℕ) (hn : 1 ≤ n) :
    |(reciprocalAnnihilator k).eval (1 / (n : ℝ))| ≤ 1 := by
  by_cases hnk : n ≤ k
  · rw [reciprocalAnnihilator_eval_reciprocal_zero_of_le hn hnk, abs_zero]
    exact zero_le_one
  · have hkn : k < n := Nat.lt_of_not_ge hnk
    rw [reciprocalAnnihilator_eval, Finset.abs_prod]
    apply finset_prod_abs_le_one
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
    have hjn : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hjk.trans hkn.le)
    have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := by positivity
    have hdiv_nonneg : 0 ≤ (j : ℝ) / (n : ℝ) := div_nonneg hj0 hn0.le
    have hdiv_le : (j : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn0).2 hjn
    have hfactor : 1 - (j : ℝ) * (1 / (n : ℝ)) = 1 - (j : ℝ) / (n : ℝ) := by ring
    rw [hfactor, abs_of_nonneg (by linarith)]
    linarith

theorem chebyshev_eval_abs_le_one (l : ℕ) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    |(Polynomial.Chebyshev.T ℝ (l : ℤ)).eval y| ≤ 1 := by
  have hcos : Real.cos (Real.arccos y) = y := Real.cos_arccos hy.1 hy.2
  rw [← hcos, Polynomial.Chebyshev.T_real_cos]
  exact Real.abs_cos_le_one _

theorem shiftedChebyshev_mem_Icc {k n : ℕ} (hk : k < n) :
    (1 - 2 * (k : ℝ) * (1 / (n : ℝ))) ∈ Set.Icc (-1 : ℝ) 1 := by
  have hnpos : 0 < n := lt_of_le_of_lt (Nat.zero_le k) hk
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk.le
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
  constructor
  · have : 2 * (k : ℝ) / (n : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hn0]
      linarith
    linarith [show 2 * (k : ℝ) * (1 / (n : ℝ)) = 2 * (k : ℝ) / (n : ℝ) by ring]
  · have : 0 ≤ 2 * (k : ℝ) * (1 / (n : ℝ)) := by positivity
    linarith

theorem reciprocalSharpnessWitness_eval_reciprocal_abs_le_one
    (k l n : ℕ) (hn : 1 ≤ n) :
    |(reciprocalSharpnessWitness k l).eval (1 / (n : ℝ))| ≤ 1 := by
  unfold reciprocalSharpnessWitness
  rw [Polynomial.eval_mul, abs_mul]
  by_cases hnk : n ≤ k
  · rw [reciprocalAnnihilator_eval_reciprocal_zero_of_le hn hnk, abs_zero, zero_mul]
    exact zero_le_one
  · have hkn : k < n := Nat.lt_of_not_ge hnk
    have h1 := reciprocalAnnihilator_eval_reciprocal_abs_le_one k n hn
    have hcheb :
        |(shiftedChebyshevFactor k l).eval (1 / (n : ℝ))| ≤ 1 := by
      unfold shiftedChebyshevFactor
      rw [Polynomial.eval_comp]
      have hev :
          (1 - Polynomial.C (2 * (k : ℝ)) * Polynomial.X).eval (1 / (n : ℝ)) =
            1 - 2 * (k : ℝ) * (1 / (n : ℝ)) := by
        simp
      rw [hev]
      exact chebyshev_eval_abs_le_one l (shiftedChebyshev_mem_Icc hkn)
    simpa only [one_mul] using mul_le_mul h1 hcheb (abs_nonneg _) zero_le_one

private theorem eval_derivative_prod_at_zero {ι : Type*} (s : Finset ι)
    (g : ι → Polynomial ℝ) (hg0 : ∀ i ∈ s, (g i).eval 0 = 1) :
    (Polynomial.derivative (∏ i ∈ s, g i)).eval 0 =
      ∑ i ∈ s, (Polynomial.derivative (g i)).eval 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Polynomial.derivative_mul,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul]
      have hprod : (∏ i ∈ s, g i).eval 0 = 1 := by
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_one fun i hi => hg0 i (Finset.mem_insert_of_mem hi)
      have ha0 : (g a).eval 0 = 1 := hg0 a (Finset.mem_insert_self a s)
      rw [hprod, ha0, ih (fun i hi => hg0 i (Finset.mem_insert_of_mem hi))]
      ring

private theorem sum_Icc_cast_eq (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 k, (j : ℝ) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      push_cast
      ring

theorem reciprocalAnnihilator_derivative_eval_zero (k : ℕ) :
    (Polynomial.derivative (reciprocalAnnihilator k)).eval 0 =
      -((k : ℝ) * ((k : ℝ) + 1) / 2) := by
  unfold reciprocalAnnihilator
  rw [eval_derivative_prod_at_zero]
  · have hterm : ∀ j ∈ Finset.Icc 1 k,
        (Polynomial.derivative (1 - Polynomial.C (j : ℝ) * Polynomial.X)).eval 0 = -(j : ℝ) := by
      intro j _
      simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, sum_Icc_cast_eq]
  · intro j _
    simp

theorem shiftedChebyshevFactor_derivative_eval_zero (k l : ℕ) :
    (Polynomial.derivative (shiftedChebyshevFactor k l)).eval 0 =
      -(2 * (k : ℝ) * (l : ℝ) ^ 2) := by
  unfold shiftedChebyshevFactor
  rw [Polynomial.derivative_comp]
  have hlin : Polynomial.derivative (1 - Polynomial.C (2 * (k : ℝ)) * Polynomial.X) =
      -Polynomial.C (2 * (k : ℝ)) := by
    simp
  rw [Polynomial.eval_mul, hlin]
  have hev : (1 - Polynomial.C (2 * (k : ℝ)) * Polynomial.X).eval 0 = 1 := by simp
  rw [Polynomial.eval_comp, hev, Polynomial.Chebyshev.derivative_T_eval_one]
  simp

theorem reciprocalSharpnessWitness_derivative_eval_zero (k l : ℕ) :
    (Polynomial.derivative (reciprocalSharpnessWitness k l)).eval 0 =
      -((k : ℝ) * ((k : ℝ) + 1) / 2 + 2 * (k : ℝ) * (l : ℝ) ^ 2) := by
  unfold reciprocalSharpnessWitness
  rw [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
    reciprocalAnnihilator_eval_zero, shiftedChebyshevFactor_eval_zero,
    reciprocalAnnihilator_derivative_eval_zero, shiftedChebyshevFactor_derivative_eval_zero]
  ring

theorem reciprocalSharpnessWitness_derivative_abs_at_zero (k l : ℕ) :
    |(Polynomial.derivative (reciprocalSharpnessWitness k l)).eval 0| =
      (k : ℝ) * ((k : ℝ) + 1) / 2 + 2 * (k : ℝ) * (l : ℝ) ^ 2 := by
  rw [reciprocalSharpnessWitness_derivative_eval_zero, abs_neg, abs_of_nonneg (by positivity)]

/-- For `k = ℓ = m ≥ 1`, `|P_{m,m}'(0)| = 2m^3 + m(m+1)/2 ≥ 2m^3 > m^2`,
witnessing cubic derivative growth on the reciprocal lattice against quadratic Markov scaling. -/
theorem reciprocalSharpnessWitness_cubic_lower_bound (m : ℕ) (hm : 1 ≤ m) :
    (m : ℝ) ^ 2 < |(Polynomial.derivative (reciprocalSharpnessWitness m m)).eval 0| ∧
      2 * (m : ℝ) ^ 3 ≤ |(Polynomial.derivative (reciprocalSharpnessWitness m m)).eval 0| := by
  rw [reciprocalSharpnessWitness_derivative_abs_at_zero]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hcubic : 2 * (m : ℝ) ^ 3 ≤ (m : ℝ) * ((m : ℝ) + 1) / 2 + 2 * (m : ℝ) * (m : ℝ) ^ 2 := by
    have h1 : (m : ℝ) * ((m : ℝ) + 1) / 2 ≥ 0 := by positivity
    nlinarith
  have hsq : (m : ℝ) ^ 2 < 2 * (m : ℝ) ^ 3 := by
    nlinarith [sq_nonneg ((m : ℝ) - 1)]
  exact ⟨lt_of_lt_of_le hsq hcubic, hcubic⟩

end ReciprocalWitness

section SqrtWitness

open Polynomial

/-- Explicit sharpness witness for the fractional `1/√n` grid:
`sqrtSharpnessWitness k ℓ (t) = (∏_{j=1}^k (1 - √j * t)) * T_ℓ(1 - 2 √k * t)`. -/
noncomputable def sqrtSharpnessWitness (k ℓ : ℕ) : Polynomial ℝ :=
  (∏ j ∈ Finset.Icc 1 k, (1 - C (Real.sqrt j) * X)) *
    (Chebyshev.T ℝ ℓ).comp (1 - C (2 * Real.sqrt k) * X)

theorem sqrtSharpnessWitness_natDegree_le (k ℓ : ℕ) :
    (sqrtSharpnessWitness k ℓ).natDegree ≤ k + ℓ := by
  unfold sqrtSharpnessWitness
  have hlin_deg : ∀ c : ℝ, (1 - C c * X).natDegree ≤ 1 := by
    intro c
    calc
      (1 - C c * X).natDegree ≤ max (1 : ℝ[X]).natDegree (C c * X).natDegree :=
        natDegree_sub_le _ _
      _ ≤ max 0 ((C c).natDegree + X.natDegree) := by
        gcongr
        · simp
        · exact natDegree_mul_le
      _ ≤ 1 := by simp
  have hprod_deg : (∏ j ∈ Finset.Icc 1 k, (1 - C (Real.sqrt j) * X)).natDegree ≤ k := by
    calc
      (∏ j ∈ Finset.Icc 1 k, (1 - C (Real.sqrt j) * X)).natDegree
          ≤ ∑ j ∈ Finset.Icc 1 k, (1 - C (Real.sqrt j) * X).natDegree :=
        natDegree_prod_le _ _
      _ ≤ ∑ _j ∈ Finset.Icc 1 k, (1 : ℕ) := by
        refine Finset.sum_le_sum fun j _ => hlin_deg (Real.sqrt j)
      _ = k := by simp
  have hT_deg : (Chebyshev.T ℝ ℓ).natDegree ≤ ℓ :=
    natDegree_le_of_degree_le (by simp [Chebyshev.degree_T])
  have hcomp_deg : ((Chebyshev.T ℝ ℓ).comp (1 - C (2 * Real.sqrt k) * X)).natDegree ≤ ℓ := by
    calc
      ((Chebyshev.T ℝ ℓ).comp (1 - C (2 * Real.sqrt k) * X)).natDegree
          ≤ (Chebyshev.T ℝ ℓ).natDegree * (1 - C (2 * Real.sqrt k) * X).natDegree :=
        natDegree_comp_le
      _ ≤ ℓ * 1 := mul_le_mul hT_deg (hlin_deg _) (Nat.zero_le _) (Nat.zero_le _)
      _ = ℓ := mul_one _
  calc
    ((∏ j ∈ Finset.Icc 1 k, (1 - C (Real.sqrt j) * X)) *
        (Chebyshev.T ℝ ℓ).comp (1 - C (2 * Real.sqrt k) * X)).natDegree
        ≤ (∏ j ∈ Finset.Icc 1 k, (1 - C (Real.sqrt j) * X)).natDegree +
          ((Chebyshev.T ℝ ℓ).comp (1 - C (2 * Real.sqrt k) * X)).natDegree :=
      natDegree_mul_le
    _ ≤ k + ℓ := add_le_add hprod_deg hcomp_deg

theorem sqrtSharpnessWitness_eval_inv_sqrt_abs_le_one
    (k ℓ n : ℕ) (hn : 1 ≤ n) :
    |(sqrtSharpnessWitness k ℓ).eval (1 / Real.sqrt n)| ≤ 1 := by
  unfold sqrtSharpnessWitness
  rw [eval_mul, eval_prod, eval_comp]
  by_cases hnk : n ≤ k
  · have hmem : n ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hn, hnk⟩
    have hfactor0 : (1 - C (Real.sqrt n) * X).eval (1 / Real.sqrt n) = 0 := by
      have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
      simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X, one_div]
      rw [mul_inv_cancel₀ hsq_pos.ne', sub_self]
    rw [Finset.prod_eq_zero hmem hfactor0, zero_mul, abs_zero]
    norm_num
  · have hnk_gt : k < n := lt_of_not_ge hnk
    have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    have hprod_le :
        |∏ j ∈ Finset.Icc 1 k, (1 - C (Real.sqrt j) * X).eval (1 / Real.sqrt n)| ≤ 1 := by
      rw [Finset.abs_prod]
      have hfactor_bound :
          ∀ j ∈ Finset.Icc 1 k,
            |(1 - C (Real.sqrt j) * X).eval (1 / Real.sqrt n)| ≤ 1 := by
        intro j hj
        have hj_le_k : j ≤ k := (Finset.mem_Icc.mp hj).2
        have hj_lt_n : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans hj_le_k hnk_gt.le)
        have hj_le_sq : Real.sqrt j ≤ Real.sqrt n := Real.sqrt_le_sqrt hj_lt_n
        have hratio_nonneg : 0 ≤ Real.sqrt j / Real.sqrt n := by positivity
        have hratio_le1 : Real.sqrt j / Real.sqrt n ≤ 1 :=
          (div_le_one hsq_pos).mpr hj_le_sq
        have hev : (1 - C (Real.sqrt j) * X).eval (1 / Real.sqrt n) =
            1 - Real.sqrt j / Real.sqrt n := by
          simp [eval_sub, eval_one, eval_mul, eval_C, eval_X, div_eq_mul_inv]
        rw [hev, abs_of_nonneg (by linarith)]
        linarith
      exact finset_prod_abs_le_one hfactor_bound
    have harg_le1 : |(1 - C (2 * Real.sqrt k) * X).eval (1 / Real.sqrt n)| ≤ 1 := by
      have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnk_gt.le
      have hsq_le : Real.sqrt k ≤ Real.sqrt n := Real.sqrt_le_sqrt hk_le_n
      have hr_nonneg : 0 ≤ Real.sqrt k / Real.sqrt n := by positivity
      have hr_le1 : Real.sqrt k / Real.sqrt n ≤ 1 := (div_le_one hsq_pos).mpr hsq_le
      have hev : (1 - C (2 * Real.sqrt k) * X).eval (1 / Real.sqrt n) =
          1 - 2 * (Real.sqrt k / Real.sqrt n) := by
        simp [eval_sub, eval_one, eval_mul, eval_C, eval_X]
        ring
      rw [hev, abs_le]
      constructor <;> linarith
    have hT_le : |((Chebyshev.T ℝ ℓ).eval ((1 - C (2 * Real.sqrt k) * X).eval (1 / Real.sqrt n)))| ≤ 1 :=
      Chebyshev.abs_eval_T_real_le_one (ℓ : ℤ) harg_le1
    rw [abs_mul]
    calc
      |∏ j ∈ Finset.Icc 1 k, (1 - C (Real.sqrt j) * X).eval (1 / Real.sqrt n)| *
          |(Chebyshev.T ℝ ℓ).eval ((1 - C (2 * Real.sqrt k) * X).eval (1 / Real.sqrt n))|
          ≤ 1 * 1 := mul_le_mul hprod_le hT_le (abs_nonneg _) (by norm_num)
      _ = 1 := one_mul 1

private lemma prod_one_sub_C_eval_zero (s : Finset ℕ) (f : ℕ → ℝ) :
    (∏ j ∈ s, (1 - C (f j) * X)).eval 0 = 1 := by
  simp [eval_prod]

private lemma prod_one_sub_C_derivative_eval_zero (s : Finset ℕ) (f : ℕ → ℝ) :
    (derivative (∏ j ∈ s, (1 - C (f j) * X))).eval 0 = -∑ j ∈ s, f j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, derivative_mul, eval_add, eval_mul, eval_mul,
        prod_one_sub_C_eval_zero, ih]
      have ha_ev : (1 - C (f a) * X).eval 0 = 1 := by simp
      have ha_der : (derivative (1 - C (f a) * X)).eval 0 = -f a := by
        simp [derivative_sub]
      rw [ha_ev, ha_der, Finset.sum_insert ha]
      ring

/-- Exact derivative at `0` and `2 m^(5/2)` sharpness lower bound for the `1/√n` grid. -/
theorem sqrtSharpnessWitness_derivative_at_zero (m : ℕ) (hm : 1 ≤ m) :
    |(derivative (sqrtSharpnessWitness m m)).eval 0| =
        2 * (m : ℝ) ^ ((5 : ℝ) / 2) + ∑ j ∈ Finset.Icc 1 m, Real.sqrt j ∧
      2 * (m : ℝ) ^ ((5 : ℝ) / 2) ≤ |(derivative (sqrtSharpnessWitness m m)).eval 0| ∧
      (m : ℝ) ^ 2 < |(derivative (sqrtSharpnessWitness m m)).eval 0| := by
  unfold sqrtSharpnessWitness
  let A : Polynomial ℝ := ∏ j ∈ Finset.Icc 1 m, (1 - C (Real.sqrt j) * X)
  let L : Polynomial ℝ := 1 - C (2 * Real.sqrt m) * X
  let B : Polynomial ℝ := (Chebyshev.T ℝ m).comp L
  have hA0 : A.eval 0 = 1 := prod_one_sub_C_eval_zero _ _
  have hAd0 : (derivative A).eval 0 = -∑ j ∈ Finset.Icc 1 m, Real.sqrt j :=
    prod_one_sub_C_derivative_eval_zero _ _
  have hL0 : L.eval 0 = 1 := by simp [L]
  have hLd0 : (derivative L).eval 0 = -(2 * Real.sqrt m) := by
    simp [L, derivative_sub]
  have hB0 : B.eval 0 = 1 := by
    simp [B, hL0, Chebyshev.T_eval_one]
  have hBd0 : (derivative B).eval 0 = -(2 * ((m : ℝ) ^ 2 * Real.sqrt m)) := by
    rw [show B = (Chebyshev.T ℝ m).comp L from rfl, derivative_comp, eval_mul, eval_comp, hL0, hLd0,
      Chebyshev.derivative_T_eval_one]
    push_cast
    ring
  have hderiv :
      (derivative (A * B)).eval 0 =
        -(2 * ((m : ℝ) ^ 2 * Real.sqrt m) + ∑ j ∈ Finset.Icc 1 m, Real.sqrt j) := by
    rw [derivative_mul, eval_add, eval_mul, eval_mul, hA0, hAd0, hB0, hBd0]
    ring
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hrpow_eq : (m : ℝ) ^ ((5 : ℝ) / 2) = (m : ℝ) ^ 2 * Real.sqrt m := by
    have hsplit : ((5 : ℝ) / 2) = (2 : ℝ) + (1 / 2 : ℝ) := by norm_num
    rw [hsplit, Real.rpow_add (by linarith), Real.rpow_two, Real.sqrt_eq_rpow]
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.Icc 1 m, Real.sqrt j :=
    Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have habs :
      |(derivative (A * B)).eval 0| =
        2 * (m : ℝ) ^ ((5 : ℝ) / 2) + ∑ j ∈ Finset.Icc 1 m, Real.sqrt j := by
    rw [hderiv, abs_neg, hrpow_eq, abs_of_nonneg (by positivity)]
  have hge_witness : 2 * (m : ℝ) ^ ((5 : ℝ) / 2) ≤ |(derivative (A * B)).eval 0| := by
    rw [habs]
    linarith
  have hsqrt_ge1 : 1 ≤ Real.sqrt m := by
    simpa using Real.sqrt_le_sqrt hm_ge1
  have hgt_sq : (m : ℝ) ^ 2 < |(derivative (A * B)).eval 0| := by
    have hm2_pos : 0 < (m : ℝ) ^ 2 := by positivity
    have h1 : (m : ℝ) ^ 2 < 2 * (m : ℝ) ^ 2 := by linarith
    have h2 : 2 * (m : ℝ) ^ 2 ≤ 2 * ((m : ℝ) ^ 2 * Real.sqrt m) := by nlinarith
    linarith [hge_witness, hrpow_eq]
  exact ⟨habs, hge_witness, hgt_sq⟩

end SqrtWitness

section GevreyWitness

open Polynomial Real

/-- Unscaled annihilator `∏_{j=1}^m (1 - j^α * X)` vanishing on `{1^(-α), …, m^(-α)}`. -/
noncomputable def fractionalAnnihilator (α : ℝ) (m : ℕ) : Polynomial ℝ :=
  ∏ j ∈ Finset.Icc 1 m, (1 - C ((j : ℝ) ^ α) * X)

/-- Explicit Gevrey-`α` sharpness polynomial family of degree `≤ m` on `{k^(-α)}`. -/
noncomputable def gevreySharpnessPoly (α R : ℝ) (m : ℕ) : Polynomial ℝ :=
  C (R⁻¹ ^ m) * fractionalAnnihilator α m

private lemma fractionalAnnihilator_zero (α : ℝ) :
    fractionalAnnihilator α 0 = 1 := by
  simp [fractionalAnnihilator]

private lemma fractionalAnnihilator_succ (α : ℝ) (m : ℕ) :
    fractionalAnnihilator α (m + 1) =
      (1 - C (((m + 1 : ℕ) : ℝ) ^ α) * X) * fractionalAnnihilator α m := by
  unfold fractionalAnnihilator
  have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
  rw [hIcc, Finset.prod_insert hnotmem]

lemma fractionalAnnihilator_natDegree_le (α : ℝ) (m : ℕ) :
    (fractionalAnnihilator α m).natDegree ≤ m := by
  induction m with
  | zero => simp [fractionalAnnihilator_zero]
  | succ m ih =>
    rw [fractionalAnnihilator_succ]
    refine le_trans Polynomial.natDegree_mul_le ?_
    have hlin : (1 - C (((m + 1 : ℕ) : ℝ) ^ α) * X : Polynomial ℝ).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    omega

/-- Degree bound: `(gevreySharpnessPoly α R m).natDegree ≤ m`. -/
theorem gevreySharpnessPoly_natDegree_le (α R : ℝ) (m : ℕ) :
    (gevreySharpnessPoly α R m).natDegree ≤ m := by
  unfold gevreySharpnessPoly
  exact le_trans (Polynomial.natDegree_C_mul_le _ _) (fractionalAnnihilator_natDegree_le α m)

/-- Uniform sample bound on `{k^(-α)}` (`k ≥ 1`): `|P_m(k^(-α))| ≤ R⁻¹ ^ m`. -/
theorem gevreySharpnessPoly_eval_le {α R : ℝ} (hα : 0 < α) (hR : 0 < R) (m : ℕ)
    {k : ℕ} (hk : 0 < k) :
    |(gevreySharpnessPoly α R m).eval ((k : ℝ) ^ (-α))| ≤ R⁻¹ ^ m := by
  unfold gevreySharpnessPoly fractionalAnnihilator
  rw [eval_mul, eval_C, eval_prod, abs_mul, abs_of_nonneg (by positivity : 0 ≤ R⁻¹ ^ m)]
  have hprod_le : |∏ j ∈ Finset.Icc 1 m, (1 - C ((j : ℝ) ^ α) * X).eval ((k : ℝ) ^ (-α))| ≤ 1 := by
    by_cases hkm : k ≤ m
    · have hkmem : k ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hk, hkm⟩
      have hzero : (1 - C ((k : ℝ) ^ α) * X).eval ((k : ℝ) ^ (-α)) = 0 := by
        simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
        have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
        rw [← Real.rpow_add hkpos, add_neg_cancel, Real.rpow_zero, sub_self]
      rw [Finset.prod_eq_zero hkmem hzero, abs_zero]
      exact zero_le_one
    · have hlt : m < k := Nat.lt_of_not_ge hkm
      have hfac_bounds : ∀ j ∈ Finset.Icc 1 m,
          0 ≤ (1 - C ((j : ℝ) ^ α) * X).eval ((k : ℝ) ^ (-α)) ∧
          (1 - C ((j : ℝ) ^ α) * X).eval ((k : ℝ) ^ (-α)) ≤ 1 := by
        intro j hj
        rcases Finset.mem_Icc.mp hj with ⟨hj1, hjm⟩
        simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
        have hjpos : (0 : ℝ) < j := by exact_mod_cast hj1
        have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
        have hjk : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast (hjm.trans hlt.le)
        have hprod_nonneg : 0 ≤ (j : ℝ) ^ α * (k : ℝ) ^ (-α) := by positivity
        have hprod_le_one : (j : ℝ) ^ α * (k : ℝ) ^ (-α) ≤ 1 := by
          have hjle : (j : ℝ) ^ α ≤ (k : ℝ) ^ α := Real.rpow_le_rpow hjpos.le hjk hα.le
          calc
            (j : ℝ) ^ α * (k : ℝ) ^ (-α)
                ≤ (k : ℝ) ^ α * (k : ℝ) ^ (-α) :=
              mul_le_mul_of_nonneg_right hjle (by positivity)
            _ = (k : ℝ) ^ (α + -α) := (Real.rpow_add hkpos α (-α)).symm
            _ = 1 := by rw [add_neg_cancel, Real.rpow_zero]
        exact ⟨by linarith, by linarith⟩
      rw [abs_of_nonneg (Finset.prod_nonneg fun j hj => (hfac_bounds j hj).1)]
      exact Finset.prod_le_one₀ (fun j hj => (hfac_bounds j hj).1) (fun j hj => (hfac_bounds j hj).2)
  calc
    R⁻¹ ^ m * |∏ j ∈ Finset.Icc 1 m, (1 - C ((j : ℝ) ^ α) * X).eval ((k : ℝ) ^ (-α))|
        ≤ R⁻¹ ^ m * 1 := mul_le_mul_of_nonneg_left hprod_le (by positivity)
    _ = R⁻¹ ^ m := mul_one _

private lemma fractionalAnnihilator_coeff_succ_zero (α : ℝ) (m : ℕ) :
    (fractionalAnnihilator α (m + 1)).coeff 0 = (fractionalAnnihilator α m).coeff 0 := by
  rw [fractionalAnnihilator_succ, sub_mul, one_mul, coeff_sub, mul_assoc, coeff_C_mul,
    coeff_X_mul_zero, mul_zero, sub_zero]

private lemma fractionalAnnihilator_coeff_succ_succ (α : ℝ) (m s : ℕ) :
    (fractionalAnnihilator α (m + 1)).coeff (s + 1) =
      (fractionalAnnihilator α m).coeff (s + 1) -
        (((m + 1 : ℕ) : ℝ) ^ α) * (fractionalAnnihilator α m).coeff s := by
  rw [fractionalAnnihilator_succ, sub_mul, one_mul, coeff_sub, mul_assoc, coeff_C_mul,
    coeff_X_mul]

private lemma fractionalAnnihilator_coeff_sign (α : ℝ) (m s : ℕ) :
    0 ≤ (-1 : ℝ) ^ s * (fractionalAnnihilator α m).coeff s := by
  induction m generalizing s with
  | zero =>
    rw [fractionalAnnihilator_zero]
    cases s with
    | zero => simp
    | succ s => simp [Polynomial.coeff_one]
  | succ m ih =>
    cases s with
    | zero =>
      rw [fractionalAnnihilator_coeff_succ_zero]
      exact ih 0
    | succ s =>
      rw [fractionalAnnihilator_coeff_succ_succ]
      have h1 := ih (s + 1)
      have h2 := ih s
      have hpow : (-1 : ℝ) ^ (s + 1) * ((((m + 1 : ℕ) : ℝ) ^ α) * (fractionalAnnihilator α m).coeff s) =
          -((((m + 1 : ℕ) : ℝ) ^ α) * ((-1 : ℝ) ^ s * (fractionalAnnihilator α m).coeff s)) := by
        rw [pow_succ]; ring
      rw [mul_sub, hpow, sub_neg_eq_add]
      have hnonneg : 0 ≤ (((m + 1 : ℕ) : ℝ) ^ α) := by positivity
      exact add_nonneg h1 (mul_nonneg hnonneg h2)

/-- Sign definiteness: `(-1)^s * [X^s] (gevreySharpnessPoly α R m) ≥ 0` for all `m, s`. -/
theorem gevreySharpnessPoly_coeff_sign (α : ℝ) {R : ℝ} (hR : 0 < R) (m s : ℕ) :
    0 ≤ (-1 : ℝ) ^ s * (gevreySharpnessPoly α R m).coeff s := by
  unfold gevreySharpnessPoly
  rw [coeff_C_mul]
  have h := fractionalAnnihilator_coeff_sign α m s
  have : (-1 : ℝ) ^ s * (R⁻¹ ^ m * (fractionalAnnihilator α m).coeff s) =
      R⁻¹ ^ m * ((-1 : ℝ) ^ s * (fractionalAnnihilator α m).coeff s) := by ring
  rw [this]
  exact mul_nonneg (by positivity) h

private lemma fractionalAnnihilator_coeff_self (α : ℝ) (s : ℕ) :
    (-1 : ℝ) ^ s * (fractionalAnnihilator α s).coeff s = ((s.factorial : ℝ) ^ α) := by
  induction s with
  | zero => simp [fractionalAnnihilator_zero]
  | succ s ih =>
    rw [fractionalAnnihilator_coeff_succ_succ]
    have hzero : (fractionalAnnihilator α s).coeff (s + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (Nat.lt_succ_of_le (fractionalAnnihilator_natDegree_le α s))
    rw [hzero, zero_sub]
    calc
      (-1 : ℝ) ^ (s + 1) * -((((s + 1 : ℕ) : ℝ) ^ α) * (fractionalAnnihilator α s).coeff s)
          = (((s + 1 : ℕ) : ℝ) ^ α) * ((-1 : ℝ) ^ s * (fractionalAnnihilator α s).coeff s) := by
        rw [pow_succ]; ring
      _ = (((s + 1 : ℕ) : ℝ) ^ α) * ((s.factorial : ℝ) ^ α) := by rw [ih]
      _ = ((((s + 1 : ℕ) : ℝ) * (s.factorial : ℝ)) ^ α) :=
        (Real.mul_rpow (by positivity) (by positivity)).symm
      _ = (((s + 1).factorial : ℝ) ^ α) := by
        rw [Nat.factorial_succ, Nat.cast_mul]

/-- Exact diagonal coefficient: `(-1)^s * [X^s] P_s = R⁻¹ ^ s * (s!)^α`. -/
theorem gevreySharpnessPoly_coeff_self (α R : ℝ) (s : ℕ) :
    (-1 : ℝ) ^ s * (gevreySharpnessPoly α R s).coeff s =
      R⁻¹ ^ s * ((s.factorial : ℝ) ^ α) := by
  unfold gevreySharpnessPoly
  rw [coeff_C_mul]
  calc
    (-1 : ℝ) ^ s * (R⁻¹ ^ s * (fractionalAnnihilator α s).coeff s)
        = R⁻¹ ^ s * ((-1 : ℝ) ^ s * (fractionalAnnihilator α s).coeff s) := by ring
    _ = R⁻¹ ^ s * ((s.factorial : ℝ) ^ α) := by rw [fractionalAnnihilator_coeff_self]

private lemma fractionalAnnihilator_coeff_le {α : ℝ} (hα : 0 < α) (m s : ℕ) :
    (-1 : ℝ) ^ s * (fractionalAnnihilator α m).coeff s ≤
      (m.choose s : ℝ) * ((m : ℝ) ^ α) ^ s := by
  induction m generalizing s with
  | zero =>
    rw [fractionalAnnihilator_zero]
    cases s with
    | zero => simp
    | succ s => simp [Polynomial.coeff_one]
  | succ m ih =>
    cases s with
    | zero =>
      rw [fractionalAnnihilator_coeff_succ_zero]
      simpa using ih 0
    | succ s =>
      rw [fractionalAnnihilator_coeff_succ_succ]
      have h1 := ih (s + 1)
      have h2 := ih s
      have hm_le : (m : ℝ) ^ α ≤ ((m + 1 : ℕ) : ℝ) ^ α :=
        Real.rpow_le_rpow (Nat.cast_nonneg m) (by exact_mod_cast Nat.le_succ m) hα.le
      have h1' : (-1 : ℝ) ^ (s + 1) * (fractionalAnnihilator α m).coeff (s + 1) ≤
          (m.choose (s + 1) : ℝ) * (((m + 1 : ℕ) : ℝ) ^ α) ^ (s + 1) :=
        h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm_le _) (by positivity))
      have h2' : (-1 : ℝ) ^ s * (fractionalAnnihilator α m).coeff s ≤
          (m.choose s : ℝ) * (((m + 1 : ℕ) : ℝ) ^ α) ^ s :=
        h2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm_le _) (by positivity))
      have hpow : (-1 : ℝ) ^ (s + 1) * ((((m + 1 : ℕ) : ℝ) ^ α) * (fractionalAnnihilator α m).coeff s) =
          -((((m + 1 : ℕ) : ℝ) ^ α) * ((-1 : ℝ) ^ s * (fractionalAnnihilator α m).coeff s)) := by
        rw [pow_succ]; ring
      rw [mul_sub, hpow, sub_neg_eq_add]
      calc
        (-1 : ℝ) ^ (s + 1) * (fractionalAnnihilator α m).coeff (s + 1) +
            (((m + 1 : ℕ) : ℝ) ^ α) * ((-1 : ℝ) ^ s * (fractionalAnnihilator α m).coeff s)
            ≤ (m.choose (s + 1) : ℝ) * (((m + 1 : ℕ) : ℝ) ^ α) ^ (s + 1) +
              (((m + 1 : ℕ) : ℝ) ^ α) * ((m.choose s : ℝ) * (((m + 1 : ℕ) : ℝ) ^ α) ^ s) :=
          add_le_add h1' (mul_le_mul_of_nonneg_left h2' (by positivity))
        _ = ((m.choose s + m.choose (s + 1) : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) ^ α) ^ (s + 1) := by
          rw [Nat.cast_add (m.choose s), pow_succ]; ring
        _ = ((m + 1).choose (s + 1) : ℝ) * (((m + 1 : ℕ) : ℝ) ^ α) ^ (s + 1) := by
          rw [Nat.choose_succ_succ]

private lemma choose_le_pow_nat (m s : ℕ) : m.choose s ≤ m ^ s := by
  have h1 : m.descFactorial s = s.factorial * m.choose s :=
    Nat.descFactorial_eq_factorial_mul_choose m s
  have h2 : m.descFactorial s ≤ m ^ s := Nat.descFactorial_le_pow m s
  have h3 : m.choose s ≤ s.factorial * m.choose s :=
    Nat.le_mul_of_pos_left _ (Nat.factorial_pos s)
  exact h3.trans (h1.symm.le.trans h2)

/-- Summability of the Gevrey-`α` sharpness coefficient profile on `0 ≤ r < R`. -/
theorem gevreySharpnessPoly_summable {α R r : ℝ}
    (hα : 0 < α) (hR : 0 < R) (hr : 0 ≤ r) (hrR : r < R) (s : ℕ) :
    Summable (fun m : ℕ =>
      (-1 : ℝ) ^ s * (gevreySharpnessPoly α R (m + 1)).coeff s * r ^ (m + 1)) := by
  let q : ℕ := Nat.ceil α
  have hαq : α ≤ (q : ℝ) := Nat.le_ceil α
  have hσ0 : 0 ≤ r / R := div_nonneg hr hR.le
  have hσ1 : r / R < 1 := (div_lt_one hR).2 hrR
  have hmaj := (geometric_power_moment (s + q * s) hσ0 hσ1).1
  refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) hmaj
  · exact mul_nonneg (gevreySharpnessPoly_coeff_sign α hR (m + 1) s) (pow_nonneg hr _)
  · unfold gevreySharpnessPoly
    rw [coeff_C_mul]
    have hcoeff := fractionalAnnihilator_coeff_le hα (m + 1) s
    have hchoose : ((m + 1).choose s : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ s := by
      exact_mod_cast choose_le_pow_nat (m + 1) s
    have hm1_ge : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hrpow_le : (((m + 1 : ℕ) : ℝ) ^ α) ^ s ≤ ((m + 1 : ℕ) : ℝ) ^ (q * s) := by
      calc
        (((m + 1 : ℕ) : ℝ) ^ α) ^ s
            ≤ (((m + 1 : ℕ) : ℝ) ^ (q : ℝ)) ^ s :=
          pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le hm1_ge hαq) s
        _ = (((m + 1 : ℕ) : ℝ) ^ q) ^ s := by rw [Real.rpow_natCast]
        _ = ((m + 1 : ℕ) : ℝ) ^ (q * s) := by rw [← pow_mul]
    have hterm : (-1 : ℝ) ^ s * (fractionalAnnihilator α (m + 1)).coeff s ≤
        ((m + 1 : ℕ) : ℝ) ^ (s + q * s) := by
      rw [pow_add]
      exact hcoeff.trans (mul_le_mul hchoose hrpow_le (by positivity) (by positivity))
    calc
      (-1 : ℝ) ^ s * (R⁻¹ ^ (m + 1) * (fractionalAnnihilator α (m + 1)).coeff s) * r ^ (m + 1)
          = ((-1 : ℝ) ^ s * (fractionalAnnihilator α (m + 1)).coeff s) * (r / R) ^ (m + 1) := by
        rw [div_eq_mul_inv, mul_pow]; ring
      _ ≤ ((m + 1 : ℕ) : ℝ) ^ (s + q * s) * (r / R) ^ (m + 1) :=
        mul_le_mul_of_nonneg_right hterm (by positivity)

/-- **Exact Real Gevrey-`α` Lower Bound:**
for all `α > 0`, `0 < r < R`, and `s ≥ 1`,
`(r / R)^s * (s!)^α ≤ ∑' m, (-1)^s * ([X^s] P_{m+1}) * r^(m+1)`. -/
theorem gevreySharpnessPoly_real_lower_bound {α R r : ℝ}
    (hα : 0 < α) (hR : 0 < R) (hr : 0 < r) (hrR : r < R) {s : ℕ} (hs : 1 ≤ s) :
    (r / R) ^ s * ((s.factorial : ℝ) ^ α) ≤
      ∑' m : ℕ, (-1 : ℝ) ^ s * (gevreySharpnessPoly α R (m + 1)).coeff s * r ^ (m + 1) := by
  have hsum := gevreySharpnessPoly_summable hα hR hr.le hrR s
  have hle := hsum.le_tsum (s - 1) (fun m _ =>
    mul_nonneg (gevreySharpnessPoly_coeff_sign α hR (m + 1) s) (pow_nonneg hr.le _))
  have hs1 : s - 1 + 1 = s := by omega
  rw [hs1, gevreySharpnessPoly_coeff_self] at hle
  refine le_trans ?_ hle
  rw [div_eq_mul_inv, mul_pow]
  exact le_of_eq (by ring)

/-- **Exact Complex Gevrey-`α` Lower Bound:**
for all `α > 0`, `0 < r < R`, and `s ≥ 1`,
`(r / R)^s * (s!)^α ≤ ‖∑' m, (([X^s] P_{m+1}) : ℂ) * (r : ℂ)^(m+1)‖`. -/
theorem gevreySharpnessPoly_complex_lower_bound {α R r : ℝ}
    (hα : 0 < α) (hR : 0 < R) (hr : 0 < r) (hrR : r < R) {s : ℕ} (hs : 1 ≤ s) :
    (r / R) ^ s * ((s.factorial : ℝ) ^ α) ≤
      ‖∑' m : ℕ, ((gevreySharpnessPoly α R (m + 1)).coeff s : ℂ) * (r : ℂ) ^ (m + 1)‖ := by
  have hsum_real := gevreySharpnessPoly_summable hα hR hr.le hrR s
  have hreal_nonneg : 0 ≤ ∑' m : ℕ,
      (-1 : ℝ) ^ s * (gevreySharpnessPoly α R (m + 1)).coeff s * r ^ (m + 1) :=
    tsum_nonneg fun m =>
      mul_nonneg (gevreySharpnessPoly_coeff_sign α hR (m + 1) s) (pow_nonneg hr.le _)
  have hcast :
      ((-1 : ℂ) ^ s) *
        (∑' m : ℕ, ((gevreySharpnessPoly α R (m + 1)).coeff s : ℂ) * (r : ℂ) ^ (m + 1)) =
      ((∑' m : ℕ, (-1 : ℝ) ^ s * (gevreySharpnessPoly α R (m + 1)).coeff s * r ^ (m + 1) : ℝ) : ℂ) := by
    rw [← tsum_mul_left, Complex.ofReal_tsum]
    refine tsum_congr fun m => ?_
    push_cast
    ring
  have hnorm_eq :
      ‖∑' m : ℕ, ((gevreySharpnessPoly α R (m + 1)).coeff s : ℂ) * (r : ℂ) ^ (m + 1)‖ =
      ∑' m : ℕ, (-1 : ℝ) ^ s * (gevreySharpnessPoly α R (m + 1)).coeff s * r ^ (m + 1) := by
    have h := congrArg norm hcast
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hreal_nonneg] at h
    exact h
  rw [hnorm_eq]
  exact gevreySharpnessPoly_real_lower_bound hα hR hr hrR hs

end GevreyWitness

end Mathematics212
