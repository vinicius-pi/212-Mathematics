import Mathematics212.GevreyMomentFactorial
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Exact Gevrey-α Sharpness Witness for All `α > 0`

Constructs the explicit polynomial family
`gevreySharpnessPoly α R m = C (R⁻¹ ^ m) * ∏_{j = 1}^m (1 - C (j^α) * X)`
and proves that Gevrey-`α` growth is **exact** on `{k^(-α)}` for every `α > 0` and
every subradius `0 < r < R`:
1. `gevreySharpnessPoly_natDegree_le`: `natDegree ≤ m`;
2. `gevreySharpnessPoly_eval_le`: `|P_m(k^(-α))| ≤ R⁻¹ ^ m` for every `k ≥ 1`;
3. `gevreySharpnessPoly_coeff_sign`: sign definiteness `0 ≤ (-1)^s * [X^s] P_m`;
4. `gevreySharpnessPoly_coeff_self`: `(-1)^s * [X^s] P_s = R⁻¹ ^ s * (s!)^α`;
5. `gevreySharpnessPoly_real_lower_bound` and `gevreySharpnessPoly_complex_lower_bound`:
   for `0 < r < R` and `s ≥ 1`, the coefficient profile at `u = r` obeys
   `(r / R)^s * (s!)^α ≤ ‖∑' m, ([X^s] P_{m+1}) * r^(m+1)‖`.
-/

noncomputable section

namespace Mathematics212

open Polynomial Real

/-- Unscaled annihilator `∏_{j=1}^m (1 - j^α * X)` vanishing on `{1^(-α), …, m^(-α)}`. -/
def fractionalAnnihilator (α : ℝ) (m : ℕ) : Polynomial ℝ :=
  ∏ j ∈ Finset.Icc 1 m, (1 - C ((j : ℝ) ^ α) * X)

/-- Explicit Gevrey-`α` sharpness polynomial family of degree `≤ m` on `{k^(-α)}`. -/
def gevreySharpnessPoly (α R : ℝ) (m : ℕ) : Polynomial ℝ :=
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

end Mathematics212
