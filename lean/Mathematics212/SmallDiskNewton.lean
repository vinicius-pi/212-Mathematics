import Mathematics212.GradedNewtonAlgebra
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic

/-!
# Small-disk all-coordinate Gevrey-1 expansion via the reciprocal Newton basis

Using the forward-difference expansion in `GradedNewtonAlgebra` and the alternating-sign
`ℓ¹` coefficient bound on `reciprocalAnnihilator k` (bypassing Cauchy contour integrals),
we prove the elementary small-disk all-coordinate Gevrey-1 remainder bound:
for `C, R > 0`, `0 ≤ r`, `v = r / R`, `θ = 12 * v`, `y = θ * exp (1/2) < 1`,
`M = 3 * C / (1 - 2 * v)`, and polynomials `P_m` with `deg P_m ≤ m`, `P_m(1) = 0`,
and `|P_m(1/j)| ≤ C * R⁻¹ ^ m` for all `j ≥ 1`,
`‖(1 + ∑' m, P_{m+1}(1/n) u^{m+1}) - (1 + ∑_{s<p} (∑' m, [X^s] P_{m+1} u^{m+1}) n^{-s})‖`
`≤ (3 * M * y / (1 - y)) * (4 / n)^p * p!`,
together with the explicit numerical corollary `(C, R, r) = (9/20, 53/100, 1/40) ⟹ 75 * (4/n)^p * p!`.
-/

noncomputable section
namespace Mathematics212

open Polynomial Finset

/-! ### Forward-difference coefficient bound -/

/-- Forward-difference bound: if `|P(1/j)| ≤ C * R⁻¹^m` for all `j ≥ 1`, then
`|newtonFwdCoeff m k P| ≤ (C * 2^k / k!) * ((k + 1) / R)^m`. -/
theorem abs_newtonFwdCoeff_le {m k : ℕ} {P : Polynomial ℝ} {C R : ℝ}
    (_hC : 0 ≤ C) (_hR : 0 < R)
    (hsample : ∀ j : ℕ, 1 ≤ j → |P.eval (1 / (j : ℝ))| ≤ C * R⁻¹ ^ m) :
    |newtonFwdCoeff m k P| ≤
      (C * (2 : ℝ) ^ k / (k.factorial : ℝ)) * (((k + 1 : ℕ) : ℝ) / R) ^ m := by
  unfold newtonFwdCoeff
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k.factorial : ℝ)⁻¹)]
  have hsum :
      |∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) *
          ((1 + (j : ℝ)) ^ m * P.eval (1 / (1 + (j : ℝ))))| ≤
      (2 : ℝ) ^ k * (C * (((k + 1 : ℕ) : ℝ) / R) ^ m) := by
    calc
      |∑ j ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) *
            ((1 + (j : ℝ)) ^ m * P.eval (1 / (1 + (j : ℝ))))|
          ≤ ∑ j ∈ Finset.range (k + 1),
              |(-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) *
                ((1 + (j : ℝ)) ^ m * P.eval (1 / (1 + (j : ℝ))))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℝ) * (C * (((k + 1 : ℕ) : ℝ) / R) ^ m) := by
            apply Finset.sum_le_sum
            intro j hj
            have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
            have hj1 : 1 + (j : ℝ) = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
            have hle_base : 1 + (j : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
              rw [hj1]
              exact_mod_cast (show j + 1 ≤ k + 1 by omega)
            have hsamp := hsample (j + 1) (by omega)
            rw [← hj1] at hsamp
            simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (k.choose j)),
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + (j : ℝ))]
            have hmul : (1 + (j : ℝ)) ^ m * |P.eval (1 / (1 + (j : ℝ)))| ≤
                C * (((k + 1 : ℕ) : ℝ) / R) ^ m := by
              calc
                (1 + (j : ℝ)) ^ m * |P.eval (1 / (1 + (j : ℝ)))|
                    ≤ ((k + 1 : ℕ) : ℝ) ^ m * (C * R⁻¹ ^ m) := by
                      gcongr
                _ = C * (((k + 1 : ℕ) : ℝ) / R) ^ m := by
                      rw [div_eq_mul_inv, mul_pow]
                      ring
            exact mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (k.choose j))
      _ = (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ)) *
            (C * (((k + 1 : ℕ) : ℝ) / R) ^ m) := by
            rw [← Finset.sum_mul]
      _ = (2 : ℝ) ^ k * (C * (((k + 1 : ℕ) : ℝ) / R) ^ m) := by
            have h2 : (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ)) = (2 : ℝ) ^ k := by
              exact_mod_cast Nat.sum_range_choose k
            rw [h2]
  calc
    (k.factorial : ℝ)⁻¹ *
        |∑ j ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) *
            ((1 + (j : ℝ)) ^ m * P.eval (1 / (1 + (j : ℝ))))|
        ≤ (k.factorial : ℝ)⁻¹ * ((2 : ℝ) ^ k * (C * (((k + 1 : ℕ) : ℝ) / R) ^ m)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (C * (2 : ℝ) ^ k / (k.factorial : ℝ)) * (((k + 1 : ℕ) : ℝ) / R) ^ m := by ring

/-! ### Alternating-sign `ℓ¹` shortcut for `reciprocalAnnihilator` -/

/-- The coefficients of `reciprocalAnnihilator k` alternate in sign:
`0 ≤ (-1)^j * coeff j (reciprocalAnnihilator k)`. -/
lemma reciprocalAnnihilator_coeff_sign (k j : ℕ) :
    0 ≤ (-1 : ℝ) ^ j * (reciprocalAnnihilator k).coeff j := by
  induction k generalizing j with
  | zero =>
    rw [reciprocalAnnihilator_zero]
    rcases j with _ | j
    · simp
    · simp [Polynomial.coeff_one]
  | succ k ih =>
    rw [reciprocalAnnihilator_succ, mul_sub, mul_one, Polynomial.coeff_sub]
    rcases j with _ | j
    · have h0 : (reciprocalAnnihilator k * (Polynomial.C ((k + 1 : ℕ) : ℝ) * Polynomial.X)).coeff 0 = 0 := by
        rw [← mul_assoc, mul_comm (reciprocalAnnihilator k) (Polynomial.C _), mul_assoc,
          Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_zero, mul_zero]
      rw [h0, sub_zero]
      simpa using ih 0
    · have hX :
          (reciprocalAnnihilator k * (Polynomial.C ((k + 1 : ℕ) : ℝ) * Polynomial.X)).coeff (j + 1) =
            ((k + 1 : ℕ) : ℝ) * (reciprocalAnnihilator k).coeff j := by
        rw [← mul_assoc, mul_comm (reciprocalAnnihilator k) (Polynomial.C _), mul_assoc,
          Polynomial.coeff_C_mul, Polynomial.coeff_mul_X]
      rw [hX, mul_sub]
      have h1 := ih (j + 1)
      have h2 := ih j
      have hsign : (-1 : ℝ) ^ (j + 1) * (((k + 1 : ℕ) : ℝ) * (reciprocalAnnihilator k).coeff j) =
          -(((k + 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ j * (reciprocalAnnihilator k).coeff j)) := by
        rw [pow_succ]
        ring
      rw [hsign, sub_neg_eq_add]
      exact add_nonneg h1 (mul_nonneg (Nat.cast_nonneg _) h2)

lemma reciprocalAnnihilator_abs_coeff (k j : ℕ) :
    |(reciprocalAnnihilator k).coeff j| = (-1 : ℝ) ^ j * (reciprocalAnnihilator k).coeff j := by
  have hnonneg := reciprocalAnnihilator_coeff_sign k j
  calc
    |(reciprocalAnnihilator k).coeff j|
        = |(-1 : ℝ) ^ j * (reciprocalAnnihilator k).coeff j| := by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    _ = (-1 : ℝ) ^ j * (reciprocalAnnihilator k).coeff j := abs_of_nonneg hnonneg

/-- Exact alternating-sign `ℓ¹` evaluation identity for `reciprocalAnnihilator k`:
for any `t : ℝ`, `∑_{j=0}^k |coeff j (e_k)| * t^j = e_k.eval (-t)`. -/
theorem reciprocalAnnihilator_sum_abs_coeff_mul_pow (k : ℕ) (t : ℝ) :
    ∑ j ∈ Finset.range (k + 1), |(reciprocalAnnihilator k).coeff j| * t ^ j =
      (reciprocalAnnihilator k).eval (-t) := by
  have hdeg : (reciprocalAnnihilator k).natDegree < k + 1 :=
    Nat.lt_succ_of_le (reciprocalAnnihilator_natDegree_le k)
  rw [Polynomial.eval_eq_sum_range' hdeg]
  apply Finset.sum_congr rfl
  intro j _
  rw [reciprocalAnnihilator_abs_coeff]
  have hneg : (-t) ^ j = (-1 : ℝ) ^ j * t ^ j := by
    rw [← mul_pow, neg_one_mul]
  rw [hneg]
  ring

private lemma finset_prod_le_pow_card {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ c) :
    ∏ i ∈ s, f i ≤ c ^ s.card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have h0a := h0 a (Finset.mem_insert_self a s)
    have hlea := hle a (Finset.mem_insert_self a s)
    have h0s : ∀ i ∈ s, 0 ≤ f i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hles : ∀ i ∈ s, f i ≤ c := fun i hi => hle i (Finset.mem_insert_of_mem hi)
    have hprod_nonneg : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg h0s
    exact mul_le_mul hlea (ih h0s hles) hprod_nonneg (le_trans h0a hlea)

/-- The alternating-sign `ℓ¹` bound at `t = 1 / k` (bypassing Cauchy's integral formula):
`∑_{j=0}^k |coeff j (e_k)| * (1/k)^j = e_k.eval (-1/k) ≤ 2^k`. -/
theorem reciprocalAnnihilator_l1_bound {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range (k + 1),
        |(reciprocalAnnihilator k).coeff j| * (1 / (k : ℝ)) ^ j =
      (reciprocalAnnihilator k).eval (-(1 / (k : ℝ))) ∧
    (reciprocalAnnihilator k).eval (-(1 / (k : ℝ))) ≤ (2 : ℝ) ^ k := by
  constructor
  · exact reciprocalAnnihilator_sum_abs_coeff_mul_pow k (1 / (k : ℝ))
  · rw [reciprocalAnnihilator_eval]
    have hcard : (Finset.Icc 1 k).card = k := by simp
    conv_rhs => rw [← hcard]
    apply finset_prod_le_pow_card
    · intro j _
      have : (0 : ℝ) ≤ (j : ℝ) * (1 / (k : ℝ)) := by positivity
      linarith
    · intro j hj
      have hjk : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hj).2
      have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
      have hdiv : (j : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hkpos).2 hjk
      have : 1 - (j : ℝ) * -(1 / (k : ℝ)) = 1 + (j : ℝ) / (k : ℝ) := by ring
      linarith

/-! ### Elementary inequalities for the coordinate estimates -/

private lemma pow_succ_div_factorial_le_three_pow (k : ℕ) :
    (((k + 1 : ℕ) : ℝ) ^ k) / (k.factorial : ℝ) ≤ 3 * (3 : ℝ) ^ k := by
  have h1 : (((k + 1 : ℕ) : ℝ) ^ k) / (k.factorial : ℝ) ≤ Real.exp ((k + 1 : ℕ) : ℝ) :=
    Real.pow_div_factorial_le_exp _ (by positivity) k
  have hexp3 : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have h2 : Real.exp ((k + 1 : ℕ) : ℝ) ≤ (3 : ℝ) ^ (k + 1) := by
    have heq : Real.exp ((k + 1 : ℕ) : ℝ) = (Real.exp 1) ^ (k + 1) := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [heq]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le hexp3 (k + 1)
  calc
    (((k + 1 : ℕ) : ℝ) ^ k) / (k.factorial : ℝ)
        ≤ Real.exp ((k + 1 : ℕ) : ℝ) := h1
    _ ≤ (3 : ℝ) ^ (k + 1) := h2
    _ = 3 * (3 : ℝ) ^ k := by rw [pow_succ]; ring

private lemma tail_split_large_le {x : ℝ} (hx : 1 / 2 < x) {p : ℕ} (_hp : 1 ≤ p) :
    1 + ∑ s ∈ Finset.range p, x ^ s ≤ 3 * (2 * x) ^ p := by
  have h2x : (1 : ℝ) ≤ 2 * x := by linarith
  have h1 : (1 : ℝ) ≤ (2 * x) ^ p := one_le_pow₀ h2x
  have hsum : ∑ s ∈ Finset.range p, x ^ s ≤ 2 * (2 * x) ^ p := by
    have hterm : ∀ s ∈ Finset.range p, x ^ s ≤ (1 / 2 : ℝ) ^ s * (2 * x) ^ p := by
      intro s hs
      have hsp : s ≤ p := le_of_lt (Finset.mem_range.1 hs)
      have hpow : (2 * x) ^ s ≤ (2 * x) ^ p := pow_le_pow_right₀ h2x hsp
      calc
        x ^ s = (1 / 2 : ℝ) ^ s * (2 * x) ^ s := by
          rw [← mul_pow]
          ring_nf
        _ ≤ (1 / 2 : ℝ) ^ s * (2 * x) ^ p :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
    calc
      ∑ s ∈ Finset.range p, x ^ s
          ≤ ∑ s ∈ Finset.range p, (1 / 2 : ℝ) ^ s * (2 * x) ^ p :=
            Finset.sum_le_sum hterm
      _ = (∑ s ∈ Finset.range p, (1 / 2 : ℝ) ^ s) * (2 * x) ^ p := by
            rw [← Finset.sum_mul]
      _ ≤ 2 * (2 * x) ^ p := by
            have hgeom : ∑ s ∈ Finset.range p, (1 / 2 : ℝ) ^ s ≤ 2 := by
              rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
              have hrew : ((1 / 2 : ℝ) ^ p - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ p) := by ring
              rw [hrew]
              have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ p := by positivity
              linarith
            exact mul_le_mul_of_nonneg_right hgeom (by positivity)
  linarith

private lemma nat_pow_le_two_pow_factorial_exp_half (k p : ℕ) :
    (k : ℝ) ^ p ≤ (2 : ℝ) ^ p * (p.factorial : ℝ) * (Real.exp (1 / 2)) ^ k := by
  have h1 := Real.pow_div_factorial_le_exp ((k : ℝ) / 2) (by positivity) p
  have hfac : (0 : ℝ) < (p.factorial : ℝ) := by positivity
  have h2 : ((k : ℝ) / 2) ^ p ≤ (p.factorial : ℝ) * Real.exp ((k : ℝ) / 2) := by
    rwa [div_le_iff₀ hfac, mul_comm] at h1
  have hexp : Real.exp ((k : ℝ) / 2) = (Real.exp (1 / 2)) ^ k := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp] at h2
  calc
    (k : ℝ) ^ p = (2 : ℝ) ^ p * ((k : ℝ) / 2) ^ p := by
      rw [← mul_pow]
      ring_nf
    _ ≤ (2 : ℝ) ^ p * ((p.factorial : ℝ) * (Real.exp (1 / 2)) ^ k) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (2 : ℝ) ^ p * (p.factorial : ℝ) * (Real.exp (1 / 2)) ^ k := by ring

private lemma two_v_lt_one_of_y_lt_one {v : ℝ} (hv : 0 ≤ v)
    (hy : 12 * v * Real.exp (1 / 2) < 1) : 2 * v < 1 := by
  have hexp1 : (1 : ℝ) ≤ Real.exp (1 / 2) := Real.one_le_exp (by norm_num)
  have h12 : 12 * v < 1 := lt_of_le_of_lt (le_mul_of_one_le_right (by positivity) hexp1) hy
  linarith

/-! ### Coordinate series `G_k` and Taylor coefficients `c_{k,s}` -/

/-- The `k`-th Newton coordinate series evaluated at `t = 1/n`, defined as `0` for `k ≥ n`. -/
def smallDiskCoordSample (P : ℕ → Polynomial ℝ) (k n : ℕ) (u : ℂ) : ℂ :=
  if k < n then
    ∑' d : ℕ,
      (((newtonFwdCoeff (d + k) k (P (d + k)) *
        (reciprocalNewtonBasis (d + k) k).eval (1 / (n : ℝ)) : ℝ)) : ℂ) * u ^ (d + k)
  else 0

/-- The `s`-th Taylor coefficient of the `k`-th Newton coordinate series (a finite sum over `m`). -/
def smallDiskCoordCoeff (P : ℕ → Polynomial ℝ) (k s : ℕ) (u : ℂ) : ℂ :=
  ∑ m ∈ Finset.Icc k (s + k),
    (((newtonFwdCoeff m k (P m) * (reciprocalNewtonBasis m k).coeff s : ℝ)) : ℂ) * u ^ m

/-- Bound on the sum of norms in `smallDiskCoordCoeff P k s u` using only the alternating-sign
`ℓ¹` shortcut. -/
lemma sum_norm_smallDiskCoordCoeff_le
    (P : ℕ → Polynomial ℝ) {C R r : ℝ} {u : ℂ}
    (hC : 0 < C) (hR : 0 < R) (hr : 0 ≤ r) (hu : ‖u‖ ≤ r)
    (hv2 : 2 * (r / R) < 1)
    (hsample : ∀ m, 1 ≤ m → ∀ j : ℕ, 1 ≤ j →
      |(P m).eval (1 / (j : ℝ))| ≤ C * R⁻¹ ^ m)
    {k : ℕ} (hk : 1 ≤ k) (s : ℕ) :
    ∑ m ∈ Finset.Icc k (s + k),
        ‖(((newtonFwdCoeff m k (P m) * (reciprocalNewtonBasis m k).coeff s : ℝ)) : ℂ) * u ^ m‖ ≤
      (3 * C / (1 - 2 * (r / R))) * (12 * (r / R)) ^ k * (k : ℝ) ^ s := by
  set v : ℝ := r / R
  have hv_nonneg : 0 ≤ v := div_nonneg hr hR.le
  have h2v_le_one : 2 * v ≤ 1 := hv2.le
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hsum_le :
      ∑ m ∈ Finset.Icc k (s + k),
          ‖(((newtonFwdCoeff m k (P m) * (reciprocalNewtonBasis m k).coeff s : ℝ)) : ℂ) * u ^ m‖ ≤
        ∑ m ∈ Finset.Icc k (s + k),
          (3 * C * (6 * v) ^ k * (k : ℝ) ^ s) *
            (|(reciprocalAnnihilator k).coeff (s - (m - k))| * (1 / (k : ℝ)) ^ (s - (m - k))) := by
    apply Finset.sum_le_sum
    intro m hm
    have hkm : k ≤ m := (Finset.mem_Icc.1 hm).1
    have hmsk : m ≤ s + k := (Finset.mem_Icc.1 hm).2
    have hm1 : 1 ≤ m := le_trans hk hkm
    have hmk_le_s : m - k ≤ s := by omega
    have hcoeff_eq :
        (reciprocalNewtonBasis m k).coeff s = (reciprocalAnnihilator k).coeff (s - (m - k)) := by
      unfold reciprocalNewtonBasis
      rw [Polynomial.coeff_X_pow_mul']
      simp [hmk_le_s]
    rw [hcoeff_eq]
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have ha := abs_newtonFwdCoeff_le (m := m) (k := k) (P := P m) hC.le hR (hsample m hm1)
    have hu_pow : ‖u‖ ^ m ≤ r ^ m := pow_le_pow_left₀ (norm_nonneg u) hu m
    have hprod_a :
        |newtonFwdCoeff m k (P m)| * ‖u‖ ^ m ≤
          3 * C * (6 * v) ^ k * ((k : ℝ) ^ s * (1 / (k : ℝ)) ^ (s - (m - k))) := by
      have hm_eq : m = k + (m - k) := by omega
      have hkp1_le : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
        exact_mod_cast (show k + 1 ≤ 2 * k by omega)
      have htail : (((k + 1 : ℕ) : ℝ) * v) ^ (m - k) ≤ (k : ℝ) ^ (m - k) := by
        calc
          (((k + 1 : ℕ) : ℝ) * v) ^ (m - k)
              ≤ (2 * (k : ℝ) * v) ^ (m - k) := by gcongr
          _ = (2 * v) ^ (m - k) * (k : ℝ) ^ (m - k) := by
              rw [← mul_pow]; congr 1; ring
          _ ≤ 1 * (k : ℝ) ^ (m - k) := by
              gcongr
              exact pow_le_one₀ (by positivity) h2v_le_one
          _ = (k : ℝ) ^ (m - k) := one_mul _
      have hkpow : (k : ℝ) ^ (m - k) = (k : ℝ) ^ s * (1 / (k : ℝ)) ^ (s - (m - k)) := by
        have h1 : (k : ℝ) ^ s = (k : ℝ) ^ (m - k) * (k : ℝ) ^ (s - (m - k)) := by
          rw [← pow_add, Nat.add_sub_cancel' hmk_le_s]
        rw [h1, mul_assoc, ← mul_pow, mul_one_div_cancel (ne_of_gt hkpos), one_pow, mul_one]
      have hfac3 := pow_succ_div_factorial_le_three_pow k
      calc
        |newtonFwdCoeff m k (P m)| * ‖u‖ ^ m
            ≤ ((C * (2 : ℝ) ^ k / (k.factorial : ℝ)) * (((k + 1 : ℕ) : ℝ) / R) ^ m) * r ^ m :=
              mul_le_mul ha hu_pow (by positivity) (by positivity)
        _ = (C * (2 : ℝ) ^ k / (k.factorial : ℝ)) * (((k + 1 : ℕ) : ℝ) * v) ^ m := by
              have : (((k + 1 : ℕ) : ℝ) / R) ^ m * r ^ m = (((k + 1 : ℕ) : ℝ) * v) ^ m := by
                rw [← mul_pow]
                congr 1
                simp only [v]
                ring
              rw [mul_assoc, this]
        _ = (C * (2 : ℝ) ^ k * ((((k + 1 : ℕ) : ℝ) ^ k) / (k.factorial : ℝ)) * v ^ k) *
              (((k + 1 : ℕ) : ℝ) * v) ^ (m - k) := by
              conv_lhs => rw [hm_eq, pow_add, mul_pow]
              ring
        _ ≤ (C * (2 : ℝ) ^ k * (3 * (3 : ℝ) ^ k) * v ^ k) * (k : ℝ) ^ (m - k) := by
              gcongr
        _ = 3 * C * (6 * v) ^ k * (k : ℝ) ^ (m - k) := by
              have h6 : (6 * v) ^ k = (2 : ℝ) ^ k * (3 : ℝ) ^ k * v ^ k := by
                rw [← mul_pow, ← mul_pow]; congr 1; ring
              rw [h6]
              ring
        _ = 3 * C * (6 * v) ^ k * ((k : ℝ) ^ s * (1 / (k : ℝ)) ^ (s - (m - k))) := by
              rw [hkpow]
    calc
      |newtonFwdCoeff m k (P m)| * |(reciprocalAnnihilator k).coeff (s - (m - k))| * ‖u‖ ^ m
          = (|newtonFwdCoeff m k (P m)| * ‖u‖ ^ m) *
              |(reciprocalAnnihilator k).coeff (s - (m - k))| := by ring
      _ ≤ (3 * C * (6 * v) ^ k * ((k : ℝ) ^ s * (1 / (k : ℝ)) ^ (s - (m - k)))) *
            |(reciprocalAnnihilator k).coeff (s - (m - k))| :=
          mul_le_mul_of_nonneg_right hprod_a (abs_nonneg _)
      _ = (3 * C * (6 * v) ^ k * (k : ℝ) ^ s) *
            (|(reciprocalAnnihilator k).coeff (s - (m - k))| * (1 / (k : ℝ)) ^ (s - (m - k))) := by
          ring
  have hreindex :
      ∑ m ∈ Finset.Icc k (s + k),
          |(reciprocalAnnihilator k).coeff (s - (m - k))| * (1 / (k : ℝ)) ^ (s - (m - k)) ≤
        (2 : ℝ) ^ k := by
    have hinj : Set.InjOn (fun m => s - (m - k)) (Finset.Icc k (s + k)) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
      dsimp only at hab
      omega
    have hmap :
        ∑ m ∈ Finset.Icc k (s + k),
            |(reciprocalAnnihilator k).coeff (s - (m - k))| * (1 / (k : ℝ)) ^ (s - (m - k)) =
          ∑ j ∈ Finset.range (s + 1),
            |(reciprocalAnnihilator k).coeff j| * (1 / (k : ℝ)) ^ j := by
      apply Finset.sum_nbij (fun m => s - (m - k))
      · intro m hm
        rw [Finset.mem_Icc] at hm
        exact Finset.mem_range.2 (by omega)
      · exact hinj
      · intro j hj
        rw [Finset.mem_coe, Finset.mem_range] at hj
        refine ⟨s + k - j, Finset.mem_coe.2 (Finset.mem_Icc.2 (by omega)), ?_⟩
        dsimp only
        omega
      · intro _ _
        rfl
    rw [hmap]
    have hcut :
        ∑ j ∈ Finset.range (s + 1),
            |(reciprocalAnnihilator k).coeff j| * (1 / (k : ℝ)) ^ j ≤
          ∑ j ∈ Finset.range (k + 1),
            |(reciprocalAnnihilator k).coeff j| * (1 / (k : ℝ)) ^ j := by
      by_cases hsk : s ≤ k
      · apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.range_mono (Nat.succ_le_succ hsk)
        · intro _ _ _; positivity
      · have hks : k + 1 ≤ s + 1 := by omega
        have heq :
            ∑ j ∈ Finset.range (s + 1),
                |(reciprocalAnnihilator k).coeff j| * (1 / (k : ℝ)) ^ j =
              ∑ j ∈ Finset.range (k + 1),
                |(reciprocalAnnihilator k).coeff j| * (1 / (k : ℝ)) ^ j := by
          symm
          apply Finset.sum_subset (Finset.range_mono hks)
          intro j _ hjnot
          have hgt : (reciprocalAnnihilator k).natDegree < j := by
            have := reciprocalAnnihilator_natDegree_le k
            rw [Finset.mem_range] at hjnot
            omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
          simp
        exact heq.le
    have hl1 := reciprocalAnnihilator_l1_bound hk
    exact le_trans hcut (hl1.1.trans_le hl1.2)
  have h3C_le : 3 * C ≤ 3 * C / (1 - 2 * v) := by
    rw [le_div_iff₀ (by linarith : 0 < 1 - 2 * v)]
    nlinarith
  calc
    ∑ m ∈ Finset.Icc k (s + k),
        ‖(((newtonFwdCoeff m k (P m) * (reciprocalNewtonBasis m k).coeff s : ℝ)) : ℂ) * u ^ m‖
        ≤ (3 * C * (6 * v) ^ k * (k : ℝ) ^ s) *
            ∑ m ∈ Finset.Icc k (s + k),
              |(reciprocalAnnihilator k).coeff (s - (m - k))| * (1 / (k : ℝ)) ^ (s - (m - k)) := by
          rw [Finset.mul_sum]
          exact hsum_le
    _ ≤ (3 * C * (6 * v) ^ k * (k : ℝ) ^ s) * (2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left hreindex (by positivity)
    _ = 3 * C * (12 * v) ^ k * (k : ℝ) ^ s := by
          have h12 : (12 * v) ^ k = (6 * v) ^ k * (2 : ℝ) ^ k := by
            rw [← mul_pow]; congr 1; ring
          rw [h12]
          ring
    _ ≤ (3 * C / (1 - 2 * v)) * (12 * v) ^ k * (k : ℝ) ^ s := by
          gcongr

/-- Bound on `‖smallDiskCoordCoeff P k s u‖` using only the alternating-sign `ℓ¹` shortcut. -/
lemma norm_smallDiskCoordCoeff_le
    (P : ℕ → Polynomial ℝ) {C R r : ℝ} {u : ℂ}
    (hC : 0 < C) (hR : 0 < R) (hr : 0 ≤ r) (hu : ‖u‖ ≤ r)
    (hv2 : 2 * (r / R) < 1)
    (hsample : ∀ m, 1 ≤ m → ∀ j : ℕ, 1 ≤ j →
      |(P m).eval (1 / (j : ℝ))| ≤ C * R⁻¹ ^ m)
    {k : ℕ} (hk : 1 ≤ k) (s : ℕ) :
    ‖smallDiskCoordCoeff P k s u‖ ≤
      (3 * C / (1 - 2 * (r / R))) * (12 * (r / R)) ^ k * (k : ℝ) ^ s :=
  le_trans (norm_sum_le _ _) (sum_norm_smallDiskCoordCoeff_le P hC hR hr hu hv2 hsample hk s)

private lemma abs_newtonFwdCoeff_mul_pow_le_geom
    (P : ℕ → Polynomial ℝ) {C R r : ℝ} {u : ℂ}
    (hC : 0 < C) (hR : 0 < R) (hr : 0 ≤ r) (hu : ‖u‖ ≤ r)
    (hsample : ∀ m, 1 ≤ m → ∀ j : ℕ, 1 ≤ j →
      |(P m).eval (1 / (j : ℝ))| ≤ C * R⁻¹ ^ m)
    {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    |newtonFwdCoeff (d + k) k (P (d + k))| * ‖u‖ ^ (d + k) * (1 / (k : ℝ)) ^ d ≤
      (3 * C * (6 * (r / R)) ^ k) * (2 * (r / R)) ^ d := by
  set v : ℝ := r / R
  have hv_nonneg : 0 ≤ v := div_nonneg hr hR.le
  have ha := abs_newtonFwdCoeff_le (m := d + k) (k := k) (P := P (d + k)) hC.le hR
    (hsample (d + k) (by omega))
  have hu_pow : ‖u‖ ^ (d + k) ≤ r ^ (d + k) := pow_le_pow_left₀ (norm_nonneg u) hu (d + k)
  have hfac3 := pow_succ_div_factorial_le_three_pow k
  have hkp1_div : ((k + 1 : ℕ) : ℝ) / (k : ℝ) ≤ 2 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ))]
    exact_mod_cast (show k + 1 ≤ 2 * k by omega)
  calc
    |newtonFwdCoeff (d + k) k (P (d + k))| * ‖u‖ ^ (d + k) * (1 / (k : ℝ)) ^ d
        ≤ (((C * (2 : ℝ) ^ k / (k.factorial : ℝ)) * (((k + 1 : ℕ) : ℝ) / R) ^ (d + k)) *
            r ^ (d + k)) * (1 / (k : ℝ)) ^ d := by
          gcongr
    _ = (C * (2 : ℝ) ^ k * ((((k + 1 : ℕ) : ℝ) ^ k) / (k.factorial : ℝ)) * v ^ k) *
          ((((k + 1 : ℕ) : ℝ) / (k : ℝ)) * v) ^ d := by
          rw [pow_add, pow_add]
          have h1 : (((k + 1 : ℕ) : ℝ) / R) ^ d * r ^ d * (1 / (k : ℝ)) ^ d =
              ((((k + 1 : ℕ) : ℝ) / (k : ℝ)) * v) ^ d := by
            rw [← mul_pow, ← mul_pow]
            congr 1
            simp only [v]
            ring
          have h2 : (((k + 1 : ℕ) : ℝ) / R) ^ k * r ^ k =
              ((k + 1 : ℕ) : ℝ) ^ k * v ^ k := by
            rw [← mul_pow, ← mul_pow]
            congr 1
            simp only [v]
            ring
          calc
            C * (2 : ℝ) ^ k / (k.factorial : ℝ) *
                ((((k + 1 : ℕ) : ℝ) / R) ^ d * (((k + 1 : ℕ) : ℝ) / R) ^ k) *
                (r ^ d * r ^ k) * (1 / (k : ℝ)) ^ d
                = (C * (2 : ℝ) ^ k / (k.factorial : ℝ)) *
                    ((((k + 1 : ℕ) : ℝ) / R) ^ k * r ^ k) *
                    ((((k + 1 : ℕ) : ℝ) / R) ^ d * r ^ d * (1 / (k : ℝ)) ^ d) := by ring
            _ = (C * (2 : ℝ) ^ k / (k.factorial : ℝ)) *
                  (((k + 1 : ℕ) : ℝ) ^ k * v ^ k) *
                  ((((k + 1 : ℕ) : ℝ) / (k : ℝ)) * v) ^ d := by rw [h1, h2]
            _ = _ := by ring
    _ ≤ (C * (2 : ℝ) ^ k * (3 * (3 : ℝ) ^ k) * v ^ k) * (2 * v) ^ d := by
          gcongr
    _ = (3 * C * (6 * v) ^ k) * (2 * v) ^ d := by
          have h6 : (6 * v) ^ k = (2 : ℝ) ^ k * (3 : ℝ) ^ k * v ^ k := by
            rw [← mul_pow, ← mul_pow]; congr 1; ring
          rw [h6]
          ring

/-- Summability and norm bound for the `k`-th Newton coordinate series `G_k(1/n, u)`. -/
lemma smallDiskCoordSample_summable_and_bound
    (P : ℕ → Polynomial ℝ) {C R r : ℝ} {u : ℂ}
    (hC : 0 < C) (hR : 0 < R) (hr : 0 ≤ r) (hu : ‖u‖ ≤ r)
    (hv2 : 2 * (r / R) < 1)
    (hsample : ∀ m, 1 ≤ m → ∀ j : ℕ, 1 ≤ j →
      |(P m).eval (1 / (j : ℝ))| ≤ C * R⁻¹ ^ m)
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    Summable (fun d : ℕ =>
      ‖(((newtonFwdCoeff (d + k) k (P (d + k)) *
        (reciprocalNewtonBasis (d + k) k).eval (1 / (n : ℝ)) : ℝ)) : ℂ) * u ^ (d + k)‖) ∧
    ‖smallDiskCoordSample P k n u‖ ≤
      (3 * C / (1 - 2 * (r / R))) * (12 * (r / R)) ^ k := by
  set v : ℝ := r / R
  have hv_nonneg : 0 ≤ v := div_nonneg hr hR.le
  have hn : 0 < n := lt_of_lt_of_le (by omega) hkn.le
  have hterm : ∀ d : ℕ,
      ‖(((newtonFwdCoeff (d + k) k (P (d + k)) *
        (reciprocalNewtonBasis (d + k) k).eval (1 / (n : ℝ)) : ℝ)) : ℂ) * u ^ (d + k)‖ ≤
      (3 * C * (12 * v) ^ k) * (2 * v) ^ d := by
    intro d
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have heval : |(reciprocalNewtonBasis (d + k) k).eval (1 / (n : ℝ))| ≤ (1 / (k : ℝ)) ^ d := by
      unfold reciprocalNewtonBasis
      rw [Nat.add_sub_cancel, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))]
      have he1 : |(reciprocalAnnihilator k).eval (1 / (n : ℝ))| ≤ 1 :=
        reciprocalAnnihilator_eval_reciprocal_abs_le_one k n hn
      have hkn_le : (1 / (n : ℝ)) ≤ 1 / (k : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hkn.le)
      calc
        (1 / (n : ℝ)) ^ d * |(reciprocalAnnihilator k).eval (1 / (n : ℝ))|
            ≤ (1 / (k : ℝ)) ^ d * 1 := by gcongr
        _ = (1 / (k : ℝ)) ^ d := mul_one _
    have h1_le_2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hbase := abs_newtonFwdCoeff_mul_pow_le_geom P hC hR hr hu hsample hk d
    calc
      |newtonFwdCoeff (d + k) k (P (d + k))| *
          |(reciprocalNewtonBasis (d + k) k).eval (1 / (n : ℝ))| * ‖u‖ ^ (d + k)
          = (|newtonFwdCoeff (d + k) k (P (d + k))| * ‖u‖ ^ (d + k)) *
              |(reciprocalNewtonBasis (d + k) k).eval (1 / (n : ℝ))| := by ring
      _ ≤ (|newtonFwdCoeff (d + k) k (P (d + k))| * ‖u‖ ^ (d + k)) * (1 / (k : ℝ)) ^ d :=
            mul_le_mul_of_nonneg_left heval (by positivity)
      _ ≤ (3 * C * (6 * v) ^ k) * (2 * v) ^ d := hbase
      _ ≤ (3 * C * ((6 * v) ^ k * (2 : ℝ) ^ k)) * (2 * v) ^ d := by
            gcongr
            exact le_mul_of_one_le_right (by positivity) h1_le_2k
      _ = (3 * C * (12 * v) ^ k) * (2 * v) ^ d := by
            have h12 : (12 * v) ^ k = (6 * v) ^ k * (2 : ℝ) ^ k := by
              rw [← mul_pow]; congr 1; ring
            rw [h12]
  have hgeom : Summable (fun d : ℕ => (3 * C * (12 * v) ^ k) * (2 * v) ^ d) :=
    (summable_geometric_of_lt_one (by positivity) hv2).mul_left _
  have hsumm : Summable (fun d : ℕ =>
      ‖(((newtonFwdCoeff (d + k) k (P (d + k)) *
        (reciprocalNewtonBasis (d + k) k).eval (1 / (n : ℝ)) : ℝ)) : ℂ) * u ^ (d + k)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hgeom
  refine ⟨hsumm, ?_⟩
  unfold smallDiskCoordSample
  simp only [hkn, ↓reduceIte]
  calc
    ‖∑' d : ℕ,
        (((newtonFwdCoeff (d + k) k (P (d + k)) *
          (reciprocalNewtonBasis (d + k) k).eval (1 / (n : ℝ)) : ℝ)) : ℂ) * u ^ (d + k)‖
        ≤ ∑' d : ℕ,
            ‖(((newtonFwdCoeff (d + k) k (P (d + k)) *
              (reciprocalNewtonBasis (d + k) k).eval (1 / (n : ℝ)) : ℝ)) : ℂ) * u ^ (d + k)‖ :=
          norm_tsum_le_tsum_norm hsumm
    _ ≤ ∑' d : ℕ, (3 * C * (12 * v) ^ k) * (2 * v) ^ d :=
          hsumm.tsum_le_tsum hterm hgeom
    _ = (3 * C * (12 * v) ^ k) * (1 - 2 * v)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hv2]
    _ = (3 * C / (1 - 2 * v)) * (12 * v) ^ k := by ring

/-- Exact Taylor series expansion of the `k`-th coordinate `G_k(1/n, u)` when `k < n`:
`G_k(1/n, u) = ∑' s, c_{k,s}(u) * (n : ℂ)⁻¹ ^ s`. -/
lemma smallDiskCoordSample_eq_tsum_coeff
    (P : ℕ → Polynomial ℝ) {C R r : ℝ} {u : ℂ}
    (hC : 0 < C) (hR : 0 < R) (hr : 0 ≤ r) (hu : ‖u‖ ≤ r)
    (hv2 : 2 * (r / R) < 1)
    (hsample : ∀ m, 1 ≤ m → ∀ j : ℕ, 1 ≤ j →
      |(P m).eval (1 / (j : ℝ))| ≤ C * R⁻¹ ^ m)
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    smallDiskCoordSample P k n u =
      ∑' s : ℕ, smallDiskCoordCoeff P k s u * ((n : ℂ)⁻¹) ^ s := by
  set v : ℝ := r / R
  have hv_nonneg : 0 ≤ v := div_nonneg hr hR.le
  let F : ℕ → ℕ → ℂ := fun d s =>
    (((newtonFwdCoeff (d + k) k (P (d + k)) *
      (reciprocalNewtonBasis (d + k) k).coeff s : ℝ)) : ℂ) * u ^ (d + k) * ((n : ℂ)⁻¹) ^ s
  have hrow_sum : ∀ d : ℕ,
      ∑' s : ℕ, F d s =
        (((newtonFwdCoeff (d + k) k (P (d + k)) *
          (reciprocalNewtonBasis (d + k) k).eval (1 / (n : ℝ)) : ℝ)) : ℂ) * u ^ (d + k) := by
    intro d
    have hdeg : (reciprocalNewtonBasis (d + k) k).natDegree < d + k + 1 :=
      Nat.lt_succ_of_le (reciprocalNewtonBasis_natDegree_le (by omega))
    rw [tsum_eq_sum (s := Finset.range (d + k + 1))]
    · rw [Polynomial.eval_eq_sum_range' hdeg]
      push_cast
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s _
      simp only [F, one_div]
      push_cast
      ring
    · intro s hs
      have hgt : (reciprocalNewtonBasis (d + k) k).natDegree < s := by
        rw [Finset.mem_range] at hs
        omega
      simp [F, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  have hcol_sum : ∀ s : ℕ,
      ∑' d : ℕ, F d s = smallDiskCoordCoeff P k s u * ((n : ℂ)⁻¹) ^ s := by
    intro s
    rw [tsum_eq_sum (s := Finset.range (s + 1))]
    · unfold smallDiskCoordCoeff
      rw [Finset.sum_mul]
      apply Finset.sum_nbij (fun d => d + k)
      · intro d hd
        rw [Finset.mem_range] at hd
        exact Finset.mem_Icc.2 (by omega)
      · intro d₁ _ d₂ _ h
        dsimp only at h
        omega
      · intro m hm
        rw [Finset.mem_coe, Finset.mem_Icc] at hm
        refine ⟨m - k, Finset.mem_coe.2 (Finset.mem_range.2 (by omega)), ?_⟩
        dsimp only
        omega
      · intro d _
        rfl
    · intro d hd
      rw [Finset.mem_range] at hd
      have hgt : s < d := by omega
      have hcoeff0 : (reciprocalNewtonBasis (d + k) k).coeff s = 0 := by
        unfold reciprocalNewtonBasis
        rw [Nat.add_sub_cancel, Polynomial.coeff_X_pow_mul']
        simp [not_le.2 hgt]
      simp [F, hcoeff0]
  have hrow_norm_summ : ∀ d : ℕ, Summable (fun s : ℕ => ‖F d s‖) := by
    intro d
    apply summable_of_ne_finset_zero (s := Finset.range (d + k + 1))
    intro s hs
    have hgt : (reciprocalNewtonBasis (d + k) k).natDegree < s := by
      have := reciprocalNewtonBasis_natDegree_le (m := d + k) (a := k) (by omega)
      rw [Finset.mem_range] at hs
      omega
    simp [F, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  have hrow_norm_bound : ∀ d : ℕ,
      ∑' s : ℕ, ‖F d s‖ ≤ (3 * C * (12 * v) ^ k) * (2 * v) ^ d := by
    intro d
    rw [tsum_eq_sum (s := Finset.range (d + k + 1))]
    · have hkn_le : (1 / (n : ℝ)) ≤ 1 / (k : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hkn.le)
      have hinner :
          ∑ s ∈ Finset.range (d + k + 1),
            |(reciprocalNewtonBasis (d + k) k).coeff s| * (1 / (n : ℝ)) ^ s ≤
          (1 / (k : ℝ)) ^ d * (2 : ℝ) ^ k := by
        have hsub :
            ∑ s ∈ Finset.range (d + k + 1),
              |(reciprocalNewtonBasis (d + k) k).coeff s| * (1 / (n : ℝ)) ^ s =
            ∑ s ∈ Finset.Icc d (d + k),
              |(reciprocalNewtonBasis (d + k) k).coeff s| * (1 / (n : ℝ)) ^ s := by
          symm
          apply Finset.sum_subset
          · intro s hs
            rw [Finset.mem_Icc] at hs
            exact Finset.mem_range.2 (by omega)
          · intro s _ hsnot
            rw [Finset.mem_Icc] at hsnot
            have hsd : s < d := by
              rw [Finset.mem_range] at *
              omega
            have hc0 : (reciprocalNewtonBasis (d + k) k).coeff s = 0 := by
              unfold reciprocalNewtonBasis
              rw [Nat.add_sub_cancel, Polynomial.coeff_X_pow_mul']
              simp [not_le.2 hsd]
            simp [hc0]
        rw [hsub]
        have hre :
            ∑ s ∈ Finset.Icc d (d + k),
              |(reciprocalNewtonBasis (d + k) k).coeff s| * (1 / (n : ℝ)) ^ s =
            (1 / (n : ℝ)) ^ d *
              ∑ j ∈ Finset.range (k + 1),
                |(reciprocalAnnihilator k).coeff j| * (1 / (n : ℝ)) ^ j := by
          rw [Finset.mul_sum]
          symm
          apply Finset.sum_nbij (fun j => j + d)
          · intro j hj
            rw [Finset.mem_range] at hj
            exact Finset.mem_Icc.2 (by omega)
          · intro j₁ _ j₂ _ h
            dsimp only at h
            omega
          · intro s hs
            rw [Finset.mem_coe, Finset.mem_Icc] at hs
            refine ⟨s - d, Finset.mem_coe.2 (Finset.mem_range.2 (by omega)), ?_⟩
            dsimp only
            omega
          · intro j _
            have hc : (reciprocalNewtonBasis (d + k) k).coeff (j + d) =
                (reciprocalAnnihilator k).coeff j := by
              unfold reciprocalNewtonBasis
              rw [Nat.add_sub_cancel, Polynomial.coeff_X_pow_mul]
            rw [hc, pow_add]
            ring
        rw [hre]
        have hsum_le :
            ∑ j ∈ Finset.range (k + 1),
              |(reciprocalAnnihilator k).coeff j| * (1 / (n : ℝ)) ^ j ≤ (2 : ℝ) ^ k := by
          have hl1 := reciprocalAnnihilator_l1_bound hk
          calc
            ∑ j ∈ Finset.range (k + 1),
                |(reciprocalAnnihilator k).coeff j| * (1 / (n : ℝ)) ^ j
                ≤ ∑ j ∈ Finset.range (k + 1),
                    |(reciprocalAnnihilator k).coeff j| * (1 / (k : ℝ)) ^ j := by
                  apply Finset.sum_le_sum
                  intro j _
                  gcongr
            _ ≤ (2 : ℝ) ^ k := hl1.1.trans_le hl1.2
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) hkn_le d) hsum_le
          (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
      have hbase := abs_newtonFwdCoeff_mul_pow_le_geom P hC hR hr hu hsample hk d
      have hnormF :
          ∑ s ∈ Finset.range (d + k + 1), ‖F d s‖ =
            (|newtonFwdCoeff (d + k) k (P (d + k))| * ‖u‖ ^ (d + k)) *
              ∑ s ∈ Finset.range (d + k + 1),
                |(reciprocalNewtonBasis (d + k) k).coeff s| * (1 / (n : ℝ)) ^ s := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        simp only [F, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          norm_inv, Complex.norm_natCast, one_div]
        ring
      rw [hnormF]
      calc
        (|newtonFwdCoeff (d + k) k (P (d + k))| * ‖u‖ ^ (d + k)) *
            ∑ s ∈ Finset.range (d + k + 1),
              |(reciprocalNewtonBasis (d + k) k).coeff s| * (1 / (n : ℝ)) ^ s
            ≤ (|newtonFwdCoeff (d + k) k (P (d + k))| * ‖u‖ ^ (d + k)) *
                ((1 / (k : ℝ)) ^ d * (2 : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = (|newtonFwdCoeff (d + k) k (P (d + k))| * ‖u‖ ^ (d + k) * (1 / (k : ℝ)) ^ d) *
              (2 : ℝ) ^ k := by ring
        _ ≤ ((3 * C * (6 * v) ^ k) * (2 * v) ^ d) * (2 : ℝ) ^ k :=
              mul_le_mul_of_nonneg_right hbase (by positivity)
        _ = (3 * C * (12 * v) ^ k) * (2 * v) ^ d := by
              have h12 : (12 * v) ^ k = (6 * v) ^ k * (2 : ℝ) ^ k := by
                rw [← mul_pow]; congr 1; ring
              rw [h12]
              ring
    · intro s hs
      have hgt : (reciprocalNewtonBasis (d + k) k).natDegree < s := by
        have := reciprocalNewtonBasis_natDegree_le (m := d + k) (a := k) (by omega)
        rw [Finset.mem_range] at hs
        omega
      simp [F, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  have hgeom : Summable (fun d : ℕ => (3 * C * (12 * v) ^ k) * (2 * v) ^ d) :=
    (summable_geometric_of_lt_one (by positivity) hv2).mul_left _
  have houter_summ : Summable (fun d : ℕ => ∑' s : ℕ, ‖F d s‖) :=
    Summable.of_nonneg_of_le (fun d => tsum_nonneg (fun _ => norm_nonneg _)) hrow_norm_bound hgeom
  have hprod_norm : Summable (fun p : ℕ × ℕ => ‖F p.1 p.2‖) :=
    (summable_prod_of_nonneg (f := fun p : ℕ × ℕ => ‖F p.1 p.2‖) (fun _ => norm_nonneg _)).2
      ⟨hrow_norm_summ, houter_summ⟩
  have hprod : Summable (Function.uncurry F) := Summable.of_norm hprod_norm
  unfold smallDiskCoordSample
  simp only [hkn, ↓reduceIte]
  calc
    ∑' d : ℕ,
        (((newtonFwdCoeff (d + k) k (P (d + k)) *
          (reciprocalNewtonBasis (d + k) k).eval (1 / (n : ℝ)) : ℝ)) : ℂ) * u ^ (d + k)
        = ∑' d : ℕ, ∑' s : ℕ, F d s := by
          apply tsum_congr
          intro d
          exact (hrow_sum d).symm
    _ = ∑' s : ℕ, ∑' d : ℕ, F d s := hprod.tsum_comm.symm
    _ = ∑' s : ℕ, smallDiskCoordCoeff P k s u * ((n : ℂ)⁻¹) ^ s := by
          apply tsum_congr
          exact hcol_sum

/-- Coordinate-wise `p`-term truncation bound valid for every `k ≥ 1` (both `k/n ≤ 1/2` and `k/n > 1/2`). -/
lemma norm_smallDiskCoord_tail_le
    (P : ℕ → Polynomial ℝ) {C R r : ℝ} {u : ℂ}
    (hC : 0 < C) (hR : 0 < R) (hr : 0 ≤ r) (hu : ‖u‖ ≤ r)
    (hv2 : 2 * (r / R) < 1)
    (hsample : ∀ m, 1 ≤ m → ∀ j : ℕ, 1 ≤ j →
      |(P m).eval (1 / (j : ℝ))| ≤ C * R⁻¹ ^ m)
    {k n p : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hp : 1 ≤ p) :
    ‖smallDiskCoordSample P k n u -
      ∑ s ∈ Finset.range p, smallDiskCoordCoeff P k s u * ((n : ℂ)⁻¹) ^ s‖ ≤
    3 * (3 * C / (1 - 2 * (r / R))) * (12 * (r / R)) ^ k *
      (2 * (k : ℝ) / (n : ℝ)) ^ p := by
  set v : ℝ := r / R
  set M : ℝ := 3 * C / (1 - 2 * v)
  set θ : ℝ := 12 * v
  have hv_nonneg : 0 ≤ v := div_nonneg hr hR.le
  have hM_nonneg : 0 ≤ M := div_nonneg (by positivity) (by linarith)
  have hθ_nonneg : 0 ≤ θ := by positivity
  have hcoeff_bound : ∀ s : ℕ,
      ‖smallDiskCoordCoeff P k s u * ((n : ℂ)⁻¹) ^ s‖ ≤ M * θ ^ k * ((k : ℝ) / (n : ℝ)) ^ s := by
    intro s
    rw [norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
    have hc := norm_smallDiskCoordCoeff_le P hC hR hr hu hv2 hsample hk s
    calc
      ‖smallDiskCoordCoeff P k s u‖ * ((n : ℝ)⁻¹) ^ s
          ≤ (M * θ ^ k * (k : ℝ) ^ s) * ((n : ℝ)⁻¹) ^ s :=
            mul_le_mul_of_nonneg_right hc (by positivity)
      _ = M * θ ^ k * ((k : ℝ) / (n : ℝ)) ^ s := by
            rw [div_eq_mul_inv, mul_pow]
            ring
  by_cases hhalf : (k : ℝ) / (n : ℝ) ≤ 1 / 2
  · have hkn : k < n := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have h2k : 2 * (k : ℝ) ≤ (n : ℝ) := by
        have := (div_le_iff₀ hn_pos).1 hhalf
        linarith
      have h2k_nat : 2 * k ≤ n := by exact_mod_cast h2k
      omega
    have hx_lt : (k : ℝ) / (n : ℝ) < 1 := lt_of_le_of_lt hhalf (by norm_num)
    have hgeom : Summable (fun s : ℕ => M * θ ^ k * ((k : ℝ) / (n : ℝ)) ^ s) :=
      (summable_geometric_of_lt_one (by positivity) hx_lt).mul_left _
    have hnorm_summ : Summable (fun s : ℕ => ‖smallDiskCoordCoeff P k s u * ((n : ℂ)⁻¹) ^ s‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hcoeff_bound hgeom
    have hsumm : Summable (fun s : ℕ => smallDiskCoordCoeff P k s u * ((n : ℂ)⁻¹) ^ s) :=
      Summable.of_norm hnorm_summ
    rw [smallDiskCoordSample_eq_tsum_coeff P hC hR hr hu hv2 hsample hk hkn]
    have htail_eq :
        (∑' s : ℕ, smallDiskCoordCoeff P k s u * ((n : ℂ)⁻¹) ^ s) -
          ∑ s ∈ Finset.range p, smallDiskCoordCoeff P k s u * ((n : ℂ)⁻¹) ^ s =
        ∑' s : ℕ, smallDiskCoordCoeff P k (s + p) u * ((n : ℂ)⁻¹) ^ (s + p) :=
      (eq_sub_of_add_eq' (hsumm.sum_add_tsum_nat_add p)).symm
    rw [htail_eq]
    have hshift_norm : Summable (fun s : ℕ => ‖smallDiskCoordCoeff P k (s + p) u * ((n : ℂ)⁻¹) ^ (s + p)‖) :=
      hnorm_summ.comp_injective (add_left_injective p)
    have hshift_geom : Summable (fun s : ℕ => (M * θ ^ k * ((k : ℝ) / (n : ℝ)) ^ p) * ((k : ℝ) / (n : ℝ)) ^ s) :=
      (summable_geometric_of_lt_one (by positivity) hx_lt).mul_left _
    have hinv_le : (1 - (k : ℝ) / (n : ℝ))⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      linarith
    have hpow_le : ((k : ℝ) / (n : ℝ)) ^ p ≤ (2 * (k : ℝ) / (n : ℝ)) ^ p := by
      gcongr
      linarith
    calc
      ‖∑' s : ℕ, smallDiskCoordCoeff P k (s + p) u * ((n : ℂ)⁻¹) ^ (s + p)‖
          ≤ ∑' s : ℕ, ‖smallDiskCoordCoeff P k (s + p) u * ((n : ℂ)⁻¹) ^ (s + p)‖ :=
            norm_tsum_le_tsum_norm hshift_norm
      _ ≤ ∑' s : ℕ, (M * θ ^ k * ((k : ℝ) / (n : ℝ)) ^ p) * ((k : ℝ) / (n : ℝ)) ^ s := by
            apply hshift_norm.tsum_le_tsum _ hshift_geom
            intro s
            calc
              ‖smallDiskCoordCoeff P k (s + p) u * ((n : ℂ)⁻¹) ^ (s + p)‖
                  ≤ M * θ ^ k * ((k : ℝ) / (n : ℝ)) ^ (s + p) := hcoeff_bound (s + p)
              _ = M * θ ^ k * ((k : ℝ) / (n : ℝ)) ^ p * ((k : ℝ) / (n : ℝ)) ^ s := by
                  rw [pow_add]; ring
      _ = M * θ ^ k * ((k : ℝ) / (n : ℝ)) ^ p * (1 - (k : ℝ) / (n : ℝ))⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hx_lt]
      _ ≤ M * θ ^ k * ((k : ℝ) / (n : ℝ)) ^ p * 2 := by gcongr
      _ ≤ M * θ ^ k * (2 * (k : ℝ) / (n : ℝ)) ^ p * 3 := by
            have h1 : M * θ ^ k * ((k : ℝ) / (n : ℝ)) ^ p * 2 ≤
                M * θ ^ k * (2 * (k : ℝ) / (n : ℝ)) ^ p * 2 := by gcongr
            have h2 : (0 : ℝ) ≤ M * θ ^ k * (2 * (k : ℝ) / (n : ℝ)) ^ p := by positivity
            linarith
      _ = 3 * M * θ ^ k * (2 * (k : ℝ) / (n : ℝ)) ^ p := by ring
  · have hgt : 1 / 2 < (k : ℝ) / (n : ℝ) := lt_of_not_ge hhalf
    have hG_bound : ‖smallDiskCoordSample P k n u‖ ≤ M * θ ^ k := by
      by_cases hkn : k < n
      · exact (smallDiskCoordSample_summable_and_bound P hC hR hr hu hv2 hsample hk hkn).2
      · unfold smallDiskCoordSample
        simp only [hkn, ↓reduceIte, norm_zero]
        positivity
    have hsum_bound :
        ‖∑ s ∈ Finset.range p, smallDiskCoordCoeff P k s u * ((n : ℂ)⁻¹) ^ s‖ ≤
          M * θ ^ k * ∑ s ∈ Finset.range p, ((k : ℝ) / (n : ℝ)) ^ s := by
      calc
        ‖∑ s ∈ Finset.range p, smallDiskCoordCoeff P k s u * ((n : ℂ)⁻¹) ^ s‖
            ≤ ∑ s ∈ Finset.range p, ‖smallDiskCoordCoeff P k s u * ((n : ℂ)⁻¹) ^ s‖ :=
              norm_sum_le _ _
        _ ≤ ∑ s ∈ Finset.range p, M * θ ^ k * ((k : ℝ) / (n : ℝ)) ^ s :=
              Finset.sum_le_sum (fun s _ => hcoeff_bound s)
        _ = M * θ ^ k * ∑ s ∈ Finset.range p, ((k : ℝ) / (n : ℝ)) ^ s := by
              rw [← Finset.mul_sum]
    have hlarge := tail_split_large_le hgt hp
    calc
      ‖smallDiskCoordSample P k n u -
          ∑ s ∈ Finset.range p, smallDiskCoordCoeff P k s u * ((n : ℂ)⁻¹) ^ s‖
          ≤ ‖smallDiskCoordSample P k n u‖ +
              ‖∑ s ∈ Finset.range p, smallDiskCoordCoeff P k s u * ((n : ℂ)⁻¹) ^ s‖ :=
            norm_sub_le _ _
      _ ≤ M * θ ^ k + M * θ ^ k * ∑ s ∈ Finset.range p, ((k : ℝ) / (n : ℝ)) ^ s :=
            add_le_add hG_bound hsum_bound
      _ = M * θ ^ k * (1 + ∑ s ∈ Finset.range p, ((k : ℝ) / (n : ℝ)) ^ s) := by ring
      _ ≤ M * θ ^ k * (3 * (2 * ((k : ℝ) / (n : ℝ))) ^ p) :=
            mul_le_mul_of_nonneg_left hlarge (by positivity)
      _ = 3 * M * θ ^ k * (2 * (k : ℝ) / (n : ℝ)) ^ p := by
            have : 2 * ((k : ℝ) / (n : ℝ)) = 2 * (k : ℝ) / (n : ℝ) := by ring
            rw [this]
            ring

/-! ### Series interchanges (`q_n` and `F_s`) -/

/-- Interchange for the sampled series:
`∑' m, P_{m+1}(1/n) * u^{m+1} = ∑' k, smallDiskCoordSample P (k + 1) n u`. -/
lemma smallDisk_sampled_eq_tsum_coord
    (P : ℕ → Polynomial ℝ) {C R r : ℝ} {u : ℂ}
    (hC : 0 < C) (hR : 0 < R) (hr : 0 ≤ r) (hu : ‖u‖ ≤ r)
    (hv2 : 2 * (r / R) < 1)
    (hdeg : ∀ m, 1 ≤ m → (P m).natDegree ≤ m)
    (h1 : ∀ m, 1 ≤ m → (P m).eval 1 = 0)
    (hsample : ∀ m, 1 ≤ m → ∀ j : ℕ, 1 ≤ j →
      |(P m).eval (1 / (j : ℝ))| ≤ C * R⁻¹ ^ m)
    {n : ℕ} (hn : 1 ≤ n) :
    (∑' m : ℕ, (((P (m + 1)).eval (1 / (n : ℝ)) : ℝ) : ℂ) * u ^ (m + 1)) =
      ∑' k : ℕ, smallDiskCoordSample P (k + 1) n u := by
  let S : ℕ → ℕ → ℂ := fun k m =>
    if k ≤ m then
      (((newtonFwdCoeff (m + 1) (k + 1) (P (m + 1)) *
        (reciprocalNewtonBasis (m + 1) (k + 1)).eval (1 / (n : ℝ)) : ℝ)) : ℂ) * u ^ (m + 1)
    else 0
  have hS_summ : ∀ k ∈ Finset.range (n - 1), Summable (fun m : ℕ => S k m) := by
    intro k hk
    have hkn : k + 1 < n := by
      rw [Finset.mem_range] at hk
      omega
    have hs := (smallDiskCoordSample_summable_and_bound P hC hR hr hu hv2 hsample
      (Nat.succ_pos k) hkn).1.of_norm
    rw [← summable_nat_add_iff k]
    refine hs.congr (fun d => ?_)
    have hdk : k ≤ d + k := Nat.le_add_left k d
    have hadd : d + k + 1 = d + (k + 1) := by omega
    simp only [S, hdk, ↓reduceIte, hadd]
  have hS_tsum : ∀ k ∈ Finset.range (n - 1),
      ∑' m : ℕ, S k m = smallDiskCoordSample P (k + 1) n u := by
    intro k hk
    have hkn : k + 1 < n := by
      rw [Finset.mem_range] at hk
      omega
    have hsum := hS_summ k hk
    have hsplit := hsum.sum_add_tsum_nat_add k
    have hhead : ∑ m ∈ Finset.range k, S k m = 0 := by
      apply Finset.sum_eq_zero
      intro m hm
      have hlt : ¬(k ≤ m) := not_le.2 (Finset.mem_range.1 hm)
      simp [S, hlt]
    rw [hhead, zero_add] at hsplit
    rw [← hsplit]
    unfold smallDiskCoordSample
    simp only [hkn, ↓reduceIte]
    apply tsum_congr
    intro d
    have hdk : k ≤ d + k := Nat.le_add_left k d
    have hadd : d + k + 1 = d + (k + 1) := by omega
    simp only [S, hdk, ↓reduceIte, hadd]
  have hrow : ∀ m : ℕ,
      ∑ k ∈ Finset.range (n - 1), S k m =
        (((P (m + 1)).eval (1 / (n : ℝ)) : ℝ) : ℂ) * u ^ (m + 1) := by
    intro m
    have hexp := eq_sum_newtonFwdCoeff (hdeg (m + 1) (Nat.succ_pos m)) (h1 (m + 1) (Nat.succ_pos m))
    have heval :
        (P (m + 1)).eval (1 / (n : ℝ)) =
          ∑ k ∈ Finset.Icc 1 (m + 1),
            newtonFwdCoeff (m + 1) k (P (m + 1)) *
              (reciprocalNewtonBasis (m + 1) k).eval (1 / (n : ℝ)) := by
      conv_lhs => rw [hexp]
      rw [Polynomial.eval_finsetSum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Polynomial.eval_mul, Polynomial.eval_C]
    rw [heval]
    push_cast
    rw [Finset.sum_mul]
    -- Restrict `Icc 1 (m + 1)` to `k < n`, since `Φ_{m+1,k}(1/n) = 0` for `k ≥ n`.
    have hcut :
        ∑ k ∈ Finset.Icc 1 (m + 1),
            ((newtonFwdCoeff (m + 1) k (P (m + 1)) : ℂ) *
              (((reciprocalNewtonBasis (m + 1) k).eval (1 / (n : ℝ)) : ℝ) : ℂ)) * u ^ (m + 1) =
        ∑ k ∈ Finset.Icc 1 (min (m + 1) (n - 1)),
            ((newtonFwdCoeff (m + 1) k (P (m + 1)) : ℂ) *
              (((reciprocalNewtonBasis (m + 1) k).eval (1 / (n : ℝ)) : ℝ) : ℂ)) * u ^ (m + 1) := by
      symm
      apply Finset.sum_subset
      · intro k hk
        rw [Finset.mem_Icc] at hk ⊢
        exact ⟨hk.1, le_trans hk.2 (min_le_left _ _)⟩
      · intro k hk hknot
        rw [Finset.mem_Icc] at hk hknot
        have hnk : n ≤ k := by omega
        have he0 : (reciprocalNewtonBasis (m + 1) k).eval (1 / (n : ℝ)) = 0 := by
          unfold reciprocalNewtonBasis
          rw [Polynomial.eval_mul, reciprocalAnnihilator_eval_reciprocal_zero_of_le hn hnk, mul_zero]
        rw [he0]
        simp
    rw [hcut]
    -- Restrict `range (n - 1)` to `range (min (m + 1) (n - 1))`.
    have hcut2 :
        ∑ k ∈ Finset.range (n - 1), S k m =
          ∑ k ∈ Finset.range (min (m + 1) (n - 1)), S k m := by
      symm
      apply Finset.sum_subset
      · exact Finset.range_mono (min_le_right _ _)
      · intro k hk hknot
        rw [Finset.mem_range] at hk hknot
        have hgt : ¬(k ≤ m) := by omega
        simp [S, hgt]
    rw [hcut2]
    apply Finset.sum_nbij (fun k => k + 1)
    · intro k hk
      rw [Finset.mem_range] at hk
      exact Finset.mem_Icc.2 (by omega)
    · intro k₁ _ k₂ _ h
      dsimp only at h
      omega
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_Icc] at hk
      refine ⟨k - 1, Finset.mem_coe.2 (Finset.mem_range.2 (by omega)), ?_⟩
      dsimp only
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      have hkm : k ≤ m := by omega
      simp only [S, hkm, ↓reduceIte]
      push_cast
      ring
  have hfin_tsum :
      (∑' k : ℕ, smallDiskCoordSample P (k + 1) n u) =
        ∑ k ∈ Finset.range (n - 1), smallDiskCoordSample P (k + 1) n u := by
    rw [tsum_eq_sum (s := Finset.range (n - 1))]
    intro k hk
    rw [Finset.mem_range] at hk
    have hnot : ¬(k + 1 < n) := by omega
    unfold smallDiskCoordSample
    simp only [hnot, ↓reduceIte]
  rw [hfin_tsum]
  calc
    (∑' m : ℕ, (((P (m + 1)).eval (1 / (n : ℝ)) : ℝ) : ℂ) * u ^ (m + 1))
        = ∑' m : ℕ, ∑ k ∈ Finset.range (n - 1), S k m := by
          apply tsum_congr
          intro m
          exact (hrow m).symm
    _ = ∑ k ∈ Finset.range (n - 1), ∑' m : ℕ, S k m :=
          Summable.tsum_finsetSum hS_summ
    _ = ∑ k ∈ Finset.range (n - 1), smallDiskCoordSample P (k + 1) n u :=
          Finset.sum_congr rfl hS_tsum

/-- Interchange for the `s`-th coefficient profile:
`∑' m, ([X^s] P_{m+1}) * u^{m+1} = ∑' k, smallDiskCoordCoeff P (k + 1) s u`. -/
lemma smallDisk_profile_eq_tsum_coord
    (P : ℕ → Polynomial ℝ) {C R r : ℝ} {u : ℂ}
    (hC : 0 < C) (hR : 0 < R) (hr : 0 ≤ r) (hu : ‖u‖ ≤ r)
    (hy : 12 * (r / R) * Real.exp (1 / 2) < 1)
    (hdeg : ∀ m, 1 ≤ m → (P m).natDegree ≤ m)
    (h1 : ∀ m, 1 ≤ m → (P m).eval 1 = 0)
    (hsample : ∀ m, 1 ≤ m → ∀ j : ℕ, 1 ≤ j →
      |(P m).eval (1 / (j : ℝ))| ≤ C * R⁻¹ ^ m)
    (s : ℕ) :
    Summable (fun k : ℕ => smallDiskCoordCoeff P (k + 1) s u) ∧
    (∑' m : ℕ, (((P (m + 1)).coeff s : ℝ) : ℂ) * u ^ (m + 1)) =
      ∑' k : ℕ, smallDiskCoordCoeff P (k + 1) s u := by
  set v : ℝ := r / R
  set θ : ℝ := 12 * v
  set y : ℝ := θ * Real.exp (1 / 2)
  set M : ℝ := 3 * C / (1 - 2 * v)
  have hv_nonneg : 0 ≤ v := div_nonneg hr hR.le
  have hv2 : 2 * v < 1 := two_v_lt_one_of_y_lt_one hv_nonneg hy
  have hy_nonneg : 0 ≤ y := by positivity
  let T : ℕ → ℕ → ℂ := fun k m =>
    if k ≤ m then
      (((newtonFwdCoeff (m + 1) (k + 1) (P (m + 1)) *
        (reciprocalNewtonBasis (m + 1) (k + 1)).coeff s : ℝ)) : ℂ) * u ^ (m + 1)
    else 0
  have hcol_fin : ∀ k : ℕ, ∀ m : ℕ, m ∉ Finset.Icc k (s + k) → T k m = 0 := by
    intro k m hm
    rw [Finset.mem_Icc] at hm
    by_cases hkm : k ≤ m
    · have hgt : s + k < m := by omega
      have hc0 : (reciprocalNewtonBasis (m + 1) (k + 1)).coeff s = 0 := by
        unfold reciprocalNewtonBasis
        rw [Polynomial.coeff_X_pow_mul']
        have hnot : ¬(m + 1 - (k + 1) ≤ s) := by omega
        simp only [hnot, ↓reduceIte]
      simp [T, hkm, hc0]
    · simp [T, hkm]
  have hcol_sum : ∀ k : ℕ, ∑' m : ℕ, T k m = smallDiskCoordCoeff P (k + 1) s u := by
    intro k
    rw [tsum_eq_sum (s := Finset.Icc k (s + k)) (hcol_fin k)]
    unfold smallDiskCoordCoeff
    apply Finset.sum_nbij (fun m => m + 1)
    · intro m hm
      rw [Finset.mem_Icc] at hm
      exact Finset.mem_Icc.2 (by omega)
    · intro m₁ _ m₂ _ h
      dsimp only at h
      omega
    · intro m hm
      rw [Finset.mem_coe, Finset.mem_Icc] at hm
      refine ⟨m - 1, Finset.mem_coe.2 (Finset.mem_Icc.2 (by omega)), ?_⟩
      dsimp only
      omega
    · intro m hm
      have hkm : k ≤ m := (Finset.mem_Icc.1 hm).1
      simp only [T, hkm, ↓reduceIte]
  have hrow_sum : ∀ m : ℕ,
      ∑' k : ℕ, T k m = (((P (m + 1)).coeff s : ℝ) : ℂ) * u ^ (m + 1) := by
    intro m
    rw [tsum_eq_sum (s := Finset.range (m + 1))]
    · have hexp := eq_sum_newtonFwdCoeff (hdeg (m + 1) (Nat.succ_pos m)) (h1 (m + 1) (Nat.succ_pos m))
      have hcoeff :
          (P (m + 1)).coeff s =
            ∑ k ∈ Finset.Icc 1 (m + 1),
              newtonFwdCoeff (m + 1) k (P (m + 1)) * (reciprocalNewtonBasis (m + 1) k).coeff s := by
        conv_lhs => rw [hexp]
        rw [Polynomial.finsetSum_coeff]
        apply Finset.sum_congr rfl
        intro k _
        rw [Polynomial.coeff_C_mul]
      rw [hcoeff]
      push_cast
      rw [Finset.sum_mul]
      apply Finset.sum_nbij (fun k => k + 1)
      · intro k hk
        rw [Finset.mem_range] at hk
        exact Finset.mem_Icc.2 (by omega)
      · intro k₁ _ k₂ _ h
        dsimp only at h
        omega
      · intro k hk
        rw [Finset.mem_coe, Finset.mem_Icc] at hk
        refine ⟨k - 1, Finset.mem_coe.2 (Finset.mem_range.2 (by omega)), ?_⟩
        dsimp only
        omega
      · intro k hk
        have hkm : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        simp only [T, hkm, ↓reduceIte]
        push_cast
        ring
    · intro k hk
      have hnot : ¬(k ≤ m) := by
        rw [Finset.mem_range] at hk
        omega
      simp [T, hnot]
  have hcol_norm_summ : ∀ k : ℕ, Summable (fun m : ℕ => ‖T k m‖) := by
    intro k
    apply summable_of_ne_finset_zero (s := Finset.Icc k (s + k))
    intro m hm
    rw [hcol_fin k m hm, norm_zero]
  have hcol_norm_bound : ∀ k : ℕ,
      ∑' m : ℕ, ‖T k m‖ ≤ (M * (2 : ℝ) ^ s * (s.factorial : ℝ)) * y ^ (k + 1) := by
    intro k
    rw [tsum_eq_sum (s := Finset.Icc k (s + k)) (fun m hm => by rw [hcol_fin k m hm, norm_zero])]
    have hshift :
        ∑ m ∈ Finset.Icc k (s + k), ‖T k m‖ =
          ∑ m ∈ Finset.Icc (k + 1) (s + (k + 1)),
            ‖(((newtonFwdCoeff m (k + 1) (P m) *
              (reciprocalNewtonBasis m (k + 1)).coeff s : ℝ)) : ℂ) * u ^ m‖ := by
      apply Finset.sum_nbij (fun m => m + 1)
      · intro m hm
        rw [Finset.mem_Icc] at hm
        exact Finset.mem_Icc.2 (by omega)
      · intro m₁ _ m₂ _ h
        dsimp only at h
        omega
      · intro m hm
        rw [Finset.mem_coe, Finset.mem_Icc] at hm
        refine ⟨m - 1, Finset.mem_coe.2 (Finset.mem_Icc.2 (by omega)), ?_⟩
        dsimp only
        omega
      · intro m hm
        have hkm : k ≤ m := (Finset.mem_Icc.1 hm).1
        simp only [T, hkm, ↓reduceIte]
    rw [hshift]
    have hb1 := sum_norm_smallDiskCoordCoeff_le P hC hR hr hu hv2 hsample (Nat.succ_pos k) s
    have hpow := nat_pow_le_two_pow_factorial_exp_half (k + 1) s
    calc
      ∑ m ∈ Finset.Icc (k + 1) (s + (k + 1)),
          ‖(((newtonFwdCoeff m (k + 1) (P m) *
            (reciprocalNewtonBasis m (k + 1)).coeff s : ℝ)) : ℂ) * u ^ m‖
          ≤ M * θ ^ (k + 1) * ((k + 1 : ℕ) : ℝ) ^ s := hb1
      _ ≤ M * θ ^ (k + 1) * ((2 : ℝ) ^ s * (s.factorial : ℝ) * (Real.exp (1 / 2)) ^ (k + 1)) := by
            gcongr
      _ = (M * (2 : ℝ) ^ s * (s.factorial : ℝ)) * y ^ (k + 1) := by
            have hy_pow : y ^ (k + 1) = θ ^ (k + 1) * (Real.exp (1 / 2)) ^ (k + 1) := by
              simp only [y, mul_pow]
            rw [hy_pow]
            ring
  have hgeom_y : Summable (fun k : ℕ => (M * (2 : ℝ) ^ s * (s.factorial : ℝ)) * y ^ (k + 1)) := by
    have h1 : Summable (fun k : ℕ => y ^ k) := summable_geometric_of_lt_one hy_nonneg hy
    have h2 : Summable (fun k : ℕ => y ^ (k + 1)) := by
      simpa [pow_succ] using h1.mul_right y
    exact h2.mul_left _
  have houter_summ : Summable (fun k : ℕ => ∑' m : ℕ, ‖T k m‖) :=
    Summable.of_nonneg_of_le (fun k => tsum_nonneg (fun _ => norm_nonneg _)) hcol_norm_bound hgeom_y
  have hprod_norm : Summable (fun p : ℕ × ℕ => ‖T p.1 p.2‖) :=
    (summable_prod_of_nonneg (f := fun p : ℕ × ℕ => ‖T p.1 p.2‖) (fun _ => norm_nonneg _)).2
      ⟨hcol_norm_summ, houter_summ⟩
  have hprod : Summable (Function.uncurry T) := Summable.of_norm hprod_norm
  have hcoord_summ : Summable (fun k : ℕ => smallDiskCoordCoeff P (k + 1) s u) := by
    have hnorm : Summable (fun k : ℕ => ‖smallDiskCoordCoeff P (k + 1) s u‖) := by
      apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hgeom_y
      intro k
      calc
        ‖smallDiskCoordCoeff P (k + 1) s u‖
            = ‖∑' m : ℕ, T k m‖ := by rw [hcol_sum k]
        _ ≤ ∑' m : ℕ, ‖T k m‖ := norm_tsum_le_tsum_norm (hcol_norm_summ k)
        _ ≤ (M * (2 : ℝ) ^ s * (s.factorial : ℝ)) * y ^ (k + 1) := hcol_norm_bound k
    exact Summable.of_norm hnorm
  refine ⟨hcoord_summ, ?_⟩
  calc
    (∑' m : ℕ, (((P (m + 1)).coeff s : ℝ) : ℂ) * u ^ (m + 1))
        = ∑' m : ℕ, ∑' k : ℕ, T k m := by
          apply tsum_congr
          intro m
          exact (hrow_sum m).symm
    _ = ∑' k : ℕ, ∑' m : ℕ, T k m := hprod.tsum_comm
    _ = ∑' k : ℕ, smallDiskCoordCoeff P (k + 1) s u := by
          apply tsum_congr
          exact hcol_sum

/-! ### Main Small-Disk All-Coordinate Gevrey-1 Theorem and Numerical Corollary -/

/-- **General small-disk all-coordinate Gevrey-1 theorem.**
For `C, R > 0`, `0 ≤ r`, `v = r / R`, `θ = 12 * v`, `y = θ * exp (1/2) < 1`,
`M = 3 * C / (1 - 2 * v)`, and real polynomials `P_m` (`m ≥ 1`) with `deg P_m ≤ m`,
`P_m(1) = 0`, and `|P_m(1/j)| ≤ C * R⁻¹^m` for all `j ≥ 1`, every `n, p ≥ 1` and `‖u‖ ≤ r`
satisfy
`‖(1 + ∑' m, P_{m+1}(1/n) u^{m+1}) - (1 + ∑_{s < p} (∑' m, [X^s] P_{m+1} u^{m+1}) n^{-s})‖`
`≤ (3 * M * y / (1 - y)) * (4 / n)^p * p!`. -/
theorem smallDisk_gevrey_expansion
    (P : ℕ → Polynomial ℝ) {C R r : ℝ}
    (hC : 0 < C) (hR : 0 < R) (hr : 0 ≤ r)
    (hy : 12 * (r / R) * Real.exp (1 / 2) < 1)
    (hdeg : ∀ m, 1 ≤ m → (P m).natDegree ≤ m)
    (h1 : ∀ m, 1 ≤ m → (P m).eval 1 = 0)
    (hsample : ∀ m, 1 ≤ m → ∀ j : ℕ, 1 ≤ j →
      |(P m).eval (1 / (j : ℝ))| ≤ C * R⁻¹ ^ m)
    {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) {u : ℂ} (hu : ‖u‖ ≤ r) :
    ‖(1 + ∑' m : ℕ, (((P (m + 1)).eval (1 / (n : ℝ)) : ℝ) : ℂ) * u ^ (m + 1)) -
      (1 + ∑ s ∈ Finset.range p,
        (∑' m : ℕ, (((P (m + 1)).coeff s : ℝ) : ℂ) * u ^ (m + 1)) * ((n : ℂ)⁻¹) ^ s)‖ ≤
    (3 * (3 * C / (1 - 2 * (r / R))) * (12 * (r / R) * Real.exp (1 / 2)) /
      (1 - 12 * (r / R) * Real.exp (1 / 2))) *
      (4 / (n : ℝ)) ^ p * (p.factorial : ℝ) := by
  set v : ℝ := r / R
  set θ : ℝ := 12 * v
  set y : ℝ := θ * Real.exp (1 / 2)
  set M : ℝ := 3 * C / (1 - 2 * v)
  have hv_nonneg : 0 ≤ v := div_nonneg hr hR.le
  have hv2 : 2 * v < 1 := two_v_lt_one_of_y_lt_one hv_nonneg hy
  have hy_nonneg : 0 ≤ y := by positivity
  have hM_nonneg : 0 ≤ M := div_nonneg (by positivity) (by linarith)
  have hsample_eq := smallDisk_sampled_eq_tsum_coord P hC hR hr hu hv2 hdeg h1 hsample hn
  have hprof := fun s : ℕ => smallDisk_profile_eq_tsum_coord P hC hR hr hu hy hdeg h1 hsample s
  -- Summability of the finite-support sampled coordinate series
  have hG_summ : Summable (fun k : ℕ => smallDiskCoordSample P (k + 1) n u) := by
    apply summable_of_ne_finset_zero (s := Finset.range (n - 1))
    intro k hk
    rw [Finset.mem_range] at hk
    unfold smallDiskCoordSample
    have hnot : ¬(k + 1 < n) := by omega
    simp only [hnot, ↓reduceIte]
  have hprof_mul_summ : ∀ s ∈ Finset.range p,
      Summable (fun k : ℕ => smallDiskCoordCoeff P (k + 1) s u * ((n : ℂ)⁻¹) ^ s) := by
    intro s _
    exact (hprof s).1.mul_right _
  have hfin_summ : Summable (fun k : ℕ =>
      ∑ s ∈ Finset.range p, smallDiskCoordCoeff P (k + 1) s u * ((n : ℂ)⁻¹) ^ s) :=
    summable_sum hprof_mul_summ
  have hdiff_eq :
      (1 + ∑' m : ℕ, (((P (m + 1)).eval (1 / (n : ℝ)) : ℝ) : ℂ) * u ^ (m + 1)) -
        (1 + ∑ s ∈ Finset.range p,
          (∑' m : ℕ, (((P (m + 1)).coeff s : ℝ) : ℂ) * u ^ (m + 1)) * ((n : ℂ)⁻¹) ^ s) =
      ∑' k : ℕ, (smallDiskCoordSample P (k + 1) n u -
        ∑ s ∈ Finset.range p, smallDiskCoordCoeff P (k + 1) s u * ((n : ℂ)⁻¹) ^ s) := by
    have hprof_sum :
        ∑ s ∈ Finset.range p,
            (∑' m : ℕ, (((P (m + 1)).coeff s : ℝ) : ℂ) * u ^ (m + 1)) * ((n : ℂ)⁻¹) ^ s =
          ∑' k : ℕ, ∑ s ∈ Finset.range p, smallDiskCoordCoeff P (k + 1) s u * ((n : ℂ)⁻¹) ^ s := by
      rw [Summable.tsum_finsetSum hprof_mul_summ]
      apply Finset.sum_congr rfl
      intro s _
      rw [(hprof s).2, tsum_mul_right]
    rw [hsample_eq, hprof_sum, add_sub_add_left_eq_sub, ← hG_summ.tsum_sub hfin_summ]
  rw [hdiff_eq]
  have hterm_le : ∀ k : ℕ,
      ‖smallDiskCoordSample P (k + 1) n u -
        ∑ s ∈ Finset.range p, smallDiskCoordCoeff P (k + 1) s u * ((n : ℂ)⁻¹) ^ s‖ ≤
      (3 * M * (4 / (n : ℝ)) ^ p * (p.factorial : ℝ)) * y ^ (k + 1) := by
    intro k
    have htail := norm_smallDiskCoord_tail_le P hC hR hr hu hv2 hsample (Nat.succ_pos k) hn hp
    have hpow := nat_pow_le_two_pow_factorial_exp_half (k + 1) p
    have hdiv_pow : (2 * ((k + 1 : ℕ) : ℝ) / (n : ℝ)) ^ p =
        (2 / (n : ℝ)) ^ p * ((k + 1 : ℕ) : ℝ) ^ p := by
      rw [← mul_pow]
      congr 1
      ring
    have h4_pow : (2 / (n : ℝ)) ^ p * (2 : ℝ) ^ p = (4 / (n : ℝ)) ^ p := by
      rw [← mul_pow]
      congr 1
      ring
    have hy_pow : y ^ (k + 1) = θ ^ (k + 1) * (Real.exp (1 / 2)) ^ (k + 1) := by
      simp only [y, mul_pow]
    calc
      ‖smallDiskCoordSample P (k + 1) n u -
          ∑ s ∈ Finset.range p, smallDiskCoordCoeff P (k + 1) s u * ((n : ℂ)⁻¹) ^ s‖
          ≤ 3 * M * θ ^ (k + 1) * (2 * ((k + 1 : ℕ) : ℝ) / (n : ℝ)) ^ p := htail
      _ = 3 * M * θ ^ (k + 1) * ((2 / (n : ℝ)) ^ p * ((k + 1 : ℕ) : ℝ) ^ p) := by
            rw [hdiv_pow]
      _ ≤ 3 * M * θ ^ (k + 1) *
            ((2 / (n : ℝ)) ^ p * ((2 : ℝ) ^ p * (p.factorial : ℝ) * (Real.exp (1 / 2)) ^ (k + 1))) := by
            gcongr
      _ = (3 * M * ((2 / (n : ℝ)) ^ p * (2 : ℝ) ^ p) * (p.factorial : ℝ)) *
            (θ ^ (k + 1) * (Real.exp (1 / 2)) ^ (k + 1)) := by ring
      _ = (3 * M * (4 / (n : ℝ)) ^ p * (p.factorial : ℝ)) * y ^ (k + 1) := by
            rw [h4_pow, ← hy_pow]
  have hgeom_y : Summable (fun k : ℕ => (3 * M * (4 / (n : ℝ)) ^ p * (p.factorial : ℝ)) * y ^ (k + 1)) := by
    have h1 : Summable (fun k : ℕ => y ^ k) := summable_geometric_of_lt_one hy_nonneg hy
    have h2 : Summable (fun k : ℕ => y ^ (k + 1)) := by
      simpa [pow_succ] using h1.mul_right y
    exact h2.mul_left _
  have hnorm_summ : Summable (fun k : ℕ =>
      ‖smallDiskCoordSample P (k + 1) n u -
        ∑ s ∈ Finset.range p, smallDiskCoordCoeff P (k + 1) s u * ((n : ℂ)⁻¹) ^ s‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hgeom_y
  have htsum_y : ∑' k : ℕ, y ^ (k + 1) = y / (1 - y) := by
    have h1 : (fun k : ℕ => y ^ (k + 1)) = (fun k : ℕ => y * y ^ k) := by
      ext k
      rw [pow_succ']
    rw [h1, tsum_mul_left, tsum_geometric_of_lt_one hy_nonneg hy, div_eq_mul_inv]
  calc
    ‖∑' k : ℕ, (smallDiskCoordSample P (k + 1) n u -
        ∑ s ∈ Finset.range p, smallDiskCoordCoeff P (k + 1) s u * ((n : ℂ)⁻¹) ^ s)‖
        ≤ ∑' k : ℕ, ‖smallDiskCoordSample P (k + 1) n u -
            ∑ s ∈ Finset.range p, smallDiskCoordCoeff P (k + 1) s u * ((n : ℂ)⁻¹) ^ s‖ :=
          norm_tsum_le_tsum_norm hnorm_summ
    _ ≤ ∑' k : ℕ, (3 * M * (4 / (n : ℝ)) ^ p * (p.factorial : ℝ)) * y ^ (k + 1) :=
          hnorm_summ.tsum_le_tsum hterm_le hgeom_y
    _ = (3 * M * (4 / (n : ℝ)) ^ p * (p.factorial : ℝ)) * (y / (1 - y)) := by
          rw [tsum_mul_left, htsum_y]
    _ = (3 * M * y / (1 - y)) * (4 / (n : ℝ)) ^ p * (p.factorial : ℝ) := by ring

/-- Numerical bound `exp (1/2) ≤ 33 / 20`, derived from `Real.exp_one_lt_d9`. -/
lemma exp_half_le_33_div_20 : Real.exp (1 / 2) ≤ 33 / 20 := by
  have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  have hlt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
  nlinarith

/-- **Explicit numerical corollary** for `(C, R, r) = (9/20, 53/100, 1/40)`:
`‖q_n(u) - 1 - ∑_{s < p} F_s(u) n^{-s}‖ ≤ 75 * (4 / n)^p * p!`. -/
theorem smallDisk_gevrey_expansion_explicit
    (P : ℕ → Polynomial ℝ)
    (hdeg : ∀ m, 1 ≤ m → (P m).natDegree ≤ m)
    (h1 : ∀ m, 1 ≤ m → (P m).eval 1 = 0)
    (hsample : ∀ m, 1 ≤ m → ∀ j : ℕ, 1 ≤ j →
      |(P m).eval (1 / (j : ℝ))| ≤ (9 / 20 : ℝ) * (53 / 100 : ℝ)⁻¹ ^ m)
    {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) {u : ℂ} (hu : ‖u‖ ≤ (1 / 40 : ℝ)) :
    ‖(1 + ∑' m : ℕ, (((P (m + 1)).eval (1 / (n : ℝ)) : ℝ) : ℂ) * u ^ (m + 1)) -
      (1 + ∑ s ∈ Finset.range p,
        (∑' m : ℕ, (((P (m + 1)).coeff s : ℝ) : ℂ) * u ^ (m + 1)) * ((n : ℂ)⁻¹) ^ s)‖ ≤
    75 * (4 / (n : ℝ)) ^ p * (p.factorial : ℝ) := by
  have hexp : Real.exp (1 / 2) ≤ 33 / 20 := exp_half_le_33_div_20
  have hexp_pos : 0 < Real.exp (1 / 2) := Real.exp_pos _
  have hv : ((1 / 40 : ℝ) / (53 / 100 : ℝ)) = 5 / 106 := by norm_num
  have hy : 12 * ((1 / 40 : ℝ) / (53 / 100 : ℝ)) * Real.exp (1 / 2) < 1 := by
    rw [hv]
    nlinarith
  have hgen := smallDisk_gevrey_expansion P (C := 9 / 20) (R := 53 / 100) (r := 1 / 40)
    (by norm_num) (by norm_num) (by norm_num) hy hdeg h1 hsample hn hp hu
  have hconst :
      3 * (3 * (9 / 20 : ℝ) / (1 - 2 * ((1 / 40 : ℝ) / (53 / 100 : ℝ)))) *
        (12 * ((1 / 40 : ℝ) / (53 / 100 : ℝ)) * Real.exp (1 / 2)) /
        (1 - 12 * ((1 / 40 : ℝ) / (53 / 100 : ℝ)) * Real.exp (1 / 2)) ≤ 75 := by
    rw [hv]
    set y := 12 * (5 / 106 : ℝ) * Real.exp (1 / 2)
    have hy_le : y ≤ 99 / 106 := by
      simp only [y]
      nlinarith
    have hy_pos : 0 < y := by
      simp only [y]
      positivity
    have hden : 0 < 1 - y := by linarith
    have hM : 3 * (9 / 20 : ℝ) / (1 - 2 * (5 / 106 : ℝ)) = 477 / 320 := by norm_num
    rw [hM, div_le_iff₀ hden]
    nlinarith
  calc
    ‖(1 + ∑' m : ℕ, (((P (m + 1)).eval (1 / (n : ℝ)) : ℝ) : ℂ) * u ^ (m + 1)) -
        (1 + ∑ s ∈ Finset.range p,
          (∑' m : ℕ, (((P (m + 1)).coeff s : ℝ) : ℂ) * u ^ (m + 1)) * ((n : ℂ)⁻¹) ^ s)‖
        ≤ (3 * (3 * (9 / 20 : ℝ) / (1 - 2 * ((1 / 40 : ℝ) / (53 / 100 : ℝ)))) *
            (12 * ((1 / 40 : ℝ) / (53 / 100 : ℝ)) * Real.exp (1 / 2)) /
            (1 - 12 * ((1 / 40 : ℝ) / (53 / 100 : ℝ)) * Real.exp (1 / 2))) *
            (4 / (n : ℝ)) ^ p * (p.factorial : ℝ) := hgen
    _ ≤ 75 * (4 / (n : ℝ)) ^ p * (p.factorial : ℝ) := by gcongr

end Mathematics212
