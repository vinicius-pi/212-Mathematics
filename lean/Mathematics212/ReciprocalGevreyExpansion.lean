import Mathematics212.ReciprocalRemainderSeries
import Mathematics212.ReciprocalCoefficientProfile

/-!
# Complex reciprocal Gevrey-1 expansion

Main Gevrey-1 asymptotic expansion results on the full open disk `‖u‖ < R` with
tightened remainder constant `(7 * C / (6 * d)) * (54 * L / d^3)^p * p! / n^p`:

1. `polynomial_reciprocal_gevrey_expansion`: positive-index `1 + ∑_{m ≥ 1}` form;
2. `polynomial_reciprocal_gevrey_expansion_zero_indexed`: clean zero-indexed
   `q_n(u) = ∑' m, P m (1/n) * u^m` form with no artificial `1 +`;
3. `polynomial_reciprocal_gevrey_expansion_complex`: extension to complex polynomial
   families `P : ℕ → Polynomial ℂ` via `Re`/`Im` split, losing at most `√2`;
4. `polynomial_reciprocal_gevrey_expansion_explicit`: explicit `L(r/R)` rate corollary
   with no existential `∃ L`, yielding `(4 * C / δ) * (36864 / δ^5)^p * p! / n^p`
   where `δ = 1 - r / R`.
-/

noncomputable section
namespace Mathematics212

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
        (54 * (L : ℝ) /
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

/-- Full reciprocal Gevrey-1 remainder from degree and sample hypotheses with tightened
constant `(7 * C / (6 * d)) * (54 * L / d^3)^p * p! / n^p`. -/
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
            (54 * (L : ℝ) /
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
tightened Gevrey-1 remainder bound `(7 * C / (6 * d)) * (54 * L / d^3)^p * p! / n^p`. -/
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
            (54 * (L : ℝ) /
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

/-- **Complex Polynomial Family Gevrey-1 Corollary (`Re`/`Im` split, losing at most `√2`):**
for any complex polynomial family `P : ℕ → Polynomial ℂ` with `(P m).natDegree ≤ m` and
`‖(P m).eval (1/k)‖ ≤ C * (1/R)^m` (`m, k ≥ 1`), every profile `A_s(u) = ∑' m, ([X^s] P m) * u^m`
is holomorphic on `‖u‖ < R`, and on every `‖u‖ ≤ r < R` the remainder loses at most `√2`:
`‖q_n(u) - ∑_{s < p} A_s(u) n^{-s}‖ ≤ √2 * (7 * C / (6 * d)) * (54 * L / d^3)^p * p! / n^p`. -/
theorem polynomial_reciprocal_gevrey_expansion_complex
    (P : ℕ → Polynomial ℂ) {C R : ℝ}
    (hC : 0 < C) (hR : 0 < R)
    (hdegree : ∀ m, (P m).natDegree ≤ m)
    (hsample : ∀ m, 0 < m → ∀ k : ℕ, 0 < k →
      ‖(P m).eval ((1 / (k : ℝ) : ℝ) : ℂ)‖ ≤ C * (1 / R) ^ m) :
    (∀ s : ℕ, DifferentiableOn ℂ (complexReciprocalProfileSeries P s) {u : ℂ | ‖u‖ < R}) ∧
    ∀ r : ℝ, 0 ≤ r → r < R → ∃ L : ℕ, 0 < L ∧
      (r / R) * Real.exp (2 / Real.sqrt (L : ℝ)) < 1 ∧
      ∀ n p : ℕ, 0 < n → 0 < p → ∀ u : ℂ, ‖u‖ ≤ r →
        ‖complexReciprocalSampledSeries P n u - complexReciprocalProfileExpansion P n p u‖ ≤
          Real.sqrt 2 * (7 * C / (6 * (1 - (r / R) * Real.exp (2 / Real.sqrt (L : ℝ)))) *
            (54 * (L : ℝ) /
              (1 - (r / R) * Real.exp (2 / Real.sqrt (L : ℝ))) ^ 3) ^ p *
                (p.factorial : ℝ) / (n : ℝ) ^ p) := by
  let Pre : ℕ → Polynomial ℝ := fun m => realPartPoly (P m)
  let Pim : ℕ → Polynomial ℝ := fun m => imagPartPoly (P m)
  have hdeg_re : ∀ m, (Pre m).natDegree ≤ m := fun m =>
    (realPartPoly_natDegree_le (P m)).trans (hdegree m)
  have hdeg_im : ∀ m, (Pim m).natDegree ≤ m := fun m =>
    (imagPartPoly_natDegree_le (P m)).trans (hdegree m)
  have hdeg_re_pos : ∀ m, 0 < m → (Pre m).natDegree ≤ m := fun m _ => hdeg_re m
  have hdeg_im_pos : ∀ m, 0 < m → (Pim m).natDegree ≤ m := fun m _ => hdeg_im m
  have hsamp_re : ∀ m, 0 < m → ∀ k : ℕ, 0 < k → |(Pre m).eval (1 / (k : ℝ))| ≤ C * (1 / R) ^ m := by
    intro m hm k hk
    rw [realPartPoly_eval]
    exact (Complex.abs_re_le_norm _).trans (hsample m hm k hk)
  have hsamp_im : ∀ m, 0 < m → ∀ k : ℕ, 0 < k → |(Pim m).eval (1 / (k : ℝ))| ≤ C * (1 / R) ^ m := by
    intro m hm k hk
    rw [imagPartPoly_eval]
    exact (Complex.abs_im_le_norm _).trans (hsample m hm k hk)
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
    refine ⟨L, hL, hσ, fun n p hn hp u hu => ?_⟩
    have huR : ‖u‖ < R := hu.trans_lt hrR
    have hs_re := reciprocal_sampled_summable Pre n hR hn huR hsamp_re
    have hs_im := reciprocal_sampled_summable Pim n hR hn huR hsamp_im
    have hre_full : Summable (fun m : ℕ => (((Pre m).eval (1 / (n : ℝ)) : ℝ) : ℂ) * u ^ m) :=
      (summable_nat_add_iff 1).mp hs_re.of_norm
    have him_full : Summable (fun m : ℕ => (((Pim m).eval (1 / (n : ℝ)) : ℝ) : ℂ) * u ^ m) :=
      (summable_nat_add_iff 1).mp hs_im.of_norm
    have hsamp_split : complexReciprocalSampledSeries P n u =
        reciprocalSampledSeries Pre n u + Complex.I * reciprocalSampledSeries Pim n u := by
      unfold complexReciprocalSampledSeries reciprocalSampledSeries
      rw [← tsum_mul_left, ← hre_full.tsum_add (him_full.mul_left Complex.I)]
      refine tsum_congr fun m => ?_
      have hev : (P m).eval ((1 / (n : ℝ) : ℝ) : ℂ) =
          (((Pre m).eval (1 / (n : ℝ)) : ℝ) : ℂ) +
            Complex.I * (((Pim m).eval (1 / (n : ℝ)) : ℝ) : ℂ) := by
        dsimp [Pre, Pim]
        rw [realPartPoly_eval, imagPartPoly_eval]
        simpa [mul_comm] using (Complex.re_add_im ((P m).eval ((1 / (n : ℝ) : ℝ) : ℂ))).symm
      rw [hev]
      ring
    have hexp_split : complexReciprocalProfileExpansion P n p u =
        reciprocalProfileSeriesExpansion Pre n p u +
          Complex.I * reciprocalProfileSeriesExpansion Pim n p u := by
      unfold complexReciprocalProfileExpansion reciprocalProfileSeriesExpansion
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hprof_split s u huR]
      ring
    have hprof_re (s : ℕ) :=
      ((reciprocalProfile_of_summable Pre s
        (polynomial_reciprocal_family_gevrey Pre s L hC hR hr hL hdeg_re_pos hsamp_re hσ).1
        (polynomial_reciprocal_family_gevrey Pre s L hC hR hr hL hdeg_re_pos hsamp_re hσ).2).1
        u hu).2.1
    have hprof_im (s : ℕ) :=
      ((reciprocalProfile_of_summable Pim s
        (polynomial_reciprocal_family_gevrey Pim s L hC hR hr hL hdeg_im_pos hsamp_im hσ).1
        (polynomial_reciprocal_family_gevrey Pim s L hC hR hr hL hdeg_im_pos hsamp_im hσ).2).1
        u hu).2.1
    have hid_re : reciprocalSampledSeries Pre n u - reciprocalProfileSeriesExpansion Pre n p u =
        ∑' k : ℕ, (((Pre (k + 1)).eval (1 / (n : ℝ)) -
          ∑ s ∈ Finset.range p, (Pre (k + 1)).coeff s * (1 / (n : ℝ)) ^ s : ℝ) : ℂ) * u ^ (k + 1) := by
      rw [reciprocalSampledSeries_sub_expansion_eq Pre n p u hp
        (Nat.eq_zero_of_le_zero (hdeg_re 0)) hs_re.of_norm hprof_re]
      exact reciprocal_complex_remainder_identity Pre n p u hs_re.of_norm hprof_re
    have hid_im : reciprocalSampledSeries Pim n u - reciprocalProfileSeriesExpansion Pim n p u =
        ∑' k : ℕ, (((Pim (k + 1)).eval (1 / (n : ℝ)) -
          ∑ s ∈ Finset.range p, (Pim (k + 1)).coeff s * (1 / (n : ℝ)) ^ s : ℝ) : ℂ) * u ^ (k + 1) := by
      rw [reciprocalSampledSeries_sub_expansion_eq Pim n p u hp
        (Nat.eq_zero_of_le_zero (hdeg_im 0)) hs_im.of_norm hprof_im]
      exact reciprocal_complex_remainder_identity Pim n p u hs_im.of_norm hprof_im
    obtain ⟨hmaj_sum, hmaj_le⟩ :=
      reciprocalRemainderMajorant_summable_and_le L n p hC hR hr hn hp hσ
    let rRe : ℕ → ℝ := fun k => (Pre (k + 1)).eval (1 / (n : ℝ)) -
      ∑ s ∈ Finset.range p, (Pre (k + 1)).coeff s * (1 / (n : ℝ)) ^ s
    let rIm : ℕ → ℝ := fun k => (Pim (k + 1)).eval (1 / (n : ℝ)) -
      ∑ s ∈ Finset.range p, (Pim (k + 1)).coeff s * (1 / (n : ℝ)) ^ s
    have hre_bnd (k : ℕ) : |rRe k| * r ^ (k + 1) ≤ reciprocalRemainderMajorant C R r L n p k :=
      polynomial_reciprocal_remainder_le_majorant Pre L n p k hC hR hr hL hn hp
        (hdeg_re (k + 1)) (hsamp_re (k + 1) (Nat.succ_pos k))
    have him_bnd (k : ℕ) : |rIm k| * r ^ (k + 1) ≤ reciprocalRemainderMajorant C R r L n p k :=
      polynomial_reciprocal_remainder_le_majorant Pim L n p k hC hR hr hL hn hp
        (hdeg_im (k + 1)) (hsamp_im (k + 1) (Nat.succ_pos k))
    have hsum_re : Summable (fun k : ℕ => ((rRe k : ℝ) : ℂ) * u ^ (k + 1)) := by
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hmaj_sum)
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) hu _) (abs_nonneg _)).trans
        (hre_bnd k)
    have hsum_im : Summable (fun k : ℕ => ((rIm k : ℝ) : ℂ) * u ^ (k + 1)) := by
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hmaj_sum)
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) hu _) (abs_nonneg _)).trans
        (him_bnd k)
    have hcomb_eq : complexReciprocalSampledSeries P n u - complexReciprocalProfileExpansion P n p u =
        ∑' k : ℕ, (((rRe k : ℝ) : ℂ) + Complex.I * ((rIm k : ℝ) : ℂ)) * u ^ (k + 1) := by
      rw [hsamp_split, hexp_split]
      have hsub : (reciprocalSampledSeries Pre n u + Complex.I * reciprocalSampledSeries Pim n u) -
          (reciprocalProfileSeriesExpansion Pre n p u + Complex.I * reciprocalProfileSeriesExpansion Pim n p u) =
          (reciprocalSampledSeries Pre n u - reciprocalProfileSeriesExpansion Pre n p u) +
            Complex.I * (reciprocalSampledSeries Pim n u - reciprocalProfileSeriesExpansion Pim n p u) := by
        ring
      rw [hsub, hid_re, hid_im, ← tsum_mul_left, ← hsum_re.tsum_add (hsum_im.mul_left Complex.I)]
      refine tsum_congr fun k => by ring
    have hterm_sqrt2 (k : ℕ) :
        ‖(((rRe k : ℝ) : ℂ) + Complex.I * ((rIm k : ℝ) : ℂ)) * u ^ (k + 1)‖ ≤
          Real.sqrt 2 * reciprocalRemainderMajorant C R r L n p k := by
      rw [norm_mul, norm_pow]
      have hz_norm : ‖((rRe k : ℝ) : ℂ) + Complex.I * ((rIm k : ℝ) : ℂ)‖ =
          Real.sqrt ((rRe k) ^ 2 + (rIm k) ^ 2) := by
        rw [Complex.norm_def, Complex.normSq_apply]
        simp [sq]
      rw [hz_norm]
      have hM := reciprocalRemainderMajorant_nonneg hC.le hR.le hr L n p k
      have hu_le : ‖u‖ ^ (k + 1) ≤ r ^ (k + 1) := pow_le_pow_left₀ (norm_nonneg u) hu _
      have ha1 : |rRe k| * ‖u‖ ^ (k + 1) ≤ reciprocalRemainderMajorant C R r L n p k :=
        (mul_le_mul_of_nonneg_left hu_le (abs_nonneg _)).trans (hre_bnd k)
      have ha2 : |rIm k| * ‖u‖ ^ (k + 1) ≤ reciprocalRemainderMajorant C R r L n p k :=
        (mul_le_mul_of_nonneg_left hu_le (abs_nonneg _)).trans (him_bnd k)
      have hsq1 : (rRe k * ‖u‖ ^ (k + 1)) ^ 2 ≤ (reciprocalRemainderMajorant C R r L n p k) ^ 2 := by
        have := sq_le_sq₀ (by positivity) hM |>.mpr ha1
        simpa [mul_pow, sq_abs] using this
      have hsq2 : (rIm k * ‖u‖ ^ (k + 1)) ^ 2 ≤ (reciprocalRemainderMajorant C R r L n p k) ^ 2 := by
        have := sq_le_sq₀ (by positivity) hM |>.mpr ha2
        simpa [mul_pow, sq_abs] using this
      calc
        Real.sqrt ((rRe k) ^ 2 + (rIm k) ^ 2) * ‖u‖ ^ (k + 1)
            = Real.sqrt (((rRe k) ^ 2 + (rIm k) ^ 2) * (‖u‖ ^ (k + 1)) ^ 2) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
        _ = Real.sqrt ((rRe k * ‖u‖ ^ (k + 1)) ^ 2 + (rIm k * ‖u‖ ^ (k + 1)) ^ 2) := by
          congr 1; ring
        _ ≤ Real.sqrt (2 * (reciprocalRemainderMajorant C R r L n p k) ^ 2) :=
          Real.sqrt_le_sqrt (by linarith)
        _ = Real.sqrt 2 * reciprocalRemainderMajorant C R r L n p k := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hM]
    have hnorm_sum : Summable (fun k : ℕ =>
        ‖(((rRe k : ℝ) : ℂ) + Complex.I * ((rIm k : ℝ) : ℂ)) * u ^ (k + 1)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_sqrt2 (hmaj_sum.mul_left (Real.sqrt 2))
    rw [hcomb_eq]
    calc
      ‖∑' k : ℕ, (((rRe k : ℝ) : ℂ) + Complex.I * ((rIm k : ℝ) : ℂ)) * u ^ (k + 1)‖
          ≤ ∑' k : ℕ, ‖(((rRe k : ℝ) : ℂ) + Complex.I * ((rIm k : ℝ) : ℂ)) * u ^ (k + 1)‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' k : ℕ, Real.sqrt 2 * reciprocalRemainderMajorant C R r L n p k :=
        hnorm_sum.tsum_le_tsum hterm_sqrt2 (hmaj_sum.mul_left (Real.sqrt 2))
      _ = Real.sqrt 2 * ∑' k : ℕ, reciprocalRemainderMajorant C R r L n p k := tsum_mul_left
      _ ≤ _ := mul_le_mul_of_nonneg_left hmaj_le (Real.sqrt_nonneg 2)

end ComplexPolynomialFamily

section ExplicitRateCorollary

private lemma exp_neg_le_one_sub_five_eighths {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 3 / 5) :
    Real.exp (-x) ≤ 1 - (5 / 8 : ℝ) * x := by
  have h1x : 0 < 1 + x := by linarith
  have hexp : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hinv : Real.exp (-x) ≤ (1 + x)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ h1x hexp
  have hrat : (1 + x)⁻¹ ≤ 1 - (5 / 8 : ℝ) * x := by
    rw [inv_le_iff_one_le_mul₀ h1x]
    nlinarith
  exact hinv.trans hrat

/-- **Explicit-Rate Reciprocal Gevrey-1 Corollary (no existential `∃ L`):**
with `δ = 1 - r / R ∈ (0, 1]`, selecting the explicit parameter `L = (⌈5 / δ⌉₊)^2`
yields the completely explicit uniform Gevrey-1 remainder bound
`‖q_n(u) - ∑_{s < p} A_s(u) n^{-s}‖ ≤ (4 * C / δ) * (36864 / δ^5)^p * p! / n^p`
for all `n, p ≥ 1` and `‖u‖ ≤ r < R`. -/
theorem polynomial_reciprocal_gevrey_expansion_explicit
    (P : ℕ → Polynomial ℝ) {C R r : ℝ}
    (hC : 0 < C) (hR : 0 < R) (hr : 0 ≤ r) (hrR : r < R)
    (hdegree : ∀ m, 0 < m → (P m).natDegree ≤ m)
    (hsample : ∀ m, 0 < m → ∀ k : ℕ, 0 < k →
      |(P m).eval (1 / (k : ℝ))| ≤ C * (1 / R) ^ m)
    {n p : ℕ} (hn : 0 < n) (hp : 0 < p) {u : ℂ} (hu : ‖u‖ ≤ r) :
    ‖reciprocalSampledFunction P n u - reciprocalProfileExpansion P n p u‖ ≤
      4 * C / (1 - r / R) *
        (36864 / (1 - r / R) ^ 5) ^ p * (p.factorial : ℝ) / (n : ℝ) ^ p := by
  let δ : ℝ := 1 - r / R
  have hδ_pos : 0 < δ := sub_pos.mpr ((div_lt_one hR).2 hrR)
  have hδ_le : δ ≤ 1 := by
    have : 0 ≤ r / R := div_nonneg hr hR.le
    dsimp [δ]; linarith
  let N : ℕ := Nat.ceil (5 / δ)
  have hN_ge : 5 / δ ≤ (N : ℝ) := Nat.le_ceil (5 / δ)
  have hN_pos_real : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN_ge
  have hN_pos : 0 < N := by exact_mod_cast hN_pos_real
  have hN_lt : (N : ℝ) ≤ 6 / δ := by
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 5 / δ by positivity)
    have h1δ : (1 : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ_pos).2 (by linarith)
    have h56 : 5 / δ + 1 / δ = 6 / δ := by ring
    linarith
  let L : ℕ := N ^ 2
  have hL_pos : 0 < L := pow_pos hN_pos 2
  have hsqrtL : Real.sqrt (L : ℝ) = (N : ℝ) := by
    dsimp [L]
    rw [Nat.cast_pow, Real.sqrt_sq hN_pos_real.le]
  have h2_div : 2 / Real.sqrt (L : ℝ) ≤ 2 * δ / 5 := by
    rw [hsqrtL, div_le_iff₀ hN_pos_real]
    have hmul : (5 / δ) * (2 * δ / 5) = 2 := by field_simp [hδ_pos.ne']
    have hle := mul_le_mul_of_nonneg_right hN_ge (show (0 : ℝ) ≤ 2 * δ / 5 by positivity)
    linarith
  have hrR_exp : r / R ≤ Real.exp (-δ) := by
    have := Real.add_one_le_exp (-δ)
    dsimp [δ] at this ⊢
    linarith
  let σ : ℝ := (r / R) * Real.exp (2 / Real.sqrt (L : ℝ))
  have hσ_le_exp : σ ≤ Real.exp (-(3 * δ / 5)) := by
    calc
      σ = (r / R) * Real.exp (2 / Real.sqrt (L : ℝ)) := rfl
      _ ≤ Real.exp (-δ) * Real.exp (2 * δ / 5) :=
        mul_le_mul hrR_exp (Real.exp_le_exp.mpr h2_div) (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (-δ + 2 * δ / 5) := (Real.exp_add _ _).symm
      _ = Real.exp (-(3 * δ / 5)) := by congr 1; ring
  have hσ_le : σ ≤ 1 - (3 / 8 : ℝ) * δ := by
    have h := exp_neg_le_one_sub_five_eighths (show (0 : ℝ) ≤ 3 * δ / 5 by positivity) (by linarith)
    linarith
  have hσ_lt : σ < 1 := by linarith
  have hd_ge : (3 / 8 : ℝ) * δ ≤ 1 - σ := by linarith
  have hd_pos : 0 < 1 - σ := sub_pos.mpr hσ_lt
  have hL_le : (L : ℝ) ≤ 36 / δ ^ 2 := by
    dsimp [L]
    rw [Nat.cast_pow]
    calc
      (N : ℝ) ^ 2 ≤ (6 / δ) ^ 2 := pow_le_pow_left₀ hN_pos_real.le hN_lt 2
      _ = 36 / δ ^ 2 := by rw [div_pow]; norm_num
  have hmain := (polynomial_reciprocal_gevrey_expansion_of_param
    P L hC hR hr hrR hL_pos hdegree hsample hσ_lt hn hp hu).2.2
  have hpref : 7 * C / (6 * (1 - σ)) ≤ 4 * C / δ := by
    calc
      7 * C / (6 * (1 - σ)) ≤ 7 * C / (6 * ((3 / 8 : ℝ) * δ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = (28 / 9 : ℝ) * (C / δ) := by field_simp [hδ_pos.ne']; ring
      _ ≤ 4 * (C / δ) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 4 * C / δ := by ring
  have hbase : 54 * (L : ℝ) / (1 - σ) ^ 3 ≤ 36864 / δ ^ 5 := by
    have hd3 : ((3 / 8 : ℝ) * δ) ^ 3 ≤ (1 - σ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hd_ge 3
    calc
      54 * (L : ℝ) / (1 - σ) ^ 3
          ≤ 54 * (36 / δ ^ 2) / ((3 / 8 : ℝ) * δ) ^ 3 :=
        div_le_div₀ (by positivity) (by gcongr) (by positivity) hd3
      _ = 36864 / δ ^ 5 := by
        rw [mul_pow]
        field_simp [hδ_pos.ne']
        norm_num
  refine hmain.trans ?_
  change 7 * C / (6 * (1 - σ)) * (54 * (L : ℝ) / (1 - σ) ^ 3) ^ p * (p.factorial : ℝ) / (n : ℝ) ^ p ≤
    4 * C / δ * (36864 / δ ^ 5) ^ p * (p.factorial : ℝ) / (n : ℝ) ^ p
  gcongr

end ExplicitRateCorollary

end Mathematics212
