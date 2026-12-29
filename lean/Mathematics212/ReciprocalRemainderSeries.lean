import Mathematics212.ReciprocalTaylorRemainder
import Mathematics212.ReciprocalGevreyMajorant

/-!
# Absolute weighted reciprocal remainder series

The two finite degree regimes are dominated by a single additive majorant
`reciprocalRemainderMajorant` that depends only on `(C, R, r, L, n, p)` (not on `P`),
yielding the tightened Gevrey-1 constant `(7 * C / (6 * d)) * (54 * L / d^3)^p * p! / n^p`.
-/

noncomputable section
namespace Mathematics212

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
  let S := (C * (8 * (L : ℝ)) ^ p / ((2 * p).factorial : ℝ)) *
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
  let S := (C * (8 * (L : ℝ)) ^ p / ((2 * p).factorial : ℝ)) * ((m : ℝ) ^ (3 * p) * σ ^ m)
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
            (8 * (L : ℝ)) ^ p * (m : ℝ) ^ (3 * p) /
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

/-- Summability and tightened Gevrey-1 total bound `(7 * C / (6 * d)) * (54 * L / d^3)^p * p! / n^p`
for `reciprocalRemainderMajorant`. -/
theorem reciprocalRemainderMajorant_summable_and_le
    (L n p : ℕ) {C R r : ℝ}
    (hC : 0 < C) (hR : 0 < R) (hr : 0 ≤ r) (hn : 0 < n) (hp : 0 < p)
    (hσ : (r / R) * Real.exp (2 / Real.sqrt (L : ℝ)) < 1) :
    Summable (reciprocalRemainderMajorant C R r L n p) ∧
    (∑' k : ℕ, reciprocalRemainderMajorant C R r L n p k) ≤
      7 * C / (6 * (1 - (r / R) * Real.exp (2 / Real.sqrt (L : ℝ)))) *
        (54 * (L : ℝ) /
          (1 - (r / R) * Real.exp (2 / Real.sqrt (L : ℝ))) ^ 3) ^ p *
            (p.factorial : ℝ) / (n : ℝ) ^ p := by
  let σ := (r / R) * Real.exp (2 / Real.sqrt (L : ℝ))
  let d := 1 - σ
  have hσ0 : 0 ≤ σ := mul_nonneg (div_nonneg hr hR.le) (Real.exp_pos _).le
  have hd : 0 < d := sub_pos.mpr hσ
  have hd1 : d ≤ 1 := by dsimp [d]; linarith
  have hd2 : d ^ 2 ≤ 1 := by nlinarith
  have hnpos : (0 : ℝ) < (n : ℝ) ^ p := by positivity
  let S : ℕ → ℝ := fun k => (C * (8 * (L : ℝ)) ^ p / ((2 * p).factorial : ℝ)) *
    (((k + 1 : ℕ) : ℝ) ^ (3 * p) * σ ^ (k + 1))
  let T : ℕ → ℝ := fun k => C * (L : ℝ) ^ p * (((k + 1 : ℕ) : ℝ) ^ p * σ ^ (k + 1))
  let U : ℕ → ℝ := fun k => C * (L : ℝ) ^ p * ∑ s ∈ Finset.range p, (4 : ℝ) ^ s *
    ((((k + 1 : ℕ) : ℝ) ^ (p + 2 * s) * σ ^ (k + 1)) / ((2 * s).factorial : ℝ))
  obtain ⟨hS, bS⟩ := cubic_geometric_gevrey_majorant_of_scale S p hC.le
    (by norm_num : (0 : ℝ) ≤ 8) (Nat.cast_nonneg L) hσ0 hσ
    (fun k => by dsimp [S]; positivity) (fun _ => le_rfl)
  obtain ⟨hmoment, bmoment⟩ := geometric_power_moment p hσ0 hσ
  have hT : Summable T := hmoment.mul_left (C * (L : ℝ) ^ p)
  obtain ⟨hmixed, bmixed⟩ := reciprocal_mixed_remainder_series p hσ0 hσ
  have hU : Summable U := hmixed.mul_left (C * (L : ℝ) ^ p)
  let H := C / d * (54 * (L : ℝ) / d ^ 3) ^ p * (p.factorial : ℝ)
  have hH_nn : 0 ≤ H := by dsimp [H]; positivity
  have bS' : (∑' k, S k) ≤ H := by
    simpa only [H, d, σ, show (27 / 4 : ℝ) * 8 * (L : ℝ) = 54 * (L : ℝ) by ring] using bS
  have bT : (∑' k, T k) ≤ (1 / 54 : ℝ) * H := by
    change (∑' k, C * (L : ℝ) ^ p * _) ≤ _
    rw [tsum_mul_left]
    have hbaseT : (L : ℝ) / d ≤ (1 / 54 : ℝ) * (54 * (L : ℝ) / d ^ 3) := by
      have hLp : 0 ≤ (L : ℝ) := Nat.cast_nonneg L
      calc
        (L : ℝ) / d = ((L : ℝ) * d ^ 2) / d ^ 3 := by field_simp [hd.ne']
        _ ≤ (L : ℝ) / d ^ 3 := div_le_div_of_nonneg_right (by nlinarith) (by positivity)
        _ = (1 / 54 : ℝ) * (54 * (L : ℝ) / d ^ 3) := by ring
    have hpow54 : ((1 / 54 : ℝ) ^ p) ≤ 1 / 54 := by
      obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
      rw [pow_succ']
      exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
    calc
      _ ≤ C * (L : ℝ) ^ p * ((p.factorial : ℝ) / d ^ (p + 1)) :=
        mul_le_mul_of_nonneg_left bmoment (by positivity)
      _ = C / d * ((L : ℝ) / d) ^ p * (p.factorial : ℝ) := by
        rw [div_pow, pow_succ]; field_simp [hd.ne']
      _ ≤ C / d * ((1 / 54 : ℝ) * (54 * (L : ℝ) / d ^ 3)) ^ p * (p.factorial : ℝ) := by gcongr
      _ = (1 / 54 : ℝ) ^ p * H := by dsimp [H]; rw [mul_pow]; ring
      _ ≤ (1 / 54 : ℝ) * H := mul_le_mul_of_nonneg_right hpow54 hH_nn
  have bU : (∑' k, U k) ≤ (1 / 8 : ℝ) * H := by
    change (∑' k, C * (L : ℝ) ^ p * _) ≤ _
    rw [tsum_mul_left]
    calc
      _ ≤ C * (L : ℝ) ^ p * (1 / (8 * d) * (27 / d ^ 3) ^ p * (p.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left bmixed (by positivity)
      _ = (1 / 8 : ℝ) * (C / d * (27 * (L : ℝ) / d ^ 3) ^ p * (p.factorial : ℝ)) := by
        have hp27 : (L : ℝ) ^ p * (27 / d ^ 3) ^ p = (27 * (L : ℝ) / d ^ 3) ^ p := by
          rw [← mul_pow]; congr 1; ring
        calc
          _ = (1 / 8 : ℝ) * (C / d * ((L : ℝ) ^ p * (27 / d ^ 3) ^ p) * (p.factorial : ℝ)) := by
            field_simp [hd.ne']
          _ = _ := by rw [hp27]
      _ ≤ (1 / 8 : ℝ) * H := by
        dsimp [H]
        gcongr
        norm_num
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
    _ = 7 * C / (6 * d) * (54 * (L : ℝ) / d ^ 3) ^ p * (p.factorial : ℝ) / (n : ℝ) ^ p := by
      dsimp [H]; field_simp [hd.ne', hnpos.ne']

/-- Original sample and degree hypotheses imply convergence and the tightened
uniform Gevrey-1 bound `(7 * C / (6 * d)) * (54 * L / d^3)^p * p! / n^p` for the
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
        (54 * (L : ℝ) /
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

end Mathematics212
