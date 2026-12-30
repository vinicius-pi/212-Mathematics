import Mathematics212.Remez.Inequality
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Unified Antitone-Gap Grid Remez Inequality and Discrete-Grid Specializations

Factors the discrete Rolle gap-counting measure bound and outer-measure Remez inequality
into a single theorem `polynomial_antitone_gap_grid_remez` valid for every strictly
decreasing null sequence `g : ℕ → ℝ` with antitone gaps `g n - g (n + 1)`.

Specializations derived directly from the unified theorem:
* **Harmonic / reciprocal grid `{1 / n}`:**
  - `polynomial_reciprocal_good_measure`: `1 / (k + m) ≤ volume.real E` on `[0, 1 / k]`;
  - `polynomial_reciprocal_remez_argument`: Remez argument `≤ 1 + 2 / L`;
  - `polynomial_reciprocal_remez_exponential_bound`: `|P(x)| ≤ exp(2m / √L) * B`;
  - `polynomial_reciprocal_endpoint_factorial_bound`,
    `polynomial_reciprocal_sharp_interval_factorial_bound`, and
    `polynomial_reciprocal_sample_factorial_bound`: sharp V. A. Markov (1892) `4 * L`
    factorial derivative bounds uniformly on all of `[0, 1 / (L * m)]`.
* **Fractional-power grid `{n^(-α)}` (`α > 0`):**
  - `polynomial_fractional_good_measure`: `(k + m)^(-α) ≤ volume.real E` on `[0, k^(-α)]`;
  - `fractional_remez_chebyshev_envelope` and `fractional_remez_discharged` (`0 < α ≤ 1`);
  - `polynomial_fractional_remez_exponential_le_one` (`0 < α ≤ 1`, `L ≥ 1`);
  - `polynomial_fractional_remez_exponential_all_pos` (all `α > 0`, `L ≥ α`).
-/

namespace Mathematics212

open Polynomial Real MeasureTheory Set Filter Topology

section AntitoneGapCore

private lemma interval_overshoot_deriv_root
    (P : Polynomial ℝ) (a b B t : ℝ)
    (hB : 0 ≤ B) (ht : t ∈ Ioo a b)
    (ha : |P.eval a| ≤ B) (hb : |P.eval b| ≤ B)
    (hbad : B < |P.eval t|) :
    ∃ c ∈ Ioo a b, P.derivative.eval c = 0 := by
  have haSq : (P.eval a) ^ 2 ≤ B ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hB).2 ha
  have hbSq : (P.eval b) ^ 2 ≤ B ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hB).2 hb
  have htSq : B ^ 2 < (P.eval t) ^ 2 := by
    simpa only [sq_abs] using (sq_lt_sq₀ hB (abs_nonneg _)).2 hbad
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc a b).Nonempty from ⟨t, ht.1.le, ht.2.le⟩)
    (P.continuous.pow 2).continuousOn
  have hcSq : B ^ 2 < (P.eval c) ^ 2 := lt_of_lt_of_le htSq (hmax ⟨ht.1.le, ht.2.le⟩)
  have hca : a < c := lt_of_le_of_ne hc.1 fun h => by subst h; linarith
  have hcb : c < b := lt_of_le_of_ne hc.2 fun h => by subst h; linarith
  have hcP : P.eval c ≠ 0 := by
    intro hz
    rw [hz] at hcSq
    nlinarith [sq_nonneg B]
  have hd : 2 * P.eval c * P.derivative.eval c = 0 := by
    simpa using (hmax.isLocalMax (Icc_mem_nhds hca hcb)).hasDerivAt_eq_zero
      ((P.hasDerivAt c).pow 2)
  exact ⟨c, ⟨hca, hcb⟩, (mul_eq_zero.mp hd).resolve_left (mul_ne_zero (by norm_num) hcP)⟩

private lemma antitone_step_ge {f : ℕ → ℝ} {k : ℕ}
    (hstep : ∀ n, k ≤ n → f (n + 1) ≤ f n) {i j : ℕ} (hi : k ≤ i) (hij : i ≤ j) :
    f j ≤ f i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => simp
  | succ d ih =>
    exact (hstep (i + d) (by omega)).trans (ih (by omega))

private lemma strictAnti_step_ge {g : ℕ → ℝ} {k : ℕ}
    (hstep : ∀ n, k ≤ n → g (n + 1) < g n) {i j : ℕ} (hi : k ≤ i) (hij : i < j) :
    g j < g i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hij)
  induction d with
  | zero => exact hstep i hi
  | succ d ih =>
    have h1 : g (i + 1 + d + 1) < g (i + 1 + d) := hstep (i + 1 + d) (by omega)
    exact h1.trans (ih (by omega))

private lemma grid_pos_of_tendsto_zero {g : ℕ → ℝ} {k : ℕ}
    (hdec : ∀ n, k ≤ n → g (n + 1) < g n)
    (htend : Tendsto g atTop (𝓝 0)) {n : ℕ} (hn : k ≤ n) :
    0 < g n := by
  have hle : (0 : ℝ) ≤ g (n + 1) := by
    refine le_of_tendsto htend ?_
    filter_upwards [Filter.eventually_ge_atTop (n + 1)] with j hj
    rcases eq_or_lt_of_le hj with rfl | hlt
    · exact le_rfl
    · exact (strictAnti_step_ge hdec (by omega) hlt).le
  exact lt_of_le_of_lt hle (hdec n hn)

private lemma antitone_finset_sum_le_initial {f : ℕ → ℝ} {k m : ℕ}
    (hnonneg : ∀ n, k ≤ n → 0 ≤ f n)
    (hanti : ∀ n, k ≤ n → f (n + 1) ≤ f n)
    (T : Finset ℕ) (hTk : ∀ j ∈ T, k ≤ j) (hcard : T.card ≤ m) :
    ∑ j ∈ T, f j ≤ ∑ i ∈ Finset.range m, f (k + i) := by
  let e : Fin T.card ↪o ℕ := T.orderEmbOfFin rfl
  have hge : ∀ i : Fin T.card, k + i.1 ≤ e i := by
    intro ⟨i, hi⟩
    induction i with
    | zero =>
      simp only [add_zero]
      exact hTk _ (Finset.orderEmbOfFin_mem T rfl ⟨0, hi⟩)
    | succ i ih =>
      have hlt : e ⟨i, Nat.lt_of_succ_lt hi⟩ < e ⟨i + 1, hi⟩ :=
        e.strictMono (show (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin T.card) < ⟨i + 1, hi⟩ from Nat.lt_succ_self i)
      have hprev : k + i ≤ e ⟨i, Nat.lt_of_succ_lt hi⟩ := ih (Nat.lt_of_succ_lt hi)
      change k + (i + 1) ≤ e ⟨i + 1, hi⟩
      omega
  have hsum_eq : ∑ j ∈ T, f j = ∑ i : Fin T.card, f (e i) := by
    have hbij : ∑ i : Fin T.card, f (e i) = ∑ j ∈ T, f j :=
      Finset.sum_nbij (fun i : Fin T.card => e i)
        (fun i _ => Finset.orderEmbOfFin_mem T rfl i)
        (fun _ _ _ _ h => e.injective h)
        (fun j hj => by
          have hj' : j ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hj
          obtain ⟨i, rfl⟩ := hj'
          exact ⟨i, Finset.mem_univ i, rfl⟩)
        (fun _ _ => rfl)
    exact hbij.symm
  rw [hsum_eq]
  calc
    ∑ i : Fin T.card, f (e i)
        ≤ ∑ i : Fin T.card, f (k + i.1) :=
      Finset.sum_le_sum fun i _ => antitone_step_ge hanti (by omega) (hge i)
    _ = ∑ i ∈ Finset.range T.card, f (k + i) := by
      rw [Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp [Finset.mem_range.mp hi]
    _ ≤ ∑ i ∈ Finset.range m, f (k + i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hcard)
        (fun i _ _ => hnonneg (k + i) (by omega))

private lemma gap_sum_telescope (g : ℕ → ℝ) (k m : ℕ) :
    ∑ i ∈ Finset.range m, (g (k + i) - g (k + i + 1)) = g k - g (k + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hadd : k + (m + 1) = k + m + 1 := by omega
    rw [hadd]
    ring

/-- **Unified Antitone-Gap Good-Set Measure Bound:**
for any sequence `g : ℕ → ℝ` that is strictly decreasing from index `k`, tends to `0`,
and has antitone gaps `g (n + 1) - g (n + 2) ≤ g n - g (n + 1)` for `n ≥ k`, if `P` has
`P.natDegree ≤ m` and `|P.eval (g n)| ≤ B` (`0 ≤ B`) for all `n ≥ k`, then the good set
`E = {t ∈ [0, g k] | |P.eval t| ≤ B}` satisfies `g (k + m) ≤ volume.real E`. -/
theorem polynomial_antitone_gap_good_measure
    (g : ℕ → ℝ) (P : Polynomial ℝ) (B : ℝ) (k m : ℕ)
    (hB : 0 ≤ B)
    (hdec : ∀ n, k ≤ n → g (n + 1) < g n)
    (hgap : ∀ n, k ≤ n → g (n + 1) - g (n + 2) ≤ g n - g (n + 1))
    (htend : Tendsto g atTop (𝓝 0))
    (hdeg : P.natDegree ≤ m)
    (hsample : ∀ n, k ≤ n → |P.eval (g n)| ≤ B) :
    g (k + m) ≤ volume.real {t : ℝ | t ∈ Icc (0 : ℝ) (g k) ∧ |P.eval t| ≤ B} := by
  classical
  have hgk_pos : 0 < g k := grid_pos_of_tendsto_zero hdec htend le_rfl
  let I : Set ℝ := Icc (0 : ℝ) (g k)
  let E : Set ℝ := {t : ℝ | t ∈ I ∧ |P.eval t| ≤ B}
  let bad : Set ℝ := {t : ℝ | t ∈ I ∧ B < |P.eval t|}
  have hE_meas : MeasurableSet E :=
    measurableSet_Icc.inter (isClosed_le P.continuous.abs continuous_const).measurableSet
  have hfinI : volume I ≠ ⊤ := by dsimp [I]; simp
  have hpart : volume.real E + volume.real bad = g k := by
    have h := measureReal_inter_add_sdiff (μ := volume) (s := I) (t := E) hE_meas hfinI
    have hint : I ∩ E = E := Set.inter_eq_right.mpr fun _ ht => ht.1
    have hsdiff : I \ E = bad := by
      ext t
      simp only [I, E, bad, Set.mem_sdiff, Set.mem_ofPred_eq, not_and, not_le]
      exact ⟨fun ⟨ht, hn⟩ => ⟨ht, hn ht⟩, fun ⟨ht, hp⟩ => ⟨ht, fun _ => hp⟩⟩
    rw [hint, hsdiff, Real.volume_real_Icc_of_le hgk_pos.le, sub_zero] at h
    exact h
  -- Every bad point lies in a unique open gap `Ioo (g (j + 1)) (g j)` with `j ≥ k`.
  have hP0 : |P.eval 0| ≤ B := by
    have hcont : Tendsto (fun n => |P.eval (g n)|) atTop (𝓝 |P.eval 0|) :=
      (P.continuous.abs.continuousAt).tendsto.comp htend
    exact le_of_tendsto hcont (by filter_upwards [Filter.eventually_ge_atTop k] with n hn; exact hsample n hn)
  have hbad_gap : ∀ t ∈ bad, ∃ j, k ≤ j ∧ t ∈ Ioo (g (j + 1)) (g j) := by
    intro t ⟨htI, htbad⟩
    have ht_pos : 0 < t := lt_of_le_of_ne htI.1 fun h => by
      rw [← h] at htbad; linarith
    have hex : ∃ r : ℕ, g (k + r + 1) < t := by
      have hev := (tendsto_order.mp htend).2 t ht_pos
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
      exact ⟨N, hN (k + N + 1) (by omega)⟩
    let r : ℕ := Nat.find hex
    have hr_lt : g (k + r + 1) < t := Nat.find_spec hex
    have hr_le : t ≤ g (k + r) := by
      cases hr_eq : r with
      | zero => simpa using htI.2
      | succ r' =>
        have hlt_find : r' < Nat.find hex := by change r' < r; omega
        have hnot : ¬ g (k + r' + 1) < t := Nat.find_min hex hlt_find
        have heq : k + (r' + 1) = k + r' + 1 := by omega
        rw [heq]
        exact le_of_not_gt hnot
    have hr_ne : t ≠ g (k + r) := fun h => by
      rw [h] at htbad
      linarith [hsample (k + r) (by omega)]
    exact ⟨k + r, by omega, hr_lt, lt_of_le_of_ne hr_le hr_ne⟩
  -- Pairwise disjointness of open gaps `j ≥ k`.
  have hgap_uniq : ∀ i j, k ≤ i → k ≤ j → ∀ x,
      x ∈ Ioo (g (i + 1)) (g i) → x ∈ Ioo (g (j + 1)) (g j) → i = j := by
    intro i j hi hj x hxi hxj
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hle : g j ≤ g (i + 1) := by
        rcases eq_or_lt_of_le (show i + 1 ≤ j by omega) with h | h
        · rw [h]
        · exact (strictAnti_step_ge hdec (by omega) h).le
      linarith [hxi.1, hxj.2]
    · rfl
    · have hle : g i ≤ g (j + 1) := by
        rcases eq_or_lt_of_le (show j + 1 ≤ i by omega) with h | h
        · rw [h]
        · exact (strictAnti_step_ge hdec (by omega) h).le
      linarith [hxj.1, hxi.2]
  -- Every finite set of occupied gaps has cardinality `≤ P.natDegree - 1`.
  have hfin_card : ∀ S : Finset ℕ,
      (∀ j ∈ S, k ≤ j ∧ ∃ t ∈ Ioo (g (j + 1)) (g j), B < |P.eval t|) →
      S.card ≤ P.natDegree - 1 := by
    intro S hS
    by_cases hp : P.derivative = 0
    · have hconst := Polynomial.eq_C_of_derivative_eq_zero hp
      have heval (x : ℝ) : P.eval x = P.coeff 0 := by
        simpa only [Polynomial.eval_C] using congrArg (fun Q : Polynomial ℝ => Q.eval x) hconst
      have hbound : |P.coeff 0| ≤ B := by simpa only [heval] using hsample k le_rfl
      have hempty : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj => by
        obtain ⟨_, t, _, ht⟩ := hS j hj
        rw [heval] at ht
        linarith
      simp [hempty]
    · have hex (j : ℕ) (hj : j ∈ S) :
          ∃ c ∈ Ioo (g (j + 1)) (g j), P.derivative.eval c = 0 := by
        obtain ⟨hjk, t, ht, htbad⟩ := hS j hj
        exact interval_overshoot_deriv_root P (g (j + 1)) (g j) B t hB ht
          (hsample (j + 1) (by omega)) (hsample j hjk) htbad
      let c : ℕ → ℝ := fun j => if hj : j ∈ S then Classical.choose (hex j hj) else 0
      have hc (j : ℕ) (hj : j ∈ S) : c j ∈ Ioo (g (j + 1)) (g j) ∧ P.derivative.eval (c j) = 0 := by
        simpa only [c, hj, ↓reduceDIte] using Classical.choose_spec (hex j hj)
      have hcard : S.card ≤ P.derivative.roots.toFinset.card := by
        refine Finset.card_le_card_of_injOn c (fun j hj => ?_) (fun i hi j hj heq => ?_)
        · exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (hc j hj).2)
        · exact hgap_uniq i j (hS i hi).1 (hS j hj).1 (c i) (hc i hi).1 (heq ▸ (hc j hj).1)
      exact hcard.trans
        ((Multiset.toFinset_card_le _).trans
          ((Polynomial.card_roots' _).trans (Polynomial.natDegree_derivative_le P)))
  -- Collect all occupied gaps `j ≥ k` into a finite set `T` of cardinality `≤ m`.
  let A : Set ℕ := {j | k ≤ j ∧ ∃ t ∈ Ioo (g (j + 1)) (g j), B < |P.eval t|}
  have hA_fin : A.Finite := by
    by_contra hinf
    obtain ⟨S, hSA, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (P.natDegree - 1 + 1)
    have hle := hfin_card S (fun j hj => hSA hj)
    omega
  let T : Finset ℕ := hA_fin.toFinset
  have hTk : ∀ j ∈ T, k ≤ j := fun j hj => ((Set.Finite.mem_toFinset hA_fin).mp hj).1
  have hTcard : T.card ≤ m :=
    (hfin_card T (fun j hj => (Set.Finite.mem_toFinset hA_fin).mp hj)).trans
      ((Nat.sub_le _ _).trans hdeg)
  let J : ℕ → Set ℝ := fun j => Ioo (g (j + 1)) (g j)
  have hcover : bad ⊆ ⋃ j ∈ T, J j := by
    intro t ht
    obtain ⟨j, hkj, htj⟩ := hbad_gap t ht
    have hjT : j ∈ T := (Set.Finite.mem_toFinset hA_fin).mpr ⟨hkj, t, htj, ht.2⟩
    exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hjT, htj⟩⟩
  have hbounded : (⋃ j ∈ T, J j) ⊆ I := by
    intro t ht
    obtain ⟨j, hjt⟩ := mem_iUnion.mp ht
    obtain ⟨hj, htj⟩ := mem_iUnion.mp hjt
    have hkj := hTk j hj
    have hlow : 0 ≤ g (j + 1) := (grid_pos_of_tendsto_zero hdec htend (by omega)).le
    have hhi : g j ≤ g k := by
      rcases eq_or_lt_of_le hkj with rfl | hlt
      · exact le_rfl
      · exact (strictAnti_step_ge hdec le_rfl hlt).le
    exact ⟨hlow.trans htj.1.le, htj.2.le.trans hhi⟩
  have hbad_le : volume.real bad ≤ g k - g (k + m) := by
    calc
      volume.real bad
          ≤ volume.real (⋃ j ∈ T, J j) :=
        measureReal_mono hcover (measure_ne_top_of_subset hbounded hfinI)
      _ ≤ ∑ j ∈ T, volume.real (J j) := measureReal_biUnion_finset_le T J
      _ = ∑ j ∈ T, (g j - g (j + 1)) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        exact Real.volume_real_Ioo_of_le (hdec j (hTk j hj)).le
      _ ≤ ∑ i ∈ Finset.range m, (g (k + i) - g (k + i + 1)) :=
        antitone_finset_sum_le_initial
          (fun n hn => sub_nonneg.mpr (hdec n hn).le) hgap T hTk hTcard
      _ = g k - g (k + m) := gap_sum_telescope g k m
  linarith

/-- **Unified Antitone-Gap Grid Remez Inequality:**
for any strictly decreasing sequence `g : ℕ → ℝ` converging to `0` with antitone gaps
`g (n + 1) - g (n + 2) ≤ g n - g (n + 1)` (`n ≥ k`), if `P.natDegree ≤ m`, `0 ≤ B`, and
`|P.eval (g n)| ≤ B` for all `n ≥ k`, then the good set `E = {t ∈ [0, g k] | |P.eval t| ≤ B}`
has `g (k + m) ≤ volume.real E` and
`∀ x ∈ [0, g k], |P.eval x| ≤ (Chebyshev.T ℝ m).eval (2 * g k / g (k + m) - 1) * B`. -/
theorem polynomial_antitone_gap_grid_remez
    (g : ℕ → ℝ) (P : Polynomial ℝ) (B : ℝ) (k m : ℕ)
    (hB : 0 ≤ B)
    (hdec : ∀ n, k ≤ n → g (n + 1) < g n)
    (hgap : ∀ n, k ≤ n → g (n + 1) - g (n + 2) ≤ g n - g (n + 1))
    (htend : Tendsto g atTop (𝓝 0))
    (hdeg : P.natDegree ≤ m)
    (hsample : ∀ n, k ≤ n → |P.eval (g n)| ≤ B) :
    g (k + m) ≤ volume.real {t : ℝ | t ∈ Icc (0 : ℝ) (g k) ∧ |P.eval t| ≤ B} ∧
    ∀ x ∈ Icc (0 : ℝ) (g k),
      |P.eval x| ≤ (Chebyshev.T ℝ m).eval (2 * g k / g (k + m) - 1) * B := by
  let E : Set ℝ := {t : ℝ | t ∈ Icc (0 : ℝ) (g k) ∧ |P.eval t| ≤ B}
  have hmeas : g (k + m) ≤ volume.real E :=
    polynomial_antitone_gap_good_measure g P B k m hB hdec hgap htend hdeg hsample
  refine ⟨hmeas, fun x hx => ?_⟩
  have hgk_pos : 0 < g k := grid_pos_of_tendsto_zero hdec htend le_rfl
  have hgkm_pos : 0 < g (k + m) := grid_pos_of_tendsto_zero hdec htend (by omega)
  have he_pos : 0 < volume.real E := lt_of_lt_of_le hgkm_pos hmeas
  have hE_le : volume.real E ≤ g k := by
    have hm := measureReal_mono (fun _ ht => ht.1 : E ⊆ Icc (0 : ℝ) (g k))
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    rwa [Real.volume_real_Icc_of_le hgk_pos.le, sub_zero] at hm
  have hrem := remez_inequality P m hgk_pos hB hdeg (fun _ ht => ht.1) he_pos (fun _ ht => ht.2) hx
  rw [sub_zero] at hrem
  have hY_ge : 1 ≤ 2 * g k / volume.real E - 1 := by
    have h2 : 2 ≤ 2 * g k / volume.real E := (le_div_iff₀ he_pos).mpr (by linarith)
    linarith
  have hY_le : 2 * g k / volume.real E - 1 ≤ 2 * g k / g (k + m) - 1 := by
    have hdiv : 2 * g k / volume.real E ≤ 2 * g k / g (k + m) :=
      div_le_div_of_nonneg_left (by positivity) hgkm_pos hmeas
    linarith
  exact le_trans hrem (mul_le_mul_of_nonneg_right (chebyshev_T_mono_of_one_le m hY_ge hY_le) hB)

end AntitoneGapCore

section ReciprocalGrid

/-- Reciprocal-grid good-set measure lower bound, as a direct specialization of
`polynomial_antitone_gap_good_measure` to `g n = 1 / n`. -/
theorem polynomial_reciprocal_good_measure
    (P : Polynomial ℝ) (B : ℝ) (k m : ℕ) (hB : 0 < B)
    (hk : 0 < k) (hdegree : P.natDegree ≤ m)
    (hsample : ∀ n : ℕ, 0 < n → |P.eval (1 / (n : ℝ))| ≤ B) :
    (1 : ℝ) / (↑(k + m) : ℝ) ≤
      volume.real {t : ℝ | t ∈ Icc (0 : ℝ) (1 / (k : ℝ)) ∧ |P.eval t| ≤ B} := by
  refine polynomial_antitone_gap_good_measure (fun n : ℕ => (1 : ℝ) / (n : ℝ)) P B k m hB.le
    (fun n hn => ?_) (fun n hn => ?_) tendsto_one_div_atTop_nhds_zero_nat hdegree
    (fun n hn => hsample n (lt_of_lt_of_le hk hn))
  · have hn_pos : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le hk hn
    exact one_div_lt_one_div_of_lt hn_pos (by exact_mod_cast Nat.lt_succ_self n)
  · have hn_pos : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le hk hn
    have h1 : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ) =
        1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
      push_cast; field_simp; ring
    have h2 : (1 : ℝ) / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) =
        1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
      push_cast; field_simp; ring
    rw [h1, h2]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

/-- Bridge from `polynomial_reciprocal_good_measure` to the Remez argument bound `≤ 1 + 2 / L`. -/
theorem polynomial_reciprocal_remez_argument
    (P : Polynomial ℝ) (B : ℝ) (L m : ℕ)
    (hB : 0 < B) (hL : 0 < L) (hm : 0 < m)
    (hdegree : P.natDegree ≤ m)
    (hsample : ∀ n : ℕ, 0 < n → |P.eval (1 / (n : ℝ))| ≤ B) :
    2 * (1 / ((L * m : ℕ) : ℝ)) /
      volume.real {t : ℝ |
        t ∈ Icc (0 : ℝ) (1 / ((L * m : ℕ) : ℝ)) ∧ |P.eval t| ≤ B} - 1
      ≤ 1 + 2 / (L : ℝ) := by
  have hkm : 0 < L * m := Nat.mul_pos hL hm
  have hmeasure :=
    polynomial_reciprocal_good_measure P B (L * m) m hB hkm hdegree hsample
  have hmeasure' :
      1 / ((L : ℝ) * (m : ℝ) + (m : ℝ)) ≤
        volume.real {t : ℝ |
          t ∈ Icc (0 : ℝ) (1 / ((L * m : ℕ) : ℝ)) ∧ |P.eval t| ≤ B} := by
    simpa only [Nat.cast_add, Nat.cast_mul] using hmeasure
  have hrealL : (0 : ℝ) < L := by exact_mod_cast hL
  have hrealm : (0 : ℝ) < m := by exact_mod_cast hm
  have result := remez_argument_of_measure
    (L : ℝ) (m : ℝ)
    (volume.real {t : ℝ |
      t ∈ Icc (0 : ℝ) (1 / ((L * m : ℕ) : ℝ)) ∧ |P.eval t| ≤ B})
    hrealL hrealm hmeasure'
  simpa only [Nat.cast_mul] using result

/-- Reciprocal samples give a uniform exponential bound on the shrinking interval `[0, 1 / (L * m)]`. -/
theorem polynomial_reciprocal_remez_exponential_bound
    (P : Polynomial ℝ) (B : ℝ) (L m : ℕ)
    (hB : 0 < B) (hL : 0 < L) (hm : 0 < m)
    (hdegree : P.natDegree ≤ m)
    (hsample : ∀ n : ℕ, 0 < n → |P.eval (1 / (n : ℝ))| ≤ B) :
    ∀ x ∈ Set.Icc (0 : ℝ) (1 / ((L : ℝ) * (m : ℝ))),
      |P.eval x| ≤ Real.exp (2 * (m : ℝ) / Real.sqrt (L : ℝ)) * B := by
  have hLreal : (0 : ℝ) < L := by exact_mod_cast hL
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
  let E : Set ℝ := {t | t ∈ Set.Icc (0 : ℝ) (1 / ((L : ℝ) * (m : ℝ))) ∧ |P.eval t| ≤ B}
  have hmeasure : 1 / ((L : ℝ) * (m : ℝ) + (m : ℝ)) ≤ volume.real E := by
    simpa only [E, Nat.cast_add, Nat.cast_mul] using
      polynomial_reciprocal_good_measure P B (L * m) m hB (Nat.mul_pos hL hm) hdegree hsample
  have hE_le : volume.real E ≤ 1 / ((L : ℝ) * (m : ℝ)) := by
    have hm' := measureReal_mono (fun _ ht => ht.1 : E ⊆ Set.Icc (0 : ℝ) (1 / ((L : ℝ) * (m : ℝ))))
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    rw [Real.volume_real_Icc_of_le (by positivity), sub_zero] at hm'
    exact hm'
  have he_pos : 0 < volume.real E := lt_of_lt_of_le (by positivity) hmeasure
  have hT_exp := remez_chebyshev_T_le_exp m hLreal hmreal hmeasure hE_le
  intro x hx
  have hrem := remez_inequality P m (by positivity) hB.le hdegree (fun _ ht => ht.1)
    he_pos (fun _ ht => ht.2) hx
  rw [sub_zero] at hrem
  exact le_trans hrem (mul_le_mul_of_nonneg_right hT_exp hB.le)

/-- Sharp endpoint factorial derivative control at `x = 0` from reciprocal samples,
retaining the sharp `4 * L` endpoint constant. -/
theorem polynomial_reciprocal_endpoint_factorial_bound
    (P : Polynomial ℝ) (B : ℝ) (L m s : ℕ)
    (hB : 0 < B) (hL : 0 < L) (hm : 0 < m) (hs : s ≤ m)
    (hdegree : P.natDegree ≤ m)
    (hsample : ∀ n : ℕ, 0 < n → |P.eval (1 / (n : ℝ))| ≤ B) :
    |((derivative^[s]) P).eval 0| / (s.factorial : ℝ) ≤
      (Real.exp (2 * (m : ℝ) / Real.sqrt (L : ℝ)) * B) *
        (((4 * (L : ℝ)) ^ s * (m : ℝ) ^ (3 * s)) / ((2 * s).factorial : ℝ)) := by
  have hdeg : P.degree ≤ m :=
    le_trans Polynomial.degree_le_natDegree (by exact_mod_cast hdegree)
  exact markov_reciprocal_endpoint_factorial_bound P m s hm hs
    (by exact_mod_cast hL) (mul_nonneg (Real.exp_pos _).le hB.le) hdeg
    (polynomial_reciprocal_remez_exponential_bound P B L m hB hL hm hdegree hsample)

/-- Sharp factorial derivative control from reciprocal samples, uniformly on ALL of
`[0, 1 / (L * m)]`, retaining the sharp V. A. Markov (1892) `4 * L` constant for every
derivative order `s : ℕ`. -/
theorem polynomial_reciprocal_sharp_interval_factorial_bound
    (P : Polynomial ℝ) (B : ℝ) (L m s : ℕ)
    (hB : 0 < B) (hL : 0 < L) (hm : 0 < m)
    (hdegree : P.natDegree ≤ m)
    (hsample : ∀ n : ℕ, 0 < n → |P.eval (1 / (n : ℝ))| ≤ B)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / ((L : ℝ) * (m : ℝ)))) :
    |((derivative^[s]) P).eval x| / (s.factorial : ℝ) ≤
      (Real.exp (2 * (m : ℝ) / Real.sqrt (L : ℝ)) * B) *
        (((4 * (L : ℝ)) ^ s * (m : ℝ) ^ (3 * s)) / ((2 * s).factorial : ℝ)) := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hh_pos : (0 : ℝ) < 1 / ((L : ℝ) * (m : ℝ)) := by positivity
  have hM_nn : 0 ≤ Real.exp (2 * (m : ℝ) / Real.sqrt (L : ℝ)) * B :=
    mul_nonneg (Real.exp_pos _).le hB.le
  have hmarkov := markov_zero_interval_sharp_factorial_bound P m s hh_pos hm hM_nn hdegree
    (polynomial_reciprocal_remez_exponential_bound P B L m hB hL hm hdegree hsample) x hx
  refine hmarkov.trans_eq ?_
  have h4div : (4 : ℝ) / (1 / ((L : ℝ) * (m : ℝ))) = (4 * (L : ℝ)) * (m : ℝ) := by
    field_simp [hLpos.ne', hmpos.ne']
  have hpow : (m : ℝ) ^ s * (m : ℝ) ^ (2 * s) = (m : ℝ) ^ (3 * s) := by
    rw [← pow_add, show s + 2 * s = 3 * s by omega]
  rw [h4div, mul_pow]
  calc
    Real.exp (2 * (m : ℝ) / Real.sqrt (L : ℝ)) * B * ((4 * (L : ℝ)) ^ s * (m : ℝ) ^ s) *
        (m : ℝ) ^ (2 * s) / ((2 * s).factorial : ℝ)
        = (Real.exp (2 * (m : ℝ) / Real.sqrt (L : ℝ)) * B) *
            (((4 * (L : ℝ)) ^ s * ((m : ℝ) ^ s * (m : ℝ) ^ (2 * s))) /
              ((2 * s).factorial : ℝ)) := by ring
    _ = _ := by rw [hpow]

/-- Sharp factorial derivative control from reciprocal samples, uniformly on the shrinking interval,
achieving the sharp V. A. Markov (1892) `4 * L` constant on ALL of `[0, 1 / (L * m)]`. -/
theorem polynomial_reciprocal_sample_factorial_bound
    (P : Polynomial ℝ) (B : ℝ) (L m s : ℕ)
    (hB : 0 < B) (hL : 0 < L) (hm : 0 < m) (_hs : s ≤ m)
    (hdegree : P.natDegree ≤ m)
    (hsample : ∀ n : ℕ, 0 < n → |P.eval (1 / (n : ℝ))| ≤ B)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / ((L : ℝ) * (m : ℝ)))) :
    |((derivative^[s]) P).eval x| / (s.factorial : ℝ) ≤
      (Real.exp (2 * (m : ℝ) / Real.sqrt (L : ℝ)) * B) *
        (((4 * (L : ℝ)) ^ s * (m : ℝ) ^ (3 * s)) / ((2 * s).factorial : ℝ)) :=
  polynomial_reciprocal_sharp_interval_factorial_bound P B L m s hB hL hm hdegree hsample hx

end ReciprocalGrid

section FractionalPowerGrid

private lemma rpow_neg_strictAnti {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    ((n + 1 : ℕ) : ℝ) ^ (-α) < (n : ℝ) ^ (-α) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  exact Real.rpow_lt_rpow_of_neg hn_pos (by exact_mod_cast Nat.lt_succ_self n) (by linarith)

private lemma rpow_neg_antitone_gaps {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    ((n + 1 : ℕ) : ℝ) ^ (-α) - ((n + 2 : ℕ) : ℝ) ^ (-α) ≤
      (n : ℝ) ^ (-α) - ((n + 1 : ℕ) : ℝ) ^ (-α) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let f : ℝ → ℝ := fun t => t ^ (-α)
  have hderiv : ∀ t > 0, HasDerivAt f ((-α) * t ^ (-α - 1)) t := fun t ht =>
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hcont1 : ContinuousOn f (Icc (n : ℝ) (n + 1 : ℝ)) := fun t ht =>
    (hderiv t (lt_of_lt_of_le hn_pos ht.1)).continuousAt.continuousWithinAt
  have hcont2 : ContinuousOn f (Icc (n + 1 : ℝ) (n + 2 : ℝ)) := fun t ht =>
    (hderiv t (by linarith [ht.1])).continuousAt.continuousWithinAt
  obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope f (fun t => (-α) * t ^ (-α - 1))
    (show (n : ℝ) < (n : ℝ) + 1 by linarith) hcont1
    (fun t ht => hderiv t (lt_trans hn_pos ht.1))
  obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope f (fun t => (-α) * t ^ (-α - 1))
    (show (n : ℝ) + 1 < (n : ℝ) + 2 by linarith) hcont2
    (fun t ht => hderiv t (by linarith [ht.1]))
  have hc₁_pos : 0 < c₁ := lt_trans hn_pos hc₁.1
  have hc_lt : c₁ < c₂ := lt_trans hc₁.2 hc₂.1
  have hpow_le : c₂ ^ (-α - 1) ≤ c₁ ^ (-α - 1) :=
    Real.rpow_le_rpow_of_nonpos hc₁_pos hc_lt.le (by linarith)
  have hd_le : (-α) * c₁ ^ (-α - 1) ≤ (-α) * c₂ ^ (-α - 1) := by nlinarith
  have h1 : f ((n : ℝ) + 1) - f (n : ℝ) = (-α) * c₁ ^ (-α - 1) := by
    have hden : ((n : ℝ) + 1) - (n : ℝ) = 1 := by ring
    rw [hden, div_one] at hslope₁
    exact hslope₁.symm
  have h2 : f ((n : ℝ) + 2) - f ((n : ℝ) + 1) = (-α) * c₂ ^ (-α - 1) := by
    have hden : ((n : ℝ) + 2) - ((n : ℝ) + 1) = 1 := by ring
    rw [hden, div_one] at hslope₂
    exact hslope₂.symm
  push_cast
  dsimp [f] at h1 h2
  linarith

private lemma rpow_neg_tendsto_zero {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (-α)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop

/-- Fractional-power Bernoulli upper bound: `(1 + x)^α ≤ 1 + α * x` for `x ≥ 0` and `0 < α ≤ 1`. -/
theorem one_add_rpow_le_one_add_mul {α x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hx : 0 ≤ x) :
    (1 + x) ^ α ≤ 1 + α * x := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp
  · let g : ℝ → ℝ := fun t => (1 + t) ^ α - (1 + α * t)
    have hderiv : ∀ t ≥ 0, HasDerivAt g (α * (1 + t) ^ (α - 1) - α) t := by
      intro t ht
      have h1t : (1 + t : ℝ) ≠ 0 := by linarith
      have h1 : HasDerivAt (fun u : ℝ => (1 + u) ^ α) (α * (1 + t) ^ (α - 1)) t := by
        simpa using ((hasDerivAt_id t).const_add (1 : ℝ)).rpow_const (Or.inl h1t)
      have h2 : HasDerivAt (fun u : ℝ => 1 + α * u) α t := by
        simpa using ((hasDerivAt_id t).const_mul α).const_add (1 : ℝ)
      exact h1.sub h2
    have hcont : ContinuousOn g (Icc 0 x) := fun t ht =>
      (hderiv t ht.1).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun t => α * (1 + t) ^ (α - 1) - α)
      hxpos hcont (fun t ht => hderiv t ht.1.le)
    have h1c : 1 ≤ 1 + c := by linarith [hc.1]
    have hpow : (1 + c) ^ (α - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1c (by linarith)
    have hd_nonpos : α * (1 + c) ^ (α - 1) - α ≤ 0 := by nlinarith
    have hgx_sub : g x - g 0 ≤ 0 := by
      rw [hslope, sub_zero, div_le_iff₀ hxpos] at hd_nonpos
      linarith
    dsimp [g] at hgx_sub
    simp only [add_zero, Real.one_rpow, mul_zero, sub_self] at hgx_sub
    linarith

private lemma exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + 2 * x := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (sub_nonneg.mpr hx1) hx0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hconv
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  nlinarith

private lemma one_add_rpow_le_one_add_two_mul {α x : ℝ}
    (hα : 0 < α) (hx0 : 0 ≤ x) (hαx : α * x ≤ 1) :
    (1 + x) ^ α ≤ 1 + 2 * α * x := by
  have h1x : 0 < 1 + x := by linarith
  have hlog : Real.log (1 + x) ≤ x := by
    have := Real.log_le_sub_one_of_pos h1x
    linarith
  calc
    (1 + x) ^ α = Real.exp (Real.log (1 + x) * α) := Real.rpow_def_of_pos h1x α
    _ ≤ Real.exp (α * x) := Real.exp_le_exp.mpr (by nlinarith)
    _ ≤ 1 + 2 * (α * x) := exp_le_one_add_two_mul (by positivity) hαx
    _ = 1 + 2 * α * x := by ring

private lemma fractional_ratio_eq {α L m : ℝ} (hL : 0 < L) (hm : 0 < m) :
    (L * m) ^ (-α) / (L * m + m) ^ (-α) = (1 + 1 / L) ^ α := by
  have hLm : 0 < L * m := mul_pos hL hm
  have hLmm : 0 < L * m + m := by positivity
  rw [← Real.div_rpow hLm.le hLmm.le, Real.rpow_neg (by positivity),
    ← Real.inv_rpow (by positivity), inv_div]
  congr 1
  field_simp [hL.ne', hm.ne']

/-- Unconditional good-set Lebesgue measure lower bound on `[0, k^(-α)]`, obtained directly
by specializing `polynomial_antitone_gap_good_measure` to `g n = n^(-α)`. -/
theorem polynomial_fractional_good_measure
    {α : ℝ} (hα : 0 < α) (P : Polynomial ℝ) (B : ℝ) (k m : ℕ)
    (hB : 0 < B) (hk : 0 < k) (hdegree : P.natDegree ≤ m)
    (hsample : ∀ n : ℕ, 0 < n → |P.eval ((n : ℝ) ^ (-α))| ≤ B) :
    (↑(k + m) : ℝ) ^ (-α) ≤
      volume.real {t : ℝ | t ∈ Icc 0 ((k : ℝ) ^ (-α)) ∧ |P.eval t| ≤ B} :=
  polynomial_antitone_gap_good_measure (fun n : ℕ => (n : ℝ) ^ (-α)) P B k m hB.le
    (fun _ hn => rpow_neg_strictAnti hα (lt_of_lt_of_le hk hn))
    (fun _ hn => rpow_neg_antitone_gaps hα (lt_of_lt_of_le hk hn))
    (rpow_neg_tendsto_zero hα) hdegree
    (fun n hn => hsample n (lt_of_lt_of_le hk hn))

/-- Fractional Remez–Chebyshev exponential envelope for `0 < α ≤ 1`:
for `(L*m + m)^(-α) ≤ e ≤ (L*m)^(-α)` (`L > 0`, `m > 0`),
`T_m(2 (L*m)^(-α) / e - 1) ≤ exp(2 m √(α / L))`. -/
theorem fractional_remez_chebyshev_envelope
    (m : ℕ) {α L e : ℝ}
    (hm : 0 < (m : ℝ)) (hα0 : 0 < α) (hα1 : α ≤ 1) (hL : 0 < L)
    (he_low : ((L * (m : ℝ) + (m : ℝ)) ^ (-α)) ≤ e)
    (he_high : e ≤ ((L * (m : ℝ)) ^ (-α))) :
    (Chebyshev.T ℝ m).eval (2 * ((L * (m : ℝ)) ^ (-α)) / e - 1) ≤
      Real.exp (2 * (m : ℝ) * Real.sqrt (α / L)) := by
  have hLm_pos : 0 < L * (m : ℝ) := mul_pos hL hm
  have hLmm_pos : 0 < L * (m : ℝ) + (m : ℝ) := add_pos hLm_pos hm
  have he_low_pos : 0 < (L * (m : ℝ) + (m : ℝ)) ^ (-α) := Real.rpow_pos_of_pos hLmm_pos _
  have he_pos : 0 < e := lt_of_lt_of_le he_low_pos he_low
  have hratio_ge : 1 ≤ ((L * (m : ℝ)) ^ (-α)) / e := (one_le_div he_pos).mpr he_high
  have hdiv_le : ((L * (m : ℝ)) ^ (-α)) / e ≤ (1 + 1 / L) ^ α := by
    calc
      ((L * (m : ℝ)) ^ (-α)) / e
          ≤ ((L * (m : ℝ)) ^ (-α)) / ((L * (m : ℝ) + (m : ℝ)) ^ (-α)) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hLm_pos.le _) he_low_pos he_low
      _ = (1 + 1 / L) ^ α := fractional_ratio_eq hL hm
  have hbern : (1 + 1 / L) ^ α ≤ 1 + α * (1 / L) :=
    one_add_rpow_le_one_add_mul hα0 hα1 (by positivity)
  have harg_ge1 : 1 ≤ 2 * ((L * (m : ℝ)) ^ (-α)) / e - 1 := by
    have : 2 * ((L * (m : ℝ)) ^ (-α)) / e = 2 * (((L * (m : ℝ)) ^ (-α)) / e) := by ring
    linarith
  have harg_le : 2 * ((L * (m : ℝ)) ^ (-α)) / e - 1 ≤ 1 + 2 / (L / α) := by
    have h1 : ((L * (m : ℝ)) ^ (-α)) / e ≤ 1 + α * (1 / L) := hdiv_le.trans hbern
    have h2 : 2 * (1 + α * (1 / L)) - 1 = 1 + 2 / (L / α) := by
      field_simp [hL.ne', hα0.ne']; ring
    calc
      2 * ((L * (m : ℝ)) ^ (-α)) / e - 1
          = 2 * (((L * (m : ℝ)) ^ (-α)) / e) - 1 := by ring
      _ ≤ 2 * (1 + α * (1 / L)) - 1 := by linarith
      _ = 1 + 2 / (L / α) := h2
  have hL'_pos : 0 < L / α := div_pos hL hα0
  have hsqrt : (1 : ℝ) / Real.sqrt (L / α) = Real.sqrt (α / L) := by
    rw [one_div, ← Real.sqrt_inv, inv_div]
  calc
    (Chebyshev.T ℝ m).eval (2 * ((L * (m : ℝ)) ^ (-α)) / e - 1)
        ≤ (Chebyshev.T ℝ m).eval (1 + 2 / (L / α)) :=
      chebyshev_T_mono_of_one_le m harg_ge1 harg_le
    _ ≤ Real.exp (2 * (m : ℝ) / Real.sqrt (L / α)) :=
      chebyshev_T_one_add_two_div_le_exp m hL'_pos
    _ = Real.exp (2 * (m : ℝ) * Real.sqrt (α / L)) := by
      congr 1; rw [div_eq_mul_inv, ← one_div, hsqrt]

/-- Discharges both measure bounds of `fractional_remez_chebyshev_envelope` at `k = L * m`
directly from degree and fractional-grid sample bounds. -/
theorem fractional_remez_discharged
    (m L : ℕ) {α B : ℝ} (P : Polynomial ℝ)
    (hm : 0 < m) (hL : 0 < L) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hB : 0 < B) (hdegree : P.natDegree ≤ m)
    (hsample : ∀ n : ℕ, 0 < n → |P.eval ((n : ℝ) ^ (-α))| ≤ B) :
    Polynomial.eval
        (2 * ((L : ℝ) * m) ^ (-α) /
          volume.real {t : ℝ | t ∈ Icc 0 (((L : ℝ) * m) ^ (-α)) ∧ |P.eval t| ≤ B} - 1)
        (Polynomial.Chebyshev.T ℝ m) ≤
      Real.exp (2 * m * √(α / L)) := by
  let k := L * m
  have hk : 0 < k := Nat.mul_pos hL hm
  have hlow_nat := polynomial_fractional_good_measure hα0 P B k m hB hk hdegree hsample
  dsimp [k] at hlow_nat
  rw [Nat.cast_add, Nat.cast_mul] at hlow_nat
  have hhigh :
      volume.real {t : ℝ | t ∈ Icc 0 (((L : ℝ) * m) ^ (-α)) ∧ |P.eval t| ≤ B} ≤
        ((L : ℝ) * m) ^ (-α) := by
    calc
      volume.real {t : ℝ | t ∈ Icc 0 (((L : ℝ) * m) ^ (-α)) ∧ |P.eval t| ≤ B} ≤
          volume.real (Icc (0 : ℝ) (((L : ℝ) * m) ^ (-α))) :=
        measureReal_mono (fun _ ht => ht.1) (by simp)
      _ = ((L : ℝ) * m) ^ (-α) := by
        rw [Real.volume_real_Icc_of_le (by positivity : (0 : ℝ) ≤ ((L : ℝ) * m) ^ (-α)), sub_zero]
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast hL
  exact fractional_remez_chebyshev_envelope m hm_pos hα0 hα1 hL_pos hlow_nat hhigh

/-- **Fractional-grid `{n^(-α)}` Remez exponential envelope for `0 < α ≤ 1`:**
for any `L, m ≥ 1`, `0 < α ≤ 1`, `0 ≤ B`, `P.natDegree ≤ m`, and
`∀ n ≥ L * m, |P.eval (n^(-α))| ≤ B`, we have on `[0, (L * m)^(-α)]`:
`|P.eval x| ≤ exp(2 * m * √(α / L)) * B`. -/
theorem polynomial_fractional_remez_exponential_le_one
    (P : Polynomial ℝ) (B : ℝ) (L m : ℕ) {α : ℝ}
    (hB : 0 ≤ B) (hL : 0 < L) (hm : 0 < m) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hdeg : P.natDegree ≤ m)
    (hsample : ∀ n, L * m ≤ n → |P.eval ((n : ℝ) ^ (-α))| ≤ B) :
    ∀ x ∈ Icc (0 : ℝ) (((L : ℝ) * (m : ℝ)) ^ (-α)),
      |P.eval x| ≤ Real.exp (2 * (m : ℝ) * Real.sqrt (α / (L : ℝ))) * B := by
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast hL
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hkm : 1 ≤ L * m := Nat.mul_pos hL hm
  have hrem := (polynomial_antitone_gap_grid_remez (fun n : ℕ => (n : ℝ) ^ (-α)) P B (L * m) m
    hB (fun n hn => rpow_neg_strictAnti hα0 (hkm.trans hn))
    (fun n hn => rpow_neg_antitone_gaps hα0 (hkm.trans hn))
    (rpow_neg_tendsto_zero hα0) hdeg hsample).2
  intro x hx
  have hx' : x ∈ Icc (0 : ℝ) (((L * m : ℕ) : ℝ) ^ (-α)) := by simpa [Nat.cast_mul] using hx
  have hPx := hrem x hx'
  rw [Nat.cast_add, Nat.cast_mul, mul_div_assoc, fractional_ratio_eq hL_pos hm_pos] at hPx
  have harg_ge : 1 ≤ 2 * (1 + 1 / (L : ℝ)) ^ α - 1 := by
    have h1 : (1 : ℝ) ≤ (1 + 1 / (L : ℝ)) ^ α :=
      Real.one_le_rpow (by linarith [show (0 : ℝ) < 1 / (L : ℝ) by positivity]) hα0.le
    linarith
  have harg_le : 2 * (1 + 1 / (L : ℝ)) ^ α - 1 ≤ 1 + 2 / ((L : ℝ) / α) := by
    have hbern := one_add_rpow_le_one_add_mul hα0 hα1 (show (0 : ℝ) ≤ 1 / (L : ℝ) by positivity)
    have hid : 2 * (1 + α * (1 / (L : ℝ))) - 1 = 1 + 2 / ((L : ℝ) / α) := by
      field_simp [hL_pos.ne', hα0.ne']; ring
    linarith
  have hT_le : (Chebyshev.T ℝ m).eval (2 * (1 + 1 / (L : ℝ)) ^ α - 1) ≤
      Real.exp (2 * (m : ℝ) * Real.sqrt (α / (L : ℝ))) := by
    calc
      (Chebyshev.T ℝ m).eval (2 * (1 + 1 / (L : ℝ)) ^ α - 1)
          ≤ (Chebyshev.T ℝ m).eval (1 + 2 / ((L : ℝ) / α)) :=
        chebyshev_T_mono_of_one_le m harg_ge harg_le
      _ ≤ Real.exp (2 * (m : ℝ) / Real.sqrt ((L : ℝ) / α)) :=
        chebyshev_T_one_add_two_div_le_exp m (div_pos hL_pos hα0)
      _ = Real.exp (2 * (m : ℝ) * Real.sqrt (α / (L : ℝ))) := by
        congr 1
        rw [Real.sqrt_div hL_pos.le, Real.sqrt_div hα0.le]
        field_simp [(Real.sqrt_pos.mpr hL_pos).ne', (Real.sqrt_pos.mpr hα0).ne']
  exact le_trans hPx (mul_le_mul_of_nonneg_right hT_le hB)

/-- **Fractional-grid `{n^(-α)}` Remez exponential envelope for ALL `α > 0` (`L ≥ α`):**
for any `α > 0`, `L, m ≥ 1` with `α ≤ L`, `0 ≤ B`, `P.natDegree ≤ m`, and
`∀ n ≥ L * m, |P.eval (n^(-α))| ≤ B`, we have on `[0, (L * m)^(-α)]`:
`|P.eval x| ≤ exp(2 * m * √(2 * α / L)) * B`. -/
theorem polynomial_fractional_remez_exponential_all_pos
    (P : Polynomial ℝ) (B : ℝ) (L m : ℕ) {α : ℝ}
    (hB : 0 ≤ B) (hL : 0 < L) (hm : 0 < m) (hα : 0 < α) (hαL : α ≤ (L : ℝ))
    (hdeg : P.natDegree ≤ m)
    (hsample : ∀ n, L * m ≤ n → |P.eval ((n : ℝ) ^ (-α))| ≤ B) :
    ∀ x ∈ Icc (0 : ℝ) (((L : ℝ) * (m : ℝ)) ^ (-α)),
      |P.eval x| ≤ Real.exp (2 * (m : ℝ) * Real.sqrt (2 * α / (L : ℝ))) * B := by
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast hL
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hkm : 1 ≤ L * m := Nat.mul_pos hL hm
  have hrem := (polynomial_antitone_gap_grid_remez (fun n : ℕ => (n : ℝ) ^ (-α)) P B (L * m) m
    hB (fun n hn => rpow_neg_strictAnti hα (hkm.trans hn))
    (fun n hn => rpow_neg_antitone_gaps hα (hkm.trans hn))
    (rpow_neg_tendsto_zero hα) hdeg hsample).2
  intro x hx
  have hx' : x ∈ Icc (0 : ℝ) (((L * m : ℕ) : ℝ) ^ (-α)) := by simpa [Nat.cast_mul] using hx
  have hPx := hrem x hx'
  rw [Nat.cast_add, Nat.cast_mul, mul_div_assoc, fractional_ratio_eq hL_pos hm_pos] at hPx
  have harg_ge : 1 ≤ 2 * (1 + 1 / (L : ℝ)) ^ α - 1 := by
    have h1 : (1 : ℝ) ≤ (1 + 1 / (L : ℝ)) ^ α :=
      Real.one_le_rpow (by linarith [show (0 : ℝ) < 1 / (L : ℝ) by positivity]) hα.le
    linarith
  have harg_le : 2 * (1 + 1 / (L : ℝ)) ^ α - 1 ≤ 1 + 2 / ((L : ℝ) / (2 * α)) := by
    have hαx : α * (1 / (L : ℝ)) ≤ 1 := by
      rw [mul_one_div, div_le_one hL_pos]
      exact hαL
    have hbd := one_add_rpow_le_one_add_two_mul hα (by positivity) hαx
    have hid : 2 * (1 + 2 * α * (1 / (L : ℝ))) - 1 = 1 + 2 / ((L : ℝ) / (2 * α)) := by
      field_simp [hL_pos.ne', hα.ne']; ring
    linarith
  have hT_le : (Chebyshev.T ℝ m).eval (2 * (1 + 1 / (L : ℝ)) ^ α - 1) ≤
      Real.exp (2 * (m : ℝ) * Real.sqrt (2 * α / (L : ℝ))) := by
    calc
      (Chebyshev.T ℝ m).eval (2 * (1 + 1 / (L : ℝ)) ^ α - 1)
          ≤ (Chebyshev.T ℝ m).eval (1 + 2 / ((L : ℝ) / (2 * α))) :=
        chebyshev_T_mono_of_one_le m harg_ge harg_le
      _ ≤ Real.exp (2 * (m : ℝ) / Real.sqrt ((L : ℝ) / (2 * α))) :=
        chebyshev_T_one_add_two_div_le_exp m (by positivity)
      _ = Real.exp (2 * (m : ℝ) * Real.sqrt (2 * α / (L : ℝ))) := by
        congr 1
        rw [Real.sqrt_div hL_pos.le, Real.sqrt_div (by positivity : 0 ≤ 2 * α)]
        field_simp [(Real.sqrt_pos.mpr hL_pos).ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * α)).ne']
  exact le_trans hPx (mul_le_mul_of_nonneg_right hT_le hB)

end FractionalPowerGrid

end Mathematics212
