import Mathematics212.Markov.AffineTransport
import Mathematics212.Markov.HigherInterior
import Mathematics212.Markov.Interior
import Mathematics212.Remez.ChebyshevEnvelope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real

/-!
# Outer-Measure Remez Inequality, Exterior Remez, and Sharpness

Formalizes the classical Remez inequality on arbitrary compact intervals `[a, b]` (`a < b`)
without any measurability hypothesis on the good subset `E ⊆ [a, b]` (using Lebesgue outer
measure `volume.real E` directly), together with its exterior form, exact sharpness witness,
and exponential / Markov corollaries:

* `remez_exterior_inequality`: for `E ⊆ [a, b]` with `0 < volume.real E` and any `x ≥ b`,
  `|P.eval x| ≤ (Polynomial.Chebyshev.T ℝ n).eval (2 * (x - a) / volume.real E - 1) * B`.
* `remez_inequality`: for `E ⊆ [a, b]` with `0 < volume.real E` and any `x ∈ [a, b]`,
  `|P.eval x| ≤ (Polynomial.Chebyshev.T ℝ n).eval (2 * (b - a) / volume.real E - 1) * B`.
* `remez_inequality_sharp`: exact equality at `x = b` for `P(t) = B * T_n(2(t - a)/μ - 1)`
  on `E = [a, a + μ] ⊆ [a, b]`.
* `remez_exponential_inequality`: if `(b - a) / (1 + 1 / L) ≤ volume.real E` (`L > 0`),
  then `|P.eval x| ≤ Real.exp (2 * (n : ℝ) / Real.sqrt L) * B` for all `x ∈ [a, b]`.
* `remez_markov_sharp_interior_derivative_bound`: combines `remez_inequality` with V. A. Markov's
  1892 sharp higher-order interior bound `markov_higher_interior_abs_le` (`T_n^{(s)}(1)`).
* `remez_markov_interior_derivative_bound`: combines `remez_inequality` with
  `markov_iterate_derivative_interior_le` on arbitrary subsets `E ⊆ [a, b]`.

The proof follows Bojanov's elementary Lagrange–Chebyshev construction: passing immediately
from `E` to the compact sublevel `K = {t ∈ [a, b] | |P(t)| ≤ B}`, extracting `n + 1` nodes
`x_k ∈ K` whose sublevel measures match the Chebyshev nodes `(1 - cos (k π / n)) / 2 * μ(K)`,
comparing Lagrange ratios at `x ≥ b` via `1`-Lipschitzness of `t ↦ μ(K ∩ [a, t])`, and
reducing interior points `x ∈ [a, b]` to right endpoints via left/right measure splitting on `K`.
-/

namespace Mathematics212

open Polynomial Real MeasureTheory Set

section MeasurePreimageLevel

private lemma remez_arg_ge_one {len e : ℝ} (he_pos : 0 < e) (he_le : e ≤ len) :
    1 ≤ 2 * len / e - 1 := by
  have h2 : 2 ≤ 2 * len / e := (le_div_iff₀ he_pos).mpr (by linarith)
  linarith

private lemma volume_real_Icc_inter_mono {a b x y : ℝ} (K : Set ℝ)
    (hKsub : K ⊆ Set.Icc a b) (hxy : x ≤ y) :
    volume.real (K ∩ Set.Icc a x) ≤ volume.real (K ∩ Set.Icc a y) := by
  refine measureReal_mono (fun t ⟨htK, hta, htx⟩ => ⟨htK, hta, htx.trans hxy⟩) ?_
  exact ne_of_lt (lt_of_le_of_lt (measure_mono (Set.inter_subset_left.trans hKsub)) (by simp))

private lemma volume_real_Icc_inter_lip {a b : ℝ} {K : Set ℝ}
    (hKm : MeasurableSet K) (hKsub : K ⊆ Set.Icc a b) {x y : ℝ} (hxy : x ≤ y) :
    volume.real (K ∩ Set.Icc a y) - volume.real (K ∩ Set.Icc a x) ≤ y - x := by
  have hsub : K ∩ Set.Icc a x ⊆ K ∩ Set.Icc a y :=
    fun t ⟨htK, hta, htx⟩ => ⟨htK, hta, htx.trans hxy⟩
  have hfin : volume (K ∩ Set.Icc a y) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono (Set.inter_subset_left.trans hKsub)) (by simp))
  have hsdiff := measureReal_sdiff (μ := volume) hsub (hKm.inter measurableSet_Icc) hfin
  have hsubset : (K ∩ Set.Icc a y) \ (K ∩ Set.Icc a x) ⊆ Set.Ioc x y := by
    rintro t ⟨⟨htK, hta, hty⟩, hnot⟩
    exact ⟨lt_of_not_ge fun hle => hnot ⟨htK, hta, hle⟩, hty⟩
  have hmono : volume.real ((K ∩ Set.Icc a y) \ (K ∩ Set.Icc a x)) ≤ volume.real (Set.Ioc x y) :=
    measureReal_mono hsubset (by simp)
  rw [hsdiff, Real.volume_real_Ioc_of_le hxy] at hmono
  exact hmono

private lemma continuous_volume_real_Icc_inter (a : ℝ) {b : ℝ} {K : Set ℝ}
    (hKm : MeasurableSet K) (hKsub : K ⊆ Set.Icc a b) :
    Continuous (fun x : ℝ => volume.real (K ∩ Set.Icc a x)) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (volume_real_Icc_inter_mono K hKsub hxy)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact volume_real_Icc_inter_lip hKm hKsub hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr (volume_real_Icc_inter_mono K hKsub hyx)),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact volume_real_Icc_inter_lip hKm hKsub hyx

private lemma exists_mem_compact_measure_eq {a b e y : ℝ} {K : Set ℝ}
    (hK : IsCompact K) (hKsub : K ⊆ Set.Icc a b) (he : volume.real K = e)
    (he_pos : 0 < e) (hy0 : 0 ≤ y) (hye : y ≤ e) :
    ∃ x ∈ K, volume.real (K ∩ Set.Icc a x) = y := by
  let φ : ℝ → ℝ := fun x => volume.real (K ∩ Set.Icc a x)
  have hφ_cont : Continuous φ := continuous_volume_real_Icc_inter a hK.measurableSet hKsub
  have hK_ne : K.Nonempty := by
    by_contra hEmp
    rw [Set.not_nonempty_iff_eq_empty] at hEmp
    simp [hEmp] at he
    linarith
  have hab : a ≤ b := by
    obtain ⟨t, ht⟩ := hK_ne
    exact (hKsub ht).1.trans (hKsub ht).2
  rcases eq_or_lt_of_le hy0 with rfl | hy_pos
  · let xmin : ℝ := sInf K
    refine ⟨xmin, hK.isClosed.csInf_mem hK_ne hK.bddBelow, ?_⟩
    have hsub : K ∩ Set.Icc a xmin ⊆ ({xmin} : Set ℝ) := fun z ⟨hzK, _, hzle⟩ =>
      le_antisymm hzle (csInf_le hK.bddBelow hzK)
    have h0 := measureReal_mono hsub (by simp : volume ({xmin} : Set ℝ) ≠ ⊤)
    simp only [Measure.real, Real.volume_singleton, ENNReal.toReal_zero] at h0
    exact le_antisymm h0 measureReal_nonneg
  · have hφa : φ a = 0 := by
      have hsub : K ∩ Set.Icc a a ⊆ ({a} : Set ℝ) := fun _ ⟨_, ha1, ha2⟩ => le_antisymm ha2 ha1
      have h0 := measureReal_mono hsub (by simp : volume ({a} : Set ℝ) ≠ ⊤)
      simp only [Measure.real, Real.volume_singleton, ENNReal.toReal_zero] at h0
      exact le_antisymm h0 measureReal_nonneg
    have hφb : φ b = e := by
      dsimp [φ]
      rw [Set.inter_eq_left.mpr hKsub, he]
    let S : Set ℝ := {x ∈ Set.Icc a b | φ x = y}
    have hS_ne : S.Nonempty := by
      obtain ⟨x, hxIcc, hφx⟩ := intermediate_value_Icc hab hφ_cont.continuousOn
        (show y ∈ Set.Icc (φ a) (φ b) from ⟨by linarith, by linarith⟩)
      exact ⟨x, hxIcc, hφx⟩
    have hS_compact : IsCompact S :=
      isCompact_Icc.inter_right (isClosed_eq hφ_cont continuous_const)
    let xstar : ℝ := sInf S
    have hxstar_S : xstar ∈ S := hS_compact.isClosed.csInf_mem hS_ne hS_compact.bddBelow
    refine ⟨xstar, ?_, hxstar_S.2⟩
    by_contra hxK
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hK.isClosed.isOpen_compl xstar hxK
    have ha_lt : a < xstar := lt_of_le_of_ne hxstar_S.1.1 fun h => by
      have := hxstar_S.2; rw [← h, hφa] at this; linarith
    let u : ℝ := max a (xstar - δ / 2)
    have hu_lt : u < xstar := max_lt ha_lt (by linarith)
    have hu_Icc : u ∈ Set.Icc a b := ⟨le_max_left _ _, hu_lt.le.trans hxstar_S.1.2⟩
    have hinter_eq : K ∩ Set.Icc a u = K ∩ Set.Icc a xstar := by
      ext t
      refine ⟨fun ⟨htK, hta, htu⟩ => ⟨htK, hta, htu.trans hu_lt.le⟩,
        fun ⟨htK, hta, htx⟩ => ⟨htK, hta, ?_⟩⟩
      by_contra hnot
      have htu : u < t := lt_of_not_ge hnot
      have ht_ball : t ∈ Metric.ball xstar δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have : xstar - δ / 2 ≤ u := le_max_right _ _
        exact ⟨by linarith, by linarith⟩
      exact hball ht_ball htK
    have hu_S : u ∈ S := ⟨hu_Icc, by dsimp [φ]; rw [hinter_eq]; exact hxstar_S.2⟩
    exact absurd (csInf_le hS_compact.bddBelow hu_S) (not_le_of_gt hu_lt)

end MeasurePreimageLevel

section ChebyshevLagrangeNodes

private noncomputable def chebNodeAsc (n k : ℕ) : ℝ :=
  Chebyshev.node n (n - k)

private lemma chebNodeAsc_mem_Icc (n k : ℕ) :
    chebNodeAsc n k ∈ Set.Icc (-1 : ℝ) 1 :=
  Chebyshev.node_mem_Icc

private lemma chebNodeAsc_strictMonoOn (n : ℕ) :
    StrictMonoOn (chebNodeAsc n) (Finset.range (n + 1)) := by
  intro i hi j hj hij
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_coe.mp hi |> Finset.mem_range.mp)
  have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_coe.mp hj |> Finset.mem_range.mp)
  have hsub : n - j < n - i := by omega
  have hni_mem : n - i ∈ (Finset.range (n + 1) : Set ℕ) :=
    Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
  have hnj_mem : n - j ∈ (Finset.range (n + 1) : Set ℕ) :=
    Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
  exact Chebyshev.strictAntiOn_node n hnj_mem hni_mem hsub

private lemma eval_T_chebNodeAsc {n k : ℕ} :
    (Chebyshev.T ℝ n).eval (chebNodeAsc n k) = (-1 : ℝ) ^ (n - k) := by
  unfold chebNodeAsc
  exact Chebyshev.eval_T_real_node (Finset.mem_Iic.mpr (Nat.sub_le n k))

private lemma chebNodeAsc_sign_prod {n k : ℕ} (hk : k ≤ n) :
    0 < (-1 : ℝ) ^ (n - k) *
      ∏ i ∈ (Finset.range (n + 1)).erase k, (chebNodeAsc n k - chebNodeAsc n i) := by
  have hmono := chebNodeAsc_strictMonoOn n
  have hk_mem : k ∈ (Finset.range (n + 1) : Set ℕ) :=
    Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hleft : 0 < ∏ i ∈ Finset.range k, (chebNodeAsc n k - chebNodeAsc n i) := by
    refine Finset.prod_pos fun i hi => sub_pos.mpr ?_
    have hi_lt : i < k := Finset.mem_range.mp hi
    have hi_mem : i ∈ (Finset.range (n + 1) : Set ℕ) :=
      Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
    exact hmono hi_mem hk_mem hi_lt
  have hright : 0 < ∏ i ∈ Finset.Ioc k n, ((-1 : ℝ) * (chebNodeAsc n k - chebNodeAsc n i)) := by
    refine Finset.prod_pos fun i hi => mul_pos_of_neg_of_neg (by norm_num) (sub_neg.mpr ?_)
    have hi_pair := Finset.mem_Ioc.mp hi
    have hi_mem : i ∈ (Finset.range (n + 1) : Set ℕ) :=
      Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
    exact hmono hk_mem hi_mem hi_pair.1
  rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ioc] at hright
  have hunion : (Finset.range (n + 1)).erase k = Finset.range k ∪ Finset.Ioc k n := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.range k) (Finset.Ioc k n) := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb _
    have := Finset.mem_range.mp ha
    have := Finset.mem_Ioc.mp hb
    omega
  rw [hunion, Finset.prod_union hdisj]
  calc
    0 < (∏ i ∈ Finset.range k, (chebNodeAsc n k - chebNodeAsc n i)) *
          ((-1 : ℝ) ^ (n - k) * ∏ i ∈ Finset.Ioc k n, (chebNodeAsc n k - chebNodeAsc n i)) :=
      mul_pos hleft hright
    _ = (-1 : ℝ) ^ (n - k) *
          ((∏ i ∈ Finset.range k, (chebNodeAsc n k - chebNodeAsc n i)) *
            ∏ i ∈ Finset.Ioc k n, (chebNodeAsc n k - chebNodeAsc n i)) := by ring

private lemma chebNodeAsc_lagrange_abs_sum (n : ℕ) (Y : ℝ) :
    ∑ k ∈ Finset.range (n + 1),
        ∏ i ∈ (Finset.range (n + 1)).erase k,
          ((Y - chebNodeAsc n i) / |chebNodeAsc n k - chebNodeAsc n i|) =
      (Chebyshev.T ℝ n).eval Y := by
  let t : ℕ → ℝ := chebNodeAsc n
  let S : Finset ℕ := Finset.range (n + 1)
  have hTdeg : (Chebyshev.T ℝ n).degree < S.card := by
    rw [Finset.card_range, Chebyshev.degree_T ℝ n]
    exact_mod_cast Nat.lt_succ_self n
  have hT_interp :
      Chebyshev.T ℝ n =
        Lagrange.interpolate S t (fun k => (Chebyshev.T ℝ n).eval (t k)) :=
    Lagrange.eq_interpolate (chebNodeAsc_strictMonoOn n).injOn hTdeg
  have hterm : ∀ k ∈ S,
      (∏ i ∈ S.erase k, ((Y - t i) / |t k - t i|)) =
        (Chebyshev.T ℝ n).eval (t k) * (Lagrange.basis S t k).eval Y := by
    intro k hk
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsign := chebNodeAsc_sign_prod hk_le
    have hprod_ne : ∏ i ∈ S.erase k, (t k - t i) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hsign
      exact lt_irrefl 0 hsign
    have hprod_div :
        (∏ i ∈ S.erase k, ((Y - t i) / |t k - t i|)) =
          (∏ i ∈ S.erase k, (Y - t i)) / (∏ i ∈ S.erase k, |t k - t i|) := by
      rw [Finset.prod_div_distrib]
    have hbasis_eval :
        (Lagrange.basis S t k).eval Y =
          (∏ i ∈ S.erase k, (Y - t i)) / (∏ i ∈ S.erase k, (t k - t i)) := by
      unfold Lagrange.basis Lagrange.basisDivisor
      rw [eval_prod]
      have hdiv : ∀ i ∈ S.erase k,
          (C (t k - t i)⁻¹ * (X - C (t i))).eval Y = (Y - t i) / (t k - t i) := by
        intro i _
        simp [div_eq_inv_mul, mul_comm]
      rw [Finset.prod_congr rfl hdiv, Finset.prod_div_distrib]
    have habs_val : ∏ i ∈ S.erase k, |t k - t i| =
        (-1 : ℝ) ^ (n - k) * ∏ i ∈ S.erase k, (t k - t i) := by
      rw [← Finset.abs_prod, ← abs_of_pos hsign, abs_mul, abs_neg_one_pow, one_mul]
    rw [hprod_div, habs_val, eval_T_chebNodeAsc, hbasis_eval]
    have hsgn2 : ((-1 : ℝ) ^ (n - k)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    field_simp [hprod_ne]
    rw [hsgn2, mul_one]
  rw [Finset.sum_congr rfl hterm]
  conv_rhs => rw [hT_interp, Lagrange.interpolate_apply, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [eval_mul, eval_C]

end ChebyshevLagrangeNodes

section RemezCore

private lemma remez_exterior_of_compact {n : ℕ} {a b x B : ℝ}
    (hab : a < b) (hbx : b ≤ x) (P : Polynomial ℝ) (hdeg : P.natDegree ≤ n)
    {K : Set ℝ} (hK : IsCompact K) (hKsub : K ⊆ Set.Icc a b)
    (he_pos : 0 < volume.real K) (hKbnd : ∀ t ∈ K, |P.eval t| ≤ B) :
    |P.eval x| ≤ (Chebyshev.T ℝ n).eval (2 * (x - a) / volume.real K - 1) * B := by
  let e : ℝ := volume.real K
  have he_le : e ≤ x - a := by
    have hm := measureReal_mono hKsub (by simp : volume (Set.Icc a b) ≠ ⊤)
    rw [Real.volume_real_Icc_of_le hab.le] at hm
    linarith
  let Y : ℝ := 2 * (x - a) / e - 1
  have hY_ge : 1 ≤ Y := remez_arg_ge_one he_pos he_le
  let yTarget : ℕ → ℝ := fun k => (chebNodeAsc n k + 1) / 2 * e
  have hyTarget_bounds : ∀ k ≤ n, 0 ≤ yTarget k ∧ yTarget k ≤ e := by
    intro k _
    have hnode := chebNodeAsc_mem_Icc n k
    dsimp [yTarget]
    exact ⟨by nlinarith [hnode.1, he_pos], by nlinarith [hnode.2, he_pos]⟩
  have hchoose : ∀ k ∈ Finset.range (n + 1),
      ∃ t ∈ K, volume.real (K ∩ Set.Icc a t) = yTarget k := by
    intro k hk
    have hbnd := hyTarget_bounds k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    exact exists_mem_compact_measure_eq hK hKsub rfl he_pos hbnd.1 hbnd.2
  choose xPick hxPick_mem hxPick_eq using fun k : { k : ℕ // k ∈ Finset.range (n + 1) } =>
    hchoose k.1 k.2
  let xNode : ℕ → ℝ := fun k => if hk : k ∈ Finset.range (n + 1) then xPick ⟨k, hk⟩ else a
  have hxNode_K : ∀ k ∈ Finset.range (n + 1), xNode k ∈ K := by
    intro k hk
    simp only [xNode, hk, ↓reduceDIte]
    exact hxPick_mem ⟨k, hk⟩
  have hxNode_vol : ∀ k ∈ Finset.range (n + 1),
      volume.real (K ∩ Set.Icc a (xNode k)) = yTarget k := by
    intro k hk
    simp only [xNode, hk, ↓reduceDIte]
    exact hxPick_eq ⟨k, hk⟩
  have hxNode_strictMono : StrictMonoOn xNode (Finset.range (n + 1)) := by
    intro i hi j hj hij
    have ht_lt : chebNodeAsc n i < chebNodeAsc n j := chebNodeAsc_strictMonoOn n hi hj hij
    have hy_lt : yTarget i < yTarget j := by
      dsimp [yTarget]
      nlinarith [he_pos]
    by_contra hnot
    have hvol_le := volume_real_Icc_inter_mono K hKsub (le_of_not_gt hnot)
    rw [hxNode_vol i hi, hxNode_vol j hj] at hvol_le
    linarith
  have hgap_lower : ∀ i ∈ Finset.range (n + 1), ∀ j ∈ Finset.range (n + 1), i ≠ j →
      e / 2 * |chebNodeAsc n i - chebNodeAsc n j| ≤ |xNode i - xNode j| := by
    intro i hi j hj hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · have hxt : xNode i < xNode j := hxNode_strictMono hi hj hij
      have hct : chebNodeAsc n i < chebNodeAsc n j := chebNodeAsc_strictMonoOn n hi hj hij
      have hlip := volume_real_Icc_inter_lip hK.measurableSet hKsub hxt.le
      rw [hxNode_vol i hi, hxNode_vol j hj] at hlip
      have heq_y : yTarget j - yTarget i = e / 2 * (chebNodeAsc n j - chebNodeAsc n i) := by
        dsimp [yTarget]; ring
      rw [abs_sub_comm (chebNodeAsc n i), abs_sub_comm (xNode i),
        abs_of_pos (sub_pos.mpr hct), abs_of_pos (sub_pos.mpr hxt)]
      linarith
    · have hxt : xNode j < xNode i := hxNode_strictMono hj hi hji
      have hct : chebNodeAsc n j < chebNodeAsc n i := chebNodeAsc_strictMonoOn n hj hi hji
      have hlip := volume_real_Icc_inter_lip hK.measurableSet hKsub hxt.le
      rw [hxNode_vol j hj, hxNode_vol i hi] at hlip
      have heq_y : yTarget i - yTarget j = e / 2 * (chebNodeAsc n i - chebNodeAsc n j) := by
        dsimp [yTarget]; ring
      rw [abs_of_pos (sub_pos.mpr hct), abs_of_pos (sub_pos.mpr hxt)]
      linarith
  have heY : e / 2 * Y = (x - a) - e / 2 := by
    calc
      e / 2 * Y = e / 2 * (2 * (x - a) / e - 1) := rfl
      _ = (x - a) * (e / e) - e / 2 := by ring
      _ = (x - a) - e / 2 := by rw [div_self he_pos.ne', mul_one]
  have hrem_upper : ∀ i ∈ Finset.range (n + 1),
      0 ≤ x - xNode i ∧ x - xNode i ≤ e / 2 * (Y - chebNodeAsc n i) := by
    intro i hi
    have hx_Icc := hKsub (hxNode_K i hi)
    refine ⟨sub_nonneg.mpr (hx_Icc.2.trans hbx), ?_⟩
    have hm := measureReal_mono (Set.inter_subset_right : K ∩ Set.Icc a (xNode i) ⊆ Set.Icc a (xNode i))
      (by simp : volume (Set.Icc a (xNode i)) ≠ ⊤)
    rw [hxNode_vol i hi, Real.volume_real_Icc_of_le hx_Icc.1] at hm
    have hyi : e / 2 * chebNodeAsc n i = yTarget i - e / 2 := by
      dsimp [yTarget]; ring
    have hid : e / 2 * (Y - chebNodeAsc n i) = (x - a) - yTarget i := by
      rw [mul_sub, heY, hyi]; ring
    linarith
  have hPdeg : P.degree < (Finset.range (n + 1)).card := by
    rw [Finset.card_range]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hdeg)
  have hP_interp := Lagrange.eq_interpolate hxNode_strictMono.injOn hPdeg
  have hP_x : P.eval x =
      ∑ k ∈ Finset.range (n + 1),
        P.eval (xNode k) * (Lagrange.basis (Finset.range (n + 1)) xNode k).eval x := by
    conv_lhs => rw [hP_interp, Lagrange.interpolate_apply, eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [eval_mul, eval_C]
  rw [hP_x]
  calc
    |∑ k ∈ Finset.range (n + 1),
        P.eval (xNode k) * (Lagrange.basis (Finset.range (n + 1)) xNode k).eval x|
        ≤ ∑ k ∈ Finset.range (n + 1),
            |P.eval (xNode k) * (Lagrange.basis (Finset.range (n + 1)) xNode k).eval x| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (n + 1),
          (∏ i ∈ (Finset.range (n + 1)).erase k,
            ((Y - chebNodeAsc n i) / |chebNodeAsc n k - chebNodeAsc n i|)) * B := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [abs_mul, mul_comm |P.eval (xNode k)|]
        have hPk := hKbnd (xNode k) (hxNode_K k hk)
        have hbasis_x :
            |(Lagrange.basis (Finset.range (n + 1)) xNode k).eval x| =
              ∏ i ∈ (Finset.range (n + 1)).erase k,
                ((x - xNode i) / |xNode k - xNode i|) := by
          unfold Lagrange.basis Lagrange.basisDivisor
          rw [eval_prod, Finset.abs_prod]
          refine Finset.prod_congr rfl fun i hi => ?_
          have hi_Icc := hrem_upper i (Finset.erase_subset k _ hi)
          simp only [eval_mul, eval_C, eval_sub, eval_X, abs_mul, abs_inv]
          rw [abs_of_nonneg hi_Icc.1, inv_mul_eq_div]
        rw [hbasis_x]
        refine mul_le_mul ?_ hPk (abs_nonneg _) ?_
        · refine Finset.prod_le_prod₀
            (fun i hi => div_nonneg (hrem_upper i (Finset.erase_subset k _ hi)).1 (abs_nonneg _))
            (fun i hi => ?_)
          have hi_mem := Finset.mem_erase.mp hi
          have hnum := (hrem_upper i hi_mem.2).2
          have hct_ne : |chebNodeAsc n k - chebNodeAsc n i| ≠ 0 := by
            intro h0
            exact hi_mem.1 ((chebNodeAsc_strictMonoOn n).injOn hi_mem.2 hk
              (sub_eq_zero.mp (abs_eq_zero.mp h0)).symm)
          have hden_pos : 0 < e / 2 * |chebNodeAsc n k - chebNodeAsc n i| :=
            mul_pos (half_pos he_pos) (lt_of_le_of_ne (abs_nonneg _) hct_ne.symm)
          have hden := hgap_lower k hk i hi_mem.2 hi_mem.1.symm
          calc
            (x - xNode i) / |xNode k - xNode i|
                ≤ (e / 2 * (Y - chebNodeAsc n i)) / (e / 2 * |chebNodeAsc n k - chebNodeAsc n i|) :=
              div_le_div₀ (by have := (chebNodeAsc_mem_Icc n i).2; nlinarith [he_pos]) hnum hden_pos hden
            _ = (Y - chebNodeAsc n i) / |chebNodeAsc n k - chebNodeAsc n i| := by
              rw [mul_div_mul_left _ _ (by positivity)]
        · refine Finset.prod_nonneg fun i _ => div_nonneg ?_ (abs_nonneg _)
          have := (chebNodeAsc_mem_Icc n i).2
          linarith
    _ = (∑ k ∈ Finset.range (n + 1),
          ∏ i ∈ (Finset.range (n + 1)).erase k,
            ((Y - chebNodeAsc n i) / |chebNodeAsc n k - chebNodeAsc n i|)) * B := by
        rw [← Finset.sum_mul]
    _ = (Chebyshev.T ℝ n).eval Y * B := by rw [chebNodeAsc_lagrange_abs_sum n Y]

end RemezCore

/-- **Exterior Remez Inequality (outer-measure form):**
if `P : Polynomial ℝ` has `P.natDegree ≤ n`, `E ⊆ [a, b]` (`a < b`) is any subset
with `0 < volume.real E`, and `|P.eval t| ≤ B` for all `t ∈ E` (`0 ≤ B`), then
for every `x ≥ b`,
  `|P.eval x| ≤ (Polynomial.Chebyshev.T ℝ n).eval (2 * (x - a) / volume.real E - 1) * B`. -/
theorem remez_exterior_inequality (P : Polynomial ℝ) (n : ℕ) {a b x B : ℝ}
    (hab : a < b) (hbx : b ≤ x) (hB : 0 ≤ B) (hdeg : P.natDegree ≤ n)
    {E : Set ℝ} (hEsub : E ⊆ Set.Icc a b)
    (he_pos : 0 < volume.real E) (hEbnd : ∀ t ∈ E, |P.eval t| ≤ B) :
    |P.eval x| ≤
      (Chebyshev.T ℝ n).eval (2 * (x - a) / volume.real E - 1) * B := by
  let K : Set ℝ := {t : ℝ | t ∈ Set.Icc a b ∧ |P.eval t| ≤ B}
  have hK_compact : IsCompact K :=
    isCompact_Icc.inter_right (isClosed_le P.continuous.abs continuous_const)
  have hKsub : K ⊆ Set.Icc a b := fun _ ht => ht.1
  have hEK : E ⊆ K := fun t ht => ⟨hEsub ht, hEbnd t ht⟩
  have hfinK : volume K ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono hKsub) (by simp))
  have heK_le : volume.real E ≤ volume.real K := measureReal_mono hEK hfinK
  have heK_pos : 0 < volume.real K := lt_of_lt_of_le he_pos heK_le
  have heK_upper : volume.real K ≤ x - a := by
    have hm := measureReal_mono hKsub (by simp : volume (Set.Icc a b) ≠ ⊤)
    rw [Real.volume_real_Icc_of_le hab.le] at hm
    linarith
  have hYK_ge : 1 ≤ 2 * (x - a) / volume.real K - 1 := remez_arg_ge_one heK_pos heK_upper
  have hY_mono : 2 * (x - a) / volume.real K - 1 ≤ 2 * (x - a) / volume.real E - 1 := by
    have hdiv : 2 * (x - a) / volume.real K ≤ 2 * (x - a) / volume.real E :=
      div_le_div_of_nonneg_left (by linarith) he_pos heK_le
    linarith
  have hT_mono := chebyshev_T_mono_of_one_le n hYK_ge hY_mono
  have hcompact := remez_exterior_of_compact hab hbx P hdeg hK_compact hKsub
    heK_pos (fun _ ht => ht.2)
  exact le_trans hcompact (mul_le_mul_of_nonneg_right hT_mono hB)

/-- **Full Outer-Measure Remez Inequality:**
if `P : Polynomial ℝ` has `P.natDegree ≤ n`, `E ⊆ [a, b]` (`a < b`) is any subset
(not required to be measurable; `volume.real E` is Lebesgue outer measure) with
`0 < volume.real E`, and `|P.eval t| ≤ B` for all `t ∈ E` (`0 ≤ B`), then
for every `x ∈ [a, b]`,
  `|P.eval x| ≤ (Polynomial.Chebyshev.T ℝ n).eval (2 * (b - a) / volume.real E - 1) * B`. -/
theorem remez_inequality (P : Polynomial ℝ) (n : ℕ) {a b B : ℝ}
    (hab : a < b) (hB : 0 ≤ B) (hdeg : P.natDegree ≤ n)
    {E : Set ℝ} (hEsub : E ⊆ Set.Icc a b)
    (he_pos : 0 < volume.real E) (hEbnd : ∀ t ∈ E, |P.eval t| ≤ B)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |P.eval x| ≤
      (Chebyshev.T ℝ n).eval (2 * (b - a) / volume.real E - 1) * B := by
  let K : Set ℝ := {t : ℝ | t ∈ Set.Icc a b ∧ |P.eval t| ≤ B}
  have hK_compact : IsCompact K :=
    isCompact_Icc.inter_right (isClosed_le P.continuous.abs continuous_const)
  have hKm : MeasurableSet K := hK_compact.measurableSet
  have hKsub : K ⊆ Set.Icc a b := fun _ ht => ht.1
  have hEK : E ⊆ K := fun t ht => ⟨hEsub ht, hEbnd t ht⟩
  have hfinK : volume K ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono hKsub) (by simp))
  have heK_le : volume.real E ≤ volume.real K := measureReal_mono hEK hfinK
  have heK_pos : 0 < volume.real K := lt_of_lt_of_le he_pos heK_le
  have heK_upper : volume.real K ≤ b - a := by
    have hm := measureReal_mono hKsub (by simp : volume (Set.Icc a b) ≠ ⊤)
    rwa [Real.volume_real_Icc_of_le hab.le] at hm
  have hK_bound : |P.eval x| ≤ (Chebyshev.T ℝ n).eval (2 * (b - a) / volume.real K - 1) * B := by
    let e := volume.real K
    let KL : Set ℝ := K ∩ Set.Icc a x
    let KR : Set ℝ := K ∩ Set.Icc x b
    have hKL_compact : IsCompact KL := hK_compact.inter_right isClosed_Icc
    have hKR_compact : IsCompact KR := hK_compact.inter_right isClosed_Icc
    have hKL_sub : KL ⊆ Set.Icc a x := Set.inter_subset_right
    have hKR_sub : KR ⊆ Set.Icc x b := Set.inter_subset_right
    have hfinL : volume KL ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono hKL_sub) (by simp))
    have hfinR : volume KR ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono hKR_sub) (by simp))
    have hunion : KL ∪ KR = K := by
      have hIcc := Set.Icc_union_Icc_eq_Icc hx.1 hx.2
      rw [← Set.inter_union_distrib_left, hIcc, Set.inter_eq_left.mpr hKsub]
    have hinter : KL ∩ KR ⊆ ({x} : Set ℝ) := by
      rintro t ⟨⟨_, _, htx⟩, ⟨_, hxt, _⟩⟩
      exact le_antisymm htx hxt
    have hinter_vol : volume.real (KL ∩ KR) = 0 := by
      have h0 := measureReal_mono hinter (by simp : volume ({x} : Set ℝ) ≠ ⊤)
      simp only [Measure.real, Real.volume_singleton, ENNReal.toReal_zero] at h0
      exact le_antisymm h0 measureReal_nonneg
    have hsplit : volume.real KL + volume.real KR = e := by
      have hadd := measureReal_union_add_inter (μ := volume) hKR_compact.measurableSet hfinL hfinR
      rw [hunion, hinter_vol, add_zero] at hadd
      exact hadd.symm
    have hKL_le : volume.real KL ≤ x - a := by
      have hm := measureReal_mono hKL_sub (by simp : volume (Set.Icc a x) ≠ ⊤)
      rwa [Real.volume_real_Icc_of_le hx.1] at hm
    have hKR_le : volume.real KR ≤ b - x := by
      have hm := measureReal_mono hKR_sub (by simp : volume (Set.Icc x b) ≠ ⊤)
      rwa [Real.volume_real_Icc_of_le hx.2] at hm
    by_cases hLeft : 0 < volume.real KL ∧ e * (x - a) ≤ volume.real KL * (b - a)
    · obtain ⟨heL_pos, hratio⟩ := hLeft
      have hax : a < x := by linarith
      have hY_left_ge : 1 ≤ 2 * (x - a) / volume.real KL - 1 := remez_arg_ge_one heL_pos hKL_le
      have hY_cmp : 2 * (x - a) / volume.real KL - 1 ≤ 2 * (b - a) / e - 1 := by
        have hdiv : (x - a) / volume.real KL ≤ (b - a) / e :=
          (div_le_div_iff₀ heL_pos heK_pos).mpr (by linarith)
        have h2 : 2 * ((x - a) / volume.real KL) ≤ 2 * ((b - a) / e) := by linarith
        rw [← mul_div_assoc, ← mul_div_assoc] at h2
        linarith
      have hT_mono := chebyshev_T_mono_of_one_le n hY_left_ge hY_cmp
      have hre := remez_exterior_of_compact hax le_rfl P hdeg hKL_compact hKL_sub heL_pos
        (fun _ ht => ht.1.2)
      exact le_trans hre (mul_le_mul_of_nonneg_right hT_mono hB)
    · have hRight_pos : 0 < volume.real KR := by
        by_cases heL0 : volume.real KL = 0
        · linarith
        · have heL_gt : 0 < volume.real KL :=
            lt_of_le_of_ne measureReal_nonneg (Ne.symm heL0)
          have hnot : volume.real KL * (b - a) < e * (x - a) := by
            by_contra hle
            exact hLeft ⟨heL_gt, not_lt.mp hle⟩
          have hmul : 0 < (b - a) * volume.real KR := by
            nlinarith [hx.2, heK_pos, hsplit]
          exact pos_of_mul_pos_right hmul (sub_nonneg.mpr hab.le)
      have hratioR : e * (b - x) ≤ volume.real KR * (b - a) := by
        by_cases heL0 : volume.real KL = 0
        · have heq : volume.real KR = e := by linarith
          rw [heq]
          exact mul_le_mul_of_nonneg_left (by linarith [hx.1]) heK_pos.le
        · have heL_gt : 0 < volume.real KL :=
            lt_of_le_of_ne measureReal_nonneg (Ne.symm heL0)
          have hlt : volume.real KL * (b - a) < e * (x - a) := by
            by_contra hle
            exact hLeft ⟨heL_gt, not_lt.mp hle⟩
          nlinarith [hx.1, hx.2, hsplit]
      have hxb : x < b := by linarith
      have hY_right_ge : 1 ≤ 2 * (b - x) / volume.real KR - 1 := remez_arg_ge_one hRight_pos hKR_le
      have hY_cmp : 2 * (b - x) / volume.real KR - 1 ≤ 2 * (b - a) / e - 1 := by
        have hdiv : (b - x) / volume.real KR ≤ (b - a) / e :=
          (div_le_div_iff₀ hRight_pos heK_pos).mpr (by linarith)
        have h2 : 2 * ((b - x) / volume.real KR) ≤ 2 * ((b - a) / e) := by linarith
        rw [← mul_div_assoc, ← mul_div_assoc] at h2
        linarith
      let Q : Polynomial ℝ := P.comp (-Polynomial.X)
      let KR' : Set ℝ := (fun t : ℝ => -t) ⁻¹' KR
      have hQdeg : Q.natDegree ≤ n := by
        refine le_trans ?_ hdeg
        calc
          (P.comp (-Polynomial.X)).natDegree
              ≤ P.natDegree * (-Polynomial.X : Polynomial ℝ).natDegree :=
            Polynomial.natDegree_comp_le
          _ ≤ P.natDegree * 1 := by simp
          _ = P.natDegree := mul_one _
      have hKR'_compact : IsCompact KR' := by
        have himg : KR' = (fun t : ℝ => -t) '' KR := by
          ext t
          simp only [KR', Set.mem_preimage, Set.mem_image]
          exact ⟨fun h => ⟨-t, h, neg_neg t⟩, fun ⟨u, hu, hut⟩ => by subst hut; simpa using hu⟩
        rw [himg]
        exact hKR_compact.image continuous_neg
      have hKR'_sub : KR' ⊆ Set.Icc (-b) (-x) := fun t ht =>
        ⟨by linarith [(hKR_sub ht).2], by linarith [(hKR_sub ht).1]⟩
      have hKR'_vol : volume.real KR' = volume.real KR := by
        have hpre : KR' = ((-1 : ℝ) * ·) ⁻¹' KR := by ext t; simp [KR']
        rw [hpre, Measure.real, Real.volume_preimage_mul_left (a := (-1 : ℝ)) (by norm_num) KR]
        simp [Measure.real]
      have hKR'_bnd : ∀ t ∈ KR', |Q.eval t| ≤ B := fun t ht => by
        dsimp [Q]; rw [eval_comp, eval_neg, eval_X]; exact ht.1.2
      have hre := remez_exterior_of_compact (by linarith : -b < -x) le_rfl Q hQdeg
        hKR'_compact hKR'_sub (hKR'_vol.symm ▸ hRight_pos) hKR'_bnd
      have hQ_eval : Q.eval (-x) = P.eval x := by dsimp [Q]; simp [eval_comp]
      have hsub_len : (-x - -b) = b - x := by ring
      rw [hQ_eval, hsub_len, hKR'_vol] at hre
      have hT_mono := chebyshev_T_mono_of_one_le n hY_right_ge hY_cmp
      exact le_trans hre (mul_le_mul_of_nonneg_right hT_mono hB)
  have hYK_ge : 1 ≤ 2 * (b - a) / volume.real K - 1 := remez_arg_ge_one heK_pos heK_upper
  have hY_mono : 2 * (b - a) / volume.real K - 1 ≤ 2 * (b - a) / volume.real E - 1 := by
    have hdiv : 2 * (b - a) / volume.real K ≤ 2 * (b - a) / volume.real E :=
      div_le_div_of_nonneg_left (by linarith) he_pos heK_le
    linarith
  exact le_trans hK_bound (mul_le_mul_of_nonneg_right (chebyshev_T_mono_of_one_le n hYK_ge hY_mono) hB)

/-- Explicit Remez extremal polynomial `B * T_n(2(t - a)/μ - 1)` for `E = [a, a + μ]`. -/
noncomputable def remezExtremalPoly (n : ℕ) (a μ B : ℝ) : Polynomial ℝ :=
  C B * (Chebyshev.T ℝ n).comp (C (2 / μ) * (X - C a) - C 1)

/-- **Exact Sharpness of the Remez Inequality:**
for every `n : ℕ`, `a < b`, `0 < μ ≤ b - a`, and `0 ≤ B`, the polynomial
`P(t) = B * T_n(2(t - a)/μ - 1)` on `E = [a, a + μ] ⊆ [a, b]` has `natDegree ≤ n`,
`volume.real E = μ`, `|P(t)| ≤ B` on `E`, and attains exact equality in `remez_inequality`
at `x = b`. -/
theorem remez_inequality_sharp (n : ℕ) {a b μ B : ℝ}
    (_hab : a < b) (hμ_pos : 0 < μ) (hμ_le : μ ≤ b - a) (hB : 0 ≤ B) :
    let P := remezExtremalPoly n a μ B
    let E := Set.Icc a (a + μ)
    P.natDegree ≤ n ∧
    E ⊆ Set.Icc a b ∧
    volume.real E = μ ∧
    (∀ t ∈ E, |P.eval t| ≤ B) ∧
    |P.eval b| = (Chebyshev.T ℝ n).eval (2 * (b - a) / volume.real E - 1) * B := by
  dsimp only
  have hE_vol : volume.real (Set.Icc a (a + μ)) = μ := by
    rw [Real.volume_real_Icc_of_le (by linarith)]
    ring
  refine ⟨?_, ?_, hE_vol, ?_, ?_⟩
  · dsimp [remezExtremalPoly]
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    refine le_trans Polynomial.natDegree_comp_le ?_
    have hTdeg : (Chebyshev.T ℝ n).natDegree ≤ n := by
      have h := Chebyshev.degree_T ℝ n
      exact Polynomial.natDegree_le_of_degree_le (by simp [h])
    have hlin : (C (2 / μ) * (X - C a) - C 1 : Polynomial ℝ).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by simp))
      refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) (by simp))
    exact le_trans (Nat.mul_le_mul hTdeg hlin) (by simp)
  · intro t ht
    exact ⟨ht.1, by linarith [ht.2]⟩
  · intro t ht
    dsimp [remezExtremalPoly]
    simp only [eval_mul, eval_C, eval_comp, eval_sub, eval_X, abs_mul, abs_of_nonneg hB]
    have hy : 2 / μ * (t - a) - 1 ∈ Set.Icc (-1 : ℝ) 1 := by
      constructor
      · have : 0 ≤ 2 / μ * (t - a) := mul_nonneg (by positivity) (sub_nonneg.mpr ht.1)
        linarith
      · have h1 : 2 / μ * (t - a) ≤ 2 / μ * μ :=
          mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by positivity)
        rw [div_mul_cancel₀ _ hμ_pos.ne'] at h1
        linarith
    have hTle : |(Chebyshev.T ℝ n).eval (2 / μ * (t - a) - 1)| ≤ 1 :=
      Chebyshev.abs_eval_T_real_le_one (n : ℤ) (abs_le.mpr hy)
    calc
      B * |(Chebyshev.T ℝ n).eval (2 / μ * (t - a) - 1)| ≤ B * 1 :=
        mul_le_mul_of_nonneg_left hTle hB
      _ = B := mul_one B
  · dsimp [remezExtremalPoly]
    rw [hE_vol]
    simp only [eval_mul, eval_C, eval_comp, eval_sub, eval_X, abs_mul, abs_of_nonneg hB]
    have harg_eq : 2 / μ * (b - a) - 1 = 2 * (b - a) / μ - 1 := by ring
    rw [harg_eq]
    have hY_ge : 1 ≤ 2 * (b - a) / μ - 1 := remez_arg_ge_one hμ_pos hμ_le
    have hT_nn : 0 ≤ (Chebyshev.T ℝ n).eval (2 * (b - a) / μ - 1) :=
      le_trans zero_le_one (Chebyshev.one_le_eval_T_real (n : ℤ) hY_ge)
    rw [abs_of_nonneg hT_nn, mul_comm]

/-- **Exponential Remez Inequality (outer-measure form):**
if `|P| ≤ B` on any subset `E ⊆ [a, b]` with `(b - a) / (1 + 1 / L) ≤ volume.real E`
(`0 < L`), then `∀ x ∈ [a, b], |P.eval x| ≤ Real.exp (2 * n / Real.sqrt L) * B`. -/
theorem remez_exponential_inequality (P : Polynomial ℝ) (n : ℕ) {a b L B : ℝ}
    (hab : a < b) (hL : 0 < L) (hB : 0 ≤ B) (hdeg : P.natDegree ≤ n)
    {E : Set ℝ} (hEsub : E ⊆ Set.Icc a b)
    (hEmeas : (b - a) / (1 + 1 / L) ≤ volume.real E) (hEbnd : ∀ t ∈ E, |P.eval t| ≤ B)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |P.eval x| ≤ Real.exp (2 * (n : ℝ) / Real.sqrt L) * B := by
  have h1L_pos : 0 < 1 + 1 / L := by positivity
  have he_pos : 0 < volume.real E :=
    lt_of_lt_of_le (div_pos (sub_pos.mpr hab) h1L_pos) hEmeas
  have hE_le : volume.real E ≤ b - a := by
    have hm := measureReal_mono hEsub (by simp : volume (Set.Icc a b) ≠ ⊤)
    rwa [Real.volume_real_Icc_of_le hab.le] at hm
  have hY_ge : 1 ≤ 2 * (b - a) / volume.real E - 1 := remez_arg_ge_one he_pos hE_le
  have hY_le : 2 * (b - a) / volume.real E - 1 ≤ 1 + 2 / L := by
    have hdiv : (b - a) / volume.real E ≤ 1 + 1 / L := (div_le_iff₀ he_pos).mpr (by
      have hmul := mul_le_mul_of_nonneg_left hEmeas h1L_pos.le
      rw [mul_div_cancel₀ _ h1L_pos.ne'] at hmul
      linarith)
    have h2 : 2 * ((b - a) / volume.real E) ≤ 2 * (1 + 1 / L) := by linarith
    have h3 : 2 * (1 + 1 / L) = 2 + 2 / L := by ring
    rw [← mul_div_assoc, h3] at h2
    linarith
  have hT_mono := chebyshev_T_mono_of_one_le n hY_ge hY_le
  have hT_exp := chebyshev_T_one_add_two_div_le_exp n hL
  have hrem := remez_inequality P n hab hB hdeg hEsub he_pos hEbnd hx
  exact le_trans hrem (mul_le_mul_of_nonneg_right (hT_mono.trans hT_exp) hB)

/-- **Combined Outer-Measure Remez + V. A. Markov (1892) Sharp Higher-Order Interior Bound:**
for any `P` of degree `≤ n` bounded by `B ≥ 0` on an arbitrary subset `E ⊆ [a, b]`
(`a < b`, `0 < volume.real E`), all `s`-th derivatives at every `x ∈ [a, b]` obey
  `|(P^(s))(x)| ≤ (2 / (b - a))^s * T_n^(s)(1) * T_n(2(b-a)/|E| - 1) * B`. -/
theorem remez_markov_sharp_interior_derivative_bound (P : Polynomial ℝ) (n s : ℕ) {a b B : ℝ}
    (hab : a < b) (hB : 0 ≤ B) (hdeg : P.natDegree ≤ n)
    {E : Set ℝ} (hEsub : E ⊆ Set.Icc a b)
    (he_pos : 0 < volume.real E) (hEbnd : ∀ t ∈ E, |P.eval t| ≤ B)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |(derivative^[s] P).eval x| ≤
      (2 / (b - a)) ^ s *
        ((derivative^[s] (Chebyshev.T ℝ n)).eval 1) *
        ((Chebyshev.T ℝ n).eval (2 * (b - a) / volume.real E - 1) * B) := by
  let δ : ℝ := (b - a) / 2
  let mid : ℝ := (a + b) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  let Q : Polynomial ℝ := P.comp (C δ * X + C mid)
  have hQdeg : Q.natDegree ≤ n := by
    dsimp [Q]
    refine le_trans Polynomial.natDegree_comp_le ?_
    have hlin : (C δ * X + C mid : Polynomial ℝ).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
      exact le_trans (Polynomial.natDegree_C_mul_le δ X) (by simp)
    exact le_trans (Nat.mul_le_mul_left _ hlin) (by simpa using hdeg)
  have hE_le : volume.real E ≤ b - a := by
    have hm := measureReal_mono hEsub (by simp : volume (Set.Icc a b) ≠ ⊤)
    rwa [Real.volume_real_Icc_of_le hab.le] at hm
  have hY_ge : 1 ≤ 2 * (b - a) / volume.real E - 1 := remez_arg_ge_one he_pos hE_le
  have hT_nonneg : 0 ≤ (Chebyshev.T ℝ n).eval (2 * (b - a) / volume.real E - 1) :=
    le_trans zero_le_one (Chebyshev.one_le_eval_T_real (n : ℤ) hY_ge)
  have hM_nn : 0 ≤ (Chebyshev.T ℝ n).eval (2 * (b - a) / volume.real E - 1) * B :=
    mul_nonneg hT_nonneg hB
  have hQb : ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      |Q.eval u| ≤ (Chebyshev.T ℝ n).eval (2 * (b - a) / volume.real E - 1) * B := by
    intro u hu
    dsimp [Q]
    simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X]
    refine remez_inequality P n hab hB hdeg hEsub he_pos hEbnd ?_
    constructor <;> dsimp [δ, mid] <;> nlinarith [hu.1, hu.2, hab]
  let u : ℝ := (x - mid) / δ
  have hu_mem : u ∈ Set.Icc (-1 : ℝ) 1 := by
    dsimp [u]
    constructor
    · rw [le_div_iff₀ hδ_pos]; dsimp [δ, mid]; linarith [hx.1]
    · rw [div_le_iff₀ hδ_pos]; dsimp [δ, mid]; linarith [hx.2]
  have hQ_int := markov_higher_interior_abs_le Q n s _ hQdeg hM_nn hQb u hu_mem
  have hQ_eval := iterate_derivative_affine_eval P δ mid u s
  have hux : δ * u + mid = x := by
    dsimp [u]
    field_simp [hδ_pos.ne']
    ring
  change (derivative^[s] Q).eval u = δ ^ s * (derivative^[s] P).eval (δ * u + mid) at hQ_eval
  rw [hux] at hQ_eval
  rw [hQ_eval, abs_mul, abs_of_pos (pow_pos hδ_pos s)] at hQ_int
  have hpow_pos : 0 < δ ^ s := pow_pos hδ_pos s
  have hinv_eq : (δ ^ s)⁻¹ = (2 / (b - a)) ^ s := by
    dsimp [δ]
    rw [← inv_pow, inv_div]
  have hle := mul_le_mul_of_nonneg_left hQ_int (inv_nonneg.mpr hpow_pos.le)
  calc
    |(derivative^[s] P).eval x|
        = (δ ^ s)⁻¹ * (δ ^ s * |(derivative^[s] P).eval x|) := by
          field_simp [hpow_pos.ne']
    _ ≤ (δ ^ s)⁻¹ *
          (((derivative^[s] (Chebyshev.T ℝ n)).eval 1) *
            ((Chebyshev.T ℝ n).eval (2 * (b - a) / volume.real E - 1) * B)) := hle
    _ = (2 / (b - a)) ^ s *
          ((derivative^[s] (Chebyshev.T ℝ n)).eval 1) *
          ((Chebyshev.T ℝ n).eval (2 * (b - a) / volume.real E - 1) * B) := by
          rw [hinv_eq]
          ring

/-- **Combined Outer-Measure Remez + Iterated Interior Markov Bound:**
for any `P` of degree `≤ n` bounded by `B ≥ 0` on an arbitrary subset `E ⊆ [a, b]`
(`a < b`, `0 < volume.real E`), all `s`-th derivatives at every `x ∈ [a, b]` obey
  `|(P^(s))(x)| ≤ (2 / (b - a))^s * (∏ j < s, (n - j)^2) * T_n(2(b-a)/|E| - 1) * B`. -/
theorem remez_markov_interior_derivative_bound (P : Polynomial ℝ) (n s : ℕ) {a b B : ℝ}
    (hab : a < b) (hB : 0 ≤ B) (hdeg : P.natDegree ≤ n)
    {E : Set ℝ} (hEsub : E ⊆ Set.Icc a b)
    (he_pos : 0 < volume.real E) (hEbnd : ∀ t ∈ E, |P.eval t| ≤ B)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |(derivative^[s] P).eval x| ≤
      (2 / (b - a)) ^ s *
        (∏ j ∈ Finset.range s, (((n - j : ℕ) : ℝ) ^ 2)) *
        ((Chebyshev.T ℝ n).eval (2 * (b - a) / volume.real E - 1) * B) := by
  let δ : ℝ := (b - a) / 2
  let mid : ℝ := (a + b) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  let Q : Polynomial ℝ := P.comp (C δ * X + C mid)
  have hQdeg : Q.natDegree ≤ n := by
    dsimp [Q]
    refine le_trans Polynomial.natDegree_comp_le ?_
    have hlin : (C δ * X + C mid : Polynomial ℝ).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
      exact le_trans (Polynomial.natDegree_C_mul_le δ X) (by simp)
    exact le_trans (Nat.mul_le_mul_left _ hlin) (by simpa using hdeg)
  have hE_le : volume.real E ≤ b - a := by
    have hm := measureReal_mono hEsub (by simp : volume (Set.Icc a b) ≠ ⊤)
    rwa [Real.volume_real_Icc_of_le hab.le] at hm
  have hY_ge : 1 ≤ 2 * (b - a) / volume.real E - 1 := remez_arg_ge_one he_pos hE_le
  have hT_nonneg : 0 ≤ (Chebyshev.T ℝ n).eval (2 * (b - a) / volume.real E - 1) :=
    le_trans zero_le_one (Chebyshev.one_le_eval_T_real (n : ℤ) hY_ge)
  have hM_nn : 0 ≤ (Chebyshev.T ℝ n).eval (2 * (b - a) / volume.real E - 1) * B :=
    mul_nonneg hT_nonneg hB
  have hQb : ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      |Q.eval u| ≤ (Chebyshev.T ℝ n).eval (2 * (b - a) / volume.real E - 1) * B := by
    intro u hu
    dsimp [Q]
    simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X]
    refine remez_inequality P n hab hB hdeg hEsub he_pos hEbnd ?_
    constructor <;> dsimp [δ, mid] <;> nlinarith [hu.1, hu.2, hab]
  let u : ℝ := (x - mid) / δ
  have hu_mem : u ∈ Set.Icc (-1 : ℝ) 1 := by
    dsimp [u]
    constructor
    · rw [le_div_iff₀ hδ_pos]; dsimp [δ, mid]; linarith [hx.1]
    · rw [div_le_iff₀ hδ_pos]; dsimp [δ, mid]; linarith [hx.2]
  have hQ_int := markov_iterate_derivative_interior_le Q n s hM_nn hQdeg hQb hu_mem
  have hQ_eval := iterate_derivative_affine_eval P δ mid u s
  have hux : δ * u + mid = x := by
    dsimp [u]
    field_simp [hδ_pos.ne']
    ring
  change (derivative^[s] Q).eval u = δ ^ s * (derivative^[s] P).eval (δ * u + mid) at hQ_eval
  rw [hux] at hQ_eval
  rw [hQ_eval, abs_mul, abs_of_pos (pow_pos hδ_pos s)] at hQ_int
  have hpow_pos : 0 < δ ^ s := pow_pos hδ_pos s
  have hinv_eq : (δ ^ s)⁻¹ = (2 / (b - a)) ^ s := by
    dsimp [δ]
    rw [← inv_pow, inv_div]
  have hle := mul_le_mul_of_nonneg_left hQ_int (inv_nonneg.mpr hpow_pos.le)
  calc
    |(derivative^[s] P).eval x|
        = (δ ^ s)⁻¹ * (δ ^ s * |(derivative^[s] P).eval x|) := by
          field_simp [hpow_pos.ne']
    _ ≤ (δ ^ s)⁻¹ *
          ((∏ j ∈ Finset.range s, (((n - j : ℕ) : ℝ) ^ 2)) *
            ((Chebyshev.T ℝ n).eval (2 * (b - a) / volume.real E - 1) * B)) := hle
    _ = (2 / (b - a)) ^ s *
          (∏ j ∈ Finset.range s, (((n - j : ℕ) : ℝ) ^ 2)) *
          ((Chebyshev.T ℝ n).eval (2 * (b - a) / volume.real E - 1) * B) := by
          rw [hinv_eq]
          ring

end Mathematics212
