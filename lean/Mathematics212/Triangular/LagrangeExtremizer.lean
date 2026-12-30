import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# Reciprocal Lagrange Basis and Exact Shrinking-Disk Extremizer

This module defines the Lagrange cardinal polynomials on the finite triangular
reciprocal grid `{1, 1/2, ..., 1/(m+1)}`, establishes their closed-form product
representation, Kronecker delta evaluation, and degree-`≤ m` Lagrange
interpolation recovery, and proves the exact shrinking-disk supremum norm
`triangularMaxNorm m d` together with its explicit alternating-sign extremizer.
-/

namespace Mathematics212

open Polynomial Finset

/-- Real reciprocal Lagrange cardinal polynomial `L_j` on `{1, 1/2, ..., 1/(m+1)}`:
`(-1)^(m + 1 - j) * (j^m / ((j - 1)! * (m + 1 - j)!)) * ∏_{h ∈ Icc 1 (m+1), h ≠ j} (1 - h * X)`. -/
noncomputable def triangularLagrangePolyReal (m j : ℕ) : Polynomial ℝ :=
  Polynomial.C ((-1 : ℝ) ^ (m + 1 - j) *
      ((j : ℝ) ^ m / (((j - 1).factorial : ℝ) * ((m + 1 - j).factorial : ℝ)))) *
    ∏ h ∈ (Finset.Icc 1 (m + 1)).erase j, (1 - Polynomial.C (h : ℝ) * Polynomial.X)

/-- Complex reciprocal Lagrange cardinal polynomial `L_j` on `{1, 1/2, ..., 1/(m+1)}`. -/
noncomputable def triangularLagrangePoly (m j : ℕ) : Polynomial ℂ :=
  Polynomial.C ((-1 : ℂ) ^ (m + 1 - j) *
      ((j : ℂ) ^ m / (((j - 1).factorial : ℂ) * ((m + 1 - j).factorial : ℂ)))) *
    ∏ h ∈ (Finset.Icc 1 (m + 1)).erase j, (1 - Polynomial.C (h : ℂ) * Polynomial.X)

theorem triangularLagrangePoly_eq_map (m j : ℕ) :
    triangularLagrangePoly m j = (triangularLagrangePolyReal m j).map (algebraMap ℝ ℂ) := by
  unfold triangularLagrangePoly triangularLagrangePolyReal
  simp [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_C,
    Polynomial.map_X, Polynomial.map_one]

theorem triangularLagrangePolyReal_eval (m j : ℕ) (t : ℝ) :
    (triangularLagrangePolyReal m j).eval t =
      (-1 : ℝ) ^ (m + 1 - j) *
        ((j : ℝ) ^ m / (((j - 1).factorial : ℝ) * ((m + 1 - j).factorial : ℝ))) *
        ∏ h ∈ (Finset.Icc 1 (m + 1)).erase j, (1 - (h : ℝ) * t) := by
  unfold triangularLagrangePolyReal
  simp [Polynomial.eval_mul, Polynomial.eval_prod]

theorem triangularLagrangePoly_eval (m j : ℕ) (t : ℂ) :
    (triangularLagrangePoly m j).eval t =
      (-1 : ℂ) ^ (m + 1 - j) *
        ((j : ℂ) ^ m / (((j - 1).factorial : ℂ) * ((m + 1 - j).factorial : ℂ))) *
        ∏ h ∈ (Finset.Icc 1 (m + 1)).erase j, (1 - (h : ℂ) * t) := by
  unfold triangularLagrangePoly
  simp [Polynomial.eval_mul, Polynomial.eval_prod]

private theorem linear_factor_natDegree_le {R : Type*} [CommRing R] (c : R) :
    (1 - Polynomial.C c * Polynomial.X).natDegree ≤ 1 := by
  calc
    (1 - Polynomial.C c * Polynomial.X).natDegree
        ≤ max (1 : Polynomial R).natDegree (Polynomial.C c * Polynomial.X).natDegree :=
      Polynomial.natDegree_sub_le _ _
    _ ≤ 1 := by
      simp only [Polynomial.natDegree_one, max_le_iff, zero_le, true_and]
      exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le

theorem triangularLagrangePolyReal_natDegree_le {m j : ℕ}
    (hj1 : 1 ≤ j) (hjm : j ≤ m + 1) :
    (triangularLagrangePolyReal m j).natDegree ≤ m := by
  unfold triangularLagrangePolyReal
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  calc
    (∏ h ∈ (Finset.Icc 1 (m + 1)).erase j, (1 - Polynomial.C (h : ℝ) * Polynomial.X)).natDegree
        ≤ ∑ h ∈ (Finset.Icc 1 (m + 1)).erase j,
            (1 - Polynomial.C (h : ℝ) * Polynomial.X).natDegree :=
      Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _h ∈ (Finset.Icc 1 (m + 1)).erase j, 1 := by
      apply Finset.sum_le_sum
      intro h _
      exact linear_factor_natDegree_le (h : ℝ)
    _ = ((Finset.Icc 1 (m + 1)).erase j).card := by simp
    _ = m := by
      rw [Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨hj1, hjm⟩)]
      simp

theorem triangularLagrangePoly_natDegree_le {m j : ℕ}
    (hj1 : 1 ≤ j) (hjm : j ≤ m + 1) :
    (triangularLagrangePoly m j).natDegree ≤ m := by
  rw [triangularLagrangePoly_eq_map]
  exact Polynomial.natDegree_map_le.trans (triangularLagrangePolyReal_natDegree_le hj1 hjm)

private theorem prod_Icc_natCast_eq_factorial (k : ℕ) :
    ∏ r ∈ Finset.Icc 1 k, (r : ℝ) = (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.prod_insert (by simp), ih, Nat.factorial_succ]
    push_cast
    ring

private theorem Icc_erase_eq_union {m j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m + 1) :
    (Finset.Icc 1 (m + 1)).erase j =
      Finset.Icc 1 (j - 1) ∪ Finset.Icc (j + 1) (m + 1) := by
  ext h
  simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union]
  omega

private theorem prod_Icc_sub_left (j : ℕ) (hj1 : 1 ≤ j) :
    ∏ h ∈ Finset.Icc 1 (j - 1), ((j : ℝ) - (h : ℝ)) = ((j - 1).factorial : ℝ) := by
  rw [← prod_Icc_natCast_eq_factorial (j - 1)]
  refine Finset.prod_bij (fun h _ => j - h) ?_ ?_ ?_ ?_
  · intro h hh
    simp only [Finset.mem_Icc] at hh ⊢
    omega
  · intro h1 hh1 h2 hh2 heq
    simp only [Finset.mem_Icc] at hh1 hh2
    omega
  · intro r hr
    refine ⟨j - r, ?_, ?_⟩
    · simp only [Finset.mem_Icc] at hr ⊢
      omega
    · simp only [Finset.mem_Icc] at hr
      omega
  · intro h hh
    simp only [Finset.mem_Icc] at hh
    have hle : h ≤ j := by omega
    rw [Nat.cast_sub hle]

private theorem prod_Icc_sub_right {m j : ℕ} (hjm : j ≤ m + 1) :
    ∏ h ∈ Finset.Icc (j + 1) (m + 1), ((j : ℝ) - (h : ℝ)) =
      (-1 : ℝ) ^ (m + 1 - j) * ((m + 1 - j).factorial : ℝ) := by
  have hbij :
      ∏ h ∈ Finset.Icc (j + 1) (m + 1), ((j : ℝ) - (h : ℝ)) =
        ∏ r ∈ Finset.Icc 1 (m + 1 - j), ((-1 : ℝ) * (r : ℝ)) := by
    refine Finset.prod_bij (fun h _ => h - j) ?_ ?_ ?_ ?_
    · intro h hh
      simp only [Finset.mem_Icc] at hh ⊢
      omega
    · intro h1 hh1 h2 hh2 heq
      simp only [Finset.mem_Icc] at hh1 hh2
      omega
    · intro r hr
      refine ⟨j + r, ?_, ?_⟩
      · simp only [Finset.mem_Icc] at hr ⊢
        omega
      · omega
    · intro h hh
      simp only [Finset.mem_Icc] at hh
      have hle : j ≤ h := by omega
      rw [Nat.cast_sub hle]
      ring
  rw [hbij, Finset.prod_mul_distrib, Finset.prod_const, prod_Icc_natCast_eq_factorial]
  have hcard : (Finset.Icc 1 (m + 1 - j)).card = m + 1 - j := by simp
  rw [hcard]

theorem triangularLagrangePolyReal_eval_self {m j : ℕ}
    (hj1 : 1 ≤ j) (hjm : j ≤ m + 1) :
    (triangularLagrangePolyReal m j).eval (1 / (j : ℝ)) = 1 := by
  rw [triangularLagrangePolyReal_eval]
  have hj0 : (j : ℝ) ≠ 0 := by positivity
  have hprod_div :
      ∏ h ∈ (Finset.Icc 1 (m + 1)).erase j, (1 - (h : ℝ) * (1 / (j : ℝ))) =
        (∏ h ∈ (Finset.Icc 1 (m + 1)).erase j, ((j : ℝ) - (h : ℝ))) / (j : ℝ) ^ m := by
    have hrewrite :
        ∏ h ∈ (Finset.Icc 1 (m + 1)).erase j, (1 - (h : ℝ) * (1 / (j : ℝ))) =
          ∏ h ∈ (Finset.Icc 1 (m + 1)).erase j, (((j : ℝ) - (h : ℝ)) / (j : ℝ)) := by
      refine Finset.prod_congr rfl ?_
      intro h _
      field_simp
    rw [hrewrite, Finset.prod_div_distrib, Finset.prod_const]
    have hcard : ((Finset.Icc 1 (m + 1)).erase j).card = m := by
      rw [Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨hj1, hjm⟩)]
      simp
    rw [hcard]
  have hdisj : Disjoint (Finset.Icc 1 (j - 1)) (Finset.Icc (j + 1) (m + 1)) := by
    rw [Finset.disjoint_left]
    intro h h1 h2
    simp only [Finset.mem_Icc] at h1 h2
    omega
  have hprod_sub :
      ∏ h ∈ (Finset.Icc 1 (m + 1)).erase j, ((j : ℝ) - (h : ℝ)) =
        (-1 : ℝ) ^ (m + 1 - j) *
          (((j - 1).factorial : ℝ) * ((m + 1 - j).factorial : ℝ)) := by
    rw [Icc_erase_eq_union hj1 hjm, Finset.prod_union hdisj,
      prod_Icc_sub_left j hj1, prod_Icc_sub_right hjm]
    ring
  rw [hprod_div, hprod_sub]
  have hf1 : ((j - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : ((m + 1 - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpow : (j : ℝ) ^ m ≠ 0 := pow_ne_zero m hj0
  have hsign : (-1 : ℝ) ^ (m + 1 - j) * (-1 : ℝ) ^ (m + 1 - j) = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    (-1 : ℝ) ^ (m + 1 - j) *
        ((j : ℝ) ^ m / (((j - 1).factorial : ℝ) * ((m + 1 - j).factorial : ℝ))) *
        ((-1 : ℝ) ^ (m + 1 - j) *
          (((j - 1).factorial : ℝ) * ((m + 1 - j).factorial : ℝ)) / (j : ℝ) ^ m)
        = ((-1 : ℝ) ^ (m + 1 - j) * (-1 : ℝ) ^ (m + 1 - j)) *
          (((j : ℝ) ^ m / (j : ℝ) ^ m) *
          ((((j - 1).factorial : ℝ) * ((m + 1 - j).factorial : ℝ)) /
            (((j - 1).factorial : ℝ) * ((m + 1 - j).factorial : ℝ)))) := by ring
    _ = 1 := by
      rw [hsign, div_self hpow, div_self (mul_ne_zero hf1 hf2)]
      ring

theorem triangularLagrangePolyReal_eval_ne {m j k : ℕ}
    (hk1 : 1 ≤ k) (hkm : k ≤ m + 1) (hkj : k ≠ j) :
    (triangularLagrangePolyReal m j).eval (1 / (k : ℝ)) = 0 := by
  rw [triangularLagrangePolyReal_eval]
  have hmem : k ∈ (Finset.Icc 1 (m + 1)).erase j :=
    Finset.mem_erase.mpr ⟨hkj, Finset.mem_Icc.mpr ⟨hk1, hkm⟩⟩
  have hzero : ∏ h ∈ (Finset.Icc 1 (m + 1)).erase j, (1 - (h : ℝ) * (1 / (k : ℝ))) = 0 := by
    apply Finset.prod_eq_zero hmem
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  rw [hzero, mul_zero]

theorem triangularLagrangePolyReal_eval_reciprocal {m j k : ℕ}
    (hk1 : 1 ≤ k) (hkm : k ≤ m + 1) :
    (triangularLagrangePolyReal m j).eval (1 / (k : ℝ)) = if k = j then 1 else 0 := by
  by_cases hkj : k = j
  · subst hkj
    simp only [↓reduceIte]
    exact triangularLagrangePolyReal_eval_self hk1 hkm
  · simp only [hkj, ↓reduceIte]
    exact triangularLagrangePolyReal_eval_ne hk1 hkm hkj

theorem triangularLagrangePoly_eval_self {m j : ℕ}
    (hj1 : 1 ≤ j) (hjm : j ≤ m + 1) :
    (triangularLagrangePoly m j).eval (1 / (j : ℂ)) = 1 := by
  rw [triangularLagrangePoly_eq_map]
  have harg : (1 / (j : ℂ)) = algebraMap ℝ ℂ (1 / (j : ℝ)) := by simp
  rw [harg, Polynomial.eval_map_algebraMap, Polynomial.aeval_algebraMap_apply]
  simp only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id]
  rw [triangularLagrangePolyReal_eval_self hj1 hjm, map_one]

theorem triangularLagrangePoly_eval_ne {m j k : ℕ}
    (hk1 : 1 ≤ k) (hkm : k ≤ m + 1) (hkj : k ≠ j) :
    (triangularLagrangePoly m j).eval (1 / (k : ℂ)) = 0 := by
  rw [triangularLagrangePoly_eq_map]
  have harg : (1 / (k : ℂ)) = algebraMap ℝ ℂ (1 / (k : ℝ)) := by simp
  rw [harg, Polynomial.eval_map_algebraMap, Polynomial.aeval_algebraMap_apply]
  simp only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id]
  rw [triangularLagrangePolyReal_eval_ne hk1 hkm hkj, map_zero]

theorem triangularLagrangePoly_eval_reciprocal {m j k : ℕ}
    (hk1 : 1 ≤ k) (hkm : k ≤ m + 1) :
    (triangularLagrangePoly m j).eval (1 / (k : ℂ)) = if k = j then 1 else 0 := by
  by_cases hkj : k = j
  · subst hkj
    simp only [↓reduceIte]
    exact triangularLagrangePoly_eval_self hk1 hkm
  · simp only [hkj, ↓reduceIte]
    exact triangularLagrangePoly_eval_ne hk1 hkm hkj

/-- Lagrange interpolation recovery on `{1, 1/2, ..., 1/(m+1)}` for real polynomials of degree `≤ m`. -/
theorem triangularLagrange_interpolation_real {m : ℕ} {P : Polynomial ℝ}
    (hdeg : P.natDegree ≤ m) :
    P = ∑ j ∈ Finset.Icc 1 (m + 1),
      Polynomial.C (P.eval (1 / (j : ℝ))) * triangularLagrangePolyReal m j := by
  set Q : Polynomial ℝ :=
    ∑ j ∈ Finset.Icc 1 (m + 1),
      Polynomial.C (P.eval (1 / (j : ℝ))) * triangularLagrangePolyReal m j
  have hQdeg : Q.natDegree ≤ m := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le m, fun j hj => ?_⟩
    simp only [Finset.mem_Icc] at hj
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      (triangularLagrangePolyReal_natDegree_le hj.1 hj.2)
  have hsub_deg : (P - Q).natDegree < m + 1 :=
    lt_of_le_of_lt ((Polynomial.natDegree_sub_le P Q).trans (max_le hdeg hQdeg))
      (Nat.lt_succ_self m)
  set S : Finset ℝ := (Finset.Icc 1 (m + 1)).image (fun k : ℕ => (1 : ℝ) / (k : ℝ))
  have hinj : Set.InjOn (fun k : ℕ => (1 : ℝ) / (k : ℝ)) (Finset.Icc 1 (m + 1) : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
    have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcast : (a : ℝ) = (b : ℝ) := by
      have h1 := congrArg (fun x => x * (a : ℝ) * (b : ℝ)) hab
      dsimp only at h1
      field_simp at h1
      linarith
    exact Nat.cast_injective hcast
  have hScard : S.card = m + 1 := by
    rw [Finset.card_image_of_injOn hinj]
    simp
  have hzero : ∀ x ∈ S, (P - Q).eval x = 0 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    simp only [Finset.mem_Icc] at hk
    rw [Polynomial.eval_sub, sub_eq_zero]
    symm
    change (∑ j ∈ Finset.Icc 1 (m + 1),
      Polynomial.C (P.eval (1 / (j : ℝ))) * triangularLagrangePolyReal m j).eval (1 / (k : ℝ)) =
      P.eval (1 / (k : ℝ))
    rw [Polynomial.eval_finsetSum]
    have hsum :
        ∑ j ∈ Finset.Icc 1 (m + 1),
          (Polynomial.C (P.eval (1 / (j : ℝ))) * triangularLagrangePolyReal m j).eval (1 / (k : ℝ)) =
        ∑ j ∈ Finset.Icc 1 (m + 1),
          if j = k then P.eval (1 / (k : ℝ)) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [Polynomial.eval_mul, Polynomial.eval_C,
        triangularLagrangePolyReal_eval_reciprocal hk.1 hk.2]
      by_cases hjk : j = k
      · subst hjk; simp
      · have hkj : k ≠ j := Ne.symm hjk
        simp [hjk, hkj]
    rw [hsum, Finset.sum_ite_eq' (Finset.Icc 1 (m + 1)) k]
    simp [Finset.mem_Icc.mpr hk]
  have hdiff : P - Q = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (P - Q) S hzero
      (by rwa [hScard])
  exact sub_eq_zero.mp hdiff

/-- Lagrange interpolation recovery on `{1, 1/2, ..., 1/(m+1)}` for complex polynomials of degree `≤ m`. -/
theorem triangularLagrange_interpolation {m : ℕ} {P : Polynomial ℂ}
    (hdeg : P.natDegree ≤ m) :
    P = ∑ j ∈ Finset.Icc 1 (m + 1),
      Polynomial.C (P.eval (1 / (j : ℂ))) * triangularLagrangePoly m j := by
  set Q : Polynomial ℂ :=
    ∑ j ∈ Finset.Icc 1 (m + 1),
      Polynomial.C (P.eval (1 / (j : ℂ))) * triangularLagrangePoly m j
  have hQdeg : Q.natDegree ≤ m := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le m, fun j hj => ?_⟩
    simp only [Finset.mem_Icc] at hj
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      (triangularLagrangePoly_natDegree_le hj.1 hj.2)
  have hsub_deg : (P - Q).natDegree < m + 1 :=
    lt_of_le_of_lt ((Polynomial.natDegree_sub_le P Q).trans (max_le hdeg hQdeg))
      (Nat.lt_succ_self m)
  set S : Finset ℂ := (Finset.Icc 1 (m + 1)).image (fun k : ℕ => (1 : ℂ) / (k : ℂ))
  have hinj : Set.InjOn (fun k : ℕ => (1 : ℂ) / (k : ℂ)) (Finset.Icc 1 (m + 1) : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
    have ha0 : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hb0 : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcast : (a : ℂ) = (b : ℂ) := by
      have h1 := congrArg (fun x => x * (a : ℂ) * (b : ℂ)) hab
      dsimp only at h1
      field_simp at h1
      exact h1.symm
    exact Nat.cast_injective hcast
  have hScard : S.card = m + 1 := by
    rw [Finset.card_image_of_injOn hinj]
    simp
  have hzero : ∀ x ∈ S, (P - Q).eval x = 0 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    simp only [Finset.mem_Icc] at hk
    rw [Polynomial.eval_sub, sub_eq_zero]
    symm
    change (∑ j ∈ Finset.Icc 1 (m + 1),
      Polynomial.C (P.eval (1 / (j : ℂ))) * triangularLagrangePoly m j).eval (1 / (k : ℂ)) =
      P.eval (1 / (k : ℂ))
    rw [Polynomial.eval_finsetSum]
    have hsum :
        ∑ j ∈ Finset.Icc 1 (m + 1),
          (Polynomial.C (P.eval (1 / (j : ℂ))) * triangularLagrangePoly m j).eval (1 / (k : ℂ)) =
        ∑ j ∈ Finset.Icc 1 (m + 1),
          if j = k then P.eval (1 / (k : ℂ)) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [Polynomial.eval_mul, Polynomial.eval_C,
        triangularLagrangePoly_eval_reciprocal hk.1 hk.2]
      by_cases hjk : j = k
      · subst hjk; simp
      · have hkj : k ≠ j := Ne.symm hjk
        simp [hjk, hkj]
    rw [hsum, Finset.sum_ite_eq' (Finset.Icc 1 (m + 1)) k]
    simp [Finset.mem_Icc.mpr hk]
  have hdiff : P - Q = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (P - Q) S hzero
      (by rwa [hScard])
  exact sub_eq_zero.mp hdiff

/-- Value of the real cardinal polynomial at `t = 0`. -/
theorem triangularLagrangePolyReal_eval_zero (m j : ℕ) :
    (triangularLagrangePolyReal m j).eval 0 =
      (-1 : ℝ) ^ (m + 1 - j) *
        ((j : ℝ) ^ m / (((j - 1).factorial : ℝ) * ((m + 1 - j).factorial : ℝ))) := by
  rw [triangularLagrangePolyReal_eval]
  simp

/-- Absolute value of the real cardinal polynomial at `t = 0`. -/
theorem triangularLagrangePolyReal_eval_zero_abs (m j : ℕ) :
    |(triangularLagrangePolyReal m j).eval 0| =
      (j : ℝ) ^ m / (((j - 1).factorial : ℝ) * ((m + 1 - j).factorial : ℝ)) := by
  rw [triangularLagrangePolyReal_eval_zero, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (by positivity)]

/-- Binomial-coefficient form of `|L_j(0)|` for `1 ≤ j ≤ m + 1`. -/
theorem triangularLagrangePolyReal_eval_zero_abs_eq_choose {m j : ℕ}
    (hj1 : 1 ≤ j) (hjm : j ≤ m + 1) :
    |(triangularLagrangePolyReal m j).eval 0| =
      (m.choose (j - 1) : ℝ) * ((j : ℝ) ^ m / (m.factorial : ℝ)) := by
  rw [triangularLagrangePolyReal_eval_zero_abs]
  have hi : j - 1 ≤ m := by omega
  have hsub : m - (j - 1) = m + 1 - j := by omega
  have hchoose := Nat.choose_mul_factorial_mul_factorial hi
  rw [hsub] at hchoose
  have hchooseR :
      (m.choose (j - 1) : ℝ) * (((j - 1).factorial : ℝ) * ((m + 1 - j).factorial : ℝ)) =
        (m.factorial : ℝ) := by
    exact_mod_cast (by linarith : m.choose (j - 1) * ((j - 1).factorial * (m + 1 - j).factorial) = m.factorial)
  have hf1 : ((j - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : ((m + 1 - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_eq_iff (mul_ne_zero hf1 hf2)]
  calc
    (j : ℝ) ^ m = (j : ℝ) ^ m * ((m.factorial : ℝ) / (m.factorial : ℝ)) := by
      rw [div_self hfm, mul_one]
    _ = (j : ℝ) ^ m *
        ((m.choose (j - 1) : ℝ) * (((j - 1).factorial : ℝ) * ((m + 1 - j).factorial : ℝ)) /
          (m.factorial : ℝ)) := by rw [hchooseR]
    _ = (m.choose (j - 1) : ℝ) * ((j : ℝ) ^ m / (m.factorial : ℝ)) *
        (((j - 1).factorial : ℝ) * ((m + 1 - j).factorial : ℝ)) := by ring

/-- Exact evaluation of `|L_j(-d / m)|` for `d ≥ 0` and `m > 0`. -/
theorem triangularLagrangePolyReal_eval_neg_div_abs {m j : ℕ} {d : ℝ}
    (hm : 0 < m) (hd : 0 ≤ d) :
    |(triangularLagrangePolyReal m j).eval (-d / (m : ℝ))| =
      ((j : ℝ) ^ m / (((j - 1).factorial : ℝ) * ((m + 1 - j).factorial : ℝ))) *
        ∏ h ∈ (Finset.Icc 1 (m + 1)).erase j, (1 + (h : ℝ) * d / (m : ℝ)) := by
  rw [triangularLagrangePolyReal_eval, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_nonneg (by positivity), Finset.abs_prod]
  congr 1
  refine Finset.prod_congr rfl ?_
  intro h _
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hrew : 1 - (h : ℝ) * (-d / (m : ℝ)) = 1 + (h : ℝ) * d / (m : ℝ) := by ring
  rw [hrew, abs_of_nonneg (by positivity)]

/-- Sign-aligned evaluation at `t = -d / m`: `(-1)^(m + 1 - j) * L_j(-d / m) = |L_j(-d / m)|`. -/
theorem triangularLagrangePolyReal_sign_eval_neg_div {m j : ℕ} {d : ℝ}
    (hm : 0 < m) (hd : 0 ≤ d) :
    (-1 : ℝ) ^ (m + 1 - j) * (triangularLagrangePolyReal m j).eval (-d / (m : ℝ)) =
      |(triangularLagrangePolyReal m j).eval (-d / (m : ℝ))| := by
  rw [triangularLagrangePolyReal_eval_neg_div_abs hm hd, triangularLagrangePolyReal_eval]
  have hsign : (-1 : ℝ) ^ (m + 1 - j) * (-1 : ℝ) ^ (m + 1 - j) = 1 := by
    rw [← mul_pow]
    norm_num
  have hprod :
      ∏ h ∈ (Finset.Icc 1 (m + 1)).erase j, (1 - (h : ℝ) * (-d / (m : ℝ))) =
        ∏ h ∈ (Finset.Icc 1 (m + 1)).erase j, (1 + (h : ℝ) * d / (m : ℝ)) := by
    refine Finset.prod_congr rfl ?_
    intro h _
    ring
  rw [hprod]
  calc
    (-1 : ℝ) ^ (m + 1 - j) *
        ((-1 : ℝ) ^ (m + 1 - j) *
          ((j : ℝ) ^ m / (((j - 1).factorial : ℝ) * ((m + 1 - j).factorial : ℝ))) *
          ∏ h ∈ (Finset.Icc 1 (m + 1)).erase j, (1 + (h : ℝ) * d / (m : ℝ)))
        = ((-1 : ℝ) ^ (m + 1 - j) * (-1 : ℝ) ^ (m + 1 - j)) *
          ((j : ℝ) ^ m / (((j - 1).factorial : ℝ) * ((m + 1 - j).factorial : ℝ)) *
          ∏ h ∈ (Finset.Icc 1 (m + 1)).erase j, (1 + (h : ℝ) * d / (m : ℝ))) := by ring
    _ = ((j : ℝ) ^ m / (((j - 1).factorial : ℝ) * ((m + 1 - j).factorial : ℝ))) *
          ∏ h ∈ (Finset.Icc 1 (m + 1)).erase j, (1 + (h : ℝ) * d / (m : ℝ)) := by
      rw [hsign, one_mul]

/-- Disk bound on individual complex Lagrange cardinal polynomials:
for `‖t‖ ≤ d / m`, `‖L_j(t)‖ ≤ |L_j(-d / m)|`. -/
theorem triangularLagrangePoly_norm_eval_le {m j : ℕ} {d : ℝ} {t : ℂ}
    (hm : 0 < m) (hd : 0 ≤ d) (ht : ‖t‖ ≤ d / (m : ℝ)) :
    ‖(triangularLagrangePoly m j).eval t‖ ≤
      |(triangularLagrangePolyReal m j).eval (-d / (m : ℝ))| := by
  rw [triangularLagrangePoly_eval, triangularLagrangePolyReal_eval_neg_div_abs hm hd]
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_div, norm_pow,
    norm_mul, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
  intro h _
  calc
    ‖(1 : ℂ) - (h : ℂ) * t‖ ≤ ‖(1 : ℂ)‖ + ‖(h : ℂ) * t‖ := norm_sub_le _ _
    _ = 1 + (h : ℝ) * ‖t‖ := by simp
    _ ≤ 1 + (h : ℝ) * (d / (m : ℝ)) := by
      have hh : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
      nlinarith
    _ = 1 + (h : ℝ) * d / (m : ℝ) := by ring

/-- Exact worst-case supremum norm `B_m(d)` on the shrinking disk `‖t‖ ≤ d / m`
for polynomials of degree `≤ m` vanishing at `1` and bounded by `1` on `{1, 1/2, ..., 1/(m+1)}`. -/
noncomputable def triangularMaxNorm (m : ℕ) (d : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 2 (m + 1), |(triangularLagrangePolyReal m j).eval (-d / (m : ℝ))|

theorem triangularMaxNorm_nonneg (m : ℕ) (d : ℝ) : 0 ≤ triangularMaxNorm m d :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

/-- Exact shrinking-disk upper bound: any complex polynomial of degree `≤ m` with
`P(1) = 0` and `‖P(1/j)‖ ≤ 1` for `1 ≤ j ≤ m + 1` satisfies `‖P(t)‖ ≤ B_m(d)` on `‖t‖ ≤ d / m`. -/
theorem triangular_disk_upper_bound {m : ℕ} {d : ℝ} {P : Polynomial ℂ}
    (hm : 0 < m) (hd : 0 ≤ d)
    (hdeg : P.natDegree ≤ m)
    (h1 : P.eval 1 = 0)
    (hbound : ∀ j ∈ Finset.Icc 1 (m + 1), ‖P.eval (1 / (j : ℂ))‖ ≤ 1)
    {t : ℂ} (ht : ‖t‖ ≤ d / (m : ℝ)) :
    ‖P.eval t‖ ≤ triangularMaxNorm m d := by
  have hinterp := congrArg (fun Q : Polynomial ℂ => Q.eval t)
    (triangularLagrange_interpolation hdeg)
  rw [hinterp, Polynomial.eval_finsetSum]
  have hsplit : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hterm1 :
      (Polynomial.C (P.eval (1 / ((1 : ℕ) : ℂ))) * triangularLagrangePoly m 1).eval t = 0 := by
    simp [h1]
  rw [hterm1, zero_add]
  refine (norm_sum_le _ _).trans ?_
  unfold triangularMaxNorm
  refine Finset.sum_le_sum ?_
  intro j hj
  rw [Polynomial.eval_mul, Polynomial.eval_C, norm_mul]
  have hj_mem : j ∈ Finset.Icc 1 (m + 1) := by
    simp only [Finset.mem_Icc] at hj ⊢
    omega
  calc
    ‖P.eval (1 / (j : ℂ))‖ * ‖(triangularLagrangePoly m j).eval t‖
        ≤ 1 * ‖(triangularLagrangePoly m j).eval t‖ :=
      mul_le_mul_of_nonneg_right (hbound j hj_mem) (norm_nonneg _)
    _ = ‖(triangularLagrangePoly m j).eval t‖ := one_mul _
    _ ≤ |(triangularLagrangePolyReal m j).eval (-d / (m : ℝ))| :=
      triangularLagrangePoly_norm_eval_le hm hd ht

/-- The explicit alternating-sign real extremizer polynomial
`P*(t) = ∑_{j=2}^{m+1} (-1)^(m + 1 - j) L_j(t)`. -/
noncomputable def triangularExtremizerReal (m : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.Icc 2 (m + 1),
    Polynomial.C ((-1 : ℝ) ^ (m + 1 - j)) * triangularLagrangePolyReal m j

/-- Attainment of `triangularMaxNorm m d` by the explicit alternating-sign real polynomial
`P* = ∑ j ∈ Icc 2 (m + 1), C ((-1)^(m + 1 - j)) * triangularLagrangePolyReal m j`. -/
theorem triangular_extremizer_attained {m : ℕ} {d : ℝ} (hm : 0 < m) (hd : 0 ≤ d) :
    let Pstar : Polynomial ℝ :=
      ∑ j ∈ Finset.Icc 2 (m + 1),
        Polynomial.C ((-1 : ℝ) ^ (m + 1 - j)) * triangularLagrangePolyReal m j
    Pstar.natDegree ≤ m ∧
      Pstar.eval 1 = 0 ∧
      (∀ j ∈ Finset.Icc 1 (m + 1), |Pstar.eval (1 / (j : ℝ))| ≤ 1) ∧
      |Pstar.eval (-d / (m : ℝ))| = triangularMaxNorm m d := by
  intro Pstar
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le m, fun j hj => ?_⟩
    simp only [Finset.mem_Icc] at hj
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      (triangularLagrangePolyReal_natDegree_le (by omega) hj.2)
  · have hone : (1 : ℝ) = 1 / ((1 : ℕ) : ℝ) := by norm_num
    rw [hone, Polynomial.eval_finsetSum]
    apply Finset.sum_eq_zero
    intro j hj
    simp only [Finset.mem_Icc] at hj
    rw [Polynomial.eval_mul, Polynomial.eval_C,
      triangularLagrangePolyReal_eval_ne (by omega) (by omega) (by omega), mul_zero]
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    rw [Polynomial.eval_finsetSum]
    have hsum :
        ∑ j ∈ Finset.Icc 2 (m + 1),
          (Polynomial.C ((-1 : ℝ) ^ (m + 1 - j)) * triangularLagrangePolyReal m j).eval
            (1 / (k : ℝ)) =
        ∑ j ∈ Finset.Icc 2 (m + 1),
          if j = k then (-1 : ℝ) ^ (m + 1 - k) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [Polynomial.eval_mul, Polynomial.eval_C,
        triangularLagrangePolyReal_eval_reciprocal hk.1 hk.2]
      by_cases hjk : j = k
      · subst hjk; simp
      · have hkj : k ≠ j := Ne.symm hjk
        simp [hjk, hkj]
    rw [hsum, Finset.sum_ite_eq' (Finset.Icc 2 (m + 1)) k]
    split_ifs
    · rw [abs_pow, abs_neg, abs_one, one_pow]
    · simp
  · rw [Polynomial.eval_finsetSum]
    have hval :
        ∑ j ∈ Finset.Icc 2 (m + 1),
          (Polynomial.C ((-1 : ℝ) ^ (m + 1 - j)) * triangularLagrangePolyReal m j).eval
            (-d / (m : ℝ)) =
        triangularMaxNorm m d := by
      unfold triangularMaxNorm
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [Polynomial.eval_mul, Polynomial.eval_C]
      exact triangularLagrangePolyReal_sign_eval_neg_div hm hd
    rw [hval, abs_of_nonneg (triangularMaxNorm_nonneg m d)]

/-! ### Unconstrained triangular norm (dropping `P(1) = 0`) -/

/-- Full unconstrained worst-case supremum norm `B_m^{\mathrm{full}}(d)` on `‖t‖ ≤ d / m`
for polynomials of degree `≤ m` bounded by `1` on `{1, 1/2, ..., 1/(m+1)}` (with no `P(1) = 0`
restriction). -/
noncomputable def triangularMaxNormFull (m : ℕ) (d : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 (m + 1), |(triangularLagrangePolyReal m j).eval (-d / (m : ℝ))|

theorem triangularMaxNormFull_nonneg (m : ℕ) (d : ℝ) : 0 ≤ triangularMaxNormFull m d :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

/-- Exact decomposition separating the `j = 1` node from the `P(1) = 0` sum `triangularMaxNorm`. -/
theorem triangularMaxNormFull_eq_add (m : ℕ) (d : ℝ) :
    triangularMaxNormFull m d =
      |(triangularLagrangePolyReal m 1).eval (-d / (m : ℝ))| + triangularMaxNorm m d := by
  unfold triangularMaxNormFull triangularMaxNorm
  have hsplit : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]

/-- Super-exponentially decaying bound on the `j = 1` cardinal term:
`|L_1(-d / m)| ≤ (1 + 2 * d)^m / m!`. -/
theorem triangularLagrangePolyReal_one_eval_neg_div_abs_le {m : ℕ} {d : ℝ}
    (hm : 0 < m) (hd : 0 ≤ d) :
    |(triangularLagrangePolyReal m 1).eval (-d / (m : ℝ))| ≤
      (1 + 2 * d) ^ m / (m.factorial : ℝ) := by
  rw [triangularLagrangePolyReal_eval_neg_div_abs hm hd]
  simp only [Nat.cast_one, one_pow, Nat.sub_self, Nat.factorial_zero, Nat.add_sub_cancel, one_mul]
  have hprod :
      ∏ h ∈ (Finset.Icc 1 (m + 1)).erase 1, (1 + (h : ℝ) * d / (m : ℝ)) ≤ (1 + 2 * d) ^ m := by
    have hcard : ((Finset.Icc 1 (m + 1)).erase 1).card = m := by
      rw [Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)]
      simp
    calc
      ∏ h ∈ (Finset.Icc 1 (m + 1)).erase 1, (1 + (h : ℝ) * d / (m : ℝ))
          ≤ ∏ _h ∈ (Finset.Icc 1 (m + 1)).erase 1, (1 + 2 * d) := by
        refine Finset.prod_le_prod₀ (fun h _ => by positivity) ?_
        intro h hh
        have hmem := (Finset.mem_erase.mp hh).2
        have hhm : h ≤ m + 1 := (Finset.mem_Icc.mp hmem).2
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
        have hdiv : (h : ℝ) * d / (m : ℝ) ≤ 2 * d := by
          rw [div_le_iff₀ hm_pos]
          have h2m : (h : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (show h ≤ 2 * m by omega)
          nlinarith
        linarith
      _ = (1 + 2 * d) ^ ((Finset.Icc 1 (m + 1)).erase 1).card := Finset.prod_const _
      _ = (1 + 2 * d) ^ m := by rw [hcard]
  calc
    1 / (m.factorial : ℝ) *
        ∏ h ∈ (Finset.Icc 1 (m + 1)).erase 1, (1 + (h : ℝ) * d / (m : ℝ))
        ≤ 1 / (m.factorial : ℝ) * (1 + 2 * d) ^ m :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = (1 + 2 * d) ^ m / (m.factorial : ℝ) := by ring

/-- Exact unconstrained shrinking-disk upper bound (no `P(1) = 0` hypothesis):
any complex polynomial of degree `≤ m` with `‖P(1/j)‖ ≤ 1` for `1 ≤ j ≤ m + 1` satisfies
`‖P(t)‖ ≤ triangularMaxNormFull m d` on `‖t‖ ≤ d / m`. -/
theorem triangular_disk_upper_bound_full {m : ℕ} {d : ℝ} {P : Polynomial ℂ}
    (hm : 0 < m) (hd : 0 ≤ d)
    (hdeg : P.natDegree ≤ m)
    (hbound : ∀ j ∈ Finset.Icc 1 (m + 1), ‖P.eval (1 / (j : ℂ))‖ ≤ 1)
    {t : ℂ} (ht : ‖t‖ ≤ d / (m : ℝ)) :
    ‖P.eval t‖ ≤ triangularMaxNormFull m d := by
  have hinterp := congrArg (fun Q : Polynomial ℂ => Q.eval t)
    (triangularLagrange_interpolation hdeg)
  rw [hinterp, Polynomial.eval_finsetSum]
  refine (norm_sum_le _ _).trans ?_
  unfold triangularMaxNormFull
  refine Finset.sum_le_sum ?_
  intro j hj
  rw [Polynomial.eval_mul, Polynomial.eval_C, norm_mul]
  calc
    ‖P.eval (1 / (j : ℂ))‖ * ‖(triangularLagrangePoly m j).eval t‖
        ≤ 1 * ‖(triangularLagrangePoly m j).eval t‖ :=
      mul_le_mul_of_nonneg_right (hbound j hj) (norm_nonneg _)
    _ = ‖(triangularLagrangePoly m j).eval t‖ := one_mul _
    _ ≤ |(triangularLagrangePolyReal m j).eval (-d / (m : ℝ))| :=
      triangularLagrangePoly_norm_eval_le hm hd ht

/-- The explicit unconstrained alternating-sign real extremizer polynomial
`P*_full(t) = ∑_{j=1}^{m+1} (-1)^(m + 1 - j) L_j(t)`. -/
noncomputable def triangularExtremizerFullReal (m : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.Icc 1 (m + 1),
    Polynomial.C ((-1 : ℝ) ^ (m + 1 - j)) * triangularLagrangePolyReal m j

/-- Attainment of `triangularMaxNormFull m d` by the explicit alternating-sign real polynomial
`P* = ∑ j ∈ Icc 1 (m + 1), C ((-1)^(m + 1 - j)) * triangularLagrangePolyReal m j`. -/
theorem triangular_extremizer_attained_full {m : ℕ} {d : ℝ} (hm : 0 < m) (hd : 0 ≤ d) :
    let Pstar : Polynomial ℝ :=
      ∑ j ∈ Finset.Icc 1 (m + 1),
        Polynomial.C ((-1 : ℝ) ^ (m + 1 - j)) * triangularLagrangePolyReal m j
    Pstar.natDegree ≤ m ∧
      (∀ j ∈ Finset.Icc 1 (m + 1), |Pstar.eval (1 / (j : ℝ))| ≤ 1) ∧
      |Pstar.eval (-d / (m : ℝ))| = triangularMaxNormFull m d := by
  intro Pstar
  refine ⟨?_, ?_, ?_⟩
  · refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le m, fun j hj => ?_⟩
    simp only [Finset.mem_Icc] at hj
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      (triangularLagrangePolyReal_natDegree_le hj.1 hj.2)
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    rw [Polynomial.eval_finsetSum]
    have hsum :
        ∑ j ∈ Finset.Icc 1 (m + 1),
          (Polynomial.C ((-1 : ℝ) ^ (m + 1 - j)) * triangularLagrangePolyReal m j).eval
            (1 / (k : ℝ)) =
        ∑ j ∈ Finset.Icc 1 (m + 1),
          if j = k then (-1 : ℝ) ^ (m + 1 - k) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [Polynomial.eval_mul, Polynomial.eval_C,
        triangularLagrangePolyReal_eval_reciprocal hk.1 hk.2]
      by_cases hjk : j = k
      · subst hjk; simp
      · have hkj : k ≠ j := Ne.symm hjk
        simp [hjk, hkj]
    rw [hsum, Finset.sum_ite_eq' (Finset.Icc 1 (m + 1)) k]
    simp only [Finset.mem_Icc.mpr hk, ↓reduceIte, abs_pow, abs_neg, abs_one, one_pow, le_refl]
  · rw [Polynomial.eval_finsetSum]
    have hval :
        ∑ j ∈ Finset.Icc 1 (m + 1),
          (Polynomial.C ((-1 : ℝ) ^ (m + 1 - j)) * triangularLagrangePolyReal m j).eval
            (-d / (m : ℝ)) =
        triangularMaxNormFull m d := by
      unfold triangularMaxNormFull
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [Polynomial.eval_mul, Polynomial.eval_C]
      exact triangularLagrangePolyReal_sign_eval_neg_div hm hd
    rw [hval, abs_of_nonneg (triangularMaxNormFull_nonneg m d)]

end Mathematics212
