import Mathematics212.Grid.Sharpness
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic

/-!
# Graded reciprocal Newton basis algebra and `exp (1/4)` submultiplicativity

For `m ≥ 1`, let `V_m = {P ∈ ℝ[X] : deg P ≤ m, P(1) = 0}`. We equip `V_m` with the
reciprocal Newton basis
`Φ_{m,a}(X) = X^(m - a) * ∏_{h=1}^a (1 - h * X)` (`1 ≤ a ≤ m`),
prove its exact falling-factorial multiplication law, establish linear independence
and the forward-difference coordinate expansion on `V_m`, and show that the weighted
`ℓ¹` norm
`‖P‖_m = ∑_{a=1}^m |b_a| * (a! * (a+1)!) / (m! * (m+1)!)`
is submultiplicative with universal constant `exp (1/4)`:
`‖P * Q‖_{i+j} ≤ exp (1/4) * ‖P‖_i * ‖Q‖_j`.

This graded algebra structure accompanies the forward-difference expansion in
`Mathematics212.Gevrey.SmallDiskNewton` and supports bilinear recurrence
applications beyond the core manuscript.
-/

noncomputable section
namespace Mathematics212

open Polynomial Finset

/-- The reciprocal Newton basis element `Φ_{m,a}(X) = X^(m - a) * ∏_{h=1}^a (1 - h * X)`. -/
def reciprocalNewtonBasis (m a : ℕ) : Polynomial ℝ :=
  Polynomial.X ^ (m - a) * reciprocalAnnihilator a

/-- The `k`-th forward-difference coordinate of `P` in degree `m`, recovering the
coefficient of `reciprocalNewtonBasis m k`. -/
def newtonFwdCoeff (m k : ℕ) (P : Polynomial ℝ) : ℝ :=
  (k.factorial : ℝ)⁻¹ *
    ∑ j ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) *
        ((1 + (j : ℝ)) ^ m * P.eval (1 / (1 + (j : ℝ))))

/-- Graded factorial weights `w(m, a) = a!(a + 1)! / (m!(m + 1)!)`. -/
def gradedNewtonWeight (m a : ℕ) : ℝ :=
  ((a.factorial * (a + 1).factorial : ℕ) : ℝ) / ((m.factorial * (m + 1).factorial : ℕ) : ℝ)

/-- Weighted `ℓ¹` norm in the degree-`m` reciprocal Newton basis. -/
def gradedNewtonNorm (m : ℕ) (P : Polynomial ℝ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 m, |newtonFwdCoeff m a P| * gradedNewtonWeight m a

/-! ### Basic properties of `reciprocalAnnihilator` and `reciprocalNewtonBasis` -/

lemma reciprocalAnnihilator_zero : reciprocalAnnihilator 0 = 1 := by
  simp [reciprocalAnnihilator]

lemma reciprocalAnnihilator_succ (k : ℕ) :
    reciprocalAnnihilator (k + 1) =
      reciprocalAnnihilator k * (1 - Polynomial.C ((k + 1 : ℕ) : ℝ) * Polynomial.X) := by
  unfold reciprocalAnnihilator
  have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
  rw [hIcc, Finset.prod_insert hnotmem, mul_comm]

lemma reciprocalAnnihilator_eval_reciprocal_ne_zero {k n : ℕ} (h : k < n) :
    (reciprocalAnnihilator k).eval (1 / (n : ℝ)) ≠ 0 := by
  rw [reciprocalAnnihilator_eval, Finset.prod_ne_zero_iff]
  intro j hj
  rw [Finset.mem_Icc] at hj
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hjn : (j : ℝ) ≠ (n : ℝ) := by
    exact_mod_cast (show j ≠ n by omega)
  intro hzero
  have h1 : (j : ℝ) * (1 / (n : ℝ)) = 1 := by linarith
  have h2 : (j : ℝ) = (n : ℝ) := by
    field_simp [hn] at h1
    linarith
  exact hjn h2

lemma reciprocalNewtonBasis_natDegree_le {m a : ℕ} (ham : a ≤ m) :
    (reciprocalNewtonBasis m a).natDegree ≤ m := by
  unfold reciprocalNewtonBasis
  calc
    (Polynomial.X ^ (m - a) * reciprocalAnnihilator a).natDegree
        ≤ (Polynomial.X ^ (m - a) : Polynomial ℝ).natDegree +
            (reciprocalAnnihilator a).natDegree :=
      Polynomial.natDegree_mul_le
    _ ≤ (m - a) + a := by
      gcongr
      · simp
      · exact reciprocalAnnihilator_natDegree_le a
    _ = m := Nat.sub_add_cancel ham

lemma reciprocalNewtonBasis_eval_one {m a : ℕ} (ha : 1 ≤ a) :
    (reciprocalNewtonBasis m a).eval 1 = 0 := by
  unfold reciprocalNewtonBasis
  rw [Polynomial.eval_mul]
  have h1 : (reciprocalAnnihilator a).eval (1 / ((1 : ℕ) : ℝ)) = 0 :=
    reciprocalAnnihilator_eval_reciprocal_zero_of_le (by norm_num) ha
  norm_num at h1
  rw [h1, mul_zero]

/-! ### Exact falling-factorial multiplication law -/

private lemma reciprocalAnnihilator_mul_range (a b : ℕ) :
    reciprocalAnnihilator a * reciprocalAnnihilator b =
      ∑ h ∈ Finset.range (a + 1),
        ((a.choose h * b.choose h * h.factorial : ℕ) : ℝ) •
          (Polynomial.X ^ h * reciprocalAnnihilator (a + b - h)) := by
  induction b with
  | zero =>
    rw [reciprocalAnnihilator_zero, mul_one]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro h _ hh
      have hch : Nat.choose 0 h = 0 := Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hh)
      simp [hch]
    · intro h0
      exact absurd (Finset.mem_range.2 (Nat.succ_pos a)) h0
  | succ b ih =>
    rw [reciprocalAnnihilator_succ, ← mul_assoc, ih, Finset.sum_mul]
    have hstep :
        ∀ h ∈ Finset.range (a + 1),
          (((a.choose h * b.choose h * h.factorial : ℕ) : ℝ) •
              (Polynomial.X ^ h * reciprocalAnnihilator (a + b - h))) *
            (1 - Polynomial.C ((b + 1 : ℕ) : ℝ) * Polynomial.X) =
          ((a.choose h * b.choose h * h.factorial : ℕ) : ℝ) •
              (Polynomial.X ^ h * reciprocalAnnihilator (a + (b + 1) - h)) +
          ((a.choose h * (a - h) * b.choose h * h.factorial : ℕ) : ℝ) •
              (Polynomial.X ^ (h + 1) * reciprocalAnnihilator (a + b - h)) := by
      intro h hh
      have hha : h ≤ a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hh)
      have hlin :
          (1 - Polynomial.C ((b + 1 : ℕ) : ℝ) * Polynomial.X) =
            (1 - Polynomial.C ((a + b - h + 1 : ℕ) : ℝ) * Polynomial.X) +
              Polynomial.C ((a - h : ℕ) : ℝ) * Polynomial.X := by
        have hcast : ((a + b - h + 1 : ℕ) : ℝ) = ((b + 1 : ℕ) : ℝ) + ((a - h : ℕ) : ℝ) := by
          exact_mod_cast (show a + b - h + 1 = b + 1 + (a - h) by omega)
        rw [hcast, map_add]
        ring
      have habh : a + (b + 1) - h = a + b - h + 1 := by omega
      rw [smul_mul_assoc, hlin, mul_add, smul_add]
      congr 1
      · rw [mul_assoc (Polynomial.X ^ h), ← reciprocalAnnihilator_succ, ← habh]
      · simp only [Polynomial.smul_eq_C_mul]
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, map_mul, map_mul, map_mul]
        rw [Nat.cast_mul, Nat.cast_mul, map_mul, map_mul]
        ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    have hsecond :
        ∑ h ∈ Finset.range (a + 1),
          ((a.choose h * (a - h) * b.choose h * h.factorial : ℕ) : ℝ) •
            (Polynomial.X ^ (h + 1) * reciprocalAnnihilator (a + b - h)) =
        ∑ h ∈ Finset.range (a + 1),
          if h = 0 then (0 : Polynomial ℝ)
          else ((a.choose h * b.choose (h - 1) * h.factorial : ℕ) : ℝ) •
            (Polynomial.X ^ h * reciprocalAnnihilator (a + (b + 1) - h)) := by
      rw [Finset.sum_range_succ, Nat.sub_self]
      simp only [mul_zero, zero_mul, Nat.cast_zero, zero_smul, add_zero]
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, add_zero]
      apply Finset.sum_congr rfl
      intro h _
      have hchoose : a.choose h * (a - h) = a.choose (h + 1) * (h + 1) :=
        (Nat.choose_succ_right_eq a h).symm
      have hfac : a.choose h * (a - h) * b.choose h * h.factorial =
          a.choose (h + 1) * b.choose h * (h + 1).factorial := by
        rw [hchoose, Nat.factorial_succ]
        ring
      have hsub : a + (b + 1) - (h + 1) = a + b - h := by omega
      simp only [Nat.add_sub_cancel, hsub, hfac]
    rw [hsecond, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro h _
    rcases h with _ | h
    · simp
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [← add_smul]
      congr 1
      have hch : (b + 1).choose (h + 1) = b.choose h + b.choose (h + 1) :=
        Nat.choose_succ_succ b h
      rw [hch]
      push_cast
      ring

/-- Exact falling-factorial product law for the reciprocal annihilators. -/
theorem reciprocalAnnihilator_mul (a b : ℕ) :
    reciprocalAnnihilator a * reciprocalAnnihilator b =
      ∑ h ∈ Finset.range (min a b + 1),
        ((a.choose h * b.choose h * h.factorial : ℕ) : ℝ) •
          (Polynomial.X ^ h * reciprocalAnnihilator (a + b - h)) := by
  rw [reciprocalAnnihilator_mul_range]
  symm
  apply Finset.sum_subset
  · intro h hh
    exact Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hh) (Nat.succ_le_succ (min_le_left a b)))
  · intro h hh hnot
    have hgt : min a b < h := by
      simp only [Finset.mem_range] at hnot
      omega
    have hha : h ≤ a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hh)
    have hbh : b < h := by omega
    rw [Nat.choose_eq_zero_of_lt hbh]
    simp

/-- Exact falling-factorial multiplication law in the graded reciprocal Newton basis:
`Φ_{i,a} * Φ_{j,b} = ∑_{h=0}^{min a b} C(a, h) C(b, h) h! Φ_{i+j, a+b-h}`. -/
theorem reciprocalNewtonBasis_mul {i j a b : ℕ} (hai : a ≤ i) (hbj : b ≤ j) :
    reciprocalNewtonBasis i a * reciprocalNewtonBasis j b =
      ∑ h ∈ Finset.range (min a b + 1),
        ((a.choose h * b.choose h * h.factorial : ℕ) : ℝ) •
          reciprocalNewtonBasis (i + j) (a + b - h) := by
  unfold reciprocalNewtonBasis
  calc
    (Polynomial.X ^ (i - a) * reciprocalAnnihilator a) *
        (Polynomial.X ^ (j - b) * reciprocalAnnihilator b)
        = Polynomial.X ^ ((i - a) + (j - b)) *
            (reciprocalAnnihilator a * reciprocalAnnihilator b) := by
          rw [pow_add]
          ring
    _ = Polynomial.X ^ ((i - a) + (j - b)) *
          ∑ h ∈ Finset.range (min a b + 1),
            ((a.choose h * b.choose h * h.factorial : ℕ) : ℝ) •
              (Polynomial.X ^ h * reciprocalAnnihilator (a + b - h)) := by
          rw [reciprocalAnnihilator_mul]
    _ = ∑ h ∈ Finset.range (min a b + 1),
          ((a.choose h * b.choose h * h.factorial : ℕ) : ℝ) •
            (Polynomial.X ^ (i + j - (a + b - h)) * reciprocalAnnihilator (a + b - h)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro h hh
          have hmin : h ≤ min a b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hh)
          have hha : h ≤ a := le_trans hmin (min_le_left a b)
          have hhb : h ≤ b := le_trans hmin (min_le_right a b)
          have hexp : (i - a) + (j - b) + h = i + j - (a + b - h) := by omega
          rw [mul_smul_comm, ← mul_assoc, ← pow_add, hexp]

/-! ### Forward-difference duality, linear independence, and expansion -/

private lemma prod_Icc_sub_eq_descFactorial (j b : ℕ) :
    ∏ h ∈ Finset.Icc 1 b, ((1 + (j : ℝ)) - (h : ℝ)) =
      ((b.factorial * j.choose b : ℕ) : ℝ) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hIcc : Finset.Icc 1 (b + 1) = insert (b + 1) (Finset.Icc 1 b) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : b + 1 ∉ Finset.Icc 1 b := by simp
    rw [hIcc, Finset.prod_insert hnotmem, ih]
    by_cases hjb : b ≤ j
    · have h1 : (1 + (j : ℝ)) - ((b + 1 : ℕ) : ℝ) = ((j - b : ℕ) : ℝ) := by
        have hnat : (j - b : ℕ) + (b + 1) = 1 + j := by omega
        have hreal : ((j - b : ℕ) : ℝ) + ((b + 1 : ℕ) : ℝ) = 1 + (j : ℝ) := by
          exact_mod_cast hnat
        linarith
      rw [h1]
      have hnat : (j - b) * (b.factorial * j.choose b) = (b + 1).factorial * j.choose (b + 1) := by
        have hch := Nat.choose_succ_right_eq j b
        rw [Nat.factorial_succ]
        nlinarith
      exact_mod_cast hnat
    · have hlt : j < b := by omega
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (by omega : j < b + 1)]
      simp

private lemma alternating_choose_choose_sum (k b : ℕ) :
    ∑ j ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) * (j.choose b : ℝ) =
      if k = b then 1 else 0 := by
  by_cases hkb : k < b
  · have hne : k ≠ b := by omega
    simp only [hne, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro j hj
    have hjb : j < b := lt_of_le_of_lt (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) hkb
    rw [Nat.choose_eq_zero_of_lt hjb]
    simp
  · have hbk : b ≤ k := by omega
    by_cases heq : k = b
    · subst heq
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j hj hjk
        have hlt : j < k := by
          have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          omega
        rw [Nat.choose_eq_zero_of_lt hlt]
        simp
      · intro hk
        exact absurd (Finset.mem_range.2 (Nat.lt_succ_self k)) hk
    · simp only [heq, ↓reduceIte]
      have hpos : 0 < k - b := by omega
      have hsub :
          ∑ j ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) * (j.choose b : ℝ) =
          ∑ j ∈ Finset.Icc b k,
            (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) * (j.choose b : ℝ) := by
        symm
        apply Finset.sum_subset
        · intro j hj
          rw [Finset.mem_Icc] at hj
          exact Finset.mem_range.2 (by omega)
        · intro j hj hnot
          rw [Finset.mem_range] at hj
          rw [Finset.mem_Icc] at hnot
          have hlt : j < b := by omega
          rw [Nat.choose_eq_zero_of_lt hlt]
          simp
      rw [hsub]
      have hshift :
          ∑ j ∈ Finset.Icc b k,
            (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) * (j.choose b : ℝ) =
          (k.choose b : ℝ) *
            ∑ r ∈ Finset.range (k - b + 1),
              (1 : ℝ) ^ r * (-1 : ℝ) ^ (k - b - r) * ((k - b).choose r : ℝ) := by
        rw [Finset.mul_sum]
        symm
        apply Finset.sum_nbij (fun r => r + b)
        · intro r hr
          rw [Finset.mem_range] at hr
          exact Finset.mem_Icc.2 (by omega)
        · intro r₁ _ r₂ _ h
          dsimp only at h
          omega
        · intro j hj
          rw [Finset.mem_coe, Finset.mem_Icc] at hj
          refine ⟨j - b, Finset.mem_coe.2 (Finset.mem_range.2 (by omega)), ?_⟩
          dsimp only
          omega
        · intro r hr
          rw [Finset.mem_range] at hr
          have hrb : r + b ≤ k := by omega
          have hchoose : k.choose (r + b) * (r + b).choose b = k.choose b * (k - b).choose r := by
            have h1 := Nat.choose_mul (n := k) (by omega : b ≤ r + b)
            have h2 : r + b - b = r := by omega
            rw [h2] at h1
            exact h1
          have hchooseR : (k.choose (r + b) : ℝ) * ((r + b).choose b : ℝ) =
              (k.choose b : ℝ) * ((k - b).choose r : ℝ) := by
            exact_mod_cast hchoose
          have hsub_exp : k - (r + b) = k - b - r := by omega
          rw [hsub_exp, one_pow, one_mul]
          calc
            (k.choose b : ℝ) * ((-1 : ℝ) ^ (k - b - r) * ((k - b).choose r : ℝ))
                = (-1 : ℝ) ^ (k - b - r) * ((k.choose b : ℝ) * ((k - b).choose r : ℝ)) := by ring
            _ = (-1 : ℝ) ^ (k - b - r) * ((k.choose (r + b) : ℝ) * ((r + b).choose b : ℝ)) := by
              rw [← hchooseR]
            _ = (-1 : ℝ) ^ (k - b - r) * (k.choose (r + b) : ℝ) * ((r + b).choose b : ℝ) := by ring
      rw [hshift, ← add_pow (1 : ℝ) (-1 : ℝ) (k - b)]
      norm_num [Nat.ne_of_gt hpos]

lemma newtonFwdCoeff_add (m k : ℕ) (P Q : Polynomial ℝ) :
    newtonFwdCoeff m k (P + Q) = newtonFwdCoeff m k P + newtonFwdCoeff m k Q := by
  unfold newtonFwdCoeff
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Polynomial.eval_add]
  ring

lemma newtonFwdCoeff_sub (m k : ℕ) (P Q : Polynomial ℝ) :
    newtonFwdCoeff m k (P - Q) = newtonFwdCoeff m k P - newtonFwdCoeff m k Q := by
  unfold newtonFwdCoeff
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Polynomial.eval_sub]
  ring

lemma newtonFwdCoeff_smul (m k : ℕ) (c : ℝ) (P : Polynomial ℝ) :
    newtonFwdCoeff m k (c • P) = c * newtonFwdCoeff m k P := by
  unfold newtonFwdCoeff
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Polynomial.eval_smul, smul_eq_mul]
  ring

lemma newtonFwdCoeff_C_mul (m k : ℕ) (c : ℝ) (P : Polynomial ℝ) :
    newtonFwdCoeff m k (Polynomial.C c * P) = c * newtonFwdCoeff m k P := by
  rw [← Polynomial.smul_eq_C_mul, newtonFwdCoeff_smul]

lemma newtonFwdCoeff_sum {ι : Type*} (s : Finset ι) (m k : ℕ) (f : ι → Polynomial ℝ) :
    newtonFwdCoeff m k (∑ i ∈ s, f i) = ∑ i ∈ s, newtonFwdCoeff m k (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [newtonFwdCoeff]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, newtonFwdCoeff_add, ih, Finset.sum_insert ha]

/-- Orthogonality: `newtonFwdCoeff m k` is dual to `reciprocalNewtonBasis m b`. -/
theorem newtonFwdCoeff_reciprocalNewtonBasis {m k b : ℕ} (hbm : b ≤ m) :
    newtonFwdCoeff m k (reciprocalNewtonBasis m b) = if k = b then 1 else 0 := by
  unfold newtonFwdCoeff
  have heval :
      ∀ j : ℕ,
        (1 + (j : ℝ)) ^ m * (reciprocalNewtonBasis m b).eval (1 / (1 + (j : ℝ))) =
          ((b.factorial * j.choose b : ℕ) : ℝ) := by
    intro j
    have hpos : (0 : ℝ) < 1 + (j : ℝ) := by positivity
    have hne : (1 + (j : ℝ)) ≠ 0 := ne_of_gt hpos
    unfold reciprocalNewtonBasis
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, reciprocalAnnihilator_eval]
    have hpow : (1 + (j : ℝ)) ^ m = (1 + (j : ℝ)) ^ (m - b) * (1 + (j : ℝ)) ^ b := by
      rw [← pow_add, Nat.sub_add_cancel hbm]
    rw [hpow]
    have hcancel : (1 + (j : ℝ)) ^ (m - b) * (1 / (1 + (j : ℝ))) ^ (m - b) = 1 := by
      rw [← mul_pow, mul_one_div_cancel hne, one_pow]
    have hprod :
        (1 + (j : ℝ)) ^ b * ∏ h ∈ Finset.Icc 1 b, (1 - (h : ℝ) * (1 / (1 + (j : ℝ)))) =
          ∏ h ∈ Finset.Icc 1 b, ((1 + (j : ℝ)) - (h : ℝ)) := by
      have hconst : (1 + (j : ℝ)) ^ b = ∏ _h ∈ Finset.Icc 1 b, (1 + (j : ℝ)) := by
        rw [Finset.prod_const]
        simp
      rw [hconst, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro h _
      field_simp [hne]
    calc
      (1 + (j : ℝ)) ^ (m - b) * (1 + (j : ℝ)) ^ b *
          ((1 / (1 + (j : ℝ))) ^ (m - b) *
            ∏ h ∈ Finset.Icc 1 b, (1 - (h : ℝ) * (1 / (1 + (j : ℝ)))))
          = ((1 + (j : ℝ)) ^ (m - b) * (1 / (1 + (j : ℝ))) ^ (m - b)) *
            ((1 + (j : ℝ)) ^ b *
              ∏ h ∈ Finset.Icc 1 b, (1 - (h : ℝ) * (1 / (1 + (j : ℝ))))) := by ring
      _ = ∏ h ∈ Finset.Icc 1 b, ((1 + (j : ℝ)) - (h : ℝ)) := by rw [hcancel, one_mul, hprod]
      _ = ((b.factorial * j.choose b : ℕ) : ℝ) := prod_Icc_sub_eq_descFactorial j b
  have hsum :
      ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) *
          ((1 + (j : ℝ)) ^ m * (reciprocalNewtonBasis m b).eval (1 / (1 + (j : ℝ)))) =
      (b.factorial : ℝ) *
        ∑ j ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) * (j.choose b : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [heval j]
    push_cast
    ring
  rw [hsum, alternating_choose_choose_sum]
  by_cases hkb : k = b
  · subst hkb
    have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
    simp [hfac]
  · simp [hkb]

/-- Linear independence of the reciprocal Newton basis `{Φ_{m,a} : 1 ≤ a ≤ m}`. -/
theorem reciprocalNewtonBasis_linearIndependent (m : ℕ) :
    LinearIndependent ℝ (fun a : Finset.Icc 1 m => reciprocalNewtonBasis m a.1) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg a
  have h0 : newtonFwdCoeff m a.1 (∑ b : Finset.Icc 1 m, g b • reciprocalNewtonBasis m b.1) = 0 := by
    rw [hg]
    simp [newtonFwdCoeff]
  rw [newtonFwdCoeff_sum] at h0
  have hterm :
      ∑ b : Finset.Icc 1 m, newtonFwdCoeff m a.1 (g b • reciprocalNewtonBasis m b.1) = g a := by
    rw [Finset.sum_eq_single a]
    · rw [newtonFwdCoeff_smul, newtonFwdCoeff_reciprocalNewtonBasis (Finset.mem_Icc.1 a.2).2]
      simp
    · intro b _ hba
      rw [newtonFwdCoeff_smul, newtonFwdCoeff_reciprocalNewtonBasis (Finset.mem_Icc.1 b.2).2]
      have hne : a.1 ≠ b.1 := fun h => hba (Subtype.ext h.symm)
      simp [hne]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  linarith

/-- Forward-difference expansion of any `P ∈ ℝ[X]` with `deg P ≤ m` and `P(1) = 0` in the
reciprocal Newton basis `{Φ_{m,k} : 1 ≤ k ≤ m}`. -/
theorem eq_sum_newtonFwdCoeff {m : ℕ} {P : Polynomial ℝ}
    (hdeg : P.natDegree ≤ m) (h1 : P.eval 1 = 0) :
    P = ∑ k ∈ Finset.Icc 1 m, Polynomial.C (newtonFwdCoeff m k P) * reciprocalNewtonBasis m k := by
  set Q : Polynomial ℝ :=
    ∑ k ∈ Finset.Icc 1 m, Polynomial.C (newtonFwdCoeff m k P) * reciprocalNewtonBasis m k
  set D : Polynomial ℝ := P - Q
  have hQdeg : Q.natDegree ≤ m := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
    intro k hk
    calc
      (Polynomial.C (newtonFwdCoeff m k P) * reciprocalNewtonBasis m k).natDegree
          ≤ (Polynomial.C (newtonFwdCoeff m k P)).natDegree +
              (reciprocalNewtonBasis m k).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + m := by
          gcongr
          · simp
          · exact reciprocalNewtonBasis_natDegree_le (Finset.mem_Icc.1 hk).2
      _ = m := zero_add m
  have hDdeg : D.natDegree ≤ m := by
    calc
      (P - Q).natDegree ≤ max P.natDegree Q.natDegree := Polynomial.natDegree_sub_le _ _
      _ ≤ m := max_le hdeg hQdeg
  have hD1 : D.eval 1 = 0 := by
    simp only [D, Q, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, h1, zero_sub, neg_eq_zero]
    apply Finset.sum_eq_zero
    intro k hk
    rw [reciprocalNewtonBasis_eval_one (Finset.mem_Icc.1 hk).1, mul_zero]
  have hDcoeff : ∀ k ∈ Finset.Icc 1 m, newtonFwdCoeff m k D = 0 := by
    intro k hk
    rw [show D = P - Q from rfl, newtonFwdCoeff_sub]
    have hQcoeff : newtonFwdCoeff m k Q = newtonFwdCoeff m k P := by
      simp only [Q, newtonFwdCoeff_sum]
      rw [Finset.sum_eq_single k]
      · rw [newtonFwdCoeff_C_mul, newtonFwdCoeff_reciprocalNewtonBasis (Finset.mem_Icc.1 hk).2]
        simp
      · intro b hb hbk
        rw [newtonFwdCoeff_C_mul, newtonFwdCoeff_reciprocalNewtonBasis (Finset.mem_Icc.1 hb).2]
        simp [Ne.symm hbk]
      · intro hnk
        exact absurd hk hnk
    linarith
  have hDroots : ∀ j : ℕ, j ≤ m → D.eval (1 / (1 + (j : ℝ))) = 0 := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hjm
      rcases j with _ | j
      · simpa using hD1
      · have hk : j + 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.2 ⟨by omega, hjm⟩
        have hzero := hDcoeff (j + 1) hk
        unfold newtonFwdCoeff at hzero
        have hfac : ((j + 1).factorial : ℝ)⁻¹ ≠ 0 := by positivity
        have hsum0 :
            ∑ r ∈ Finset.range (j + 1 + 1),
              (-1 : ℝ) ^ (j + 1 - r) * ((j + 1).choose r : ℝ) *
                ((1 + (r : ℝ)) ^ m * D.eval (1 / (1 + (r : ℝ)))) = 0 :=
          (mul_eq_zero.1 hzero).resolve_left hfac
        rw [Finset.sum_eq_single (j + 1)] at hsum0
        · simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one,
            one_mul] at hsum0
          have hpow_ne : (1 + ((j + 1 : ℕ) : ℝ)) ^ m ≠ 0 := by positivity
          exact (mul_eq_zero.1 hsum0).resolve_left hpow_ne
        · intro r hr hne
          have hlt : r < j + 1 := by
            rw [Finset.mem_range] at hr
            omega
          rw [ih r hlt (by omega), mul_zero, mul_zero]
        · intro hnot
          exact absurd (Finset.mem_range.2 (Nat.lt_succ_self (j + 1))) hnot
  have hDzero : D = 0 := by
    by_contra hne
    let S : Finset ℝ := (Finset.range (m + 1)).image (fun j : ℕ => 1 / (1 + (j : ℝ)))
    have hinj : Set.InjOn (fun j : ℕ => 1 / (1 + (j : ℝ))) (Finset.range (m + 1)) := by
      intro a _ b _ hab
      have h1 : 1 + (a : ℝ) = 1 + (b : ℝ) := by
        have := congrArg Inv.inv hab
        simpa [one_div] using this
      exact_mod_cast (by linarith : (a : ℝ) = (b : ℝ))
    have hcard : S.card = m + 1 := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    have hsub : S.val ⊆ D.roots := by
      intro x hx
      rw [Finset.mem_val, Finset.mem_image] at hx
      rcases hx with ⟨j, hj, rfl⟩
      rw [Polynomial.mem_roots hne, Polynomial.IsRoot]
      exact hDroots j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    have hle : S.card ≤ D.roots.card := by
      have hnodup : S.val.Nodup := S.nodup
      exact Multiset.card_le_card ((Multiset.le_iff_subset hnodup).2 hsub)
    have hroots := Polynomial.card_roots' D
    omega
  exact sub_eq_zero.1 hDzero

/-- Exact characterization of the span of `{Φ_{m,a} : 1 ≤ a ≤ m}` as
`{P ∈ ℝ[X] : P.natDegree ≤ m ∧ P.eval 1 = 0}`. -/
theorem mem_span_reciprocalNewtonBasis_iff (m : ℕ) (P : Polynomial ℝ) :
    P ∈ Submodule.span ℝ (Set.range (fun a : Finset.Icc 1 m => reciprocalNewtonBasis m a.1)) ↔
      P.natDegree ≤ m ∧ P.eval 1 = 0 := by
  constructor
  · intro hP
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
    · rintro _ ⟨a, rfl⟩
      exact ⟨reciprocalNewtonBasis_natDegree_le (Finset.mem_Icc.1 a.2).2,
        reciprocalNewtonBasis_eval_one (Finset.mem_Icc.1 a.2).1⟩
    · simp
    · intro x y _ _ hx hy
      exact ⟨le_trans (Polynomial.natDegree_add_le _ _) (max_le hx.1 hy.1), by
        rw [Polynomial.eval_add, hx.2, hy.2, add_zero]⟩
    · intro c x _ hx
      exact ⟨le_trans (Polynomial.natDegree_smul_le _ _) hx.1, by
        rw [Polynomial.eval_smul, hx.2, smul_zero]⟩
  · rintro ⟨hdeg, h1⟩
    rw [eq_sum_newtonFwdCoeff hdeg h1]
    refine Submodule.sum_mem _ ?_
    intro k hk
    rw [← Polynomial.smul_eq_C_mul]
    refine Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩

/-! ### Graded weights, norm properties, and `exp (1/4)` submultiplicativity -/

lemma gradedNewtonWeight_pos (m a : ℕ) : 0 < gradedNewtonWeight m a := by
  unfold gradedNewtonWeight
  positivity

lemma gradedNewtonNorm_nonneg (m : ℕ) (P : Polynomial ℝ) : 0 ≤ gradedNewtonNorm m P := by
  unfold gradedNewtonNorm
  apply Finset.sum_nonneg
  intro a _
  exact mul_nonneg (abs_nonneg _) (gradedNewtonWeight_pos m a).le

lemma gradedNewtonNorm_add_le (m : ℕ) (P Q : Polynomial ℝ) :
    gradedNewtonNorm m (P + Q) ≤ gradedNewtonNorm m P + gradedNewtonNorm m Q := by
  unfold gradedNewtonNorm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  rw [newtonFwdCoeff_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (gradedNewtonWeight_pos m a).le

lemma gradedNewtonNorm_smul (m : ℕ) (c : ℝ) (P : Polynomial ℝ) :
    gradedNewtonNorm m (c • P) = |c| * gradedNewtonNorm m P := by
  unfold gradedNewtonNorm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [newtonFwdCoeff_smul, abs_mul, mul_assoc]

lemma gradedNewtonNorm_C_mul (m : ℕ) (c : ℝ) (P : Polynomial ℝ) :
    gradedNewtonNorm m (Polynomial.C c * P) = |c| * gradedNewtonNorm m P := by
  rw [← Polynomial.smul_eq_C_mul, gradedNewtonNorm_smul]

lemma gradedNewtonNorm_sum_le {ι : Type*} (s : Finset ι) (m : ℕ) (f : ι → Polynomial ℝ) :
    gradedNewtonNorm m (∑ i ∈ s, f i) ≤ ∑ i ∈ s, gradedNewtonNorm m (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [gradedNewtonNorm, newtonFwdCoeff]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    calc
      gradedNewtonNorm m (f a + ∑ x ∈ s, f x)
          ≤ gradedNewtonNorm m (f a) + gradedNewtonNorm m (∑ x ∈ s, f x) :=
            gradedNewtonNorm_add_le m _ _
      _ ≤ gradedNewtonNorm m (f a) + ∑ x ∈ s, gradedNewtonNorm m (f x) := by gcongr

lemma gradedNewtonNorm_basis {m a : ℕ} (ha : a ∈ Finset.Icc 1 m) :
    gradedNewtonNorm m (reciprocalNewtonBasis m a) = gradedNewtonWeight m a := by
  unfold gradedNewtonNorm
  rw [Finset.sum_eq_single a]
  · rw [newtonFwdCoeff_reciprocalNewtonBasis (Finset.mem_Icc.1 ha).2]
    simp
  · intro b hb hba
    rw [newtonFwdCoeff_reciprocalNewtonBasis (Finset.mem_Icc.1 ha).2]
    simp [hba]
  · intro hna
    exact absurd ha hna

private lemma factorial_mul_mono_nat {a b i j : ℕ} (hai : a ≤ i) (hbj : b ≤ j) :
    (a + b).factorial * i.factorial * j.factorial ≤
      a.factorial * b.factorial * (i + j).factorial := by
  have hstep_l : ∀ x y : ℕ,
      (x + y).factorial * (x + 1).factorial * y.factorial ≤
        x.factorial * y.factorial * (x + 1 + y).factorial := by
    intro x y
    have h1 : x + 1 + y = x + y + 1 := by omega
    rw [h1, Nat.factorial_succ (x + y), Nat.factorial_succ x]
    have hle : x + 1 ≤ x + y + 1 := by omega
    nlinarith [Nat.mul_le_mul_left (x.factorial * y.factorial * (x + y).factorial) hle]
  have hmono_l : ∀ x y k : ℕ,
      (x + y).factorial * (x + k).factorial * y.factorial ≤
        x.factorial * y.factorial * (x + k + y).factorial := by
    intro x y k
    induction k with
    | zero =>
      simp only [add_zero]
      exact le_of_eq (by ring)
    | succ k ih =>
      have h1 := hstep_l (x + k) y
      have h2 : x + (k + 1) = x + k + 1 := by omega
      rw [h2]
      have hpos : 0 < (x + k).factorial * y.factorial * (x + k + y).factorial := by positivity
      have hmul :
          ((x + y).factorial * (x + k + 1).factorial * y.factorial) *
            ((x + k).factorial * y.factorial * (x + k + y).factorial) ≤
          (x.factorial * y.factorial * (x + k + 1 + y).factorial) *
            ((x + k).factorial * y.factorial * (x + k + y).factorial) := by
        calc
          ((x + y).factorial * (x + k + 1).factorial * y.factorial) *
              ((x + k).factorial * y.factorial * (x + k + y).factorial)
              = ((x + y).factorial * (x + k).factorial * y.factorial) *
                  ((x + k + y).factorial * (x + k + 1).factorial * y.factorial) := by ring
          _ ≤ (x.factorial * y.factorial * (x + k + y).factorial) *
                ((x + k).factorial * y.factorial * (x + k + 1 + y).factorial) :=
              Nat.mul_le_mul ih h1
          _ = (x.factorial * y.factorial * (x + k + 1 + y).factorial) *
                ((x + k).factorial * y.factorial * (x + k + y).factorial) := by ring
      exact Nat.le_of_mul_le_mul_right hmul hpos
  obtain ⟨k₁, rfl⟩ := Nat.exists_eq_add_of_le hai
  obtain ⟨k₂, rfl⟩ := Nat.exists_eq_add_of_le hbj
  have hleft := hmono_l a b k₁
  have hright := hmono_l b (a + k₁) k₂
  have hpos : 0 < (a + k₁).factorial * b.factorial * (a + k₁ + b).factorial := by positivity
  have hmul :
      ((a + b).factorial * (a + k₁).factorial * (b + k₂).factorial) *
        ((a + k₁).factorial * b.factorial * (a + k₁ + b).factorial) ≤
      (a.factorial * b.factorial * (a + k₁ + (b + k₂)).factorial) *
        ((a + k₁).factorial * b.factorial * (a + k₁ + b).factorial) := by
    have heq1 : b + (a + k₁) = a + k₁ + b := by omega
    have heq2 : b + k₂ + (a + k₁) = a + k₁ + (b + k₂) := by omega
    rw [heq1, heq2] at hright
    calc
      ((a + b).factorial * (a + k₁).factorial * (b + k₂).factorial) *
          ((a + k₁).factorial * b.factorial * (a + k₁ + b).factorial)
          = ((a + b).factorial * (a + k₁).factorial * b.factorial) *
              ((a + k₁ + b).factorial * (b + k₂).factorial * (a + k₁).factorial) := by ring
      _ ≤ (a.factorial * b.factorial * (a + k₁ + b).factorial) *
            (b.factorial * (a + k₁).factorial * (a + k₁ + (b + k₂)).factorial) :=
          Nat.mul_le_mul hleft hright
      _ = (a.factorial * b.factorial * (a + k₁ + (b + k₂)).factorial) *
            ((a + k₁).factorial * b.factorial * (a + k₁ + b).factorial) := by ring
  exact Nat.le_of_mul_le_mul_right hmul hpos

private lemma factorial_succ_mul_mono_nat {a b i j : ℕ} (hai : a ≤ i) (hbj : b ≤ j) :
    (a + b + 1).factorial * (i + 1).factorial * (j + 1).factorial ≤
      (a + 1).factorial * (b + 1).factorial * (i + j + 1).factorial := by
  have hstep_l : ∀ x y : ℕ,
      (x + y + 1).factorial * (x + 2).factorial * (y + 1).factorial ≤
        (x + 1).factorial * (y + 1).factorial * (x + 1 + y + 1).factorial := by
    intro x y
    have h1 : x + 1 + y + 1 = x + y + 1 + 1 := by omega
    rw [h1, Nat.factorial_succ (x + y + 1), Nat.factorial_succ (x + 1)]
    have hle : x + 2 ≤ x + y + 2 := by omega
    nlinarith [Nat.mul_le_mul_left ((x + 1).factorial * (y + 1).factorial * (x + y + 1).factorial) hle]
  have hmono_l : ∀ x y k : ℕ,
      (x + y + 1).factorial * (x + k + 1).factorial * (y + 1).factorial ≤
        (x + 1).factorial * (y + 1).factorial * (x + k + y + 1).factorial := by
    intro x y k
    induction k with
    | zero =>
      simp only [add_zero]
      exact le_of_eq (by ring)
    | succ k ih =>
      have h1 := hstep_l (x + k) y
      have h2 : x + (k + 1) + 1 = x + k + 2 := by omega
      have h3 : x + (k + 1) + y + 1 = x + k + 1 + y + 1 := by omega
      rw [h2, h3]
      have hpos : 0 < (x + k + 1).factorial * (y + 1).factorial * (x + k + y + 1).factorial := by
        positivity
      have hmul :
          ((x + y + 1).factorial * (x + k + 2).factorial * (y + 1).factorial) *
            ((x + k + 1).factorial * (y + 1).factorial * (x + k + y + 1).factorial) ≤
          ((x + 1).factorial * (y + 1).factorial * (x + k + 1 + y + 1).factorial) *
            ((x + k + 1).factorial * (y + 1).factorial * (x + k + y + 1).factorial) := by
        calc
          ((x + y + 1).factorial * (x + k + 2).factorial * (y + 1).factorial) *
              ((x + k + 1).factorial * (y + 1).factorial * (x + k + y + 1).factorial)
              = ((x + y + 1).factorial * (x + k + 1).factorial * (y + 1).factorial) *
                  ((x + k + y + 1).factorial * (x + k + 2).factorial * (y + 1).factorial) := by ring
          _ ≤ ((x + 1).factorial * (y + 1).factorial * (x + k + y + 1).factorial) *
                ((x + k + 1).factorial * (y + 1).factorial * (x + k + 1 + y + 1).factorial) :=
              Nat.mul_le_mul ih h1
          _ = ((x + 1).factorial * (y + 1).factorial * (x + k + 1 + y + 1).factorial) *
                ((x + k + 1).factorial * (y + 1).factorial * (x + k + y + 1).factorial) := by ring
      exact Nat.le_of_mul_le_mul_right hmul hpos
  obtain ⟨k₁, rfl⟩ := Nat.exists_eq_add_of_le hai
  obtain ⟨k₂, rfl⟩ := Nat.exists_eq_add_of_le hbj
  have hleft := hmono_l a b k₁
  have hright := hmono_l b (a + k₁) k₂
  have hpos : 0 < (a + k₁ + 1).factorial * (b + 1).factorial * (a + k₁ + b + 1).factorial := by
    positivity
  have hmul :
      ((a + b + 1).factorial * (a + k₁ + 1).factorial * (b + k₂ + 1).factorial) *
        ((a + k₁ + 1).factorial * (b + 1).factorial * (a + k₁ + b + 1).factorial) ≤
      ((a + 1).factorial * (b + 1).factorial * (a + k₁ + (b + k₂) + 1).factorial) *
        ((a + k₁ + 1).factorial * (b + 1).factorial * (a + k₁ + b + 1).factorial) := by
    have heq1 : b + (a + k₁) + 1 = a + k₁ + b + 1 := by omega
    have heq2 : b + k₂ + (a + k₁) + 1 = a + k₁ + (b + k₂) + 1 := by omega
    rw [heq1, heq2] at hright
    calc
      ((a + b + 1).factorial * (a + k₁ + 1).factorial * (b + k₂ + 1).factorial) *
          ((a + k₁ + 1).factorial * (b + 1).factorial * (a + k₁ + b + 1).factorial)
          = ((a + b + 1).factorial * (a + k₁ + 1).factorial * (b + 1).factorial) *
              ((a + k₁ + b + 1).factorial * (b + k₂ + 1).factorial * (a + k₁ + 1).factorial) := by ring
      _ ≤ ((a + 1).factorial * (b + 1).factorial * (a + k₁ + b + 1).factorial) *
            ((b + 1).factorial * (a + k₁ + 1).factorial * (a + k₁ + (b + k₂) + 1).factorial) :=
          Nat.mul_le_mul hleft hright
      _ = ((a + 1).factorial * (b + 1).factorial * (a + k₁ + (b + k₂) + 1).factorial) *
            ((a + k₁ + 1).factorial * (b + 1).factorial * (a + k₁ + b + 1).factorial) := by ring
  exact Nat.le_of_mul_le_mul_right hmul hpos

/-- Base weight inequality `D_0 = w(i + j, a + b) ≤ w(i, a) * w(j, b)`. -/
lemma gradedNewtonWeight_add_le {i j a b : ℕ} (hai : a ≤ i) (hbj : b ≤ j) :
    gradedNewtonWeight (i + j) (a + b) ≤ gradedNewtonWeight i a * gradedNewtonWeight j b := by
  unfold gradedNewtonWeight
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 := factorial_mul_mono_nat hai hbj
  have h2 := factorial_succ_mul_mono_nat hai hbj
  have hnat :
      (a + b).factorial * (a + b + 1).factorial * (i.factorial * (i + 1).factorial * (j.factorial * (j + 1).factorial)) ≤
        a.factorial * (a + 1).factorial * (b.factorial * (b + 1).factorial) *
          ((i + j).factorial * (i + j + 1).factorial) := by
    calc
      (a + b).factorial * (a + b + 1).factorial *
          (i.factorial * (i + 1).factorial * (j.factorial * (j + 1).factorial))
          = ((a + b).factorial * i.factorial * j.factorial) *
              ((a + b + 1).factorial * (i + 1).factorial * (j + 1).factorial) := by ring
      _ ≤ (a.factorial * b.factorial * (i + j).factorial) *
            ((a + 1).factorial * (b + 1).factorial * (i + j + 1).factorial) :=
          Nat.mul_le_mul h1 h2
      _ = a.factorial * (a + 1).factorial * (b.factorial * (b + 1).factorial) *
            ((i + j).factorial * (i + j + 1).factorial) := by ring
  exact_mod_cast hnat

/-- Step ratio bound `D_{h+1} ≤ D_h / (4 * (h + 1))` for `h < min a b`. -/
lemma gradedNewtonTerm_step_le {i j a b h : ℕ} (hh : h < min a b) :
    ((a.choose (h + 1) * b.choose (h + 1) * (h + 1).factorial : ℕ) : ℝ) *
        gradedNewtonWeight (i + j) (a + b - (h + 1)) ≤
      (1 / (4 * ((h + 1 : ℕ) : ℝ))) *
        (((a.choose h * b.choose h * h.factorial : ℕ) : ℝ) *
          gradedNewtonWeight (i + j) (a + b - h)) := by
  have hha : h < a := lt_of_lt_of_le hh (min_le_left a b)
  have hhb : h < b := lt_of_lt_of_le hh (min_le_right a b)
  have hden_pos : (0 : ℝ) < (((i + j).factorial * (i + j + 1).factorial : ℕ) : ℝ) := by positivity
  have habh_pos : 1 ≤ a + b - h := by omega
  have hfac1 : (a + b - h).factorial = (a + b - h) * (a + b - (h + 1)).factorial := by
    have heq : a + b - h = (a + b - (h + 1)) + 1 := by omega
    conv_lhs => rw [heq, Nat.factorial_succ]
    rw [← heq]
  have hfac2 : (a + b - h + 1).factorial = (a + b - h + 1) * (a + b - h).factorial := by
    rw [Nat.factorial_succ]
  have hch_a : a.choose (h + 1) * (h + 1) = a.choose h * (a - h) := Nat.choose_succ_right_eq a h
  have hch_b : b.choose (h + 1) * (h + 1) = b.choose h * (b - h) := Nat.choose_succ_right_eq b h
  have hnum_id :
      (h + 1) * (a.choose (h + 1) * b.choose (h + 1) * (h + 1).factorial *
          ((a + b - (h + 1)).factorial * (a + b - (h + 1) + 1).factorial)) *
        ((a + b - h) * (a + b - h + 1)) =
      (a - h) * (b - h) *
        (a.choose h * b.choose h * h.factorial *
          ((a + b - h).factorial * (a + b - h + 1).factorial)) := by
    have hsub1 : a + b - (h + 1) + 1 = a + b - h := by omega
    rw [hsub1, Nat.factorial_succ h, hfac2]
    calc
      (h + 1) * (a.choose (h + 1) * b.choose (h + 1) * ((h + 1) * h.factorial) *
          ((a + b - (h + 1)).factorial * (a + b - h).factorial)) *
        ((a + b - h) * (a + b - h + 1))
          = (a.choose (h + 1) * (h + 1)) * (b.choose (h + 1) * (h + 1)) * h.factorial *
              (((a + b - h) * (a + b - (h + 1)).factorial) *
                ((a + b - h + 1) * (a + b - h).factorial)) := by ring
      _ = (a.choose h * (a - h)) * (b.choose h * (b - h)) * h.factorial *
            ((a + b - h).factorial * ((a + b - h + 1) * (a + b - h).factorial)) := by
          rw [hch_a, hch_b, ← hfac1]
      _ = (a - h) * (b - h) *
            (a.choose h * b.choose h * h.factorial *
              ((a + b - h).factorial * ((a + b - h + 1) * (a + b - h).factorial))) := by ring
  have hamgm : 4 * ((a - h) * (b - h)) ≤ (a + b - h) * (a + b - h + 1) := by
    set x := a - h
    set y := b - h
    have hsum_le : x + y ≤ a + b - h := by omega
    have h1 : 4 * (x * y) ≤ (x + y) * (x + y) := by
      zify
      nlinarith [sq_nonneg ((x : ℤ) - (y : ℤ))]
    have h2 : (x + y) * (x + y) ≤ (a + b - h) * (a + b - h + 1) :=
      Nat.mul_le_mul hsum_le (by omega)
    exact le_trans h1 h2
  have hnat_ineq :
      4 * (h + 1) *
        (a.choose (h + 1) * b.choose (h + 1) * (h + 1).factorial *
          ((a + b - (h + 1)).factorial * (a + b - (h + 1) + 1).factorial)) ≤
      a.choose h * b.choose h * h.factorial *
        ((a + b - h).factorial * (a + b - h + 1).factorial) := by
    have hpos_f : 0 < (a + b - h) * (a + b - h + 1) := by positivity
    apply Nat.le_of_mul_le_mul_right _ hpos_f
    calc
      4 * (h + 1) *
          (a.choose (h + 1) * b.choose (h + 1) * (h + 1).factorial *
            ((a + b - (h + 1)).factorial * (a + b - (h + 1) + 1).factorial)) *
          ((a + b - h) * (a + b - h + 1))
          = 4 * ((h + 1) * (a.choose (h + 1) * b.choose (h + 1) * (h + 1).factorial *
              ((a + b - (h + 1)).factorial * (a + b - (h + 1) + 1).factorial)) *
            ((a + b - h) * (a + b - h + 1))) := by ring
      _ = 4 * ((a - h) * (b - h)) *
            (a.choose h * b.choose h * h.factorial *
              ((a + b - h).factorial * (a + b - h + 1).factorial)) := by
          rw [hnum_id]; ring
      _ ≤ ((a + b - h) * (a + b - h + 1)) *
            (a.choose h * b.choose h * h.factorial *
              ((a + b - h).factorial * (a + b - h + 1).factorial)) :=
          Nat.mul_le_mul_right _ hamgm
      _ = a.choose h * b.choose h * h.factorial *
            ((a + b - h).factorial * (a + b - h + 1).factorial) *
            ((a + b - h) * (a + b - h + 1)) := by ring
  have hreal_ineq :
      (4 * ((h + 1 : ℕ) : ℝ)) *
        (((a.choose (h + 1) * b.choose (h + 1) * (h + 1).factorial : ℕ) : ℝ) *
          (((a + b - (h + 1)).factorial * (a + b - (h + 1) + 1).factorial : ℕ) : ℝ)) ≤
      ((a.choose h * b.choose h * h.factorial : ℕ) : ℝ) *
        (((a + b - h).factorial * (a + b - h + 1).factorial : ℕ) : ℝ) := by
    exact_mod_cast hnat_ineq
  unfold gradedNewtonWeight
  rw [one_div, inv_mul_eq_div, le_div_iff₀' (by positivity : (0 : ℝ) < 4 * ((h + 1 : ℕ) : ℝ))]
  calc
    (4 * ((h + 1 : ℕ) : ℝ)) *
        (((a.choose (h + 1) * b.choose (h + 1) * (h + 1).factorial : ℕ) : ℝ) *
          ((((a + b - (h + 1)).factorial * (a + b - (h + 1) + 1).factorial : ℕ) : ℝ) /
            (((i + j).factorial * (i + j + 1).factorial : ℕ) : ℝ)))
        = ((4 * ((h + 1 : ℕ) : ℝ)) *
            (((a.choose (h + 1) * b.choose (h + 1) * (h + 1).factorial : ℕ) : ℝ) *
              (((a + b - (h + 1)).factorial * (a + b - (h + 1) + 1).factorial : ℕ) : ℝ))) /
            (((i + j).factorial * (i + j + 1).factorial : ℕ) : ℝ) := by ring
    _ ≤ (((a.choose h * b.choose h * h.factorial : ℕ) : ℝ) *
          (((a + b - h).factorial * (a + b - h + 1).factorial : ℕ) : ℝ)) /
          (((i + j).factorial * (i + j + 1).factorial : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hreal_ineq hden_pos.le
    _ = ((a.choose h * b.choose h * h.factorial : ℕ) : ℝ) *
          ((((a + b - h).factorial * (a + b - h + 1).factorial : ℕ) : ℝ) /
            (((i + j).factorial * (i + j + 1).factorial : ℕ) : ℝ)) := by ring

/-- Basis-element submultiplicativity:
`‖Φ_{i,a} * Φ_{j,b}‖_{i+j} ≤ exp (1/4) * w(i, a) * w(j, b)`. -/
theorem gradedNewtonNorm_mul_basis_le {i j a b : ℕ}
    (ha : a ∈ Finset.Icc 1 i) (hb : b ∈ Finset.Icc 1 j) :
    gradedNewtonNorm (i + j) (reciprocalNewtonBasis i a * reciprocalNewtonBasis j b) ≤
      Real.exp (1 / 4) * gradedNewtonWeight i a * gradedNewtonWeight j b := by
  have ha1 : 1 ≤ a := (Finset.mem_Icc.1 ha).1
  have hai : a ≤ i := (Finset.mem_Icc.1 ha).2
  have hb1 : 1 ≤ b := (Finset.mem_Icc.1 hb).1
  have hbj : b ≤ j := (Finset.mem_Icc.1 hb).2
  rw [reciprocalNewtonBasis_mul hai hbj]
  have hterm_le :
      ∀ h : ℕ, h ≤ min a b →
        ((a.choose h * b.choose h * h.factorial : ℕ) : ℝ) *
            gradedNewtonWeight (i + j) (a + b - h) ≤
          ((1 / 4 : ℝ) ^ h / (h.factorial : ℝ)) *
            (gradedNewtonWeight i a * gradedNewtonWeight j b) := by
    intro h
    induction h with
    | zero =>
      intro _
      simp only [Nat.choose_zero_right, Nat.factorial_zero, mul_one, Nat.cast_one, one_mul,
        Nat.sub_zero, pow_zero, div_one]
      exact gradedNewtonWeight_add_le hai hbj
    | succ h ih =>
      intro hh
      have hlt : h < min a b := Nat.lt_of_succ_le hh
      calc
        ((a.choose (h + 1) * b.choose (h + 1) * (h + 1).factorial : ℕ) : ℝ) *
            gradedNewtonWeight (i + j) (a + b - (h + 1))
            ≤ (1 / (4 * ((h + 1 : ℕ) : ℝ))) *
                (((a.choose h * b.choose h * h.factorial : ℕ) : ℝ) *
                  gradedNewtonWeight (i + j) (a + b - h)) :=
              gradedNewtonTerm_step_le hlt
        _ ≤ (1 / (4 * ((h + 1 : ℕ) : ℝ))) *
              (((1 / 4 : ℝ) ^ h / (h.factorial : ℝ)) *
                (gradedNewtonWeight i a * gradedNewtonWeight j b)) :=
              mul_le_mul_of_nonneg_left (ih (le_of_lt hlt)) (by positivity)
        _ = ((1 / 4 : ℝ) ^ (h + 1) / ((h + 1).factorial : ℝ)) *
              (gradedNewtonWeight i a * gradedNewtonWeight j b) := by
              rw [pow_succ, Nat.factorial_succ]
              have hfac_ne : (h.factorial : ℝ) ≠ 0 := by positivity
              have hh1_ne : ((h + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              push_cast
              field_simp [hfac_ne, hh1_ne]
  have hw_nonneg : 0 ≤ gradedNewtonWeight i a * gradedNewtonWeight j b :=
    mul_nonneg (gradedNewtonWeight_pos i a).le (gradedNewtonWeight_pos j b).le
  calc
    gradedNewtonNorm (i + j)
        (∑ h ∈ Finset.range (min a b + 1),
          ((a.choose h * b.choose h * h.factorial : ℕ) : ℝ) •
            reciprocalNewtonBasis (i + j) (a + b - h))
        ≤ ∑ h ∈ Finset.range (min a b + 1),
            gradedNewtonNorm (i + j)
              (((a.choose h * b.choose h * h.factorial : ℕ) : ℝ) •
                reciprocalNewtonBasis (i + j) (a + b - h)) :=
          gradedNewtonNorm_sum_le _ _ _
    _ = ∑ h ∈ Finset.range (min a b + 1),
          ((a.choose h * b.choose h * h.factorial : ℕ) : ℝ) *
            gradedNewtonWeight (i + j) (a + b - h) := by
          apply Finset.sum_congr rfl
          intro h hh
          have hmin : h ≤ min a b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hh)
          have hhb : h ≤ b := le_trans hmin (min_le_right a b)
          have hmem : a + b - h ∈ Finset.Icc 1 (i + j) :=
            Finset.mem_Icc.2 ⟨by omega, by omega⟩
          rw [gradedNewtonNorm_smul, gradedNewtonNorm_basis hmem, abs_of_nonneg (by positivity)]
    _ ≤ ∑ h ∈ Finset.range (min a b + 1),
          ((1 / 4 : ℝ) ^ h / (h.factorial : ℝ)) *
            (gradedNewtonWeight i a * gradedNewtonWeight j b) := by
          apply Finset.sum_le_sum
          intro h hh
          exact hterm_le h (Nat.lt_succ_iff.1 (Finset.mem_range.1 hh))
    _ = (∑ h ∈ Finset.range (min a b + 1), (1 / 4 : ℝ) ^ h / (h.factorial : ℝ)) *
          (gradedNewtonWeight i a * gradedNewtonWeight j b) := by
          rw [← Finset.sum_mul]
    _ ≤ Real.exp (1 / 4) * (gradedNewtonWeight i a * gradedNewtonWeight j b) :=
          mul_le_mul_of_nonneg_right (Real.sum_le_exp_of_nonneg (by norm_num) (min a b + 1)) hw_nonneg
    _ = Real.exp (1 / 4) * gradedNewtonWeight i a * gradedNewtonWeight j b := by ring

/-- The `exp (1/4)` submultiplicativity theorem for the graded reciprocal Newton norm:
for all `P ∈ V_i` and `Q ∈ V_j`,
`‖P * Q‖_{i+j} ≤ exp (1/4) * ‖P‖_i * ‖Q‖_j`. -/
theorem gradedNewtonNorm_mul_le {i j : ℕ} {P Q : Polynomial ℝ}
    (hPdeg : P.natDegree ≤ i) (hP1 : P.eval 1 = 0)
    (hQdeg : Q.natDegree ≤ j) (hQ1 : Q.eval 1 = 0) :
    gradedNewtonNorm (i + j) (P * Q) ≤
      Real.exp (1 / 4) * gradedNewtonNorm i P * gradedNewtonNorm j Q := by
  have hP := eq_sum_newtonFwdCoeff hPdeg hP1
  have hQ := eq_sum_newtonFwdCoeff hQdeg hQ1
  have hPQ :
      P * Q =
        ∑ a ∈ Finset.Icc 1 i, ∑ b ∈ Finset.Icc 1 j,
          (newtonFwdCoeff i a P * newtonFwdCoeff j b Q) •
            (reciprocalNewtonBasis i a * reciprocalNewtonBasis j b) := by
    conv_lhs => rw [hP, hQ]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [← Polynomial.smul_eq_C_mul, ← Polynomial.smul_eq_C_mul, smul_mul_smul_comm]
  rw [hPQ]
  calc
    gradedNewtonNorm (i + j)
        (∑ a ∈ Finset.Icc 1 i, ∑ b ∈ Finset.Icc 1 j,
          (newtonFwdCoeff i a P * newtonFwdCoeff j b Q) •
            (reciprocalNewtonBasis i a * reciprocalNewtonBasis j b))
        ≤ ∑ a ∈ Finset.Icc 1 i,
            gradedNewtonNorm (i + j)
              (∑ b ∈ Finset.Icc 1 j,
                (newtonFwdCoeff i a P * newtonFwdCoeff j b Q) •
                  (reciprocalNewtonBasis i a * reciprocalNewtonBasis j b)) :=
          gradedNewtonNorm_sum_le _ _ _
    _ ≤ ∑ a ∈ Finset.Icc 1 i, ∑ b ∈ Finset.Icc 1 j,
          gradedNewtonNorm (i + j)
            ((newtonFwdCoeff i a P * newtonFwdCoeff j b Q) •
              (reciprocalNewtonBasis i a * reciprocalNewtonBasis j b)) := by
          apply Finset.sum_le_sum
          intro a _
          exact gradedNewtonNorm_sum_le _ _ _
    _ = ∑ a ∈ Finset.Icc 1 i, ∑ b ∈ Finset.Icc 1 j,
          |newtonFwdCoeff i a P| * |newtonFwdCoeff j b Q| *
            gradedNewtonNorm (i + j) (reciprocalNewtonBasis i a * reciprocalNewtonBasis j b) := by
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          rw [gradedNewtonNorm_smul, abs_mul]
    _ ≤ ∑ a ∈ Finset.Icc 1 i, ∑ b ∈ Finset.Icc 1 j,
          |newtonFwdCoeff i a P| * |newtonFwdCoeff j b Q| *
            (Real.exp (1 / 4) * gradedNewtonWeight i a * gradedNewtonWeight j b) := by
          apply Finset.sum_le_sum
          intro a ha
          apply Finset.sum_le_sum
          intro b hb
          exact mul_le_mul_of_nonneg_left (gradedNewtonNorm_mul_basis_le ha hb) (by positivity)
    _ = Real.exp (1 / 4) * gradedNewtonNorm i P * gradedNewtonNorm j Q := by
          unfold gradedNewtonNorm
          rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b _
          ring

/-- Span-membership formulation of the `exp (1/4)` submultiplicativity theorem. -/
theorem gradedNewtonNorm_mul_le_of_mem_span {i j : ℕ} {P Q : Polynomial ℝ}
    (hP : P ∈ Submodule.span ℝ (Set.range (fun a : Finset.Icc 1 i => reciprocalNewtonBasis i a.1)))
    (hQ : Q ∈ Submodule.span ℝ (Set.range (fun b : Finset.Icc 1 j => reciprocalNewtonBasis j b.1))) :
    gradedNewtonNorm (i + j) (P * Q) ≤
      Real.exp (1 / 4) * gradedNewtonNorm i P * gradedNewtonNorm j Q := by
  rw [mem_span_reciprocalNewtonBasis_iff] at hP hQ
  exact gradedNewtonNorm_mul_le hP.1 hP.2 hQ.1 hQ.2

end Mathematics212
