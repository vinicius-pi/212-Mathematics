import Mathematics212.Markov.AffineTransport
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.LinearAlgebra.Lagrange

/-!
# V. A. Markov's 1892 Sharp Higher-Order Interior Derivative Inequality

Formalizes V. A. Markov's sharp 1892 interior derivative inequality and its
Duffin–Schaeffer (1941) nodewise refinement via Shadrin's (1992) Lagrange
interpolation and interlacing proof:

* `duffin_schaeffer_higher_interior_abs_le`: if `P.natDegree ≤ n` and
  `|P(cos(jπ/n))| ≤ B` at the `n + 1` Chebyshev extrema, then for `1 ≤ s`
  and every `x ∈ [-1, 1]`, `|P^(s)(x)| ≤ T_n^(s)(1) * B`.
* `markov_higher_interior_abs_le`: the classical V. A. Markov 1892 theorem for
  all `x ∈ [-1, 1]` and all `s : ℕ`, assuming the bound on the entire interval.
* `markov_zero_interval_sharp_factorial_bound`: uniform `[0, h]` Taylor-coefficient
  bound with `(4 / h)^s` (eliminating the `2^s` half-interval reflection loss)
  for ALL `x ∈ [0, h]` and ALL `s : ℕ`.
-/

namespace Mathematics212

open Polynomial Real

/-! ## Section 1: Real Simple-Rooted Polynomials and Rolle's Theorem -/

section SimpleRoots

private lemma iterate_derivative_C_mul_eq (c : ℝ) (p : ℝ[X]) (k : ℕ) :
    derivative^[k] (C c * p) = C c * derivative^[k] p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Polynomial.derivative_C_mul]

private lemma leadingCoeff_C_mul_eq {c : ℝ} (p : ℝ[X]) :
    (C c * p).leadingCoeff = c * p.leadingCoeff := by
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]

private lemma leadingCoeff_derivative_pos_of_pos {p : ℝ[X]}
    (hdeg : p.natDegree ≠ 0) (hlc : 0 < p.leadingCoeff) :
    0 < (derivative p).leadingCoeff := by
  have hdeg' : (derivative p).natDegree = p.natDegree - 1 := by
    rw [Polynomial.natDegree_derivative]
  rw [Polynomial.leadingCoeff, hdeg', Polynomial.coeff_derivative]
  have hsub : p.natDegree - 1 + 1 = p.natDegree := Nat.sub_add_cancel (Nat.pos_of_ne_zero hdeg)
  rw [hsub]
  have hpos : (0 : ℝ) < ((p.natDegree - 1 : ℕ) : ℝ) + 1 := by positivity
  rw [Polynomial.leadingCoeff] at hlc
  exact mul_pos hlc hpos

/-- A real polynomial `p` of degree `m` with positive leading coefficient and
`m` strictly increasing simple real roots `a : Fin m → ℝ`. -/
private def HasSimpleRoots (p : ℝ[X]) (m : ℕ) (a : Fin m → ℝ) : Prop :=
  StrictMono a ∧ ∃ c : ℝ, 0 < c ∧ p = C c * ∏ i : Fin m, (X - C (a i))

private lemma monic_prod_X_sub_C_fin {m : ℕ} (a : Fin m → ℝ) :
    (∏ i : Fin m, (X - C (a i))).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (a i))

private lemma natDegree_prod_X_sub_C_fin {m : ℕ} (a : Fin m → ℝ) :
    (∏ i : Fin m, (X - C (a i))).natDegree = m := by
  rw [Polynomial.natDegree_prod_of_monic (s := Finset.univ)
    (f := fun i : Fin m => X - C (a i)) (fun i _ => Polynomial.monic_X_sub_C (a i))]
  simp

private lemma HasSimpleRoots.natDegree_eq {p : ℝ[X]} {m : ℕ} {a : Fin m → ℝ}
    (hp : HasSimpleRoots p m a) : p.natDegree = m := by
  rcases hp with ⟨_, c, hc, rfl⟩
  rw [Polynomial.natDegree_C_mul hc.ne', natDegree_prod_X_sub_C_fin]

private lemma HasSimpleRoots.ne_zero {p : ℝ[X]} {m : ℕ} {a : Fin m → ℝ}
    (hp : HasSimpleRoots p m a) : p ≠ 0 := by
  rcases hp with ⟨_, c, hc, rfl⟩
  exact mul_ne_zero (Polynomial.C_ne_zero.mpr hc.ne') (monic_prod_X_sub_C_fin a).ne_zero

private lemma HasSimpleRoots.leadingCoeff_pos {p : ℝ[X]} {m : ℕ} {a : Fin m → ℝ}
    (hp : HasSimpleRoots p m a) : 0 < p.leadingCoeff := by
  rcases hp with ⟨_, c, hc, rfl⟩
  have hmon : (∏ i : Fin m, (X - C (a i))).Monic := monic_prod_X_sub_C_fin a
  rw [leadingCoeff_C_mul_eq, hmon.leadingCoeff, mul_one]
  exact hc

private lemma HasSimpleRoots.eval_eq {p : ℝ[X]} {m : ℕ} {a : Fin m → ℝ}
    (hp : HasSimpleRoots p m a) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, p.eval x = c * ∏ i : Fin m, (x - a i) := by
  rcases hp with ⟨_, c, hc, rfl⟩
  refine ⟨c, hc, fun x => ?_⟩
  simp [Polynomial.eval_mul, Polynomial.eval_prod]

private lemma HasSimpleRoots.eval_root {p : ℝ[X]} {m : ℕ} {a : Fin m → ℝ}
    (hp : HasSimpleRoots p m a) (i : Fin m) : p.eval (a i) = 0 := by
  rcases hp.eval_eq with ⟨c, _, hev⟩
  rw [hev]
  have h0 : ∏ j : Fin m, (a i - a j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  rw [h0, mul_zero]

private lemma HasSimpleRoots.eval_eq_zero_iff {p : ℝ[X]} {m : ℕ} {a : Fin m → ℝ}
    (hp : HasSimpleRoots p m a) (x : ℝ) : p.eval x = 0 ↔ ∃ i : Fin m, x = a i := by
  rcases hp.eval_eq with ⟨c, hc, hev⟩
  rw [hev, mul_eq_zero, or_iff_right hc.ne', Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨i, _, hi⟩
    exact ⟨i, sub_eq_zero.mp hi⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, Finset.mem_univ i, sub_self _⟩

private lemma HasSimpleRoots.smul_pos {p : ℝ[X]} {m : ℕ} {a : Fin m → ℝ}
    (hp : HasSimpleRoots p m a) {α : ℝ} (hα : 0 < α) :
    HasSimpleRoots (C α * p) m a := by
  rcases hp with ⟨hmono, c, hc, rfl⟩
  refine ⟨hmono, α * c, mul_pos hα hc, ?_⟩
  rw [← mul_assoc, ← map_mul]

/-- Sign of `p.eval x` when `r` roots of `p` are `< x` and `m - r` roots are `> x`. -/
private lemma HasSimpleRoots.eval_sign {p : ℝ[X]} {m : ℕ} {a : Fin m → ℝ}
    (hp : HasSimpleRoots p m a) {x : ℝ} {r : ℕ}
    (hlt : ∀ i : Fin m, i.1 < r → a i < x)
    (hgt : ∀ i : Fin m, r ≤ i.1 → x < a i) :
    0 < (-1 : ℝ) ^ (m - r) * p.eval x := by
  rcases hp.eval_eq with ⟨c, hc, hev⟩
  rw [hev]
  have hcard : (Finset.univ.filter (fun i : Fin m => r ≤ i.1)).card = m - r := by
    have hbij : (Finset.univ.filter (fun i : Fin m => r ≤ i.1)) =
        (Finset.Ico r m).attach.image (fun x => ⟨x.1, (Finset.mem_Ico.mp x.2).2⟩) := by
      ext ⟨i, hi⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
        Fin.mk.injEq, Subtype.exists, Finset.mem_Ico]
      constructor
      · intro hir; exact ⟨i, ⟨hir, hi⟩, rfl⟩
      · rintro ⟨j, ⟨hjr, _⟩, rfl⟩; exact hjr
    rw [hbij, Finset.card_image_of_injective]
    · rw [Finset.card_attach, Nat.card_Ico]
    · intro x y hxy
      exact Subtype.ext (congrArg Fin.val hxy)
  have hsplit : ∏ i : Fin m, (x - a i) =
      (∏ i ∈ Finset.univ.filter (fun i : Fin m => ¬ r ≤ i.1), (x - a i)) *
      (∏ i ∈ Finset.univ.filter (fun i : Fin m => r ≤ i.1), (x - a i)) := by
    rw [mul_comm, Finset.prod_filter_mul_prod_filter_not]
  have hneg : (-1 : ℝ) ^ (m - r) *
      (∏ i ∈ Finset.univ.filter (fun i : Fin m => r ≤ i.1), (x - a i)) =
      ∏ i ∈ Finset.univ.filter (fun i : Fin m => r ≤ i.1), (a i - x) := by
    rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => by ring
  have hpos1 : 0 < ∏ i ∈ Finset.univ.filter (fun i : Fin m => ¬ r ≤ i.1), (x - a i) := by
    refine Finset.prod_pos fun i hi => ?_
    have hi' : i.1 < r := Nat.lt_of_not_ge (Finset.mem_filter.mp hi).2
    linarith [hlt i hi']
  have hpos2 : 0 < ∏ i ∈ Finset.univ.filter (fun i : Fin m => r ≤ i.1), (a i - x) := by
    refine Finset.prod_pos fun i hi => ?_
    linarith [hgt i (Finset.mem_filter.mp hi).2]
  have hrewrite : (-1 : ℝ) ^ (m - r) * (c * ∏ i : Fin m, (x - a i)) =
      c * (∏ i ∈ Finset.univ.filter (fun i : Fin m => ¬ r ≤ i.1), (x - a i)) *
        ((-1 : ℝ) ^ (m - r) *
          ∏ i ∈ Finset.univ.filter (fun i : Fin m => r ≤ i.1), (x - a i)) := by
    rw [hsplit]; ring
  rw [hrewrite, hneg]
  exact mul_pos (mul_pos hc hpos1) hpos2

private lemma HasSimpleRoots.eval_pos_of_gt_last {p : ℝ[X]} {m : ℕ} {a : Fin m → ℝ}
    (hp : HasSimpleRoots p m a) {x : ℝ} (hx : ∀ i : Fin m, a i < x) :
    0 < p.eval x := by
  have h := hp.eval_sign (r := m) (fun i _ => hx i) (fun i hi => by omega)
  simpa using h

private lemma HasSimpleRoots.eval_sign_of_lt_first {p : ℝ[X]} {m : ℕ} {a : Fin m → ℝ}
    (hp : HasSimpleRoots p m a) {x : ℝ} (hx : ∀ i : Fin m, x < a i) :
    0 < (-1 : ℝ) ^ m * p.eval x := by
  have h := hp.eval_sign (r := 0) (fun i hi => by omega) (fun i _ => hx i)
  simpa using h

private lemma HasSimpleRoots.eval_sign_between {p : ℝ[X]} {m : ℕ} {a : Fin m → ℝ}
    (hp : HasSimpleRoots p m a) {i : ℕ} (hi : i + 1 < m) {x : ℝ}
    (h1 : a ⟨i, by omega⟩ < x) (h2 : x < a ⟨i + 1, hi⟩) :
    0 < (-1 : ℝ) ^ (m - (i + 1)) * p.eval x := by
  refine hp.eval_sign (r := i + 1) ?_ ?_
  · intro j hj
    have hle : a j ≤ a ⟨i, by omega⟩ := hp.1.monotone (show j ≤ ⟨i, by omega⟩ by
      change j.1 ≤ i; omega)
    linarith
  · intro j hj
    have hle : a ⟨i + 1, hi⟩ ≤ a j := hp.1.monotone (show ⟨i + 1, hi⟩ ≤ j by
      change i + 1 ≤ j.1; omega)
    linarith

/-- Nonnegative sign of `(-1)^(m - r) * p.eval x` when `a i ≤ x` for `i < r`
and `x ≤ a i` for `i ≥ r` (allowing equality at the boundary). -/
private lemma HasSimpleRoots.eval_sign_nonneg {p : ℝ[X]} {m : ℕ} {a : Fin m → ℝ}
    (hp : HasSimpleRoots p m a) {x : ℝ} {r : ℕ}
    (hle : ∀ i : Fin m, i.1 < r → a i ≤ x)
    (hge : ∀ i : Fin m, r ≤ i.1 → x ≤ a i) :
    0 ≤ (-1 : ℝ) ^ (m - r) * p.eval x := by
  rcases hp.eval_eq with ⟨c, hc, hev⟩
  rw [hev]
  have hcard : (Finset.univ.filter (fun i : Fin m => r ≤ i.1)).card = m - r := by
    have hbij : (Finset.univ.filter (fun i : Fin m => r ≤ i.1)) =
        (Finset.Ico r m).attach.image (fun x => ⟨x.1, (Finset.mem_Ico.mp x.2).2⟩) := by
      ext ⟨i, hi⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
        Fin.mk.injEq, Subtype.exists, Finset.mem_Ico]
      constructor
      · intro hir; exact ⟨i, ⟨hir, hi⟩, rfl⟩
      · rintro ⟨j, ⟨hjr, _⟩, rfl⟩; exact hjr
    rw [hbij, Finset.card_image_of_injective]
    · rw [Finset.card_attach, Nat.card_Ico]
    · intro x y hxy
      exact Subtype.ext (congrArg Fin.val hxy)
  have hsplit : ∏ i : Fin m, (x - a i) =
      (∏ i ∈ Finset.univ.filter (fun i : Fin m => ¬ r ≤ i.1), (x - a i)) *
      (∏ i ∈ Finset.univ.filter (fun i : Fin m => r ≤ i.1), (x - a i)) := by
    rw [mul_comm, Finset.prod_filter_mul_prod_filter_not]
  have hneg : (-1 : ℝ) ^ (m - r) *
      (∏ i ∈ Finset.univ.filter (fun i : Fin m => r ≤ i.1), (x - a i)) =
      ∏ i ∈ Finset.univ.filter (fun i : Fin m => r ≤ i.1), (a i - x) := by
    rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => by ring
  have hnn1 : 0 ≤ ∏ i ∈ Finset.univ.filter (fun i : Fin m => ¬ r ≤ i.1), (x - a i) := by
    refine Finset.prod_nonneg fun i hi => ?_
    have hi' : i.1 < r := Nat.lt_of_not_ge (Finset.mem_filter.mp hi).2
    linarith [hle i hi']
  have hnn2 : 0 ≤ ∏ i ∈ Finset.univ.filter (fun i : Fin m => r ≤ i.1), (a i - x) := by
    refine Finset.prod_nonneg fun i hi => ?_
    linarith [hge i (Finset.mem_filter.mp hi).2]
  have hrewrite : (-1 : ℝ) ^ (m - r) * (c * ∏ i : Fin m, (x - a i)) =
      c * (∏ i ∈ Finset.univ.filter (fun i : Fin m => ¬ r ≤ i.1), (x - a i)) *
        ((-1 : ℝ) ^ (m - r) *
          ∏ i ∈ Finset.univ.filter (fun i : Fin m => r ≤ i.1), (x - a i)) := by
    rw [hsplit]; ring
  rw [hrewrite, hneg]
  exact mul_nonneg (mul_nonneg hc.le hnn1) hnn2

/-- If a nonzero real polynomial `h` has `h.natDegree` distinct real roots,
then every root of `h` is simple (`(derivative h).eval r ≠ 0`). -/
private lemma eval_derivative_ne_zero_of_card_roots_eq_natDegree
    {h : ℝ[X]} (hne : h ≠ 0) {S : Finset ℝ} (hcard : S.card = h.natDegree)
    (hroots : ∀ r ∈ S, h.eval r = 0) {x : ℝ} (hx : h.eval x = 0) :
    (derivative h).eval x ≠ 0 := by
  have hsub : S.val ≤ h.roots := by
    rw [Multiset.le_iff_count]
    intro r
    by_cases hr : r ∈ S
    · have hc1 : Multiset.count r S.val = 1 := Multiset.count_eq_one_of_mem S.nodup hr
      have hmem : r ∈ h.roots := (Polynomial.mem_roots hne).mpr (hroots r hr)
      have hc2 : 1 ≤ Multiset.count r h.roots := Multiset.one_le_count_iff_mem.mpr hmem
      omega
    · rw [Multiset.count_eq_zero.mpr hr]
      exact Nat.zero_le _
  have hcard_le : h.roots.card ≤ S.val.card := by
    simpa [hcard] using Polynomial.card_roots' h
  have heq : S.val = h.roots := Multiset.eq_of_le_of_card_le hsub hcard_le
  have hnodup : h.roots.Nodup := heq ▸ S.nodup
  have hxmem : x ∈ h.roots := (Polynomial.mem_roots hne).mpr hx
  have hmult : h.rootMultiplicity x = 1 := by
    rw [← Polynomial.count_roots h, Multiset.count_eq_one_of_mem hnodup hxmem]
  have hdvd : (X - C x) ∣ h := Polynomial.dvd_iff_isRoot.mpr hx
  rcases hdvd with ⟨g, hg⟩
  have hg_ne : g.eval x ≠ 0 := by
    intro hgx
    have hdvd2 : (X - C x) ∣ g := Polynomial.dvd_iff_isRoot.mpr hgx
    rcases hdvd2 with ⟨q, hq⟩
    have hsq : (X - C x) ^ 2 ∣ h := ⟨q, by rw [hg, hq]; ring⟩
    have h2le : 2 ≤ h.rootMultiplicity x :=
      (Polynomial.le_rootMultiplicity_iff hne).mpr hsq
    omega
  have hder : (derivative h).eval x = g.eval x := by
    rw [hg, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul]
    simp
  rw [hder]
  exact hg_ne

/-- If a nonzero real polynomial `h` has `S.card = h.natDegree` distinct roots in `S`,
then `h` cannot vanish outside `S`. -/
private lemma eval_ne_zero_of_notMem_of_card_roots_eq_natDegree
    {h : ℝ[X]} (hne : h ≠ 0) {S : Finset ℝ} (hcard : S.card = h.natDegree)
    (hroots : ∀ r ∈ S, h.eval r = 0) {x : ℝ} (hx : x ∉ S) :
    h.eval x ≠ 0 := by
  intro hx0
  have hsub : (insert x S).val ≤ h.roots := by
    rw [Multiset.le_iff_count]
    intro r
    by_cases hr : r ∈ insert x S
    · rw [Multiset.count_eq_one_of_mem (insert x S).nodup hr]
      have hr0 : h.eval r = 0 := by
        rcases Finset.mem_insert.mp hr with rfl | hr'
        · exact hx0
        · exact hroots r hr'
      exact Multiset.one_le_count_iff_mem.mpr ((Polynomial.mem_roots hne).mpr hr0)
    · rw [Multiset.count_eq_zero.mpr hr]; exact Nat.zero_le _
  have hc1 := Multiset.card_le_card hsub
  have hc2 := Polynomial.card_roots' h
  simp only [Finset.card_val, Finset.card_insert_of_notMem hx] at hc1
  omega

/-- If a real polynomial `p` of degree `m` with leading coefficient `c > 0`
vanishes at `m` strictly increasing points `a : Fin m → ℝ`, then `HasSimpleRoots p m a`. -/
private lemma hasSimpleRoots_of_natDegree_eq_of_roots
    {p : ℝ[X]} {m : ℕ} {a : Fin m → ℝ}
    (hmono : StrictMono a) (hdeg : p.natDegree = m) (hlc : 0 < p.leadingCoeff)
    (hroots : ∀ i : Fin m, p.eval (a i) = 0) :
    HasSimpleRoots p m a := by
  refine ⟨hmono, p.leadingCoeff, hlc, ?_⟩
  have hne : p ≠ 0 := by
    intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hlc; exact lt_irrefl _ hlc
  let q : ℝ[X] := ∏ i : Fin m, (X - C (a i))
  have hqmon : q.Monic := monic_prod_X_sub_C_fin a
  have hqdeg : q.natDegree = m := natDegree_prod_X_sub_C_fin a
  have hdvd : q ∣ p := by
    have hcop : ∀ i ∈ (Finset.univ : Finset (Fin m)), ∀ j ∈ (Finset.univ : Finset (Fin m)),
        i ≠ j → IsCoprime (X - C (a i)) (X - C (a j)) := by
      intro i _ j _ hij
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hmono.injective.ne hij)))
    exact Finset.prod_dvd_of_coprime hcop (fun i _ => Polynomial.dvd_iff_isRoot.mpr (hroots i))
  rcases hdvd with ⟨r, hr⟩
  have hrne : r ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hr; exact hne hr
  have hrdeg : r.natDegree = 0 := by
    have hmul := Polynomial.natDegree_mul hqmon.ne_zero hrne
    rw [← hr, hdeg, hqdeg] at hmul
    omega
  have hrC : r = C (r.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hrdeg
  have hcoeff : r.coeff 0 = p.leadingCoeff := by
    have hlc_eq : p.leadingCoeff = q.leadingCoeff * r.leadingCoeff := by
      rw [hr, Polynomial.leadingCoeff_mul]
    rw [hqmon.leadingCoeff, one_mul, hrC, Polynomial.leadingCoeff_C] at hlc_eq
    exact hlc_eq.symm
  calc
    p = q * r := hr
    _ = q * C p.leadingCoeff := by rw [hrC, hcoeff]
    _ = C p.leadingCoeff * ∏ i : Fin m, (X - C (a i)) := by rw [mul_comm]

/-- Rolle's theorem for `HasSimpleRoots`: `derivative p` has `m - 1` strictly increasing
simple roots strictly separating the roots of `p`. -/
private lemma HasSimpleRoots.derivative_exists {p : ℝ[X]} {m : ℕ} {a : Fin m → ℝ}
    (hp : HasSimpleRoots p m a) (hm : 1 ≤ m) :
    ∃ a' : Fin (m - 1) → ℝ,
      HasSimpleRoots (derivative p) (m - 1) a' ∧
      ∀ i : Fin (m - 1), a ⟨i.1, by omega⟩ < a' i ∧ a' i < a ⟨i.1 + 1, by omega⟩ := by
  have hex : ∀ i : Fin (m - 1),
      ∃ x ∈ Set.Ioo (a ⟨i.1, by omega⟩) (a ⟨i.1 + 1, by omega⟩), (derivative p).eval x = 0 := by
    intro i
    have hlt : a ⟨i.1, by omega⟩ < a ⟨i.1 + 1, by omega⟩ :=
      hp.1 (show (⟨i.1, by omega⟩ : Fin m) < ⟨i.1 + 1, by omega⟩ by
        change i.1 < i.1 + 1; omega)
    have hcont : ContinuousOn (fun x => p.eval x)
        (Set.Icc (a ⟨i.1, by omega⟩) (a ⟨i.1 + 1, by omega⟩)) :=
      p.continuous.continuousOn
    have heq : p.eval (a ⟨i.1, by omega⟩) = p.eval (a ⟨i.1 + 1, by omega⟩) := by
      rw [hp.eval_root, hp.eval_root]
    obtain ⟨c, hcIoo, hderiv⟩ := exists_deriv_eq_zero hlt hcont heq
    refine ⟨c, hcIoo, ?_⟩
    simpa [Polynomial.deriv] using hderiv
  choose a' ha'Ioo ha'root using hex
  have hmono' : StrictMono a' := by
    intro i j hij
    have h1 : a' i < a ⟨i.1 + 1, by omega⟩ := (ha'Ioo i).2
    have h2 : a ⟨i.1 + 1, by omega⟩ ≤ a ⟨j.1, by omega⟩ :=
      hp.1.monotone (show (⟨i.1 + 1, by omega⟩ : Fin m) ≤ ⟨j.1, by omega⟩ by
        change i.1 + 1 ≤ j.1; omega)
    have h3 : a ⟨j.1, by omega⟩ < a' j := (ha'Ioo j).1
    linarith
  have hdeg' : (derivative p).natDegree = m - 1 := by
    rw [Polynomial.natDegree_derivative, hp.natDegree_eq]
  have hlc' : 0 < (derivative p).leadingCoeff :=
    leadingCoeff_derivative_pos_of_pos (by rw [hp.natDegree_eq]; omega) hp.leadingCoeff_pos
  refine ⟨a', hasSimpleRoots_of_natDegree_eq_of_roots hmono' hdeg' hlc' ha'root, fun i => ha'Ioo i⟩

/-- Roots of `HasSimpleRoots` are uniquely determined. -/
private lemma HasSimpleRoots.roots_unique {p : ℝ[X]} {m : ℕ} {a b : Fin m → ℝ}
    (ha : HasSimpleRoots p m a) (hb : HasSimpleRoots p m b) : a = b := by
  have himg : Finset.univ.image a = Finset.univ.image b := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := (hb.eval_eq_zero_iff (a i)).mp (ha.eval_root i)
      exact ⟨j, hj.symm⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨i, hi⟩ := (ha.eval_eq_zero_iff (b j)).mp (hb.eval_root j)
      exact ⟨i, hi.symm⟩
  have hle : ∀ (f g : Fin m → ℝ), StrictMono f → StrictMono g →
      Finset.univ.image f = Finset.univ.image g → ∀ (k : ℕ) (hk : k < m), f ⟨k, hk⟩ ≤ g ⟨k, hk⟩ := by
    intro f g hf hg hfg k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      have hmem : g ⟨k, hk⟩ ∈ Finset.univ.image f := by
        rw [hfg]; exact Finset.mem_image_of_mem g (Finset.mem_univ (⟨k, hk⟩ : Fin m))
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
      by_contra hlt
      push Not at hlt
      have hjk : j < ⟨k, hk⟩ := hf.lt_iff_lt.mp (by rw [hj]; exact hlt)
      have h1 := ih j.1 hjk j.2
      have h2 : g j < g ⟨k, hk⟩ := hg hjk
      linarith
  funext i
  exact le_antisymm (hle a b ha.1 hb.1 himg i.1 i.2) (hle b a hb.1 ha.1 himg.symm i.1 i.2)

/-- Iterated Rolle's theorem: `derivative^[k] p` has `m - k` simple real roots. -/
private lemma HasSimpleRoots.iterate_derivative_exists {p : ℝ[X]} {m : ℕ} {a : Fin m → ℝ}
    (hp : HasSimpleRoots p m a) (k : ℕ) (hk : k ≤ m) :
    ∃ a_k : Fin (m - k) → ℝ, HasSimpleRoots (derivative^[k] p) (m - k) a_k := by
  induction k with
  | zero =>
    exact ⟨a, by simpa using hp⟩
  | succ k ih =>
    obtain ⟨ak, hak⟩ := ih (by omega)
    obtain ⟨ak1, hak1, _⟩ := hak.derivative_exists (by omega)
    refine ⟨fun i => ak1 ⟨i.1, by omega⟩, ?_⟩
    rw [Function.iterate_succ_apply']
    rcases hak1 with ⟨hmono, c, hc, heq⟩
    refine ⟨fun i j hij => hmono hij, c, hc, ?_⟩
    rw [heq]; rfl

private lemma HasSimpleRoots.iterate_derivative_roots_mem_Ioo
    {p : ℝ[X]} {m : ℕ} {a : Fin m → ℝ} (hp : HasSimpleRoots p m a)
    {lo hi : ℝ} (hbound : ∀ i : Fin m, lo ≤ a i ∧ a i ≤ hi)
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m)
    {a_k : Fin (m - k) → ℝ} (hpk : HasSimpleRoots (derivative^[k] p) (m - k) a_k) :
    ∀ i : Fin (m - k), lo < a_k i ∧ a_k i < hi := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      obtain ⟨a', ha', hsep⟩ := hp.derivative_exists (by omega)
      have heq : a_k = a' := by
        simpa [Function.iterate_one] using hpk.roots_unique ha'
      rw [heq]
      intro i
      exact ⟨lt_of_le_of_lt (hbound ⟨i.1, by omega⟩).1 (hsep i).1,
        lt_of_lt_of_le (hsep i).2 (hbound ⟨i.1 + 1, by omega⟩).2⟩
    | succ k' =>
      obtain ⟨ak, hak⟩ := hp.iterate_derivative_exists (k' + 1) (by omega)
      have hprev := ih (by omega) (by omega) hak
      obtain ⟨a', ha', hsep⟩ := hak.derivative_exists (by omega)
      have hcast : HasSimpleRoots (derivative^[k' + 2] p) (m - (k' + 2))
          (fun i => a' ⟨i.1, by omega⟩) := by
        rw [Function.iterate_succ_apply']
        rcases ha' with ⟨hmono, c, hc, heq⟩
        refine ⟨fun i j hij => hmono hij, c, hc, ?_⟩
        rw [heq]; rfl
      have heq : a_k = fun i => a' ⟨i.1, by omega⟩ := hpk.roots_unique hcast
      rw [heq]
      intro i
      exact ⟨lt_trans (hprev ⟨i.1, by omega⟩).1 (hsep ⟨i.1, by omega⟩).1,
        lt_trans (hsep ⟨i.1, by omega⟩).2 (hprev ⟨i.1 + 1, by omega⟩).2⟩

end SimpleRoots

/-! ## Section 2: Weak & Strict Interlacing and V. A. Markov's Lemma 2.1 -/

section Interlacing

private def WeakInterlace {m : ℕ} (a b : Fin m → ℝ) : Prop :=
  (∀ i : Fin m, a i ≤ b i) ∧
  (∀ (i : ℕ) (hi : i + 1 < m), b ⟨i, by omega⟩ ≤ a ⟨i + 1, hi⟩)

private def StrictInterlace {m : ℕ} (a b : Fin m → ℝ) : Prop :=
  (∀ i : Fin m, a i < b i) ∧
  (∀ (i : ℕ) (hi : i + 1 < m), b ⟨i, by omega⟩ < a ⟨i + 1, hi⟩)

private lemma StrictInterlace.weak {m : ℕ} {a b : Fin m → ℝ} (h : StrictInterlace a b) :
    WeakInterlace a b :=
  ⟨fun i => (h.1 i).le, fun i hi => (h.2 i hi).le⟩

/-- Wronskian of two polynomials: `W(p, q) = p' q - p q'`. -/
private noncomputable def polyWronskian (p q : ℝ[X]) : ℝ[X] :=
  derivative p * q - p * derivative q

private lemma polyWronskian_mul_left (d p q : ℝ[X]) :
    polyWronskian (d * p) (d * q) = d ^ 2 * polyWronskian p q := by
  unfold polyWronskian
  rw [Polynomial.derivative_mul, Polynomial.derivative_mul]
  ring

private lemma polyWronskian_C_mul (c₁ c₂ : ℝ) (p q : ℝ[X]) :
    polyWronskian (C c₁ * p) (C c₂ * q) = C (c₁ * c₂) * polyWronskian p q := by
  unfold polyWronskian
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_C_mul, map_mul]
  ring

private lemma exists_gt_eval_pos_of_leadingCoeff_pos {h : ℝ[X]} (hlc : 0 < h.leadingCoeff) (M : ℝ) :
    ∃ x : ℝ, M < x ∧ 0 < h.eval x := by
  have hne : h ≠ 0 := by
    intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hlc; exact lt_irrefl _ hlc
  by_cases hd : h.natDegree = 0
  · refine ⟨M + 1, by linarith, ?_⟩
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.eval_C]
    simpa [Polynomial.leadingCoeff, hd] using hlc
  · have hdeg : 0 < h.degree := by
      rw [Polynomial.degree_eq_natDegree hne]
      exact_mod_cast Nat.pos_of_ne_zero hd
    have ht : Filter.Tendsto (fun x => h.eval x) Filter.atTop Filter.atTop :=
      Polynomial.tendsto_atTop_of_leadingCoeff_nonneg h hdeg hlc.le
    have hev1 : ∀ᶠ x in Filter.atTop, M < x := Filter.eventually_gt_atTop M
    have hev2 : ∀ᶠ x in Filter.atTop, (0 : ℝ) < h.eval x :=
      ht.eventually (Filter.eventually_gt_atTop 0)
    exact (hev1.and hev2).exists

private lemma exists_lt_eval_sign_of_leadingCoeff_pos {h : ℝ[X]} (hlc : 0 < h.leadingCoeff)
    (M : ℝ) :
    ∃ x : ℝ, x < M ∧ 0 < (-1 : ℝ) ^ h.natDegree * h.eval x := by
  let g : ℝ[X] := C ((-1 : ℝ) ^ h.natDegree) * h.comp (-X)
  have hcomp_lc : (h.comp (-X)).leadingCoeff = (-1 : ℝ) ^ h.natDegree * h.leadingCoeff := by
    rw [Polynomial.leadingCoeff_comp (by simp)]
    simp [mul_comm]
  have hglc : 0 < g.leadingCoeff := by
    dsimp [g]
    rw [leadingCoeff_C_mul_eq, hcomp_lc, ← mul_assoc, ← mul_pow]
    simpa using hlc
  obtain ⟨y, hygt, hypos⟩ := exists_gt_eval_pos_of_leadingCoeff_pos hglc (-M)
  refine ⟨-y, by linarith, ?_⟩
  simpa [g, Polynomial.eval_mul, Polynomial.eval_comp] using hypos

/-- Intermediate value theorem for polynomials on an open interval `(a, b)` when
`h.eval a` and `h.eval b` have strictly opposite signs. -/
private lemma exists_root_Ioo_of_mul_neg {h : ℝ[X]} {a b : ℝ} (hab : a < b)
    (hsign : h.eval a * h.eval b < 0) :
    ∃ x ∈ Set.Ioo a b, h.eval x = 0 := by
  have hcont : ContinuousOn (fun x => h.eval x) (Set.Icc a b) := h.continuous.continuousOn
  by_cases ha : h.eval a < 0
  · have hb : 0 < h.eval b := by nlinarith
    have hmem : (0 : ℝ) ∈ Set.Ioo (h.eval a) (h.eval b) := ⟨ha, hb⟩
    exact intermediate_value_Ioo hab.le hcont hmem
  · have ha' : 0 < h.eval a := by
      have hne : h.eval a ≠ 0 := by intro h0; rw [h0, zero_mul] at hsign; exact lt_irrefl _ hsign
      exact lt_of_le_of_ne (not_lt.mp ha) hne.symm
    have hb : h.eval b < 0 := by nlinarith
    have hmem : (0 : ℝ) ∈ Set.Ioo (h.eval b) (h.eval a) := ⟨hb, ha'⟩
    exact intermediate_value_Ioo' hab.le hcont hmem

/-- If `p` and `q` have strictly interlacing simple roots (`m ≥ 1`), then their Wronskian
`p' q - p q'` is strictly negative everywhere on `ℝ`. -/
private lemma polyWronskian_eval_neg_of_strictInterlace
    {p q : ℝ[X]} {m : ℕ} {a b : Fin m → ℝ}
    (hm : 1 ≤ m) (hp : HasSimpleRoots p m a) (hq : HasSimpleRoots q m b)
    (hint : StrictInterlace a b) :
    ∀ x : ℝ, (polyWronskian p q).eval x < 0 := by
  rcases hp with ⟨hmono_a, cp, hcp, rfl⟩
  rcases hq with ⟨hmono_b, cq, hcq, rfl⟩
  let pm : ℝ[X] := ∏ i : Fin m, (X - C (a i))
  let qm : ℝ[X] := ∏ i : Fin m, (X - C (b i))
  have hpm : HasSimpleRoots pm m a := ⟨hmono_a, 1, zero_lt_one, by simp [pm]⟩
  have hqm : HasSimpleRoots qm m b := ⟨hmono_b, 1, zero_lt_one, by simp [qm]⟩
  have hpm_mon : pm.Monic := monic_prod_X_sub_C_fin a
  have hqm_mon : qm.Monic := monic_prod_X_sub_C_fin b
  have hpm_deg : pm.natDegree = m := natDegree_prod_X_sub_C_fin a
  have hqm_deg : qm.natDegree = m := natDegree_prod_X_sub_C_fin b
  suffices hmon_neg : ∀ x : ℝ, (polyWronskian pm qm).eval x < 0 by
    intro x
    rw [polyWronskian_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
    exact mul_neg_of_pos_of_neg (mul_pos hcp hcq) (hmon_neg x)
  have hpm_b : ∀ i : Fin m, 0 < (-1 : ℝ) ^ (m - (i.1 + 1)) * pm.eval (b i) := by
    intro i
    by_cases hi : i.1 + 1 < m
    · exact hpm.eval_sign_between hi (hint.1 i) (hint.2 i.1 hi)
    · have hsub : m - (i.1 + 1) = 0 := by omega
      rw [hsub, pow_zero, one_mul]
      refine hpm.eval_pos_of_gt_last fun j => ?_
      have hle : a j ≤ a i := hmono_a.monotone (show j ≤ i by change j.1 ≤ i.1; omega)
      exact lt_of_le_of_lt hle (hint.1 i)
  have hsimple : ∀ (lam x : ℝ), (pm - C lam * qm).eval x = 0 →
      (derivative (pm - C lam * qm)).eval x ≠ 0 := by
    intro lam x hx
    let h : ℝ[X] := pm - C lam * qm
    have hmid : ∀ i : Fin (m - 1),
        ∃ r ∈ Set.Ioo (b ⟨i.1, by omega⟩) (b ⟨i.1 + 1, by omega⟩), h.eval r = 0 := by
      intro i
      have hlt : b ⟨i.1, by omega⟩ < b ⟨i.1 + 1, by omega⟩ :=
        hmono_b (show (⟨i.1, by omega⟩ : Fin m) < ⟨i.1 + 1, by omega⟩ by
          change i.1 < i.1 + 1; omega)
      have h1 := hpm_b ⟨i.1, by omega⟩
      have h2 := hpm_b ⟨i.1 + 1, by omega⟩
      have hev1 : h.eval (b ⟨i.1, by omega⟩) = pm.eval (b ⟨i.1, by omega⟩) := by
        simp [h, hqm.eval_root]
      have hev2 : h.eval (b ⟨i.1 + 1, by omega⟩) = pm.eval (b ⟨i.1 + 1, by omega⟩) := by
        simp [h, hqm.eval_root]
      have hprod : h.eval (b ⟨i.1, by omega⟩) * h.eval (b ⟨i.1 + 1, by omega⟩) < 0 := by
        rw [hev1, hev2]
        have hmul := mul_pos h1 h2
        have hpow : (-1 : ℝ) ^ (m - (i.1 + 1)) * (-1 : ℝ) ^ (m - (i.1 + 1 + 1)) = -1 := by
          rw [← pow_add]
          have hev : m - (i.1 + 1) + (m - (i.1 + 1 + 1)) = 2 * (m - (i.1 + 2)) + 1 := by omega
          rw [hev, pow_succ, pow_mul]; norm_num
        have hre : (-1 : ℝ) ^ (m - (i.1 + 1)) * pm.eval (b ⟨i.1, by omega⟩) *
            ((-1 : ℝ) ^ (m - (i.1 + 1 + 1)) * pm.eval (b ⟨i.1 + 1, by omega⟩)) =
            ((-1 : ℝ) ^ (m - (i.1 + 1)) * (-1 : ℝ) ^ (m - (i.1 + 1 + 1))) *
              (pm.eval (b ⟨i.1, by omega⟩) * pm.eval (b ⟨i.1 + 1, by omega⟩)) := by ring
        rw [hre, hpow] at hmul
        linarith
      exact exists_root_Ioo_of_mul_neg hlt hprod
    choose rmid hrmid_Ioo hrmid_root using hmid
    have hrmid_inj : Function.Injective rmid := by
      have hrmid_mono : StrictMono rmid := by
        intro i j hij
        have h1 := (hrmid_Ioo i).2
        have h2 : b ⟨i.1 + 1, by omega⟩ ≤ b ⟨j.1, by omega⟩ :=
          hmono_b.monotone (show (⟨i.1 + 1, by omega⟩ : Fin m) ≤ ⟨j.1, by omega⟩ by
            change i.1 + 1 ≤ j.1; omega)
        have h3 := (hrmid_Ioo j).1
        linarith
      exact hrmid_mono.injective
    let Smid : Finset ℝ := Finset.univ.image rmid
    have hSmid_card : Smid.card = m - 1 := by
      rw [Finset.card_image_of_injective _ hrmid_inj, Finset.card_fin]
    have hSmid_roots : ∀ r ∈ Smid, h.eval r = 0 := by
      intro r hr
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
      exact hrmid_root i
    rcases lt_trichotomy lam 1 with hlt1 | rfl | hgt1
    · have hcoeff_m : h.coeff m = 1 - lam := by
        simp [h, hpm_deg ▸ hpm_mon.coeff_natDegree, hqm_deg ▸ hqm_mon.coeff_natDegree]
      have hdeg_le : h.natDegree ≤ m := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le hpm_deg.le ?_)
        exact le_trans (Polynomial.natDegree_C_mul_le lam qm) hqm_deg.le
      have hdeg_eq : h.natDegree = m := by
        refine le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero ?_)
        rw [hcoeff_m]; linarith
      have hlc : 0 < h.leadingCoeff := by
        rw [Polynomial.leadingCoeff, hdeg_eq, hcoeff_m]; linarith
      have hne : h ≠ 0 := by
        intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hlc; exact lt_irrefl _ hlc
      obtain ⟨x0, hx0_lt, hx0_sign⟩ :=
        exists_lt_eval_sign_of_leadingCoeff_pos hlc (b ⟨0, by omega⟩)
      rw [hdeg_eq] at hx0_sign
      have hb0_sign : 0 < (-1 : ℝ) ^ (m - 1) * h.eval (b ⟨0, by omega⟩) := by
        simpa [h, hqm.eval_root] using hpm_b ⟨0, by omega⟩
      have hprod0 : h.eval x0 * h.eval (b ⟨0, by omega⟩) < 0 := by
        have hmul := mul_pos hx0_sign hb0_sign
        have hpow : (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m - 1) = -1 := by
          rw [← pow_add]
          have hev : m + (m - 1) = 2 * (m - 1) + 1 := by omega
          rw [hev, pow_succ, pow_mul]; norm_num
        have hre : (-1 : ℝ) ^ m * h.eval x0 * ((-1 : ℝ) ^ (m - 1) * h.eval (b ⟨0, by omega⟩)) =
            ((-1 : ℝ) ^ m * (-1 : ℝ) ^ (m - 1)) * (h.eval x0 * h.eval (b ⟨0, by omega⟩)) := by ring
        rw [hre, hpow] at hmul
        linarith
      obtain ⟨r0, hr0_Ioo, hr0_root⟩ := exists_root_Ioo_of_mul_neg hx0_lt hprod0
      have hr0_not : r0 ∉ Smid := by
        intro hmem
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
        have hb0_le : b ⟨0, by omega⟩ ≤ b ⟨i.1, by omega⟩ :=
          hmono_b.monotone (show (⟨0, by omega⟩ : Fin m) ≤ ⟨i.1, by omega⟩ by
            change 0 ≤ i.1; omega)
        linarith [(hrmid_Ioo i).1, hr0_Ioo.2]
      refine eval_derivative_ne_zero_of_card_roots_eq_natDegree hne
        (S := insert r0 Smid) ?_ ?_ hx
      · rw [Finset.card_insert_of_notMem hr0_not, hSmid_card, hdeg_eq]; omega
      · intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hr'
        · exact hr0_root
        · exact hSmid_roots r hr'
    · have hne : h ≠ 0 := by
        intro h0
        have hev := congrArg (fun f : ℝ[X] => f.eval (b ⟨0, by omega⟩)) h0
        simp only [h, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          hqm.eval_root, mul_zero, sub_zero, Polynomial.eval_zero] at hev
        have hpos := hpm_b ⟨0, by omega⟩
        rw [hev, mul_zero] at hpos
        exact lt_irrefl _ hpos
      have hdeg_le : h.natDegree ≤ m - 1 := by
        have hcm : h.coeff m = 0 := by
          simp [h, hpm_deg ▸ hpm_mon.coeff_natDegree, hqm_deg ▸ hqm_mon.coeff_natDegree]
        have hle : h.natDegree ≤ m := by
          refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le hpm_deg.le ?_)
          simp [hqm_deg]
        have hne_m : h.natDegree ≠ m := by
          intro heq
          have hlc := Polynomial.leadingCoeff_ne_zero.mpr hne
          rw [Polynomial.leadingCoeff, heq] at hlc
          exact hlc hcm
        omega
      have hdeg_ge : m - 1 ≤ h.natDegree := by
        have hsub : Smid.val ≤ h.roots := by
          rw [Multiset.le_iff_count]
          intro r
          by_cases hr : r ∈ Smid
          · rw [Multiset.count_eq_one_of_mem Smid.nodup hr]
            exact Multiset.one_le_count_iff_mem.mpr ((Polynomial.mem_roots hne).mpr (hSmid_roots r hr))
          · rw [Multiset.count_eq_zero.mpr hr]; exact Nat.zero_le _
        have hc := Multiset.card_le_card hsub
        have hcr := Polynomial.card_roots' h
        simp only [Finset.card_val] at hc
        omega
      have hdeg_eq : h.natDegree = m - 1 := le_antisymm hdeg_le hdeg_ge
      exact eval_derivative_ne_zero_of_card_roots_eq_natDegree hne
        (S := Smid) (by rw [hSmid_card, hdeg_eq]) hSmid_roots hx
    · have hcoeff_m : (-h).coeff m = lam - 1 := by
        simp [h, hpm_deg ▸ hpm_mon.coeff_natDegree, hqm_deg ▸ hqm_mon.coeff_natDegree]
      have hdeg_le : (-h).natDegree ≤ m := by
        rw [Polynomial.natDegree_neg]
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le hpm_deg.le ?_)
        exact le_trans (Polynomial.natDegree_C_mul_le lam qm) hqm_deg.le
      have hdeg_eq : (-h).natDegree = m := by
        refine le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero ?_)
        rw [hcoeff_m]; linarith
      have hlc : 0 < (-h).leadingCoeff := by
        rw [Polynomial.leadingCoeff, hdeg_eq, hcoeff_m]; linarith
      have hne : h ≠ 0 := by
        intro h0; rw [h0, neg_zero, Polynomial.leadingCoeff_zero] at hlc; exact lt_irrefl _ hlc
      obtain ⟨x1, hx1_gt, hx1_pos⟩ :=
        exists_gt_eval_pos_of_leadingCoeff_pos hlc (b ⟨m - 1, by omega⟩)
      have hx1_neg : h.eval x1 < 0 := by
        simpa [Polynomial.eval_neg] using hx1_pos
      have hbm_pos : 0 < h.eval (b ⟨m - 1, by omega⟩) := by
        have hb := hpm_b ⟨m - 1, by omega⟩
        have hsub : m - (m - 1 + 1) = 0 := by omega
        rw [hsub, pow_zero, one_mul] at hb
        simpa [h, hqm.eval_root] using hb
      obtain ⟨r1, hr1_Ioo, hr1_root⟩ :=
        exists_root_Ioo_of_mul_neg hx1_gt (mul_neg_of_pos_of_neg hbm_pos hx1_neg)
      have hr1_not : r1 ∉ Smid := by
        intro hmem
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
        have hbi_le : b ⟨i.1 + 1, by omega⟩ ≤ b ⟨m - 1, by omega⟩ :=
          hmono_b.monotone (show (⟨i.1 + 1, by omega⟩ : Fin m) ≤ ⟨m - 1, by omega⟩ by
            change i.1 + 1 ≤ m - 1; omega)
        linarith [(hrmid_Ioo i).2, hr1_Ioo.1]
      have hdeg_h : h.natDegree = m := by rwa [Polynomial.natDegree_neg] at hdeg_eq
      refine eval_derivative_ne_zero_of_card_roots_eq_natDegree hne
        (S := insert r1 Smid) ?_ ?_ hx
      · rw [Finset.card_insert_of_notMem hr1_not, hSmid_card, hdeg_h]; omega
      · intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hr'
        · exact hr1_root
        · exact hSmid_roots r hr'
  have hW_ne : ∀ x : ℝ, (polyWronskian pm qm).eval x ≠ 0 := by
    intro x
    by_cases hqx : qm.eval x = 0
    · obtain ⟨i, rfl⟩ := (hqm.eval_eq_zero_iff x).mp hqx
      have hpm_ne : pm.eval (b i) ≠ 0 := by
        have hpos := hpm_b i
        intro h0; rw [h0, mul_zero] at hpos; exact lt_irrefl _ hpos
      have hqm_der_ne : (derivative qm).eval (b i) ≠ 0 := by
        refine eval_derivative_ne_zero_of_card_roots_eq_natDegree hqm.ne_zero
          (S := Finset.univ.image b) ?_ ?_ (hqm.eval_root i)
        · rw [Finset.card_image_of_injective _ hmono_b.injective, Finset.card_fin, hqm_deg]
        · intro r hr; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr; exact hqm.eval_root j
      simp [polyWronskian, hqm.eval_root, hpm_ne, hqm_der_ne]
    · let lam : ℝ := pm.eval x / qm.eval x
      have hev : (pm - C lam * qm).eval x = 0 := by
        simp [lam, hqx]
      have hder := hsimple lam x hev
      have hrel : (polyWronskian pm qm).eval x =
          qm.eval x * (derivative (pm - C lam * qm)).eval x := by
        simp only [polyWronskian, Polynomial.derivative_sub, Polynomial.derivative_C_mul,
          Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, lam]
        field_simp [hqx]
      rw [hrel]
      exact mul_ne_zero hqx hder
  have hW_bm : (polyWronskian pm qm).eval (b ⟨m - 1, by omega⟩) < 0 := by
    have hpm_pos : 0 < pm.eval (b ⟨m - 1, by omega⟩) := by
      have hb := hpm_b ⟨m - 1, by omega⟩
      have hsub : m - (m - 1 + 1) = 0 := by omega
      simpa [hsub] using hb
    have hqm_der_pos : 0 < (derivative qm).eval (b ⟨m - 1, by omega⟩) := by
      let last : Fin m := ⟨m - 1, by omega⟩
      have hfac : qm = (X - C (b last)) * ∏ j ∈ Finset.univ.erase last, (X - C (b j)) :=
        (Finset.mul_prod_erase Finset.univ (fun j : Fin m => X - C (b j)) (Finset.mem_univ last)).symm
      have hder : (derivative qm).eval (b last) =
          ∏ j ∈ Finset.univ.erase last, (b last - b j) := by
        rw [hfac, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
          Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero,
          Polynomial.eval_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        simp
      rw [hder]
      refine Finset.prod_pos fun j hj => ?_
      have hjne : j ≠ last := (Finset.mem_erase.mp hj).1
      have hjlt : j < last := by
        change j.1 < m - 1
        have h1 := Fin.val_ne_of_ne hjne
        dsimp [last] at h1
        have h2 := j.2
        omega
      linarith [hmono_b hjlt]
    simp only [polyWronskian, Polynomial.eval_sub, Polynomial.eval_mul, hqm.eval_root,
      mul_zero, zero_sub]
    linarith [mul_pos hpm_pos hqm_der_pos]
  intro x
  by_contra hge
  push Not at hge
  have hpos : 0 < (polyWronskian pm qm).eval x := lt_of_le_of_ne hge (hW_ne x).symm
  rcases lt_trichotomy x (b ⟨m - 1, by omega⟩) with hlt | rfl | hgt
  · obtain ⟨r, _, hr⟩ := exists_root_Ioo_of_mul_neg hlt (mul_neg_of_pos_of_neg hpos hW_bm)
    exact hW_ne r hr
  · linarith
  · obtain ⟨r, _, hr⟩ := exists_root_Ioo_of_mul_neg hgt (mul_neg_of_neg_of_pos hW_bm hpos)
    exact hW_ne r hr

/-- Counting-function characterization: removing common elements from two weakly interlacing
strictly increasing sequences leaves strictly interlacing disjoint sequences of equal length. -/
private lemma strip_common_weakInterlace {m : ℕ} {a b : Fin m → ℝ}
    (ha : StrictMono a) (hb : StrictMono b) (hint : WeakInterlace a b) (hne : a ≠ b) :
    ∃ (k : ℕ) (_ : 1 ≤ k) (Cset : Finset ℝ) (a' b' : Fin k → ℝ),
      StrictMono a' ∧ StrictMono b' ∧ StrictInterlace a' b' ∧
      (∀ r ∈ Cset, ∃ i : Fin m, a i = r) ∧
      (∏ i : Fin m, (X - C (a i))) =
        (∏ r ∈ Cset, (X - C r)) * ∏ i : Fin k, (X - C (a' i)) ∧
      (∏ i : Fin m, (X - C (b i))) =
        (∏ r ∈ Cset, (X - C r)) * ∏ i : Fin k, (X - C (b' i)) := by
  let Sa : Finset ℝ := Finset.univ.image a
  let Sb : Finset ℝ := Finset.univ.image b
  let Cset : Finset ℝ := Sa ∩ Sb
  let Sa' : Finset ℝ := Sa \ Cset
  let Sb' : Finset ℝ := Sb \ Cset
  have hSa_card : Sa.card = m := by
    rw [Finset.card_image_of_injective _ ha.injective, Finset.card_fin]
  have hSb_card : Sb.card = m := by
    rw [Finset.card_image_of_injective _ hb.injective, Finset.card_fin]
  have hC_sub_Sa : Cset ⊆ Sa := Finset.inter_subset_left
  have hC_sub_Sb : Cset ⊆ Sb := Finset.inter_subset_right
  have hSa'_card : Sa'.card = m - Cset.card := by
    rw [Finset.card_sdiff_of_subset hC_sub_Sa, hSa_card]
  have hSb'_card : Sb'.card = m - Cset.card := by
    rw [Finset.card_sdiff_of_subset hC_sub_Sb, hSb_card]
  have hk_pos : 1 ≤ m - Cset.card := by
    by_contra h0
    have hCeqSa : Cset = Sa := Finset.eq_of_subset_of_card_le hC_sub_Sa (by omega)
    have hCeqSb : Cset = Sb := Finset.eq_of_subset_of_card_le hC_sub_Sb (by omega)
    have hSaSb : Sa = Sb := hCeqSa.symm.trans hCeqSb
    have hp : HasSimpleRoots (∏ i : Fin m, (X - C (a i))) m a :=
      ⟨ha, 1, zero_lt_one, by simp⟩
    have hq : HasSimpleRoots (∏ i : Fin m, (X - C (b i))) m b :=
      ⟨hb, 1, zero_lt_one, by simp⟩
    have hpeq : (∏ i : Fin m, (X - C (a i))) = ∏ i : Fin m, (X - C (b i)) := by
      have h1 : (∏ i : Fin m, (X - C (a i))) = ∏ r ∈ Sa, (X - C r) := by
        rw [Finset.prod_image (fun i _ j _ hij => ha.injective hij)]
      have h2 : (∏ i : Fin m, (X - C (b i))) = ∏ r ∈ Sb, (X - C r) := by
        rw [Finset.prod_image (fun i _ j _ hij => hb.injective hij)]
      rw [h1, h2, hSaSb]
    exact hne (hp.roots_unique (hpeq ▸ hq))
  let k : ℕ := m - Cset.card
  let embA : Fin k ↪o ℝ := Sa'.orderEmbOfFin hSa'_card
  let embB : Fin k ↪o ℝ := Sb'.orderEmbOfFin hSb'_card
  let a' : Fin k → ℝ := fun i => embA i
  let b' : Fin k → ℝ := fun i => embB i
  have ha' : StrictMono a' := embA.strictMono
  have hb' : StrictMono b' := embB.strictMono
  have hcount_orig : ∀ x : ℝ,
      (Sb.filter (· ≤ x)).card ≤ (Sa.filter (· ≤ x)).card ∧
      (Sa.filter (· ≤ x)).card ≤ (Sb.filter (· ≤ x)).card + 1 := by
    intro x
    have hfa : (Sa.filter (· ≤ x)).card = (Finset.univ.filter (fun i : Fin m => a i ≤ x)).card := by
      rw [show Sa.filter (· ≤ x) = (Finset.univ.filter (fun i : Fin m => a i ≤ x)).image a by
        ext r; simp only [Sa, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨⟨i, hi⟩, hrx⟩ => ⟨i, hi.symm ▸ hrx, hi⟩,
          fun ⟨i, hix, hi⟩ => ⟨⟨i, hi⟩, hi ▸ hix⟩⟩]
      exact Finset.card_image_of_injective _ ha.injective
    have hfb : (Sb.filter (· ≤ x)).card = (Finset.univ.filter (fun i : Fin m => b i ≤ x)).card := by
      rw [show Sb.filter (· ≤ x) = (Finset.univ.filter (fun i : Fin m => b i ≤ x)).image b by
        ext r; simp only [Sb, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨⟨i, hi⟩, hrx⟩ => ⟨i, hi.symm ▸ hrx, hi⟩,
          fun ⟨i, hix, hi⟩ => ⟨⟨i, hi⟩, hi ▸ hix⟩⟩]
      exact Finset.card_image_of_injective _ hb.injective
    rw [hfa, hfb]
    constructor
    · refine Finset.card_le_card fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact (hint.1 i).trans hi
    · let S1 := Finset.univ.filter (fun i : Fin m => a i ≤ x ∧ 1 ≤ i.1)
      let S0 := Finset.univ.filter (fun i : Fin m => a i ≤ x ∧ i.1 = 0)
      have hpart : (Finset.univ.filter (fun i : Fin m => a i ≤ x)) = S0 ∪ S1 := by
        ext i
        simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h
          rcases Nat.eq_zero_or_pos i.1 with h0 | h1
          · exact Or.inl ⟨h, h0⟩
          · exact Or.inr ⟨h, h1⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hdisj : Disjoint S0 S1 := by
        rw [Finset.disjoint_left]
        intro i hi0 hi1
        simp only [S0, S1, Finset.mem_filter] at hi0 hi1
        omega
      have hS0_le : S0.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun i hi j hj => ?_
        simp only [S0, Finset.mem_filter] at hi hj
        exact Fin.ext (by omega)
      have hS1_le : S1.card ≤ (Finset.univ.filter (fun i : Fin m => b i ≤ x)).card := by
        refine Finset.card_le_card_of_injOn
          (fun i : Fin m => ⟨i.1 - 1, by omega⟩) ?_ ?_
        · intro i hi
          simp only [S1, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          have hi2 := i.2
          have hhi : (i.1 - 1) + 1 < m := by omega
          have hle := hint.2 (i.1 - 1) hhi
          have hidx : (⟨(i.1 - 1) + 1, hhi⟩ : Fin m) = i := by
            apply Fin.ext; dsimp; omega
          rw [hidx] at hle
          exact hle.trans hi.1
        · intro i hi j hj hij
          simp only [S1, Finset.mem_coe, Finset.mem_filter] at hi hj
          have hv := congrArg Fin.val hij
          dsimp at hv
          exact Fin.ext (by omega)
      rw [hpart, Finset.card_union_of_disjoint hdisj]
      omega
  have hcount : ∀ x : ℝ,
      (Sb'.filter (· ≤ x)).card ≤ (Sa'.filter (· ≤ x)).card ∧
      (Sa'.filter (· ≤ x)).card ≤ (Sb'.filter (· ≤ x)).card + 1 := by
    intro x
    have h1 := hcount_orig x
    have hSa_split : (Sa.filter (· ≤ x)).card =
        (Sa'.filter (· ≤ x)).card + (Cset.filter (· ≤ x)).card := by
      have hu : Sa.filter (· ≤ x) = Sa'.filter (· ≤ x) ∪ Cset.filter (· ≤ x) := by
        rw [← Finset.filter_union, Finset.sdiff_union_of_subset hC_sub_Sa]
      have hd : Disjoint (Sa'.filter (· ≤ x)) (Cset.filter (· ≤ x)) :=
        Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) Finset.sdiff_disjoint
      rw [hu, Finset.card_union_of_disjoint hd]
    have hSb_split : (Sb.filter (· ≤ x)).card =
        (Sb'.filter (· ≤ x)).card + (Cset.filter (· ≤ x)).card := by
      have hu : Sb.filter (· ≤ x) = Sb'.filter (· ≤ x) ∪ Cset.filter (· ≤ x) := by
        rw [← Finset.filter_union, Finset.sdiff_union_of_subset hC_sub_Sb]
      have hd : Disjoint (Sb'.filter (· ≤ x)) (Cset.filter (· ≤ x)) :=
        Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) Finset.sdiff_disjoint
      rw [hu, Finset.card_union_of_disjoint hd]
    omega
  have hcard_a' : ∀ i : Fin k, (Sa'.filter (· ≤ a' i)).card = i.1 + 1 := by
    intro i
    have hbij : Sa'.filter (· ≤ a' i) = (Finset.univ.filter (fun j : Fin k => j ≤ i)).image a' := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hr, hrle⟩
        have hmem : r ∈ Set.range embA := by
          rw [Finset.range_orderEmbOfFin]; exact hr
        obtain ⟨j, rfl⟩ := hmem
        exact ⟨j, embA.le_iff_le.mp hrle, rfl⟩
      · rintro ⟨j, hjle, rfl⟩
        exact ⟨Finset.orderEmbOfFin_mem Sa' hSa'_card j, embA.monotone hjle⟩
    rw [hbij, Finset.card_image_of_injective _ ha'.injective]
    have heq : Finset.univ.filter (fun j : Fin k => j ≤ i) =
        (Finset.range (i.1 + 1)).attach.image (fun x => ⟨x.1, by
          have := Finset.mem_range.mp x.2; omega⟩) := by
      ext ⟨j, hj⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.mk.injEq, Fin.le_def]
      constructor
      · intro hji; exact ⟨j, by omega, rfl⟩
      · rintro ⟨r, hr, rfl⟩; omega
    rw [heq, Finset.card_image_of_injective]
    · rw [Finset.card_attach, Finset.card_range]
    · intro x y hxy; exact Subtype.ext (congrArg Fin.val hxy)
  have hcard_b' : ∀ i : Fin k, (Sb'.filter (· ≤ b' i)).card = i.1 + 1 := by
    intro i
    have hbij : Sb'.filter (· ≤ b' i) = (Finset.univ.filter (fun j : Fin k => j ≤ i)).image b' := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hr, hrle⟩
        have hmem : r ∈ Set.range embB := by
          rw [Finset.range_orderEmbOfFin]; exact hr
        obtain ⟨j, rfl⟩ := hmem
        exact ⟨j, embB.le_iff_le.mp hrle, rfl⟩
      · rintro ⟨j, hjle, rfl⟩
        exact ⟨Finset.orderEmbOfFin_mem Sb' hSb'_card j, embB.monotone hjle⟩
    rw [hbij, Finset.card_image_of_injective _ hb'.injective]
    have heq : Finset.univ.filter (fun j : Fin k => j ≤ i) =
        (Finset.range (i.1 + 1)).attach.image (fun x => ⟨x.1, by
          have := Finset.mem_range.mp x.2; omega⟩) := by
      ext ⟨j, hj⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.mk.injEq, Fin.le_def]
      constructor
      · intro hji; exact ⟨j, by omega, rfl⟩
      · rintro ⟨r, hr, rfl⟩; omega
    rw [heq, Finset.card_image_of_injective]
    · rw [Finset.card_attach, Finset.card_range]
    · intro x y hxy; exact Subtype.ext (congrArg Fin.val hxy)
  have hdisj_ab : ∀ i j : Fin k, a' i ≠ b' j := by
    intro i j heq
    have ha_mem : a' i ∈ Sa' := Finset.orderEmbOfFin_mem Sa' hSa'_card i
    have hb_mem : b' j ∈ Sb' := Finset.orderEmbOfFin_mem Sb' hSb'_card j
    rw [← heq] at hb_mem
    have h1 := Finset.mem_sdiff.mp ha_mem
    have h2 := Finset.mem_sdiff.mp hb_mem
    exact h1.2 (Finset.mem_inter.mpr ⟨h1.1, h2.1⟩)
  have hint' : StrictInterlace a' b' := by
    constructor
    · intro i
      refine lt_of_le_of_ne ?_ (hdisj_ab i i)
      by_contra hlt
      push Not at hlt
      have hsub : Sa'.filter (· ≤ b' i) ⊆ (Sa'.filter (· ≤ a' i)).erase (a' i) := by
        intro r hr
        simp only [Finset.mem_filter] at hr
        exact Finset.mem_erase.mpr ⟨by linarith, Finset.mem_filter.mpr ⟨hr.1, by linarith⟩⟩
      have hmem : a' i ∈ Sa'.filter (· ≤ a' i) :=
        Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem Sa' hSa'_card i, le_rfl⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hmem, hcard_a' i] at hle
      have hc := (hcount (b' i)).1
      rw [hcard_b' i] at hc
      omega
    · intro i hi
      refine lt_of_le_of_ne ?_ (hdisj_ab ⟨i + 1, hi⟩ ⟨i, by omega⟩).symm
      by_contra hlt
      push Not at hlt
      have hsub : Sb'.filter (· ≤ a' ⟨i + 1, hi⟩) ⊆
          (Sb'.filter (· ≤ b' ⟨i, by omega⟩)).erase (b' ⟨i, by omega⟩) := by
        intro r hr
        simp only [Finset.mem_filter] at hr
        exact Finset.mem_erase.mpr ⟨by linarith, Finset.mem_filter.mpr ⟨hr.1, by linarith⟩⟩
      have hmem : b' ⟨i, by omega⟩ ∈ Sb'.filter (· ≤ b' ⟨i, by omega⟩) :=
        Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem Sb' hSb'_card _, le_rfl⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hmem, hcard_b' ⟨i, by omega⟩] at hle
      have hc := (hcount (a' ⟨i + 1, hi⟩)).2
      rw [hcard_a' ⟨i + 1, hi⟩] at hc
      simp only at hle hc
      omega
  have hprod_a : (∏ i : Fin m, (X - C (a i))) =
      (∏ r ∈ Cset, (X - C r)) * ∏ i : Fin k, (X - C (a' i)) := by
    have h1 : (∏ i : Fin m, (X - C (a i))) = ∏ r ∈ Sa, (X - C r) := by
      rw [Finset.prod_image (fun i _ j _ hij => ha.injective hij)]
    have h2 : (∏ i : Fin k, (X - C (a' i))) = ∏ r ∈ Sa', (X - C r) := by
      have himg : Finset.univ.image a' = Sa' := by
        ext r
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem Sa' hSa'_card i
        · intro hr
          have hmem : r ∈ Set.range embA := by rw [Finset.range_orderEmbOfFin]; exact hr
          obtain ⟨i, rfl⟩ := hmem
          exact ⟨i, rfl⟩
      rw [← himg, Finset.prod_image (fun i _ j _ hij => ha'.injective hij)]
    rw [h1, h2, ← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hC_sub_Sa]
  have hprod_b : (∏ i : Fin m, (X - C (b i))) =
      (∏ r ∈ Cset, (X - C r)) * ∏ i : Fin k, (X - C (b' i)) := by
    have h1 : (∏ i : Fin m, (X - C (b i))) = ∏ r ∈ Sb, (X - C r) := by
      rw [Finset.prod_image (fun i _ j _ hij => hb.injective hij)]
    have h2 : (∏ i : Fin k, (X - C (b' i))) = ∏ r ∈ Sb', (X - C r) := by
      have himg : Finset.univ.image b' = Sb' := by
        ext r
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem Sb' hSb'_card i
        · intro hr
          have hmem : r ∈ Set.range embB := by rw [Finset.range_orderEmbOfFin]; exact hr
          obtain ⟨i, rfl⟩ := hmem
          exact ⟨i, rfl⟩
      rw [← himg, Finset.prod_image (fun i _ j _ hij => hb'.injective hij)]
    rw [h1, h2, ← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hC_sub_Sb]
  refine ⟨k, hk_pos, Cset, a', b', ha', hb', hint', ?_, hprod_a, hprod_b⟩
  intro r hr
  have hrSa : r ∈ Sa := hC_sub_Sa hr
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hrSa
  exact ⟨i, hi⟩

/-- V. A. Markov's Lemma 2.1: if `p` and `q` have weakly interlacing simple roots
and `a ≠ b` (`m ≥ 2`), then `p'` and `q'` have STRICTLY interlacing simple roots. -/
private lemma strictInterlace_derivative_of_weakInterlace
    {p q : ℝ[X]} {m : ℕ} {a b : Fin m → ℝ}
    (hm : 2 ≤ m) (hp : HasSimpleRoots p m a) (hq : HasSimpleRoots q m b)
    (hint : WeakInterlace a b) (hne : a ≠ b)
    {a' b' : Fin (m - 1) → ℝ}
    (hp' : HasSimpleRoots (derivative p) (m - 1) a')
    (hq' : HasSimpleRoots (derivative q) (m - 1) b') :
    StrictInterlace a' b' := by
  obtain ⟨a_rol, ha_rol, hsep_a⟩ := hp.derivative_exists (by omega)
  have ha_eq : a' = a_rol := hp'.roots_unique ha_rol
  subst ha_eq
  obtain ⟨k, hk, Cset, atil, btil, hatil, hbtil, hint_til, hC_in_a, hprod_a, hprod_b⟩ :=
    strip_common_weakInterlace hp.1 hq.1 hint hne
  rcases hp with ⟨hmono_a, cp, hcp, hpeq⟩
  rcases hq with ⟨hmono_b, cq, hcq, hqeq⟩
  let d : ℝ[X] := ∏ r ∈ Cset, (X - C r)
  let ptil : ℝ[X] := ∏ i : Fin k, (X - C (atil i))
  let qtil : ℝ[X] := ∏ i : Fin k, (X - C (btil i))
  have hptil : HasSimpleRoots ptil k atil := ⟨hatil, 1, zero_lt_one, by simp [ptil]⟩
  have hqtil : HasSimpleRoots qtil k btil := ⟨hbtil, 1, zero_lt_one, by simp [qtil]⟩
  have hW_til : ∀ x : ℝ, (polyWronskian ptil qtil).eval x < 0 :=
    polyWronskian_eval_neg_of_strictInterlace hk hptil hqtil hint_til
  have hW_eq : polyWronskian p q = C (cp * cq) * (d ^ 2 * polyWronskian ptil qtil) := by
    rw [hpeq, hqeq, hprod_a, hprod_b, polyWronskian_C_mul, polyWronskian_mul_left]
  have hq'_sign : ∀ i : Fin (m - 1),
      0 < (-1 : ℝ) ^ (m - (i.1 + 1)) * (derivative q).eval (a' i) := by
    intro i
    have hp_sign : 0 < (-1 : ℝ) ^ (m - (i.1 + 1)) * p.eval (a' i) := by
      have hp_orig : HasSimpleRoots p m a := ⟨hmono_a, cp, hcp, hpeq⟩
      exact hp_orig.eval_sign_between (by omega) (hsep_a i).1 (hsep_a i).2
    have hd_ne : d.eval (a' i) ≠ 0 := by
      intro hd0
      rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hd0
      obtain ⟨r, hrC, hr0⟩ := hd0
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hr0
      obtain ⟨j, rfl⟩ := hC_in_a r hrC
      have hp0 : p.eval (a' i) = 0 := by
        rw [hr0]
        exact HasSimpleRoots.eval_root ⟨hmono_a, cp, hcp, hpeq⟩ j
      rw [hp0, mul_zero] at hp_sign
      exact lt_irrefl _ hp_sign
    have hW_neg : (polyWronskian p q).eval (a' i) < 0 := by
      rw [hW_eq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_pow]
      exact mul_neg_of_pos_of_neg (mul_pos hcp hcq)
        (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hd_ne) (hW_til (a' i)))
    have hW_at : (polyWronskian p q).eval (a' i) =
        -p.eval (a' i) * (derivative q).eval (a' i) := by
      simp [polyWronskian, ha_rol.eval_root i]
    rw [hW_at] at hW_neg
    have hprod_pos : 0 < p.eval (a' i) * (derivative q).eval (a' i) := by linarith
    have hsq : ((-1 : ℝ) ^ (m - (i.1 + 1))) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    nlinarith [mul_pos hp_sign hprod_pos, hsq]
  have hmid : ∀ i : Fin (m - 2),
      ∃ r ∈ Set.Ioo (a' ⟨i.1, by omega⟩) (a' ⟨i.1 + 1, by omega⟩),
        (derivative q).eval r = 0 := by
    intro i
    have hlt : a' ⟨i.1, by omega⟩ < a' ⟨i.1 + 1, by omega⟩ :=
      ha_rol.1 (show (⟨i.1, by omega⟩ : Fin (m - 1)) < ⟨i.1 + 1, by omega⟩ by
        change i.1 < i.1 + 1; omega)
    have h1 := hq'_sign ⟨i.1, by omega⟩
    have h2 := hq'_sign ⟨i.1 + 1, by omega⟩
    have hprod : (derivative q).eval (a' ⟨i.1, by omega⟩) *
        (derivative q).eval (a' ⟨i.1 + 1, by omega⟩) < 0 := by
      have hmul := mul_pos h1 h2
      have hpow : (-1 : ℝ) ^ (m - (i.1 + 1)) * (-1 : ℝ) ^ (m - (i.1 + 1 + 1)) = -1 := by
        rw [← pow_add]
        have hev : m - (i.1 + 1) + (m - (i.1 + 1 + 1)) = 2 * (m - (i.1 + 2)) + 1 := by omega
        rw [hev, pow_succ, pow_mul]; norm_num
      have hre : (-1 : ℝ) ^ (m - (i.1 + 1)) * (derivative q).eval (a' ⟨i.1, by omega⟩) *
          ((-1 : ℝ) ^ (m - (i.1 + 1 + 1)) * (derivative q).eval (a' ⟨i.1 + 1, by omega⟩)) =
          ((-1 : ℝ) ^ (m - (i.1 + 1)) * (-1 : ℝ) ^ (m - (i.1 + 1 + 1))) *
            ((derivative q).eval (a' ⟨i.1, by omega⟩) *
              (derivative q).eval (a' ⟨i.1 + 1, by omega⟩)) := by ring
      rw [hre, hpow] at hmul
      linarith
    exact exists_root_Ioo_of_mul_neg hlt hprod
  choose rmid hrmid_Ioo hrmid_root using hmid
  obtain ⟨xtop, hxtop_gt, hxtop_pos⟩ :=
    exists_gt_eval_pos_of_leadingCoeff_pos hq'.leadingCoeff_pos (a' ⟨m - 2, by omega⟩)
  have hlast_neg : (derivative q).eval (a' ⟨m - 2, by omega⟩) < 0 := by
    have h := hq'_sign ⟨m - 2, by omega⟩
    have hsub : m - (m - 2 + 1) = 1 := by omega
    rw [hsub, pow_one] at h
    linarith
  obtain ⟨rlast, hrlast_Ioo, hrlast_root⟩ :=
    exists_root_Ioo_of_mul_neg hxtop_gt (mul_neg_of_neg_of_pos hlast_neg hxtop_pos)
  let r : Fin (m - 1) → ℝ := fun i =>
    if h : i.1 < m - 2 then rmid ⟨i.1, h⟩ else rlast
  have hr_gt : ∀ i : Fin (m - 1), a' i < r i := by
    intro i
    dsimp [r]
    split_ifs with h
    · exact (hrmid_Ioo ⟨i.1, h⟩).1
    · have him : i = ⟨m - 2, by omega⟩ := by
        apply Fin.ext; dsimp; have := i.2; omega
      rw [him]
      exact hrlast_Ioo.1
  have hr_lt : ∀ (i : ℕ) (hi : i + 1 < m - 1), r ⟨i, by omega⟩ < a' ⟨i + 1, hi⟩ := by
    intro i hi
    dsimp [r]
    have h : i < m - 2 := by omega
    simp only [h, ↓reduceDIte]
    exact (hrmid_Ioo ⟨i, h⟩).2
  have hr_mono : StrictMono r := by
    intro i j hij
    have hi1 : i.1 + 1 < m - 1 := by omega
    have h1 : r i < a' ⟨i.1 + 1, hi1⟩ := hr_lt i.1 hi1
    have h2 : a' ⟨i.1 + 1, hi1⟩ ≤ a' j :=
      ha_rol.1.monotone (show (⟨i.1 + 1, hi1⟩ : Fin (m - 1)) ≤ j by change i.1 + 1 ≤ j.1; omega)
    have h3 : a' j < r j := hr_gt j
    linarith
  have hr_root : ∀ i : Fin (m - 1), (derivative q).eval (r i) = 0 := by
    intro i
    dsimp [r]
    split_ifs with h
    · exact hrmid_root ⟨i.1, h⟩
    · exact hrlast_root
  have hr_simple : HasSimpleRoots (derivative q) (m - 1) r :=
    hasSimpleRoots_of_natDegree_eq_of_roots hr_mono hq'.natDegree_eq hq'.leadingCoeff_pos hr_root
  have hbeq : b' = r := hq'.roots_unique hr_simple
  rw [hbeq]
  exact ⟨hr_gt, hr_lt⟩

/-- Iterated version of V. A. Markov's Lemma 2.1: if `p` and `q` have weakly interlacing
simple roots with `a ≠ b`, then for every `1 ≤ k < m`, `p^(k)` and `q^(k)` have
STRICTLY interlacing simple roots. -/
private lemma strictInterlace_iterate_derivative_of_weakInterlace
    {p q : ℝ[X]} {m : ℕ} {a b : Fin m → ℝ}
    (hp : HasSimpleRoots p m a) (hq : HasSimpleRoots q m b)
    (hint : WeakInterlace a b) (hne : a ≠ b)
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m)
    {ak bk : Fin (m - k) → ℝ}
    (hpk : HasSimpleRoots (derivative^[k] p) (m - k) ak)
    (hqk : HasSimpleRoots (derivative^[k] q) (m - k) bk) :
    StrictInterlace ak bk := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      exact strictInterlace_derivative_of_weakInterlace (by omega) hp hq hint hne
        (by simpa [Function.iterate_one] using hpk) (by simpa [Function.iterate_one] using hqk)
    | succ k' =>
      obtain ⟨ap, hap⟩ := hp.iterate_derivative_exists (k' + 1) (by omega)
      obtain ⟨bp, hbp⟩ := hq.iterate_derivative_exists (k' + 1) (by omega)
      have hprev : StrictInterlace ap bp := ih (by omega) (by omega) hap hbp
      have hne_prev : ap ≠ bp := by
        intro heq
        have hlt := hprev.1 ⟨0, by omega⟩
        rw [heq] at hlt
        exact lt_irrefl _ hlt
      have hcast_p : HasSimpleRoots (derivative (derivative^[k' + 1] p)) (m - (k' + 1) - 1)
          (fun i => ak ⟨i.1, by omega⟩) := by
        rcases hpk with ⟨hmono, c, hc, heq⟩
        rw [Function.iterate_succ_apply'] at heq
        refine ⟨fun i j hij => hmono hij, c, hc, ?_⟩
        rw [heq]; rfl
      have hcast_q : HasSimpleRoots (derivative (derivative^[k' + 1] q)) (m - (k' + 1) - 1)
          (fun i => bk ⟨i.1, by omega⟩) := by
        rcases hqk with ⟨hmono, c, hc, heq⟩
        rw [Function.iterate_succ_apply'] at heq
        refine ⟨fun i j hij => hmono hij, c, hc, ?_⟩
        rw [heq]; rfl
      have hstep := strictInterlace_derivative_of_weakInterlace (by omega) hap hbp hprev.weak
        hne_prev hcast_p hcast_q
      exact ⟨fun i => hstep.1 ⟨i.1, by omega⟩, fun i hi => hstep.2 i (by omega)⟩

/-- Weakly interlacing version (allowing `a = b`): for every `1 ≤ k < m`, `p^(k)` and `q^(k)`
have weakly interlacing simple roots. -/
private lemma weakInterlace_iterate_derivative
    {p q : ℝ[X]} {m : ℕ} {a b : Fin m → ℝ}
    (hp : HasSimpleRoots p m a) (hq : HasSimpleRoots q m b)
    (hint : WeakInterlace a b)
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m)
    {ak bk : Fin (m - k) → ℝ}
    (hpk : HasSimpleRoots (derivative^[k] p) (m - k) ak)
    (hqk : HasSimpleRoots (derivative^[k] q) (m - k) bk) :
    WeakInterlace ak bk := by
  by_cases heq : a = b
  · subst heq
    rcases hp with ⟨hmono, cp, hcp, rfl⟩
    rcases hq with ⟨_, cq, hcq, rfl⟩
    have hsmul : derivative^[k] (C cq * ∏ i : Fin m, (X - C (a i))) =
        C (cq / cp) * derivative^[k] (C cp * ∏ i : Fin m, (X - C (a i))) := by
      rw [iterate_derivative_C_mul_eq cq, iterate_derivative_C_mul_eq cp, ← mul_assoc, ← map_mul,
        div_mul_cancel₀ _ hcp.ne']
    have hqk' : HasSimpleRoots (derivative^[k] (C cq * ∏ i : Fin m, (X - C (a i)))) (m - k) ak := by
      rw [hsmul]
      exact hpk.smul_pos (div_pos hcq hcp)
    have hbk : bk = ak := hqk.roots_unique hqk'
    rw [hbk]
    exact ⟨fun _ => le_rfl, fun i hi => (hpk.1 (show (⟨i, by omega⟩ : Fin (m - k)) < ⟨i + 1, hi⟩ by
      change i < i + 1; omega)).le⟩
  · exact (strictInterlace_iterate_derivative_of_weakInterlace hp hq hint heq hk1 hkm hpk hqk).weak

end Interlacing

/-! ## Section 3: Chebyshev Nodes, `ω₀`, `ω_n`, `q_j`, and Shadrin's Polynomial `Z_{n,k}` -/

section ChebyshevObjects

/-- The `n + 1` Chebyshev extrema in strictly increasing order:
`-1 = t 0 < t 1 < ... < t n = 1`. -/
private noncomputable def chebNodeAsc (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  Chebyshev.node n (n - i.1)

private lemma chebNodeAsc_strictMono (n : ℕ) : StrictMono (chebNodeAsc n) := by
  intro i j hij
  exact Chebyshev.node_lt (by omega) (show n - j.1 < n - i.1 by omega)

private lemma chebNodeAsc_zero {n : ℕ} (hn : n ≠ 0) :
    chebNodeAsc n ⟨0, Nat.zero_lt_succ n⟩ = -1 := by
  simpa [chebNodeAsc] using Chebyshev.node_eq_neg_one hn

private lemma chebNodeAsc_last (n : ℕ) :
    chebNodeAsc n ⟨n, Nat.lt_succ_self n⟩ = 1 := by
  simpa [chebNodeAsc] using (Chebyshev.node_eq_one (n := n))

private lemma chebNodeAsc_mem_Icc (n : ℕ) (i : Fin (n + 1)) :
    chebNodeAsc n i ∈ Set.Icc (-1 : ℝ) 1 :=
  Chebyshev.node_mem_Icc

private lemma eval_T_chebNodeAsc (n : ℕ) (i : Fin (n + 1)) :
    (Chebyshev.T ℝ n).eval (chebNodeAsc n i) = (-1 : ℝ) ^ (n - i.1) :=
  Chebyshev.eval_T_real_node (Finset.mem_Iic.mpr (Nat.sub_le n i.1))

/-- The `n` zeros of `T_n` in strictly increasing order. -/
private noncomputable def chebZeroAsc (n : ℕ) (i : Fin n) : ℝ :=
  Real.cos ((2 * ((n - 1 - i.1 : ℕ) : ℝ) + 1) * Real.pi / (2 * (n : ℝ)))

private lemma chebZeroAsc_strictMono (n : ℕ) : StrictMono (chebZeroAsc n) := by
  intro i j hij
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold chebZeroAsc
  refine Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
  · rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
    have hle : (2 * ((n - 1 - i.1 : ℕ) : ℝ) + 1) ≤ 2 * (n : ℝ) := by
      have : 2 * (n - 1 - i.1) + 1 ≤ 2 * n := by omega
      exact_mod_cast this
    nlinarith [Real.pi_pos]
  · refine div_lt_div_of_pos_right ?_ (by positivity)
    have hlt : (2 * ((n - 1 - j.1 : ℕ) : ℝ) + 1) < (2 * ((n - 1 - i.1 : ℕ) : ℝ) + 1) := by
      have : 2 * (n - 1 - j.1) + 1 < 2 * (n - 1 - i.1) + 1 := by omega
      exact_mod_cast this
    exact mul_lt_mul_of_pos_right hlt Real.pi_pos

private lemma chebNodeAsc_lt_chebZeroAsc (n : ℕ) (i : Fin n) :
    chebNodeAsc n ⟨i.1, by omega⟩ < chebZeroAsc n i := by
  have hi := i.2
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold chebNodeAsc Chebyshev.node chebZeroAsc
  dsimp
  refine Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
  · rw [div_le_iff₀ hn]
    have hle : ((n - i.1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n i.1
    nlinarith [Real.pi_pos]
  · rw [div_lt_div_iff₀ (by positivity) hn]
    have hlt : 2 * (n - 1 - i.1) + 1 < 2 * (n - i.1) := by omega
    have hlt' : (2 * ((n - 1 - i.1 : ℕ) : ℝ) + 1) < 2 * ((n - i.1 : ℕ) : ℝ) := by exact_mod_cast hlt
    have hpn : (0 : ℝ) < Real.pi * (n : ℝ) := mul_pos Real.pi_pos hn
    nlinarith

private lemma chebZeroAsc_lt_chebNodeAsc (n : ℕ) (i : Fin n) :
    chebZeroAsc n i < chebNodeAsc n ⟨i.1 + 1, by omega⟩ := by
  have hi := i.2
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold chebNodeAsc Chebyshev.node chebZeroAsc
  dsimp
  refine Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
  · rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
    have hle : 2 * (n - 1 - i.1) + 1 ≤ 2 * n := by omega
    have hle' : (2 * ((n - 1 - i.1 : ℕ) : ℝ) + 1) ≤ 2 * (n : ℝ) := by exact_mod_cast hle
    nlinarith [Real.pi_pos]
  · rw [div_lt_div_iff₀ hn (by positivity)]
    have hlt : 2 * (n - (i.1 + 1)) < 2 * (n - 1 - i.1) + 1 := by omega
    have hlt' : 2 * ((n - (i.1 + 1) : ℕ) : ℝ) < (2 * ((n - 1 - i.1 : ℕ) : ℝ) + 1) := by
      exact_mod_cast hlt
    have hpn : (0 : ℝ) < Real.pi * (n : ℝ) := mul_pos Real.pi_pos hn
    nlinarith

private lemma chebT_hasSimpleRoots {n : ℕ} (hn : 1 ≤ n) :
    HasSimpleRoots (Chebyshev.T ℝ n) n (chebZeroAsc n) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine hasSimpleRoots_of_natDegree_eq_of_roots (chebZeroAsc_strictMono n) ?_ ?_ ?_
  · exact Chebyshev.natDegree_T ℝ n
  · rw [Chebyshev.leadingCoeff_T ℝ n]
    positivity
  · intro i
    unfold chebZeroAsc
    rw [Chebyshev.T_real_cos, Real.cos_eq_zero_iff]
    refine ⟨(n - 1 - i.1 : ℕ), ?_⟩
    push_cast
    field_simp [hn0]

/-- `ω₀(X) = (X + 1) * T_n'(X)` and `ω_n(X) = (X - 1) * T_n'(X)`. -/
private noncomputable def chebOmega0 (n : ℕ) : ℝ[X] :=
  (X + 1) * derivative (Chebyshev.T ℝ n)

private noncomputable def chebOmegaN (n : ℕ) : ℝ[X] :=
  (X - 1) * derivative (Chebyshev.T ℝ n)

private lemma eval_derivative_T_chebNodeAsc_interior {n : ℕ} {i : ℕ} (hi1 : 1 ≤ i) (hin : i < n) :
    (derivative (Chebyshev.T ℝ n)).eval (chebNodeAsc n ⟨i, by omega⟩) = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hU : derivative (Chebyshev.T ℝ n) = (n : ℝ[X]) * Chebyshev.U ℝ ((n - 1 : ℕ) : ℤ) := by
    have h := Chebyshev.T_derivative_eq_U (R := ℝ) (n : ℤ)
    have hsub : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by omega
    simpa [hsub] using h
  rw [hU, Polynomial.eval_mul, Polynomial.eval_natCast]
  suffices h0 : (Chebyshev.U ℝ ((n - 1 : ℕ) : ℤ)).eval (chebNodeAsc n ⟨i, by omega⟩) = 0 by
    rw [h0, mul_zero]
  let θ : ℝ := ((n - i : ℕ) : ℝ) * Real.pi / (n : ℝ)
  have hθ_pos : 0 < θ := by
    dsimp [θ]
    have hni : (0 : ℝ) < ((n - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hθ_lt : θ < Real.pi := by
    dsimp [θ]
    have hni : ((n - i : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (show n - i < n by omega)
    have hnp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_lt_iff₀ hnp]
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  have hprod : (Chebyshev.U ℝ ((n - 1 : ℕ) : ℤ)).eval (Real.cos θ) * Real.sin θ = 0 := by
    rw [Chebyshev.U_real_cos]
    have harg : ((((n - 1 : ℕ) : ℤ) + 1 : ℝ)) * θ = ((n - i : ℕ) : ℝ) * Real.pi := by
      have h1 : (((n - 1 : ℕ) : ℤ) + 1 : ℝ) = (n : ℝ) := by
        push_cast; norm_cast; omega
      rw [h1]
      dsimp [θ]
      field_simp [hn0]
    rw [harg, Real.sin_nat_mul_pi]
  exact (mul_eq_zero.mp hprod).resolve_right hsin_pos.ne'

private lemma chebOmega0_hasSimpleRoots {n : ℕ} (hn : 1 ≤ n) :
    HasSimpleRoots (chebOmega0 n) n (fun i : Fin n => chebNodeAsc n ⟨i.1, by omega⟩) := by
  have hTdeg : (Chebyshev.T ℝ n).natDegree = n := Chebyshev.natDegree_T ℝ n
  have hTlc : 0 < (Chebyshev.T ℝ n).leadingCoeff := by
    rw [Chebyshev.leadingCoeff_T ℝ n]; positivity
  have hTd_deg : (derivative (Chebyshev.T ℝ n)).natDegree = n - 1 := by
    rw [Polynomial.natDegree_derivative, hTdeg]
  have hTd_lc : 0 < (derivative (Chebyshev.T ℝ n)).leadingCoeff :=
    leadingCoeff_derivative_pos_of_pos (by omega) hTlc
  have hTd_ne : derivative (Chebyshev.T ℝ n) ≠ 0 := by
    intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hTd_lc; exact lt_irrefl _ hTd_lc
  have hX1_mon : (X + 1 : ℝ[X]).Monic := Polynomial.monic_X_add_C 1
  have hX1_deg : (X + 1 : ℝ[X]).natDegree = 1 := Polynomial.natDegree_X_add_C 1
  refine hasSimpleRoots_of_natDegree_eq_of_roots ?_ ?_ ?_ ?_
  · intro i j hij
    exact chebNodeAsc_strictMono n (show (⟨i.1, by omega⟩ : Fin (n + 1)) < ⟨j.1, by omega⟩ by
      change i.1 < j.1; exact hij)
  · unfold chebOmega0
    rw [Polynomial.natDegree_mul hX1_mon.ne_zero hTd_ne, hX1_deg, hTd_deg]
    omega
  · unfold chebOmega0
    rw [Polynomial.leadingCoeff_mul, hX1_mon.leadingCoeff, one_mul]
    exact hTd_lc
  · intro i
    unfold chebOmega0
    rw [Polynomial.eval_mul]
    by_cases hi0 : i.1 = 0
    · have hnode : chebNodeAsc n ⟨i.1, by omega⟩ = -1 := by
        have : (⟨i.1, by omega⟩ : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hi0
        rw [this, chebNodeAsc_zero (by omega)]
      rw [hnode]; simp
    · rw [eval_derivative_T_chebNodeAsc_interior (by omega) i.2, mul_zero]

private lemma chebOmegaN_hasSimpleRoots {n : ℕ} (hn : 1 ≤ n) :
    HasSimpleRoots (chebOmegaN n) n (fun i : Fin n => chebNodeAsc n ⟨i.1 + 1, by omega⟩) := by
  have hTdeg : (Chebyshev.T ℝ n).natDegree = n := Chebyshev.natDegree_T ℝ n
  have hTlc : 0 < (Chebyshev.T ℝ n).leadingCoeff := by
    rw [Chebyshev.leadingCoeff_T ℝ n]; positivity
  have hTd_deg : (derivative (Chebyshev.T ℝ n)).natDegree = n - 1 := by
    rw [Polynomial.natDegree_derivative, hTdeg]
  have hTd_lc : 0 < (derivative (Chebyshev.T ℝ n)).leadingCoeff :=
    leadingCoeff_derivative_pos_of_pos (by omega) hTlc
  have hTd_ne : derivative (Chebyshev.T ℝ n) ≠ 0 := by
    intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hTd_lc; exact lt_irrefl _ hTd_lc
  have hX1_mon : (X - 1 : ℝ[X]).Monic := Polynomial.monic_X_sub_C 1
  have hX1_deg : (X - 1 : ℝ[X]).natDegree = 1 := Polynomial.natDegree_X_sub_C 1
  refine hasSimpleRoots_of_natDegree_eq_of_roots ?_ ?_ ?_ ?_
  · intro i j hij
    exact chebNodeAsc_strictMono n (show (⟨i.1 + 1, by omega⟩ : Fin (n + 1)) < ⟨j.1 + 1, by omega⟩ by
      change i.1 + 1 < j.1 + 1; exact Nat.add_lt_add_right hij 1)
  · unfold chebOmegaN
    rw [Polynomial.natDegree_mul hX1_mon.ne_zero hTd_ne, hX1_deg, hTd_deg]
    omega
  · unfold chebOmegaN
    rw [Polynomial.leadingCoeff_mul, hX1_mon.leadingCoeff, one_mul]
    exact hTd_lc
  · intro i
    unfold chebOmegaN
    rw [Polynomial.eval_mul]
    by_cases hin : i.1 + 1 = n
    · have hnode : chebNodeAsc n ⟨i.1 + 1, by omega⟩ = 1 := by
        have : (⟨i.1 + 1, by omega⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hin
        rw [this, chebNodeAsc_last]
      rw [hnode]; simp
    · rw [eval_derivative_T_chebNodeAsc_interior (by omega) (by omega), mul_zero]

/-- Monic nodal polynomial omitting the `j`-th Chebyshev node. -/
private noncomputable def chebNodeOmit (n : ℕ) (j : Fin (n + 1)) (i : Fin n) : ℝ :=
  chebNodeAsc n (j.succAbove i)

private noncomputable def chebNodalOmit (n : ℕ) (j : Fin (n + 1)) : ℝ[X] :=
  ∏ i : Fin n, (X - C (chebNodeOmit n j i))

private lemma chebNodalOmit_hasSimpleRoots (n : ℕ) (j : Fin (n + 1)) :
    HasSimpleRoots (chebNodalOmit n j) n (chebNodeOmit n j) :=
  ⟨(chebNodeAsc_strictMono n).comp (Fin.strictMono_succAbove j), 1, zero_lt_one,
    by simp [chebNodalOmit]⟩

private lemma chebNodalOmit_eq_prod_erase (n : ℕ) (j : Fin (n + 1)) :
    chebNodalOmit n j = ∏ i ∈ Finset.univ.erase j, (X - C (chebNodeAsc n i)) := by
  unfold chebNodalOmit chebNodeOmit
  refine Finset.prod_bij (fun i _ => j.succAbove i) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne j i, Finset.mem_univ _⟩
  · intro i₁ _ i₂ _ h
    exact Fin.succAbove_right_injective h
  · intro k hk
    have hne : k ≠ j := (Finset.mem_erase.mp hk).1
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hne
    exact ⟨i, Finset.mem_univ i, rfl⟩
  · intro _ _; rfl

private lemma weakInterlace_omega0_omit (n : ℕ) (j : Fin (n + 1)) :
    WeakInterlace (fun i : Fin n => chebNodeAsc n ⟨i.1, by omega⟩) (chebNodeOmit n j) := by
  constructor
  · intro i
    apply (chebNodeAsc_strictMono n).monotone
    change i.1 ≤ (j.succAbove i).1
    unfold Fin.succAbove
    split_ifs <;> simp
  · intro i hi
    apply (chebNodeAsc_strictMono n).monotone
    change (j.succAbove ⟨i, by omega⟩).1 ≤ i + 1
    unfold Fin.succAbove
    split_ifs <;> simp

private lemma weakInterlace_omit_omegaN (n : ℕ) (j : Fin (n + 1)) :
    WeakInterlace (chebNodeOmit n j) (fun i : Fin n => chebNodeAsc n ⟨i.1 + 1, by omega⟩) := by
  constructor
  · intro i
    apply (chebNodeAsc_strictMono n).monotone
    change (j.succAbove i).1 ≤ i.1 + 1
    unfold Fin.succAbove
    split_ifs <;> simp
  · intro i hi
    apply (chebNodeAsc_strictMono n).monotone
    change i + 1 ≤ (j.succAbove ⟨i + 1, hi⟩).1
    unfold Fin.succAbove
    split_ifs <;> simp

/-- Iterated Leibniz rule for multiplication by `(X + C b)`. -/
private lemma iterate_derivative_X_add_C_mul (b : ℝ) (p : ℝ[X]) (k : ℕ) :
    derivative^[k + 1] ((X + C b) * p) =
      (X + C b) * derivative^[k + 1] p + C ((k + 1 : ℕ) : ℝ) * derivative^[k] p := by
  induction k with
  | zero =>
    simp only [Nat.zero_add, Function.iterate_one, Function.iterate_zero_apply,
      Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_X,
      Polynomial.derivative_C, add_zero, one_mul, Nat.cast_one, map_one]
    ring
  | succ k ih =>
    have h1 : derivative^[k + 1 + 1] ((X + C b) * p) =
        derivative (derivative^[k + 1] ((X + C b) * p)) :=
      Function.iterate_succ_apply' derivative (k + 1) ((X + C b) * p)
    have h2 : derivative (derivative^[k + 1] p) = derivative^[k + 1 + 1] p :=
      (Function.iterate_succ_apply' derivative (k + 1) p).symm
    have h3 : derivative (derivative^[k] p) = derivative^[k + 1] p :=
      (Function.iterate_succ_apply' derivative k p).symm
    have hC : C ((k + 1 + 1 : ℕ) : ℝ) = C ((k + 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_one, map_add, map_one]
    rw [h1, ih, Polynomial.derivative_add, Polynomial.derivative_mul,
      Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C, add_zero,
      one_mul, Polynomial.derivative_C_mul, h2, h3, hC]
    ring

private lemma iterate_derivative_chebOmega0 {n k : ℕ} (hk : 1 ≤ k) :
    derivative^[k] (chebOmega0 n) =
      (X + 1) * derivative^[k + 1] (Chebyshev.T ℝ n) +
        C (k : ℝ) * derivative^[k] (Chebyshev.T ℝ n) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have h := iterate_derivative_X_add_C_mul 1 (derivative (Chebyshev.T ℝ n)) k'
  have h1 : derivative^[k' + 1] (derivative (Chebyshev.T ℝ n)) =
      derivative^[k' + 2] (Chebyshev.T ℝ n) := by
    rw [← Function.iterate_succ_apply]
  have h2 : derivative^[k'] (derivative (Chebyshev.T ℝ n)) =
      derivative^[k' + 1] (Chebyshev.T ℝ n) := by
    rw [← Function.iterate_succ_apply]
  have hX1 : (X + C (1 : ℝ)) = X + 1 := by simp
  rw [chebOmega0, ← hX1, h, hX1, h1, h2]

private lemma iterate_derivative_chebOmegaN {n k : ℕ} (hk : 1 ≤ k) :
    derivative^[k] (chebOmegaN n) =
      (X - 1) * derivative^[k + 1] (Chebyshev.T ℝ n) +
        C (k : ℝ) * derivative^[k] (Chebyshev.T ℝ n) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have h := iterate_derivative_X_add_C_mul (-1) (derivative (Chebyshev.T ℝ n)) k'
  have h1 : derivative^[k' + 1] (derivative (Chebyshev.T ℝ n)) =
      derivative^[k' + 2] (Chebyshev.T ℝ n) := by
    rw [← Function.iterate_succ_apply]
  have h2 : derivative^[k'] (derivative (Chebyshev.T ℝ n)) =
      derivative^[k' + 1] (Chebyshev.T ℝ n) := by
    rw [← Function.iterate_succ_apply]
  have hXsub : (X + C (-1 : ℝ)) = X - 1 := by simp [sub_eq_add_neg]
  rw [chebOmegaN, ← hXsub, h, hXsub, h1, h2]

/-- Shadrin's (1992) Zolotarev-set majorant polynomial:
`Z_{n,k}(X) = ((X^2 - 1) / k) * T_n^(k+1)(X) + X * T_n^(k)(X)`. -/
private noncomputable def shadrinZ (n k : ℕ) : ℝ[X] :=
  C ((k : ℝ)⁻¹) * ((X ^ 2 - 1) * derivative^[k + 1] (Chebyshev.T ℝ n)) +
    X * derivative^[k] (Chebyshev.T ℝ n)

private lemma shadrinZ_sub_T {n k : ℕ} (hk : 1 ≤ k) :
    shadrinZ n k - derivative^[k] (Chebyshev.T ℝ n) =
      C ((k : ℝ)⁻¹) * (X - 1) * derivative^[k] (chebOmega0 n) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [iterate_derivative_chebOmega0 hk, shadrinZ]
  have hcancel : C ((k : ℝ)⁻¹) * C (k : ℝ) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hk0, map_one]
  calc
    C ((k : ℝ)⁻¹) * ((X ^ 2 - 1) * derivative^[k + 1] (Chebyshev.T ℝ n)) +
        X * derivative^[k] (Chebyshev.T ℝ n) - derivative^[k] (Chebyshev.T ℝ n)
      = C ((k : ℝ)⁻¹) * ((X - 1) * ((X + 1) * derivative^[k + 1] (Chebyshev.T ℝ n))) +
        (C ((k : ℝ)⁻¹) * C (k : ℝ)) * ((X - 1) * derivative^[k] (Chebyshev.T ℝ n)) := by
          rw [hcancel]; ring
    _ = C ((k : ℝ)⁻¹) * (X - 1) *
        ((X + 1) * derivative^[k + 1] (Chebyshev.T ℝ n) +
          C (k : ℝ) * derivative^[k] (Chebyshev.T ℝ n)) := by ring

private lemma shadrinZ_add_T {n k : ℕ} (hk : 1 ≤ k) :
    shadrinZ n k + derivative^[k] (Chebyshev.T ℝ n) =
      C ((k : ℝ)⁻¹) * (X + 1) * derivative^[k] (chebOmegaN n) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [iterate_derivative_chebOmegaN hk, shadrinZ]
  have hcancel : C ((k : ℝ)⁻¹) * C (k : ℝ) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hk0, map_one]
  calc
    C ((k : ℝ)⁻¹) * ((X ^ 2 - 1) * derivative^[k + 1] (Chebyshev.T ℝ n)) +
        X * derivative^[k] (Chebyshev.T ℝ n) + derivative^[k] (Chebyshev.T ℝ n)
      = C ((k : ℝ)⁻¹) * ((X + 1) * ((X - 1) * derivative^[k + 1] (Chebyshev.T ℝ n))) +
        (C ((k : ℝ)⁻¹) * C (k : ℝ)) * ((X + 1) * derivative^[k] (Chebyshev.T ℝ n)) := by
          rw [hcancel]; ring
    _ = C ((k : ℝ)⁻¹) * (X + 1) *
        ((X - 1) * derivative^[k + 1] (Chebyshev.T ℝ n) +
          C (k : ℝ) * derivative^[k] (Chebyshev.T ℝ n)) := by ring

private lemma natDegree_shadrinZ {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    (shadrinZ n k).natDegree = n - k + 1 := by
  have hT := chebT_hasSimpleRoots (n := n) (by omega)
  obtain ⟨γ, hγ⟩ := hT.iterate_derivative_exists k (by omega)
  have hOm0 := chebOmega0_hasSimpleRoots (n := n) (by omega)
  obtain ⟨α, hα⟩ := hOm0.iterate_derivative_exists k (by omega)
  have hZ : shadrinZ n k =
      derivative^[k] (Chebyshev.T ℝ n) +
        C ((k : ℝ)⁻¹) * (X - 1) * derivative^[k] (chebOmega0 n) := by
    have h := shadrinZ_sub_T (n := n) hk1
    linear_combination h
  have hdeg1 : (derivative^[k] (Chebyshev.T ℝ n)).natDegree = n - k := hγ.natDegree_eq
  have hdeg2 : (C ((k : ℝ)⁻¹) * (X - 1) * derivative^[k] (chebOmega0 n)).natDegree = n - k + 1 := by
    have hk_ne : ((k : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    have hX1_ne : (X - 1 : ℝ[X]) ≠ 0 := (Polynomial.monic_X_sub_C 1).ne_zero
    have hX1_deg : (X - 1 : ℝ[X]).natDegree = 1 := by
      simpa using Polynomial.natDegree_X_sub_C (1 : ℝ)
    rw [mul_assoc, Polynomial.natDegree_C_mul hk_ne, Polynomial.natDegree_mul hX1_ne hα.ne_zero,
      hX1_deg, hα.natDegree_eq]
    omega
  rw [hZ, Polynomial.natDegree_add_eq_right_of_natDegree_lt (by omega), hdeg2]

end ChebyshevObjects

/-! ## Section 4: Shadrin's Pointwise Bound on `[-1, 1]` -/

section ShadrinPointwise

/-- Sign of the Lagrange denominator `∏_{i ≠ j} (t_j - t_i)` for ascending Chebyshev nodes:
`(-1)^(n - j) * ∏_{i ≠ j} (t_j - t_i) > 0`. -/
private lemma chebNodeAsc_denom_sign (n : ℕ) (j : Fin (n + 1)) :
    0 < (-1 : ℝ) ^ (n - j.1) *
      ∏ i ∈ Finset.univ.erase j, (chebNodeAsc n j - chebNodeAsc n i) := by
  have hcard : ((Finset.univ.erase j).filter (fun i : Fin (n + 1) => j < i)).card = n - j.1 := by
    have hbij : (Finset.univ.erase j).filter (fun i : Fin (n + 1) => j < i) =
        (Finset.Ioo j.1 (n + 1)).attach.image (fun x => ⟨x.1, (Finset.mem_Ioo.mp x.2).2⟩) := by
      ext ⟨i, hi⟩
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image,
        Finset.mem_attach, Fin.mk.injEq, Subtype.exists, Finset.mem_Ioo, Fin.lt_def]
      constructor
      · rintro ⟨_, hjlt⟩; exact ⟨i, ⟨hjlt, hi⟩, trivial, rfl⟩
      · rintro ⟨r, ⟨hjr, _⟩, _, rfl⟩; exact ⟨Fin.ne_of_gt hjr, hjr⟩
    rw [hbij, Finset.card_image_of_injective]
    · rw [Finset.card_attach, Nat.card_Ioo]; omega
    · intro x y hxy; exact Subtype.ext (congrArg Fin.val hxy)
  have hsplit : ∏ i ∈ Finset.univ.erase j, (chebNodeAsc n j - chebNodeAsc n i) =
      (∏ i ∈ (Finset.univ.erase j).filter (fun i => ¬ j < i),
        (chebNodeAsc n j - chebNodeAsc n i)) *
      (∏ i ∈ (Finset.univ.erase j).filter (fun i => j < i),
        (chebNodeAsc n j - chebNodeAsc n i)) := by
    rw [mul_comm, Finset.prod_filter_mul_prod_filter_not]
  have hneg : (-1 : ℝ) ^ (n - j.1) *
      (∏ i ∈ (Finset.univ.erase j).filter (fun i => j < i),
        (chebNodeAsc n j - chebNodeAsc n i)) =
      ∏ i ∈ (Finset.univ.erase j).filter (fun i => j < i),
        (chebNodeAsc n i - chebNodeAsc n j) := by
    rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => by ring
  have hpos1 : 0 < ∏ i ∈ (Finset.univ.erase j).filter (fun i => ¬ j < i),
      (chebNodeAsc n j - chebNodeAsc n i) := by
    refine Finset.prod_pos fun i hi => ?_
    have hne : i ≠ j := (Finset.mem_erase.mp (Finset.mem_filter.mp hi).1).1
    have hnotlt : ¬ j < i := (Finset.mem_filter.mp hi).2
    have hlt : i < j := lt_of_le_of_ne (not_lt.mp hnotlt) hne
    linarith [chebNodeAsc_strictMono n hlt]
  have hpos2 : 0 < ∏ i ∈ (Finset.univ.erase j).filter (fun i => j < i),
      (chebNodeAsc n i - chebNodeAsc n j) := by
    refine Finset.prod_pos fun i hi => ?_
    linarith [chebNodeAsc_strictMono n (Finset.mem_filter.mp hi).2]
  have hre : (-1 : ℝ) ^ (n - j.1) *
      ∏ i ∈ Finset.univ.erase j, (chebNodeAsc n j - chebNodeAsc n i) =
      (∏ i ∈ (Finset.univ.erase j).filter (fun i => ¬ j < i),
        (chebNodeAsc n j - chebNodeAsc n i)) *
      ((-1 : ℝ) ^ (n - j.1) *
        ∏ i ∈ (Finset.univ.erase j).filter (fun i => j < i),
          (chebNodeAsc n j - chebNodeAsc n i)) := by
    rw [hsplit]; ring
  rw [hre, hneg]
  exact mul_pos hpos1 hpos2

/-- Lagrange basis polynomial at ascending Chebyshev nodes expressed via `chebNodalOmit`. -/
private lemma lagrange_basis_chebNodeAsc_eq (n : ℕ) (j : Fin (n + 1)) :
    Lagrange.basis Finset.univ (chebNodeAsc n) j =
      C ((∏ i ∈ Finset.univ.erase j, (chebNodeAsc n j - chebNodeAsc n i))⁻¹) *
        chebNodalOmit n j := by
  rw [chebNodalOmit_eq_prod_erase, Lagrange.basis]
  simp only [Lagrange.basisDivisor, Finset.prod_mul_distrib, ← map_prod, Finset.prod_inv_distrib]

/-- Iterated derivative of any polynomial of degree `≤ n` via Lagrange interpolation at
`chebNodeAsc n`. -/
private lemma iterate_derivative_eval_lagrange_chebNodeAsc
    {P : ℝ[X]} {n : ℕ} (hdeg : P.natDegree ≤ n) (k : ℕ) (x : ℝ) :
    (derivative^[k] P).eval x =
      ∑ j : Fin (n + 1),
        P.eval (chebNodeAsc n j) *
          (derivative^[k] (Lagrange.basis Finset.univ (chebNodeAsc n) j)).eval x := by
  have hPdeg : P.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hdeg)
  have hinterp : P = ∑ j : Fin (n + 1),
      C (P.eval (chebNodeAsc n j)) * Lagrange.basis Finset.univ (chebNodeAsc n) j := by
    have h := Lagrange.eq_interpolate (f := P) (s := Finset.univ) (v := chebNodeAsc n)
      ((chebNodeAsc_strictMono n).injective.injOn) hPdeg
    simpa [Lagrange.interpolate_apply] using h
  have hder : derivative^[k] P =
      ∑ j : Fin (n + 1),
        C (P.eval (chebNodeAsc n j)) *
          derivative^[k] (Lagrange.basis Finset.univ (chebNodeAsc n) j) := by
    conv_lhs => rw [hinterp]
    rw [Polynomial.iterate_derivative_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact iterate_derivative_C_mul_eq _ _ k
  rw [hder, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Polynomial.eval_mul, Polynomial.eval_C]

/-- Shadrin's (1992) pointwise bound (Theorem 1.3 for `Q = T_n`):
if `1 ≤ k < n`, `P.natDegree ≤ n`, and `|P(node n j)| ≤ 1` at all `n + 1` Chebyshev extrema,
then for EVERY `x ∈ [-1, 1]`,
`|P^(k)(x)| ≤ max |T_n^(k)(x)| |Z_{n,k}(x)|`. -/
private theorem shadrin_pointwise_bound
    {P : ℝ[X]} {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (hdeg : P.natDegree ≤ n)
    (hbound : ∀ j : Fin (n + 1), |P.eval (chebNodeAsc n j)| ≤ 1) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |(derivative^[k] P).eval x| ≤
        max |(derivative^[k] (Chebyshev.T ℝ n)).eval x| |(shadrinZ n k).eval x| := by
  have hn1 : 1 ≤ n := by omega
  have hOm0 := chebOmega0_hasSimpleRoots hn1
  have hOmN := chebOmegaN_hasSimpleRoots hn1
  have hT := chebT_hasSimpleRoots hn1
  obtain ⟨α, hα⟩ := hOm0.iterate_derivative_exists k (by omega)
  obtain ⟨β, hβ⟩ := hOmN.iterate_derivative_exists k (by omega)
  obtain ⟨γ, hγ⟩ := hT.iterate_derivative_exists k (by omega)
  -- Interlacing: α ≺ γ ≺ β and α ≺ β strictly!
  have hint_Om0_T : WeakInterlace (fun i : Fin n => chebNodeAsc n ⟨i.1, by omega⟩) (chebZeroAsc n) :=
    ⟨fun i => (chebNodeAsc_lt_chebZeroAsc n i).le,
      fun i hi => (chebZeroAsc_lt_chebNodeAsc n ⟨i, by omega⟩).le⟩
  have hne_Om0_T : (fun i : Fin n => chebNodeAsc n ⟨i.1, by omega⟩) ≠ chebZeroAsc n := by
    intro heq
    have h := chebNodeAsc_lt_chebZeroAsc n ⟨0, by omega⟩
    have h0 := congrFun heq ⟨0, by omega⟩
    linarith
  have hint_T_OmN : WeakInterlace (chebZeroAsc n) (fun i : Fin n => chebNodeAsc n ⟨i.1 + 1, by omega⟩) :=
    ⟨fun i => (chebZeroAsc_lt_chebNodeAsc n i).le,
      fun i hi => (chebNodeAsc_lt_chebZeroAsc n ⟨i + 1, hi⟩).le⟩
  have hne_T_OmN : chebZeroAsc n ≠ (fun i : Fin n => chebNodeAsc n ⟨i.1 + 1, by omega⟩) := by
    intro heq
    have h := chebZeroAsc_lt_chebNodeAsc n ⟨0, by omega⟩
    have h0 := congrFun heq ⟨0, by omega⟩
    linarith
  have hint_Om0_OmN : WeakInterlace (fun i : Fin n => chebNodeAsc n ⟨i.1, by omega⟩)
      (fun i : Fin n => chebNodeAsc n ⟨i.1 + 1, by omega⟩) :=
    ⟨fun i => (chebNodeAsc_strictMono n (show (⟨i.1, by omega⟩ : Fin (n + 1)) < ⟨i.1 + 1, by omega⟩ by
        change i.1 < i.1 + 1; omega)).le,
      fun i hi => le_rfl⟩
  have hne_Om0_OmN : (fun i : Fin n => chebNodeAsc n ⟨i.1, by omega⟩) ≠
      (fun i : Fin n => chebNodeAsc n ⟨i.1 + 1, by omega⟩) := by
    intro heq
    have h0 := congrFun heq ⟨0, by omega⟩
    have hlt := chebNodeAsc_strictMono n (show (⟨0, by omega⟩ : Fin (n + 1)) < ⟨1, by omega⟩ by
      change 0 < 1; omega)
    linarith
  have hαγ : StrictInterlace α γ :=
    strictInterlace_iterate_derivative_of_weakInterlace hOm0 hT hint_Om0_T hne_Om0_T hk1 hkn hα hγ
  have hγβ : StrictInterlace γ β :=
    strictInterlace_iterate_derivative_of_weakInterlace hT hOmN hint_T_OmN hne_T_OmN hk1 hkn hγ hβ
  have hαβ : StrictInterlace α β :=
    strictInterlace_iterate_derivative_of_weakInterlace hOm0 hOmN hint_Om0_OmN hne_Om0_OmN hk1 hkn hα hβ
  -- All α i and β i lie strictly inside (-1, 1)
  have hα_Ioo : ∀ i : Fin (n - k), -1 < α i ∧ α i < 1 :=
    hOm0.iterate_derivative_roots_mem_Ioo (fun i => Set.mem_Icc.mp (chebNodeAsc_mem_Icc n _)) hk1 hkn hα
  have hβ_Ioo : ∀ i : Fin (n - k), -1 < β i ∧ β i < 1 :=
    hOmN.iterate_derivative_roots_mem_Ioo (fun i => Set.mem_Icc.mp (chebNodeAsc_mem_Icc n _)) hk1 hkn hβ
  -- Part A: On the Chebyshev set I_{n,k} = {x | ∀ i, x ≤ α i ∨ β i ≤ x}, |P^(k)(x)| ≤ |T_n^(k)(x)|.
  have hChebSet : ∀ x : ℝ, (∀ i : Fin (n - k), x ≤ α i ∨ β i ≤ x) →
      |(derivative^[k] P).eval x| ≤ |(derivative^[k] (Chebyshev.T ℝ n)).eval x| := by
    intro x hxI
    -- Count how many i satisfy β i ≤ x; call this r.
    -- Since α 0 < β 0 < α 1 < β 1 < ..., the indices with β i ≤ x form an initial segment {0, ..., r-1}!
    let S := Finset.univ.filter (fun i : Fin (n - k) => β i ≤ x)
    let r := S.card
    have hS_iff : ∀ i : Fin (n - k), β i ≤ x ↔ i.1 < r := by
      -- Since β is StrictMono, S is downward-closed!
      have hdown : ∀ a b : Fin (n - k), a ≤ b → b ∈ S → a ∈ S := by
        intro a b hab hb
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        exact (hβ.1.monotone hab).trans hb
      have hSeq : S = Finset.univ.filter (fun i : Fin (n - k) => i.1 < r) := by
        by_cases hSne : S.Nonempty
        · let mx := S.max' hSne
          have hS_le : ∀ i : Fin (n - k), i ∈ S ↔ i ≤ mx := by
            intro i
            constructor
            · exact fun hi => Finset.le_max' S i hi
            · exact fun hle => hdown i mx hle (Finset.max'_mem S hSne)
          have hr_eq : r = mx.1 + 1 := by
            dsimp [r]
            have hbij : S = (Finset.range (mx.1 + 1)).attach.image (fun y => ⟨y.1, by
                have := Finset.mem_range.mp y.2; omega⟩) := by
              ext ⟨i, hi⟩
              rw [hS_le]
              simp only [Finset.mem_image, Finset.mem_attach, Subtype.exists, Finset.mem_range,
                Fin.mk.injEq, Fin.le_def]
              constructor
              · intro hle; exact ⟨i, by omega, trivial, rfl⟩
              · rintro ⟨y, hy, _, rfl⟩; omega
            rw [hbij, Finset.card_image_of_injective]
            · rw [Finset.card_attach, Finset.card_range]
            · intro y₁ y₂ hy; exact Subtype.ext (congrArg Fin.val hy)
          ext i
          rw [hS_le]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, hr_eq]
          omega
        · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
          have hr0 : r = 0 := by simp [r, hS0]
          ext i
          simp [hS0, hr0]
      intro i
      have h1 : β i ≤ x ↔ i ∈ S := by simp [S]
      rw [h1, hSeq]
      simp
    -- For every j : Fin (n + 1), the signed Lagrange derivative (-1)^(n - j) * L_j^(k)(x) has sign (-1)^(n - k - r)!
    have hsign_L : ∀ j : Fin (n + 1),
        0 ≤ (-1 : ℝ) ^ (n - k - r) *
          ((Chebyshev.T ℝ n).eval (chebNodeAsc n j) *
            (derivative^[k] (Lagrange.basis Finset.univ (chebNodeAsc n) j)).eval x) := by
      intro j
      have hqj := chebNodalOmit_hasSimpleRoots n j
      obtain ⟨ζ, hζ⟩ := hqj.iterate_derivative_exists k (by omega)
      have hαζ : WeakInterlace α ζ :=
        weakInterlace_iterate_derivative hOm0 hqj (weakInterlace_omega0_omit n j) hk1 hkn hα hζ
      have hζβ : WeakInterlace ζ β :=
        weakInterlace_iterate_derivative hqj hOmN (weakInterlace_omit_omegaN n j) hk1 hkn hζ hβ
      have hq_sign : 0 ≤ (-1 : ℝ) ^ (n - k - r) * (derivative^[k] (chebNodalOmit n j)).eval x := by
        refine hζ.eval_sign_nonneg (r := r) ?_ ?_
        · intro i hir
          have hβi : β i ≤ x := (hS_iff i).mpr hir
          exact (hζβ.1 i).trans hβi
        · intro i hir
          have hnotβ : ¬ β i ≤ x := by intro h; exact absurd ((hS_iff i).mp h) (by omega)
          have hxα : x ≤ α i := (hxI i).resolve_right hnotβ
          exact hxα.trans (hαζ.1 i)
      rw [eval_T_chebNodeAsc, lagrange_basis_chebNodeAsc_eq, iterate_derivative_C_mul_eq,
        Polynomial.eval_mul, Polynomial.eval_C]
      have hden_pos := chebNodeAsc_denom_sign n j
      have hinv_pos : 0 < (-1 : ℝ) ^ (n - j.1) *
          (∏ i ∈ Finset.univ.erase j, (chebNodeAsc n j - chebNodeAsc n i))⁻¹ := by
        have h := inv_pos.mpr hden_pos
        rwa [mul_inv, ← inv_pow, inv_neg_one] at h
      have hre : (-1 : ℝ) ^ (n - k - r) *
          ((-1 : ℝ) ^ (n - j.1) *
            ((∏ i ∈ Finset.univ.erase j, (chebNodeAsc n j - chebNodeAsc n i))⁻¹ *
              (derivative^[k] (chebNodalOmit n j)).eval x)) =
          ((-1 : ℝ) ^ (n - j.1) *
            (∏ i ∈ Finset.univ.erase j, (chebNodeAsc n j - chebNodeAsc n i))⁻¹) *
          ((-1 : ℝ) ^ (n - k - r) * (derivative^[k] (chebNodalOmit n j)).eval x) := by ring
      rw [hre]
      exact mul_nonneg hinv_pos.le hq_sign
    -- Now bound |P^(k)(x)| ≤ ∑ |L_j^(k)(x)| = |T_n^(k)(x)|!
    rw [iterate_derivative_eval_lagrange_chebNodeAsc hdeg k x]
    have hTdeg_le : (Chebyshev.T ℝ n).natDegree ≤ n := by simp
    have hT_interp := iterate_derivative_eval_lagrange_chebNodeAsc hTdeg_le k x
    calc
      |∑ j : Fin (n + 1), P.eval (chebNodeAsc n j) *
          (derivative^[k] (Lagrange.basis Finset.univ (chebNodeAsc n) j)).eval x|
        ≤ ∑ j : Fin (n + 1), |P.eval (chebNodeAsc n j) *
            (derivative^[k] (Lagrange.basis Finset.univ (chebNodeAsc n) j)).eval x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin (n + 1),
            |(derivative^[k] (Lagrange.basis Finset.univ (chebNodeAsc n) j)).eval x| := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          calc
            |P.eval (chebNodeAsc n j)| *
                |(derivative^[k] (Lagrange.basis Finset.univ (chebNodeAsc n) j)).eval x|
              ≤ 1 * |(derivative^[k] (Lagrange.basis Finset.univ (chebNodeAsc n) j)).eval x| :=
                mul_le_mul_of_nonneg_right (hbound j) (abs_nonneg _)
            _ = _ := one_mul _
      _ = ∑ j : Fin (n + 1),
            (-1 : ℝ) ^ (n - k - r) *
              ((Chebyshev.T ℝ n).eval (chebNodeAsc n j) *
                (derivative^[k] (Lagrange.basis Finset.univ (chebNodeAsc n) j)).eval x) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← abs_of_nonneg (hsign_L j), abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
            one_mul, eval_T_chebNodeAsc, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      _ = (-1 : ℝ) ^ (n - k - r) * (derivative^[k] (Chebyshev.T ℝ n)).eval x := by
          rw [← Finset.mul_sum, ← hT_interp]
      _ ≤ |(derivative^[k] (Chebyshev.T ℝ n)).eval x| := by
          refine le_trans (le_abs_self _) ?_
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  -- Part B: On the Zolotarev set J_{n,k} = ⋃ i, (α i, β i), |P^(k)(x)| ≤ |Z_{n,k}(x)|.
  intro x _
  by_cases hxI : ∀ i : Fin (n - k), x ≤ α i ∨ β i ≤ x
  · exact le_trans (hChebSet x hxI) (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    push Not at hxI
    obtain ⟨i₀, hxα₀, hxβ₀⟩ := hxI
    -- Suppose for contradiction that |Z_{n,k}(x)| < |P^(k)(x)|.
    by_contra hlt
    push Not at hlt
    have hPne : (derivative^[k] P).eval x ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hlt
      linarith [abs_nonneg ((shadrinZ n k).eval x)]
    let c : ℝ := (shadrinZ n k).eval x / (derivative^[k] P).eval x
    have hc_abs : |c| < 1 := by
      dsimp [c]
      rw [abs_div]
      exact (div_lt_one (abs_pos.mpr hPne)).mpr hlt
    let R : ℝ[X] := shadrinZ n k - C c * derivative^[k] P
    have hRx : R.eval x = 0 := by
      simp [R, c, hPne]
    -- Degree of R is n - k + 1
    have hZdeg : (shadrinZ n k).natDegree = n - k + 1 := natDegree_shadrinZ hk1 hkn
    have hPk_deg : (C c * derivative^[k] P).natDegree ≤ n - k := by
      refine le_trans (Polynomial.natDegree_C_mul_le c _) ?_
      have hnat : ∀ s : ℕ, (derivative^[s] P).natDegree ≤ P.natDegree - s := by
        intro s
        induction s with
        | zero => simp
        | succ s ih =>
          rw [Function.iterate_succ_apply']
          have := Polynomial.natDegree_derivative_le (derivative^[s] P)
          omega
      have := hnat k
      omega
    have hRdeg : R.natDegree = n - k + 1 := by
      have hneg : (-(C c * derivative^[k] P)).natDegree < (shadrinZ n k).natDegree := by
        rw [Polynomial.natDegree_neg, hZdeg]; omega
      rw [show R = shadrinZ n k + -(C c * derivative^[k] P) by simp [R, sub_eq_add_neg],
        Polynomial.natDegree_add_eq_left_of_natDegree_lt hneg, hZdeg]
    have hRne : R ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hRdeg; omega
    -- Helper: at any point y ∈ I_{n,k} where Z(y) = σ * T^(k)(y) with σ ∈ {±1} and T^(k)(y) ≠ 0,
    -- R(y) has the EXACT same strict sign as Z(y)!
    have hR_same_sign : ∀ y : ℝ, (∀ i : Fin (n - k), y ≤ α i ∨ β i ≤ y) →
        |(shadrinZ n k).eval y| = |(derivative^[k] (Chebyshev.T ℝ n)).eval y| →
        (shadrinZ n k).eval y ≠ 0 →
        0 < (shadrinZ n k).eval y * R.eval y := by
      intro y hyI hZabs hZne
      have hPy : |(derivative^[k] P).eval y| ≤ |(shadrinZ n k).eval y| :=
        hZabs ▸ hChebSet y hyI
      have hcy : |c * (derivative^[k] P).eval y| < |(shadrinZ n k).eval y| := by
        rw [abs_mul]
        calc
          |c| * |(derivative^[k] P).eval y| ≤ |c| * |(shadrinZ n k).eval y| :=
            mul_le_mul_of_nonneg_left hPy (abs_nonneg c)
          _ < 1 * |(shadrinZ n k).eval y| :=
            mul_lt_mul_of_pos_right hc_abs (abs_pos.mpr hZne)
          _ = |(shadrinZ n k).eval y| := one_mul _
      have hRy : R.eval y = (shadrinZ n k).eval y - c * (derivative^[k] P).eval y := by
        simp [R]
      rw [hRy]
      have habs := abs_lt.mp hcy
      rcases lt_or_gt_of_ne hZne with hneg | hpos
      · rw [abs_of_neg hneg] at habs
        nlinarith
      · rw [abs_of_pos hpos] at habs
        nlinarith
    -- Values of Z_{n,k} at -1, 1, α i, β i:
    have hZ_alpha : ∀ i : Fin (n - k),
        (shadrinZ n k).eval (α i) = (derivative^[k] (Chebyshev.T ℝ n)).eval (α i) := by
      intro i
      have h := congrArg (fun f : ℝ[X] => f.eval (α i)) (shadrinZ_sub_T (n := n) hk1)
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, hα.eval_root i, mul_zero] at h
      linarith
    have hZ_beta : ∀ i : Fin (n - k),
        (shadrinZ n k).eval (β i) = -(derivative^[k] (Chebyshev.T ℝ n)).eval (β i) := by
      intro i
      have h := congrArg (fun f : ℝ[X] => f.eval (β i)) (shadrinZ_add_T (n := n) hk1)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, hβ.eval_root i, mul_zero] at h
      linarith
    have hZ_one : (shadrinZ n k).eval 1 = (derivative^[k] (Chebyshev.T ℝ n)).eval 1 := by
      have h := congrArg (fun f : ℝ[X] => f.eval 1) (shadrinZ_sub_T (n := n) hk1)
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
        sub_self, mul_zero, zero_mul] at h
      linarith
    have hZ_neg_one : (shadrinZ n k).eval (-1) = -(derivative^[k] (Chebyshev.T ℝ n)).eval (-1) := by
      have h := congrArg (fun f : ℝ[X] => f.eval (-1)) (shadrinZ_add_T (n := n) hk1)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
        neg_add_cancel, mul_zero, zero_mul] at h
      linarith
    -- Membership of -1, 1, α i, β i in I_{n,k}:
    have hmem_neg1 : ∀ i : Fin (n - k), (-1 : ℝ) ≤ α i ∨ β i ≤ (-1 : ℝ) :=
      fun i => Or.inl (hα_Ioo i).1.le
    have hmem_one : ∀ i : Fin (n - k), (1 : ℝ) ≤ α i ∨ β i ≤ (1 : ℝ) :=
      fun i => Or.inr (hβ_Ioo i).2.le
    have hmem_alpha : ∀ j i : Fin (n - k), α j ≤ α i ∨ β i ≤ α j := by
      intro j i
      by_cases hji : j ≤ i
      · exact Or.inl (hα.1.monotone hji)
      · have hij : i.1 + 1 ≤ j.1 := by
          have : ¬ j.1 ≤ i.1 := hji
          omega
        have hi1 : i.1 + 1 < n - k := by omega
        exact Or.inr ((hαβ.2 i.1 hi1).le.trans (hα.1.monotone (show (⟨i.1 + 1, hi1⟩ : Fin (n - k)) ≤ j by
          change i.1 + 1 ≤ j.1; omega)))
    have hmem_beta : ∀ j i : Fin (n - k), β j ≤ α i ∨ β i ≤ β j := by
      intro j i
      by_cases hij : i ≤ j
      · exact Or.inr (hβ.1.monotone hij)
      · have hji : j.1 + 1 ≤ i.1 := by
          have : ¬ i.1 ≤ j.1 := hij
          omega
        have hj1 : j.1 + 1 < n - k := by omega
        exact Or.inl ((hαβ.2 j.1 hj1).le.trans (hα.1.monotone (show (⟨j.1 + 1, hj1⟩ : Fin (n - k)) ≤ i by
          change j.1 + 1 ≤ i.1; omega)))
    -- Root 0: in (-1, α 0)
    have hroot0 : ∃ r ∈ Set.Ioo (-1 : ℝ) (α ⟨0, by omega⟩), R.eval r = 0 := by
      have hT_neg1 : 0 < (-1 : ℝ) ^ (n - k) * (derivative^[k] (Chebyshev.T ℝ n)).eval (-1) := by
        refine hγ.eval_sign_of_lt_first fun j => ?_
        have h0 := (hα_Ioo ⟨0, by omega⟩).1
        have h1 : α ⟨0, by omega⟩ ≤ α j :=
          hα.1.monotone (show (⟨0, by omega⟩ : Fin (n - k)) ≤ j by change 0 ≤ j.1; omega)
        linarith [hαγ.1 j]
      have hT_a0 : 0 < (-1 : ℝ) ^ (n - k) * (derivative^[k] (Chebyshev.T ℝ n)).eval (α ⟨0, by omega⟩) := by
        refine hγ.eval_sign_of_lt_first fun j => ?_
        have h1 : α ⟨0, by omega⟩ ≤ α j :=
          hα.1.monotone (show (⟨0, by omega⟩ : Fin (n - k)) ≤ j by change 0 ≤ j.1; omega)
        linarith [hαγ.1 j]
      have hZ_neg1_ne : (shadrinZ n k).eval (-1) ≠ 0 := by
        rw [hZ_neg_one]; intro h0; rw [neg_eq_zero] at h0; rw [h0, mul_zero] at hT_neg1; exact lt_irrefl _ hT_neg1
      have hZ_a0_ne : (shadrinZ n k).eval (α ⟨0, by omega⟩) ≠ 0 := by
        rw [hZ_alpha]; intro h0; rw [h0, mul_zero] at hT_a0; exact lt_irrefl _ hT_a0
      have hR1 := hR_same_sign (-1) hmem_neg1 (by rw [hZ_neg_one, abs_neg]) hZ_neg1_ne
      have hR2 := hR_same_sign (α ⟨0, by omega⟩) (hmem_alpha _) (by rw [hZ_alpha]) hZ_a0_ne
      have hZZ : (shadrinZ n k).eval (-1) * (shadrinZ n k).eval (α ⟨0, by omega⟩) < 0 := by
        rw [hZ_neg_one, hZ_alpha]
        have hmul := mul_pos hT_neg1 hT_a0
        have hsq : ((-1 : ℝ) ^ (n - k)) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        nlinarith [hsq]
      have hRR : R.eval (-1) * R.eval (α ⟨0, by omega⟩) < 0 := by
        have hpos := mul_pos hR1 hR2
        nlinarith [hZZ]
      exact exists_root_Ioo_of_mul_neg (hα_Ioo ⟨0, by omega⟩).1 hRR
    -- Middle roots: in (β i, α (i + 1)) for i : Fin (n - k - 1)
    have hroots_mid : ∀ i : Fin (n - k - 1),
        ∃ r ∈ Set.Ioo (β ⟨i.1, by omega⟩) (α ⟨i.1 + 1, by omega⟩), R.eval r = 0 := by
      intro i
      have hi1 : i.1 + 1 < n - k := by omega
      have hT_bi : 0 < (-1 : ℝ) ^ (n - k - (i.1 + 1)) *
          (derivative^[k] (Chebyshev.T ℝ n)).eval (β ⟨i.1, by omega⟩) :=
        hγ.eval_sign_between hi1 (hγβ.1 ⟨i.1, by omega⟩) (hγβ.2 i.1 hi1)
      have hT_ai1 : 0 < (-1 : ℝ) ^ (n - k - (i.1 + 1)) *
          (derivative^[k] (Chebyshev.T ℝ n)).eval (α ⟨i.1 + 1, hi1⟩) :=
        hγ.eval_sign_between hi1 ((hγβ.1 ⟨i.1, by omega⟩).trans (hαβ.2 i.1 hi1)) (hαγ.1 ⟨i.1 + 1, hi1⟩)
      have hZ_bi_ne : (shadrinZ n k).eval (β ⟨i.1, by omega⟩) ≠ 0 := by
        rw [hZ_beta]; intro h0; rw [neg_eq_zero] at h0; rw [h0, mul_zero] at hT_bi; exact lt_irrefl _ hT_bi
      have hZ_ai1_ne : (shadrinZ n k).eval (α ⟨i.1 + 1, hi1⟩) ≠ 0 := by
        rw [hZ_alpha]; intro h0; rw [h0, mul_zero] at hT_ai1; exact lt_irrefl _ hT_ai1
      have hR1 := hR_same_sign (β ⟨i.1, by omega⟩) (hmem_beta _) (by rw [hZ_beta, abs_neg]) hZ_bi_ne
      have hR2 := hR_same_sign (α ⟨i.1 + 1, hi1⟩) (hmem_alpha _) (by rw [hZ_alpha]) hZ_ai1_ne
      have hZZ : (shadrinZ n k).eval (β ⟨i.1, by omega⟩) *
          (shadrinZ n k).eval (α ⟨i.1 + 1, hi1⟩) < 0 := by
        rw [hZ_beta, hZ_alpha]
        have hmul := mul_pos hT_bi hT_ai1
        have hsq : ((-1 : ℝ) ^ (n - k - (i.1 + 1))) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        nlinarith [hsq]
      have hRR : R.eval (β ⟨i.1, by omega⟩) * R.eval (α ⟨i.1 + 1, hi1⟩) < 0 := by
        have hpos := mul_pos hR1 hR2
        nlinarith [hZZ]
      exact exists_root_Ioo_of_mul_neg (hαβ.2 i.1 hi1) hRR
    -- Last root: in (β (n - k - 1), 1)
    have hroot_last : ∃ r ∈ Set.Ioo (β ⟨n - k - 1, by omega⟩) (1 : ℝ), R.eval r = 0 := by
      have hT_blast : 0 < (derivative^[k] (Chebyshev.T ℝ n)).eval (β ⟨n - k - 1, by omega⟩) := by
        refine hγ.eval_pos_of_gt_last fun j => ?_
        have hle : γ j ≤ γ ⟨n - k - 1, by omega⟩ :=
          hγ.1.monotone (show j ≤ ⟨n - k - 1, by omega⟩ by change j.1 ≤ n - k - 1; omega)
        linarith [hγβ.1 ⟨n - k - 1, by omega⟩]
      have hT_one : 0 < (derivative^[k] (Chebyshev.T ℝ n)).eval 1 := by
        refine hγ.eval_pos_of_gt_last fun j => ?_
        have hle : γ j ≤ γ ⟨n - k - 1, by omega⟩ :=
          hγ.1.monotone (show j ≤ ⟨n - k - 1, by omega⟩ by change j.1 ≤ n - k - 1; omega)
        linarith [hγβ.1 ⟨n - k - 1, by omega⟩, (hβ_Ioo ⟨n - k - 1, by omega⟩).2]
      have hZ_blast_ne : (shadrinZ n k).eval (β ⟨n - k - 1, by omega⟩) ≠ 0 := by
        rw [hZ_beta]; linarith
      have hZ_one_ne : (shadrinZ n k).eval 1 ≠ 0 := by
        rw [hZ_one]; linarith
      have hR1 := hR_same_sign (β ⟨n - k - 1, by omega⟩) (hmem_beta _)
        (by rw [hZ_beta, abs_neg]) hZ_blast_ne
      have hR2 := hR_same_sign 1 hmem_one (by rw [hZ_one]) hZ_one_ne
      have hZZ : (shadrinZ n k).eval (β ⟨n - k - 1, by omega⟩) * (shadrinZ n k).eval 1 < 0 := by
        rw [hZ_beta, hZ_one]; nlinarith
      have hRR : R.eval (β ⟨n - k - 1, by omega⟩) * R.eval 1 < 0 := by
        have hpos := mul_pos hR1 hR2
        nlinarith [hZZ]
      exact exists_root_Ioo_of_mul_neg (hβ_Ioo ⟨n - k - 1, by omega⟩).2 hRR
    -- Collect all n - k + 1 roots into a strictly increasing sequence `rseq : Fin (n - k + 1) → ℝ`
    obtain ⟨r0, hr0_Ioo, hr0_eq⟩ := hroot0
    choose rmid hrmid_Ioo hrmid_eq using hroots_mid
    obtain ⟨rlast, hrlast_Ioo, hrlast_eq⟩ := hroot_last
    let rseq : Fin (n - k + 1) → ℝ := fun j =>
      if h0 : j.1 = 0 then r0
      else if hmid : j.1 < n - k then rmid ⟨j.1 - 1, by omega⟩
      else rlast
    have hrseq_root : ∀ j : Fin (n - k + 1), R.eval (rseq j) = 0 := by
      intro j
      dsimp [rseq]
      split_ifs with h0 hmid
      · exact hr0_eq
      · exact hrmid_eq ⟨j.1 - 1, by omega⟩
      · exact hrlast_eq
    -- Every rseq j lies OUTSIDE (α i₀, β i₀) (in fact ≤ α j for j ≤ i₀ and ≥ β (j-1) for j > i₀)!
    have hrseq_ne_x : ∀ j : Fin (n - k + 1), rseq j ≠ x := by
      intro j
      dsimp [rseq]
      split_ifs with h0 hmid
      · have hle : α ⟨0, by omega⟩ ≤ α i₀ :=
          hα.1.monotone (show (⟨0, by omega⟩ : Fin (n - k)) ≤ i₀ by change 0 ≤ i₀.1; omega)
        linarith [hr0_Ioo.2]
      · by_cases hji : j.1 ≤ i₀.1
        · have hle : α ⟨j.1, by omega⟩ ≤ α i₀ :=
            hα.1.monotone (show (⟨j.1, by omega⟩ : Fin (n - k)) ≤ i₀ by change j.1 ≤ i₀.1; omega)
          have hhi := (hrmid_Ioo ⟨j.1 - 1, by omega⟩).2
          have hidx : (⟨j.1 - 1 + 1, by omega⟩ : Fin (n - k)) = ⟨j.1, by omega⟩ := by
            apply Fin.ext; dsimp; omega
          rw [hidx] at hhi
          linarith
        · have hle : β i₀ ≤ β ⟨j.1 - 1, by omega⟩ :=
            hβ.1.monotone (show i₀ ≤ ⟨j.1 - 1, by omega⟩ by change i₀.1 ≤ j.1 - 1; omega)
          linarith [(hrmid_Ioo ⟨j.1 - 1, by omega⟩).1]
      · have hle : β i₀ ≤ β ⟨n - k - 1, by omega⟩ :=
          hβ.1.monotone (show i₀ ≤ ⟨n - k - 1, by omega⟩ by change i₀.1 ≤ n - k - 1; omega)
        linarith [hrlast_Ioo.1]
    -- Also rseq is strictly increasing!
    have hrseq_mono : StrictMono rseq := by
      intro j₁ j₂ hj
      have hj1_lt : j₁.1 < n - k := by omega
      have hleft : rseq j₁ < α ⟨j₁.1, hj1_lt⟩ := by
        dsimp [rseq]
        split_ifs with h0
        · have : (⟨j₁.1, hj1_lt⟩ : Fin (n - k)) = ⟨0, by omega⟩ := Fin.ext h0
          rw [this]; exact hr0_Ioo.2
        · have hhi := (hrmid_Ioo ⟨j₁.1 - 1, by omega⟩).2
          have hidx : (⟨j₁.1 - 1 + 1, by omega⟩ : Fin (n - k)) = ⟨j₁.1, hj1_lt⟩ := by
            apply Fin.ext; dsimp; omega
          rwa [hidx] at hhi
      have hright : β ⟨j₁.1, hj1_lt⟩ < rseq j₂ := by
        dsimp [rseq]
        split_ifs with h0 hmid
        · omega
        · have hle : β ⟨j₁.1, hj1_lt⟩ ≤ β ⟨j₂.1 - 1, by omega⟩ :=
            hβ.1.monotone (show (⟨j₁.1, hj1_lt⟩ : Fin (n - k)) ≤ ⟨j₂.1 - 1, by omega⟩ by
              change j₁.1 ≤ j₂.1 - 1; omega)
          linarith [(hrmid_Ioo ⟨j₂.1 - 1, by omega⟩).1]
        · have hle : β ⟨j₁.1, hj1_lt⟩ ≤ β ⟨n - k - 1, by omega⟩ :=
            hβ.1.monotone (show (⟨j₁.1, hj1_lt⟩ : Fin (n - k)) ≤ ⟨n - k - 1, by omega⟩ by
              change j₁.1 ≤ n - k - 1; omega)
          linarith [hrlast_Ioo.1]
      linarith [hαβ.1 ⟨j₁.1, hj1_lt⟩]
    let S : Finset ℝ := Finset.univ.image rseq
    have hScard : S.card = R.natDegree := by
      rw [Finset.card_image_of_injective _ hrseq_mono.injective, Finset.card_fin, hRdeg]
    have hSroots : ∀ r ∈ S, R.eval r = 0 := by
      intro r hr
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
      exact hrseq_root j
    have hx_notMem : x ∉ S := by
      intro hxS
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hxS
      exact hrseq_ne_x j hj
    exact eval_ne_zero_of_notMem_of_card_roots_eq_natDegree hRne hScard hSroots hx_notMem hRx

end ShadrinPointwise

/-! ## Section 5: Chebyshev-Expansion Bound on `shadrinZ` -/

section ShadrinZBound

/-- The Chebyshev differential operator `L(p) = (X^2 - 1) p'' + X p'`. -/
private noncomputable def chebDiffOp (p : ℝ[X]) : ℝ[X] :=
  (X ^ 2 - 1) * derivative^[2] p + X * derivative p

private lemma chebDiffOp_add (p q : ℝ[X]) :
    chebDiffOp (p + q) = chebDiffOp p + chebDiffOp q := by
  unfold chebDiffOp
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, Polynomial.derivative_add]
  ring

private lemma chebDiffOp_zero : chebDiffOp 0 = 0 := by
  simp [chebDiffOp]

private lemma chebDiffOp_nsmul (a : ℕ) (p : ℝ[X]) :
    chebDiffOp (a • p) = a • chebDiffOp p := by
  induction a with
  | zero => simp [chebDiffOp_zero]
  | succ a ih =>
    rw [succ_nsmul, succ_nsmul, chebDiffOp_add, ih]

private lemma chebDiffOp_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) :
    chebDiffOp (∑ i ∈ s, f i) = ∑ i ∈ s, chebDiffOp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chebDiffOp_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, chebDiffOp_add, ih]

private lemma chebDiffOp_T (m : ℕ) :
    chebDiffOp (Chebyshev.T ℝ m) = C ((m : ℝ) ^ 2) * Chebyshev.T ℝ m := by
  have h := Chebyshev.one_sub_X_sq_mul_derivative_derivative_T_eq_poly_in_T (R := ℝ) (m : ℤ)
  unfold chebDiffOp
  have hcast : ((m : ℤ) ^ 2 : ℝ[X]) = C ((m : ℝ) ^ 2) := by
    push_cast; simp
  rw [hcast] at h
  linear_combination -h

/-- Exact algebraic identity:
`2 * k * Z_{n,k} = L(T_n^(k-1)) + (n^2 - (k - 1)^2) * T_n^(k-1)`. -/
private lemma two_mul_k_mul_shadrinZ_eq {n k : ℕ} (hk : 1 ≤ k) :
    C (2 * (k : ℝ)) * shadrinZ n k =
      chebDiffOp (derivative^[k - 1] (Chebyshev.T ℝ n)) +
        C ((n : ℝ) ^ 2 - ((k - 1 : ℕ) : ℝ) ^ 2) * derivative^[k - 1] (Chebyshev.T ℝ n) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hode := Chebyshev.one_sub_X_sq_mul_iterate_derivative_T_eq_poly_in_T (R := ℝ) (n : ℤ) (k - 1)
  have hk1 : k - 1 + 2 = k + 1 := by omega
  have hk2 : k - 1 + 1 = k := by omega
  rw [hk1, hk2] at hode
  have hL : chebDiffOp (derivative^[k - 1] (Chebyshev.T ℝ n)) =
      (X ^ 2 - 1) * derivative^[k + 1] (Chebyshev.T ℝ n) +
        X * derivative^[k] (Chebyshev.T ℝ n) := by
    unfold chebDiffOp
    have h1 : derivative^[2] (derivative^[k - 1] (Chebyshev.T ℝ n)) =
        derivative^[k + 1] (Chebyshev.T ℝ n) := by
      rw [← Function.iterate_add_apply]
      congr 1; omega
    have h2 : derivative (derivative^[k - 1] (Chebyshev.T ℝ n)) =
        derivative^[k] (Chebyshev.T ℝ n) := by
      rw [← Function.iterate_succ_apply' derivative (k - 1)]
      have hk2' : (k - 1).succ = k := hk2
      rw [hk2']
    rw [h1, h2]
  have hLHS : C (2 * (k : ℝ)) * shadrinZ n k =
      2 * (X ^ 2 - 1) * derivative^[k + 1] (Chebyshev.T ℝ n) +
        C (2 * (k : ℝ)) * X * derivative^[k] (Chebyshev.T ℝ n) := by
    unfold shadrinZ
    have hcancel : C (2 * (k : ℝ)) * C ((k : ℝ)⁻¹) = 2 := by
      rw [← map_mul]
      have h2 : 2 * (k : ℝ) * (k : ℝ)⁻¹ = 2 := by field_simp [hk0]
      rw [h2, map_ofNat]
    calc
      C (2 * (k : ℝ)) * (C ((k : ℝ)⁻¹) * ((X ^ 2 - 1) * derivative^[k + 1] (Chebyshev.T ℝ n)) +
          X * derivative^[k] (Chebyshev.T ℝ n))
        = (C (2 * (k : ℝ)) * C ((k : ℝ)⁻¹)) * ((X ^ 2 - 1) * derivative^[k + 1] (Chebyshev.T ℝ n)) +
          C (2 * (k : ℝ)) * X * derivative^[k] (Chebyshev.T ℝ n) := by ring
      _ = _ := by rw [hcancel]; ring
  have hcast1 : (2 * ((k - 1 : ℕ) : ℝ[X]) + 1) = C (2 * (k : ℝ) - 1) := by
    have hksub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk, Nat.cast_one]
    have h1 : (2 * ((k - 1 : ℕ) : ℝ[X]) + 1) = C (2 * ((k - 1 : ℕ) : ℝ) + 1) := by
      rw [map_add, map_mul, map_ofNat, map_natCast, map_one]
    rw [h1, hksub]
    congr 1; ring
  have hcast2 : (((n : ℤ) : ℝ[X]) ^ 2 - ((k - 1 : ℕ) : ℝ[X]) ^ 2) =
      C ((n : ℝ) ^ 2 - ((k - 1 : ℕ) : ℝ) ^ 2) := by
    simp
  rw [hcast1, hcast2] at hode
  rw [hLHS, hL]
  have hCsplit : C (2 * (k : ℝ)) = C (2 * (k : ℝ) - 1) + 1 := by
    rw [show (1 : ℝ[X]) = C 1 by simp, ← map_add]
    congr 1; ring
  rw [hCsplit]
  linear_combination -hode

/-- For every `1 ≤ k ≤ n` and every `x ∈ [-1, 1]`, `|Z_{n,k}(x)| ≤ T_n^(k)(1)`.
Proved in one shot because `2 * k * Z_{n,k}` has nonnegative Chebyshev expansion! -/
private theorem abs_eval_shadrinZ_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(shadrinZ n k).eval x| ≤ (derivative^[k] (Chebyshev.T ℝ n)).eval 1 := by
  have hspan := Chebyshev.T_iterate_derivative_mem_span_T (R := ℝ) n (k - 1)
  obtain ⟨f, hfsupp, hfderiv⟩ := Submodule.mem_span_set.mp hspan
  replace hfderiv : ∑ p ∈ f.support, f p • p = derivative^[k - 1] (Chebyshev.T ℝ n) := by
    rw [← hfderiv]; rfl
  let c₀ : ℝ := (n : ℝ) ^ 2 - ((k - 1 : ℕ) : ℝ) ^ 2
  have hc₀_nonneg : 0 ≤ c₀ := by
    dsimp [c₀]
    have hle : ((k - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show k - 1 ≤ n by omega)
    nlinarith
  have hZ_sum : ∀ y : ℝ,
      2 * (k : ℝ) * (shadrinZ n k).eval y =
        ∑ p ∈ f.support, (f p : ℝ) * (chebDiffOp p + C c₀ * p).eval y := by
    intro y
    have h := congrArg (fun q : ℝ[X] => q.eval y) (two_mul_k_mul_shadrinZ_eq (n := n) hk1)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add] at h
    rw [h, ← hfderiv, chebDiffOp_sum, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [chebDiffOp_nsmul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    simp only [nsmul_eq_mul, Polynomial.eval_mul, Polynomial.eval_natCast, c₀]
    ring
  have hZ_one : (shadrinZ n k).eval 1 = (derivative^[k] (Chebyshev.T ℝ n)).eval 1 := by
    have h := congrArg (fun f : ℝ[X] => f.eval 1) (shadrinZ_sub_T (n := n) hk1)
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
      sub_self, mul_zero, zero_mul] at h
    linarith
  have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  have hbound_2k : |2 * (k : ℝ) * (shadrinZ n k).eval x| ≤ 2 * (k : ℝ) * (shadrinZ n k).eval 1 := by
    rw [hZ_sum x, hZ_sum 1]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p hp => ?_)
    obtain ⟨m, _, rfl⟩ := hfsupp hp
    rw [chebDiffOp_T m, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C, Chebyshev.T_eval_one]
    have hcoeff_nn : 0 ≤ (f (Chebyshev.T ℝ m) : ℝ) * ((m : ℝ) ^ 2 + c₀) := by positivity
    have hre_x : (f (Chebyshev.T ℝ m) : ℝ) *
        ((m : ℝ) ^ 2 * (Chebyshev.T ℝ m).eval x + c₀ * (Chebyshev.T ℝ m).eval x) =
        ((f (Chebyshev.T ℝ m) : ℝ) * ((m : ℝ) ^ 2 + c₀)) * (Chebyshev.T ℝ m).eval x := by ring
    have hre_1 : (f (Chebyshev.T ℝ m) : ℝ) * ((m : ℝ) ^ 2 * 1 + c₀ * 1) =
        ((f (Chebyshev.T ℝ m) : ℝ) * ((m : ℝ) ^ 2 + c₀)) * 1 := by ring
    rw [hre_x, hre_1, abs_mul, abs_of_nonneg hcoeff_nn]
    exact mul_le_mul_of_nonneg_left
      (Chebyshev.abs_eval_T_real_le_one m (abs_le.mpr (Set.mem_Icc.mp hx))) hcoeff_nn
  rw [abs_mul, abs_of_pos h2k_pos, hZ_one] at hbound_2k
  exact le_of_mul_le_mul_left hbound_2k h2k_pos

end ShadrinZBound

/-! ## Section 6: Main Theorems — Duffin–Schaeffer, V. A. Markov (1892), and Uniform `[0, h]` Bound -/

section MainTheorems

private lemma eq_zero_of_abs_eval_chebNodeAsc_le_zero
    {P : ℝ[X]} {n : ℕ} (hdeg : P.natDegree ≤ n)
    (hbound : ∀ j : Fin (n + 1), |P.eval (chebNodeAsc n j)| ≤ 0) :
    P = 0 := by
  refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ
    (chebNodeAsc_strictMono n).injective.injOn ?_ ?_
  · rw [Finset.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hdeg)
  · intro j _
    exact abs_nonpos_iff.mp (hbound j)

/-- **Duffin–Schaeffer (1941) refinement of V. A. Markov's 1892 inequality**:
if `P.natDegree ≤ n` and `|P(cos(jπ/n))| ≤ B` at the `n + 1` Chebyshev extrema,
then for ALL `s ≥ 1` and ALL `x ∈ [-1, 1]`,
`|(derivative^[s] P).eval x| ≤ (derivative^[s] (T_n)).eval 1 * B`. -/
theorem duffin_schaeffer_higher_interior_abs_le
    (P : Polynomial ℝ) (n s : ℕ) (B : ℝ)
    (hs : 1 ≤ s) (hdeg : P.natDegree ≤ n) (hB : 0 ≤ B)
    (hbound : ∀ j : Fin (n + 1), |P.eval (Polynomial.Chebyshev.node n j.1)| ≤ B) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |(Polynomial.derivative^[s] P).eval x| ≤
        ((Polynomial.derivative^[s] (Polynomial.Chebyshev.T ℝ n)).eval 1) * B := by
  have hbound_asc : ∀ j : Fin (n + 1), |P.eval (chebNodeAsc n j)| ≤ B := by
    intro j
    exact hbound ⟨n - j.1, by omega⟩
  rcases eq_or_lt_of_le hB with rfl | hBpos
  · have hP0 : P = 0 := eq_zero_of_abs_eval_chebNodeAsc_le_zero hdeg hbound_asc
    subst hP0
    intro x _
    simp
  -- Normalize to B = 1
  let Q : ℝ[X] := C B⁻¹ * P
  have hQdeg : Q.natDegree ≤ n := le_trans (Polynomial.natDegree_C_mul_le B⁻¹ P) hdeg
  have hQbound : ∀ j : Fin (n + 1), |Q.eval (chebNodeAsc n j)| ≤ 1 := by
    intro j
    simp only [Q, Polynomial.eval_mul, Polynomial.eval_C, abs_mul, abs_of_pos (inv_pos.mpr hBpos)]
    calc
      B⁻¹ * |P.eval (chebNodeAsc n j)| ≤ B⁻¹ * B :=
        mul_le_mul_of_nonneg_left (hbound_asc j) (inv_nonneg.mpr hB)
      _ = 1 := inv_mul_cancel₀ hBpos.ne'
  suffices hQ : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |(derivative^[s] Q).eval x| ≤ (derivative^[s] (Chebyshev.T ℝ n)).eval 1 by
    intro x hx
    have h := hQ x hx
    rw [iterate_derivative_C_mul_eq, Polynomial.eval_mul, Polynomial.eval_C, abs_mul,
      abs_of_pos (inv_pos.mpr hBpos)] at h
    have hmul := mul_le_mul_of_nonneg_right h hB
    have hcancel : B⁻¹ * |(derivative^[s] P).eval x| * B = |(derivative^[s] P).eval x| := by
      field_simp [hBpos.ne']
    linarith
  -- Case split on s vs n
  intro x hx
  have hs_pos : 1 ≤ s := hs
  by_cases hsn : n < s
  · have hQ0 : derivative^[s] Q = 0 :=
      Polynomial.iterate_derivative_eq_zero (lt_of_le_of_lt hQdeg hsn)
    have hT0 : derivative^[s] (Chebyshev.T ℝ n) = 0 :=
      Polynomial.iterate_derivative_eq_zero (by rw [Chebyshev.natDegree_T]; exact hsn)
    simp [hQ0, hT0]
  · by_cases hseq : s = n
    · subst hseq
      -- s = n ≥ 1: both Q^(n) and T_n^(n) are constants!
      have hQdeg_s : (derivative^[s] Q).natDegree = 0 := by
        have hnat : ∀ k : ℕ, (derivative^[k] Q).natDegree ≤ Q.natDegree - k := by
          intro k; induction k with
          | zero => simp
          | succ k ih =>
            rw [Function.iterate_succ_apply']
            have := Polynomial.natDegree_derivative_le (derivative^[k] Q)
            omega
        have := hnat s
        omega
      have hconst : (derivative^[s] Q).eval x = (derivative^[s] Q).eval 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hQdeg_s]
        simp
      rw [hconst]
      -- Use Lagrange formula at x = 1 (all signs match!)
      rw [iterate_derivative_eval_lagrange_chebNodeAsc hQdeg s 1]
      have hTs_deg : (Chebyshev.T ℝ s).natDegree ≤ s := by simp
      have hT_interp := iterate_derivative_eval_lagrange_chebNodeAsc hTs_deg s 1
      have hL_sign : ∀ j : Fin (s + 1),
          0 ≤ (Chebyshev.T ℝ s).eval (chebNodeAsc s j) *
            (derivative^[s] (Lagrange.basis Finset.univ (chebNodeAsc s) j)).eval 1 := by
        intro j
        rw [eval_T_chebNodeAsc, lagrange_basis_chebNodeAsc_eq, iterate_derivative_C_mul_eq,
          Polynomial.eval_mul, Polynomial.eval_C]
        have hqj_mon : (chebNodalOmit s j).Monic := monic_prod_X_sub_C_fin _
        have hqj_deg : (chebNodalOmit s j).natDegree = s := natDegree_prod_X_sub_C_fin _
        have hqj_der : (derivative^[s] (chebNodalOmit s j)).eval 1 = (s.factorial : ℝ) := by
          let q : ℝ[X] := chebNodalOmit s j
          have hq_mon : q.Monic := hqj_mon
          have hq_deg : q.natDegree = s := hqj_deg
          have hdecomp : q = ∑ i ∈ Finset.range (s + 1), C (q.coeff i) * X ^ i := by
            simp_rw [Polynomial.C_mul_X_pow_eq_monomial]
            exact Polynomial.as_sum_range' q (s + 1) (by omega)
          have hiter : derivative^[s] q = C (s.factorial : ℝ) := by
            conv_lhs => rw [hdecomp]
            rw [Polynomial.iterate_derivative_sum, Finset.sum_eq_single s]
            · rw [iterate_derivative_C_mul_eq, Polynomial.iterate_derivative_X_pow_eq_C_mul]
              have hcoeff : q.coeff s = 1 := by
                have hc := hq_mon.coeff_natDegree
                rwa [hq_deg] at hc
              simp [hcoeff, Nat.descFactorial_self]
            · intro i hi his
              have hilt : i < s := by
                have := Finset.mem_range.mp hi; omega
              rw [iterate_derivative_C_mul_eq, Polynomial.iterate_derivative_X_pow_eq_C_mul,
                Nat.descFactorial_of_lt hilt]
              simp
            · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self s)) h
          change (derivative^[s] q).eval 1 = (s.factorial : ℝ)
          rw [hiter, Polynomial.eval_C]
        rw [hqj_der]
        have hden_pos := chebNodeAsc_denom_sign s j
        have hinv_pos : 0 < (-1 : ℝ) ^ (s - j.1) *
            (∏ i ∈ Finset.univ.erase j, (chebNodeAsc s j - chebNodeAsc s i))⁻¹ := by
          have h := inv_pos.mpr hden_pos
          rwa [mul_inv, ← inv_pow, inv_neg_one] at h
        have hre : (-1 : ℝ) ^ (s - j.1) *
            ((∏ i ∈ Finset.univ.erase j, (chebNodeAsc s j - chebNodeAsc s i))⁻¹ *
              (s.factorial : ℝ)) =
            ((-1 : ℝ) ^ (s - j.1) *
              (∏ i ∈ Finset.univ.erase j, (chebNodeAsc s j - chebNodeAsc s i))⁻¹) *
            (s.factorial : ℝ) := by ring
        rw [hre]
        exact mul_nonneg hinv_pos.le (Nat.cast_nonneg _)
      calc
        |∑ j : Fin (s + 1), Q.eval (chebNodeAsc s j) *
            (derivative^[s] (Lagrange.basis Finset.univ (chebNodeAsc s) j)).eval 1|
          ≤ ∑ j : Fin (s + 1), |Q.eval (chebNodeAsc s j) *
              (derivative^[s] (Lagrange.basis Finset.univ (chebNodeAsc s) j)).eval 1| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin (s + 1),
              |(derivative^[s] (Lagrange.basis Finset.univ (chebNodeAsc s) j)).eval 1| := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            calc
              |Q.eval (chebNodeAsc s j)| *
                  |(derivative^[s] (Lagrange.basis Finset.univ (chebNodeAsc s) j)).eval 1|
                ≤ 1 * |(derivative^[s] (Lagrange.basis Finset.univ (chebNodeAsc s) j)).eval 1| :=
                  mul_le_mul_of_nonneg_right (hQbound j) (abs_nonneg _)
              _ = _ := one_mul _
        _ = ∑ j : Fin (s + 1),
              (Chebyshev.T ℝ s).eval (chebNodeAsc s j) *
                (derivative^[s] (Lagrange.basis Finset.univ (chebNodeAsc s) j)).eval 1 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← abs_of_nonneg (hL_sign j), abs_mul, eval_T_chebNodeAsc, abs_pow, abs_neg,
              abs_one, one_pow, one_mul]
        _ = (derivative^[s] (Chebyshev.T ℝ s)).eval 1 := hT_interp.symm
    · -- Main case: 1 ≤ s < n
      have hlt : s < n := by omega
      have hpt := shadrin_pointwise_bound hs_pos hlt hQdeg hQbound x hx
      have hT_le : |(derivative^[s] (Chebyshev.T ℝ n)).eval x| ≤
          (derivative^[s] (Chebyshev.T ℝ n)).eval 1 :=
        Chebyshev.abs_iterate_derivative_T_real_le n s (abs_le.mpr (Set.mem_Icc.mp hx))
      have hZ_le : |(shadrinZ n s).eval x| ≤ (derivative^[s] (Chebyshev.T ℝ n)).eval 1 :=
        abs_eval_shadrinZ_le hs_pos hlt.le hx
      exact le_trans hpt (max_le hT_le hZ_le)

/-- **V. A. Markov's 1892 sharp higher-order interior derivative inequality**:
for any real polynomial `P` of degree `≤ n` bounded by `B ≥ 0` on `[-1, 1]`,
for ALL `s : ℕ` and ALL `x ∈ [-1, 1]`,
`|(derivative^[s] P).eval x| ≤ (derivative^[s] (T_n)).eval 1 * B`. -/
theorem markov_higher_interior_abs_le
    (P : Polynomial ℝ) (n s : ℕ) (B : ℝ)
    (hdeg : P.natDegree ≤ n) (hB : 0 ≤ B)
    (hbound : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ B) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |(Polynomial.derivative^[s] P).eval x| ≤
        ((Polynomial.derivative^[s] (Polynomial.Chebyshev.T ℝ n)).eval 1) * B := by
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · intro x hx
    simpa using hbound x hx
  · exact duffin_schaeffer_higher_interior_abs_le P n s B hs_pos hdeg hB
      (fun j => hbound _ Chebyshev.node_mem_Icc)

/-- **Uniform `[0, h]` Taylor-coefficient bound for all `x ∈ [0, h]` and all `s : ℕ`**:
eliminates the `2^s` half-interval reflection loss completely, achieving `(4 / h)^s`
on the entire interval `[0, h]`. Replacing the Chebyshev product by `m^(2*s)`
introduces slack for `2 ≤ s ≤ m`. -/
theorem markov_zero_interval_sharp_factorial_bound
    (P : Polynomial ℝ) (m s : ℕ) {h M : ℝ}
    (hh : 0 < h) (hm : 1 ≤ m) (hM : 0 ≤ M)
    (hdeg : P.natDegree ≤ m)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) h, |P.eval t| ≤ M) :
    ∀ x ∈ Set.Icc (0 : ℝ) h,
      |(Polynomial.derivative^[s] P).eval x| / (s.factorial : ℝ) ≤
        M * (4 / h) ^ s * (m : ℝ) ^ (2 * s) / ((2 * s).factorial : ℝ) := by
  intro x hx
  by_cases hsm : m < s
  · have hP0 : derivative^[s] P = 0 :=
      Polynomial.iterate_derivative_eq_zero (lt_of_le_of_lt hdeg hsm)
    rw [hP0, Polynomial.eval_zero, abs_zero, zero_div]
    positivity
  · have hs : s ≤ m := not_lt.mp hsm
    let a : ℝ := h / 2
    have ha_pos : 0 < a := by dsimp [a]; positivity
    let Q : Polynomial ℝ := P.comp (C a * X + C a)
    have hQdeg : Q.natDegree ≤ m := by
      have hlin : (C a * X + C a).natDegree ≤ 1 := by
        calc
          (C a * X + C a).natDegree ≤ max (C a * X).natDegree (C a).natDegree :=
            Polynomial.natDegree_add_le _ _
          _ ≤ max ((C a).natDegree + (X : ℝ[X]).natDegree) 0 := by
            gcongr
            · exact Polynomial.natDegree_mul_le
            · simp
          _ ≤ 1 := by simp
      calc
        Q.natDegree ≤ P.natDegree * (C a * X + C a).natDegree := Polynomial.natDegree_comp_le
        _ ≤ m * 1 := Nat.mul_le_mul hdeg hlin
        _ = m := mul_one m
    have hQbound : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |Q.eval y| ≤ M := by
      intro y hy
      rcases Set.mem_Icc.mp hy with ⟨hy1, hy2⟩
      have hmem : a * y + a ∈ Set.Icc (0 : ℝ) h := by
        dsimp [a]
        constructor <;> nlinarith
      simpa [Q, Polynomial.eval_comp] using hbound (a * y + a) hmem
    let y : ℝ := (x - a) / a
    have hy_mem : y ∈ Set.Icc (-1 : ℝ) 1 := by
      rcases Set.mem_Icc.mp hx with ⟨hx0, hxh⟩
      dsimp [y, a]
      constructor
      · rw [le_div_iff₀ (by positivity : (0 : ℝ) < h / 2)]; linarith
      · rw [div_le_iff₀ (by positivity : (0 : ℝ) < h / 2)]; linarith
    have hQ_y := markov_higher_interior_abs_le Q m s M hQdeg hM hQbound y hy_mem
    have hay : a * y + a = x := by
      dsimp [y]
      field_simp [ha_pos.ne']
      ring
    have hEval : (derivative^[s] Q).eval y = a ^ s * (derivative^[s] P).eval x := by
      have h1 := iterate_derivative_affine_eval P a a y s
      simpa [Q, hay] using h1
    rw [hEval, abs_mul, abs_of_nonneg (pow_nonneg ha_pos.le s),
      chebyshev_iterate_derivative_eval_one_eq] at hQ_y
    have h_inv_a : a⁻¹ = 2 / h := by
      dsimp [a]
      field_simp [hh.ne']
    have hPs :
        |(derivative^[s] P).eval x| ≤
          M * ((2 / h) ^ s *
            ((∏ j ∈ Finset.range s, ((m : ℝ) ^ 2 - (j : ℝ) ^ 2)) / markovOddDenom s)) := by
      have ha_pow_pos : 0 < a ^ s := pow_pos ha_pos s
      have hdiv := (le_div_iff₀' ha_pow_pos).mpr hQ_y
      rw [div_eq_mul_inv, ← inv_pow, h_inv_a] at hdiv
      simpa [mul_comm, mul_left_comm, mul_assoc] using hdiv
    have hsfact_pos : (0 : ℝ) < (s.factorial : ℝ) := by positivity
    have hdeg_pow := markov_normalized_product_le_degree_power m s hs
    have hfact2 : ((2 * s).factorial : ℝ) =
        (2 : ℝ) ^ s * (s.factorial : ℝ) * markovOddDenom s :=
      markov_odd_factorial_identity s
    have hodd_pos : 0 < markovOddDenom s := markovOddDenom_pos s
    calc
      |(derivative^[s] P).eval x| / (s.factorial : ℝ)
          ≤ (M * ((2 / h) ^ s *
              ((∏ j ∈ Finset.range s, ((m : ℝ) ^ 2 - (j : ℝ) ^ 2)) / markovOddDenom s))) /
            (s.factorial : ℝ) := div_le_div_of_nonneg_right hPs hsfact_pos.le
      _ ≤ (M * ((2 / h) ^ s * ((m : ℝ) ^ (2 * s) / markovOddDenom s))) /
            (s.factorial : ℝ) := by gcongr
      _ = M * (4 / h) ^ s * (m : ℝ) ^ (2 * s) / ((2 * s).factorial : ℝ) := by
          rw [hfact2, show (4 / h : ℝ) = 2 * (2 / h) by ring, mul_pow]
          field_simp [hsfact_pos.ne', hodd_pos.ne']

end MainTheorems

end Mathematics212
