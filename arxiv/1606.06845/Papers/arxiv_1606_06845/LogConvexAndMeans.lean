module

public import PaperLib.Analysis.Convex.LogConvex
public import Papers.arxiv_1606_06845.ConvexRefinements

/-!
# Log-Convex Refinements and Scalar Mean Inequalities

This module formalizes Subsection 2.2 ("Log-Convex function"), Subsection 3.1 ("Refinements of means
inequalities"), and Subsection 3.2 ("Reversed Version") of Mohammad Sababheh, *Means refinements via
convexity* (`arXiv:1606.06845v1`) inside `namespace Papers.arxiv_1606_06845`:

1. **Log-convexity of weighted scalar means**: `Convex.LogConvexOn` instances for
   `t ↦ weightedGeomMean t x y` and `t ↦ weightedHarmMean t x y` when `0 < x, 0 < y`.
2. **Multiplicative and squared refinements and reversals for log-convex functions**: `N`-term
   multiplicative and squared additive refinements and reversals on `[a, b]`.
3. **Scalar mean refinements and Kantorovich bounds**: `N`-term additive, multiplicative, and
   squared refinements of the Young, arithmetic--harmonic, and geometric--harmonic inequalities.
4. **Reversed scalar mean inequalities and source discrepancy witnesses**: sharp repaired `N`-term
   linear and squared reversals for weighted geometric and harmonic means, paired with compiling
   rational counterexamples for three typographical discrepancies in Subsection 3.2.

## Main declarations

* Weighted mean log-convexity: `Papers.arxiv_1606_06845.logConvexOn_univ_weightedGeomMean`,
  `Papers.arxiv_1606_06845.logConvexOn_Icc_weightedGeomMean`,
  `Papers.arxiv_1606_06845.logConvexOn_Icc_weightedHarmMean`.
* Subsection 2.2 log-convex inequalities:
  `Papers.arxiv_1606_06845.logConvex_multiplicative_refinement`,
  `Papers.arxiv_1606_06845.logConvex_multiplicative_reverse_le_half`,
  `Papers.arxiv_1606_06845.logConvex_multiplicative_reverse_half_le`,
  `Papers.arxiv_1606_06845.logConvex_sq_refinement`,
  `Papers.arxiv_1606_06845.logConvex_sq_reverse_le_half`,
  `Papers.arxiv_1606_06845.logConvex_sq_reverse_half_le_midpoint`,
  `Papers.arxiv_1606_06845.logConvex_sq_reverse_half_le_lt_one`,
  `Papers.arxiv_1606_06845.logConvex_sq_reverse_half_le`.
* Subsection 3.1 mean refinements: `Papers.arxiv_1606_06845.young_refinement`,
  `Papers.arxiv_1606_06845.arith_harm_refinement`,
  `Papers.arxiv_1606_06845.geom_harm_multiplicative_refinement`,
  `Papers.arxiv_1606_06845.geom_harm_kantorovich_le_half`,
  `Papers.arxiv_1606_06845.geom_harm_kantorovich_half_le`,
  `Papers.arxiv_1606_06845.young_sq_refinement`,
  `Papers.arxiv_1606_06845.arith_harm_sq_refinement`.
* Subsection 3.2 reversed mean inequalities & counterexamples:
  `Papers.arxiv_1606_06845.young_reverse_le_half`,
  `Papers.arxiv_1606_06845.young_reverse_half_le`,
  `Papers.arxiv_1606_06845.arith_harm_reverse_le_half`,
  `Papers.arxiv_1606_06845.arith_harm_reverse_half_le`,
  `Papers.arxiv_1606_06845.exists_reversed_arith_harm_literal_false`,
  `Papers.arxiv_1606_06845.young_sq_reverse_le_half`,
  `Papers.arxiv_1606_06845.young_sq_reverse_half_le`,
  `Papers.arxiv_1606_06845.exists_young_sq_reverse_first_gt_half_false`,
  `Papers.arxiv_1606_06845.exists_young_sq_reverse_second_literal_false`,
  `Papers.arxiv_1606_06845.arith_harm_sq_reverse_le_half`,
  `Papers.arxiv_1606_06845.arith_harm_sq_reverse_half_le`,
  `Papers.arxiv_1606_06845.exists_arith_harm_sq_reverse_first_gt_half_false`,
  `Papers.arxiv_1606_06845.exists_arith_harm_sq_reverse_second_literal_false`.

## Source correspondence

Read against `arXiv:1606.06845v1` (`arxiv.tex`), Subsections 2.2, 3.1, and 3.2 (lines 327--604):
* Standing log-convexity of weighted means (lines 50--51, 523, 532):
  `logConvexOn_univ_weightedGeomMean`, `logConvexOn_Icc_weightedGeomMean`,
  `logConvexOn_Icc_weightedHarmMean`.
* Corollary 2.11 (`\label{corollar_log_convex_first}`, lines 329--335):
  `logConvex_multiplicative_refinement`.
* Corollary 2.12 (`\label{corollar_log_convex_second}`, lines 338--351):
  `logConvex_multiplicative_reverse_le_half`, `logConvex_multiplicative_reverse_half_le`.
* Theorem 2.13 (`\label{squared_log_convex_first}`, lines 357--384):
  `logConvex_sq_refinement`.
* Theorem 2.14 (`\label{reversed_square_theorem}`, lines 386--399):
  `logConvex_sq_reverse_le_half`, `logConvex_sq_reverse_half_le_lt_one`,
  `logConvex_sq_reverse_half_le_midpoint`, `logConvex_sq_reverse_half_le`.
* Corollary 3.1 (Eq. (3.1), lines 502--510): `young_refinement`.
* Corollary 3.2 (`\label{arith_har_cor}`, lines 514--520):
  `arith_harm_refinement`.
* Corollary 3.3 (`\label{mult_arith_har}`, lines 524--530):
  `geom_harm_multiplicative_refinement`, `geom_harm_kantorovich_le_half`,
  `geom_harm_kantorovich_half_le`.
* Corollary 3.4 (lines 533--546): `young_sq_refinement`, `arith_harm_sq_refinement`.
* Corollary 3.5 (`\label{reversed_young_cor}`, lines 549--558):
  `young_reverse_le_half`, `young_reverse_half_le`.
* Corollary 3.6 (`\label{reversed_arith_har_cor}`, lines 563--572):
  `arith_harm_reverse_le_half`, `arith_harm_reverse_half_le`,
  `exists_reversed_arith_harm_literal_false`.
* Corollary 3.7 (lines 578--587): `young_sq_reverse_le_half`, `young_sq_reverse_half_le`,
  `exists_young_sq_reverse_first_gt_half_false`, `exists_young_sq_reverse_second_literal_false`.
* Corollary 3.8 (lines 592--603): `arith_harm_sq_reverse_le_half`,
  `arith_harm_sq_reverse_half_le`, `exists_arith_harm_sq_reverse_first_gt_half_false`,
  `exists_arith_harm_sq_reverse_second_literal_false`.

## Formalization Notes

Three typographical statement discrepancies occur in Subsection 3.2 of `arXiv:1606.06845v1`:

1. **Corollary 3.6 (`\label{reversed_arith_har_cor}`, line 564)**: Line 560 introduces the corollary
   by applying Theorem 2.7 to `f(t) = x !_t y`, whereas line 564 writes `let f(t) = x #_t y`. With
   `f(t) = x #_t y` on the right-hand side, the `[0, 1 / 2]` inequality fails at `x = 81`, `y = 1`,
   `ν = 3 / 8`, `N = 1` (`exists_reversed_arith_harm_literal_false`). Using `t ↦ x !_t y`
   yields `arith_harm_reverse_le_half` and `arith_harm_reverse_half_le`.
2. **Corollary 3.7 (lines 579 and 585)**: Line 579 writes `0 ≤ ν ≤ 1` instead of `0 ≤ ν ≤ 1 / 2`,
   and line 585 writes `Δ_j f^2(1 - 2ν; 0, 1 / 2)` instead of `Δ_j f^2(2 - 2ν; 0, 1 / 2)` (compare
   Theorem 2.14, lines 387 and 397). Both literal forms fail on positive reals
   (`exists_young_sq_reverse_first_gt_half_false` and
   `exists_young_sq_reverse_second_literal_false`, with and without `[0, 1]`-indicator
   extension); `young_sq_reverse_le_half` and `young_sq_reverse_half_le` give the sharp
   repaired bounds.
3. **Corollary 3.8 (lines 593 and 601)**: Line 593 likewise writes `0 ≤ ν ≤ 1` instead of
   `0 ≤ ν ≤ 1 / 2`, and line 601 writes `Δ_j g^2(1 - 2ν; 0, 1 / 2)` instead of
   `Δ_j g^2(2 - 2ν; 0, 1 / 2)`. Both literal forms fail on positive reals
   (`exists_arith_harm_sq_reverse_first_gt_half_false` and
   `exists_arith_harm_sq_reverse_second_literal_false`); `arith_harm_sq_reverse_le_half`
   and `arith_harm_sq_reverse_half_le` give the sharp repaired bounds.
-/

public section

namespace Papers.arxiv_1606_06845

open Convex Real Set

/-! ### Log-convexity of weighted geometric and harmonic means -/

/-- For `0 < x` and `0 < y`, `t ↦ weightedGeomMean t x y` is logarithmically convex on `ℝ`. -/
theorem logConvexOn_univ_weightedGeomMean {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    LogConvexOn univ (fun t ↦ weightedGeomMean t x y) :=
  ConvexOn.logConvexOn_of_log (fun _ _ ↦ weightedGeomMean_pos hx hy)
    (convexOn_univ_log_weightedGeomMean hx hy)

/-- For `0 < x` and `0 < y`, `t ↦ weightedGeomMean t x y` is logarithmically convex on `[0, 1]`. -/
theorem logConvexOn_Icc_weightedGeomMean {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    LogConvexOn (Icc 0 1) (fun t ↦ weightedGeomMean t x y) :=
  (logConvexOn_univ_weightedGeomMean hx hy).subset (subset_univ _) (convex_Icc 0 1)

/-- For `0 < x` and `0 < y`, `t ↦ weightedHarmMean t x y` is logarithmically convex on `[0, 1]`. -/
theorem logConvexOn_Icc_weightedHarmMean {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    LogConvexOn (Icc 0 1) (fun t ↦ weightedHarmMean t x y) :=
  ConvexOn.logConvexOn_of_log (fun _ ht ↦ weightedHarmMean_pos hx hy ht)
    (convexOn_Icc_log_weightedHarmMean hx hy)

/-! ### Subsection 2.2: Multiplicative and squared refinements for log-convex functions -/

private lemma exp_weighted_log {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (t : ℝ) :
    exp ((1 - t) * log u + t * log v) = u ^ (1 - t) * v ^ t := by
  rw [exp_add, rpow_def_of_pos hu, rpow_def_of_pos hv, mul_comm (1 - t), mul_comm t]

private lemma exp_mul_log_second_diff {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (r : ℝ) :
    exp (r * (log u + log v - 2 * log w)) = (u * v / w ^ 2) ^ r := by
  have hpos : 0 < u * v / w ^ 2 := div_pos (mul_pos hu hv) (sq_pos_of_pos hw)
  rw [rpow_def_of_pos hpos, log_div (mul_pos hu hv).ne' (sq_pos_of_pos hw).ne',
    log_mul hu.ne' hv.ne', log_pow]
  congr 1; push_cast; ring

private lemma exp_sababhehWeight_mul_sababhehDelta_log {u v : ℝ} (huv : u ≤ v) {f : ℝ → ℝ}
    (hpos : ∀ x ∈ Icc u v, 0 < f x) {j : ℕ} (hj : 1 ≤ j) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) :
    exp (sababhehWeight j μ * sababhehDelta (fun x ↦ log (f x)) j μ u v) =
      (f (sababhehNodeX j μ u v) * f (sababhehNodeY j μ u v) /
          f (sababhehNodeZ j μ u v) ^ 2) ^ sababhehWeight j μ := by
  rcases eq_or_lt_of_le hμ.2 with rfl | hμ1
  · rw [sababhehWeight_one hj, zero_mul, exp_zero, rpow_zero]
  · have hx := hpos _ (sababhehNodeX_mem_Icc (j := j) huv hμ.1 hμ1)
    have hy := hpos _ (sababhehNodeY_mem_Icc (j := j) huv hμ.1 hμ1)
    have hz := hpos _ (sababhehNodeZ_mem_Icc hj huv hμ.1 hμ1)
    rw [sababhehDelta_def]
    exact exp_mul_log_second_diff hx hy hz (sababhehWeight j μ)

/-- `N`-term multiplicative dyadic refinement for strictly positive logarithmically convex functions
on `[a, b]`: for `a ≤ b`, `N : ℕ`, and `ν ∈ [0, 1]`,
`f ((1 - ν) * a + ν * b) * ∏_{j=1}^N (f X_j * f Y_j / f Z_j ^ 2) ^ A_j(ν) ≤
f a ^ (1 - ν) * f b ^ ν`. -/
theorem logConvex_multiplicative_refinement {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : LogConvexOn (Icc a b) f) (hpos : ∀ x ∈ Icc a b, 0 < f x) (N : ℕ) {ν : ℝ}
    (hν : ν ∈ Icc (0 : ℝ) 1) :
    f ((1 - ν) * a + ν * b) *
        ∏ j ∈ Finset.Icc 1 N,
          (f (sababhehNodeX j ν a b) * f (sababhehNodeY j ν a b) /
              f (sababhehNodeZ j ν a b) ^ 2) ^ sababhehWeight j ν ≤
      f a ^ (1 - ν) * f b ^ ν := by
  have hexp := exp_le_exp.mpr (convex_secant_refinement hab (hf.convexOn_log hpos) N hν)
  have hpt : (1 - ν) * a + ν * b ∈ Icc a b := weightedArithMean_mem_Icc hab hν
  rw [exp_add, exp_log (hpos _ hpt), exp_sum,
    exp_weighted_log (hpos a ⟨le_rfl, hab⟩) (hpos b ⟨hab, le_rfl⟩) ν,
    Finset.prod_congr rfl fun j hj ↦
      exp_sababhehWeight_mul_sababhehDelta_log hab hpos (Finset.mem_Icc.mp hj).1 hν] at hexp
  exact hexp

/-- `N`-term multiplicative reversed inequality on `[0, 1 / 2]` for strictly positive
logarithmically convex functions on `[a, b]`. -/
theorem logConvex_multiplicative_reverse_le_half {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : LogConvexOn (Icc a b) f) (hpos : ∀ x ∈ Icc a b, 0 < f x) (N : ℕ) {ν : ℝ}
    (hν : ν ∈ Icc (0 : ℝ) (1 / 2)) :
    f a ^ (1 - ν) * f b ^ ν *
        ∏ j ∈ Finset.Icc 1 N,
          (f (sababhehNodeX j (1 - 2 * ν) ((a + b) / 2) b) *
              f (sababhehNodeY j (1 - 2 * ν) ((a + b) / 2) b) /
            f (sababhehNodeZ j (1 - 2 * ν) ((a + b) / 2) b) ^ 2) ^
            sababhehWeight j (1 - 2 * ν) ≤
      f ((1 - ν) * a + ν * b) *
        (f a * f b / f ((a + b) / 2) ^ 2) ^ (1 - sababhehWeight 1 ν) := by
  have hrev := convex_secant_reverse_le_half hab (hf.convexOn_log hpos) N hν
  rw [sababhehDelta_one_of_lt_one _ hν.1 (by linarith [hν.2]) a b] at hrev
  have hexp := exp_le_exp.mpr hrev
  have hpt : (1 - ν) * a + ν * b ∈ Icc a b :=
    weightedArithMean_mem_Icc hab ⟨hν.1, by linarith [hν.2]⟩
  have ha : 0 < f a := hpos a ⟨le_rfl, hab⟩
  have hb : 0 < f b := hpos b ⟨hab, le_rfl⟩
  have hm : 0 < f ((a + b) / 2) := hpos ((a + b) / 2) ⟨by linarith, by linarith⟩
  rw [exp_add, exp_weighted_log ha hb ν, exp_sum, exp_add, exp_log (hpos _ hpt),
    exp_mul_log_second_diff ha hb hm (1 - sababhehWeight 1 ν)] at hexp
  have hμ : 1 - 2 * ν ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hν.2], by linarith [hν.1]⟩
  have hpos_mb : ∀ x ∈ Icc ((a + b) / 2) b, 0 < f x := fun x hx ↦
    hpos x ⟨by linarith [hx.1], hx.2⟩
  rw [Finset.prod_congr rfl fun j hj ↦
    exp_sababhehWeight_mul_sababhehDelta_log (by linarith) hpos_mb
      (Finset.mem_Icc.mp hj).1 hμ] at hexp
  exact hexp

/-- `N`-term multiplicative reversed inequality on `[1 / 2, 1]` for strictly positive
logarithmically convex functions on `[a, b]`. -/
theorem logConvex_multiplicative_reverse_half_le {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : LogConvexOn (Icc a b) f) (hpos : ∀ x ∈ Icc a b, 0 < f x) (N : ℕ) {ν : ℝ}
    (hν : ν ∈ Icc ((1 : ℝ) / 2) 1) :
    f a ^ (1 - ν) * f b ^ ν *
        ∏ j ∈ Finset.Icc 1 N,
          (f (sababhehNodeX j (2 - 2 * ν) a ((a + b) / 2)) *
              f (sababhehNodeY j (2 - 2 * ν) a ((a + b) / 2)) /
            f (sababhehNodeZ j (2 - 2 * ν) a ((a + b) / 2)) ^ 2) ^
            sababhehWeight j (2 - 2 * ν) ≤
      f ((1 - ν) * a + ν * b) *
        (f a * f b / f ((a + b) / 2) ^ 2) ^ (1 - sababhehWeight 1 ν) := by
  have hexp := exp_le_exp.mpr
    (convex_secant_reverse_half_le_midpoint hab (hf.convexOn_log hpos) N hν)
  have hpt : (1 - ν) * a + ν * b ∈ Icc a b :=
    weightedArithMean_mem_Icc hab ⟨by linarith [hν.1], hν.2⟩
  have ha : 0 < f a := hpos a ⟨le_rfl, hab⟩
  have hb : 0 < f b := hpos b ⟨hab, le_rfl⟩
  have hm : 0 < f ((a + b) / 2) := hpos ((a + b) / 2) ⟨by linarith, by linarith⟩
  rw [exp_add, exp_weighted_log ha hb ν, exp_sum, exp_add, exp_log (hpos _ hpt),
    exp_mul_log_second_diff ha hb hm (1 - sababhehWeight 1 ν)] at hexp
  have hμ : 2 - 2 * ν ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hν.2], by linarith [hν.1]⟩
  have hpos_am : ∀ x ∈ Icc a ((a + b) / 2), 0 < f x := fun x hx ↦
    hpos x ⟨hx.1, by linarith [hx.2]⟩
  rw [Finset.prod_congr rfl fun j hj ↦
    exp_sababhehWeight_mul_sababhehDelta_log (by linarith) hpos_am
      (Finset.mem_Icc.mp hj).1 hμ] at hexp
  exact hexp

private lemma sababhehWeight_one_sq_sub {ν : ℝ} (hν : ν ∈ Icc (0 : ℝ) 1) :
    sababhehWeight 1 ν ^ 2 - sababhehWeight 1 ν = -ν * (1 - ν) := by
  by_cases h : ν ≤ 1 / 2
  · rw [sababhehWeight_one_of_le_half ⟨hν.1, h⟩]; ring
  · push Not at h
    rw [sababhehWeight_one_of_half_le ⟨h.le, hν.2⟩]; ring

private lemma midpoint_sq_le_mul_of_logConvexOn {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : LogConvexOn (Icc a b) f) :
    f ((a + b) / 2) ^ 2 ≤ f a * f b := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hm : (a + b) / 2 ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hle := hf.apply_le ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  rw [show (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = (a + b) / 2 by simp only [smul_eq_mul]; ring,
    ← sqrt_eq_rpow, ← sqrt_eq_rpow] at hle
  have hsq := pow_le_pow_left₀ (hf.nonneg hm) hle 2
  rwa [mul_pow, sq_sqrt (hf.nonneg ha), sq_sqrt (hf.nonneg hb)] at hsq

private lemma sum_Icc_two_sababhehWeight_one_mul (g : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ Finset.Icc 2 N, sababhehWeight j 1 * g j = 0 :=
  Finset.sum_eq_zero fun j hj ↦ by
    have hj1 : 1 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
    rw [sababhehWeight_one hj1, zero_mul]

/-- Squared additive dyadic secant refinement for logarithmically convex functions on `[a, b]`: for
`a ≤ b`, `N : ℕ`, and `ν ∈ [0, 1]`,
`f ((1 - ν) * a + ν * b) ^ 2 + A_1(ν) ^ 2 * Δ_1 (f ^ 2)(ν; a, b) +
∑_{j=2}^N A_j(ν) * Δ_j (f ^ 2)(ν; a, b) ≤ ((1 - ν) * f a + ν * f b) ^ 2`. -/
theorem logConvex_sq_refinement {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : LogConvexOn (Icc a b) f) (N : ℕ) {ν : ℝ} (hν : ν ∈ Icc (0 : ℝ) 1) :
    f ((1 - ν) * a + ν * b) ^ 2 +
        sababhehWeight 1 ν ^ 2 * sababhehDelta (fun t ↦ f t ^ 2) 1 ν a b +
        ∑ j ∈ Finset.Icc 2 N,
          sababhehWeight j ν * sababhehDelta (fun t ↦ f t ^ 2) j ν a b ≤
      ((1 - ν) * f a + ν * f b) ^ 2 := by
  rcases eq_or_lt_of_le hν.2 with rfl | hν1
  · rw [sababhehWeight_one le_rfl,
      sum_Icc_two_sababhehWeight_one_mul (fun j ↦ sababhehDelta (fun t ↦ f t ^ 2) j 1 a b) N]
    ring_nf; exact le_rfl
  · have href := convex_secant_refinement hab hf.sq.convexOn (max 1 N) hν
    have hIcc_eq : Finset.Icc 1 (max 1 N) = insert 1 (Finset.Icc 2 N) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc_eq, Finset.sum_insert (by simp)] at href
    have hΔ1 := sababhehDelta_one_of_lt_one (fun t ↦ f t ^ 2) hν.1 hν1 a b
    have hmid := midpoint_sq_le_mul_of_logConvexOn hab hf
    have hH : (1 - ν) * f a ^ 2 + ν * f b ^ 2 +
        (sababhehWeight 1 ν ^ 2 - sababhehWeight 1 ν) *
          (f a ^ 2 + f b ^ 2 - 2 * f ((a + b) / 2) ^ 2) -
        ((1 - ν) * f a + ν * f b) ^ 2 =
        2 * ν * (1 - ν) * (f ((a + b) / 2) ^ 2 - f a * f b) := by
      rw [sababhehWeight_one_sq_sub hν]; ring
    have hH_nonpos : 2 * ν * (1 - ν) * (f ((a + b) / 2) ^ 2 - f a * f b) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (mul_nonneg zero_le_two hν.1) (sub_nonneg.mpr hν.2))
        (sub_nonpos.mpr hmid)
    rw [hΔ1] at href ⊢
    linarith

/-- Squared additive reversed inequality on `[0, 1 / 2]` for logarithmically convex functions on
`[a, b]`. -/
theorem logConvex_sq_reverse_le_half {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : LogConvexOn (Icc a b) f) (N : ℕ) {ν : ℝ} (hν : ν ∈ Icc (0 : ℝ) (1 / 2)) :
    ((1 - ν) * f a + ν * f b) ^ 2 +
        ∑ j ∈ Finset.Icc 1 N,
          sababhehWeight j (1 - 2 * ν) *
            sababhehDelta (fun t ↦ f t ^ 2) j (1 - 2 * ν) ((a + b) / 2) b ≤
      f ((1 - ν) * a + ν * b) ^ 2 +
        (1 - ν) ^ 2 * sababhehDelta (fun t ↦ f t ^ 2) 1 ν a b +
        2 * ν * (1 - ν) * (f a * f b - f ((a + b) / 2) ^ 2) := by
  have hrev := convex_secant_reverse_le_half hab hf.sq.convexOn N hν
  have hΔ1 := sababhehDelta_one_of_lt_one (fun t ↦ f t ^ 2) hν.1 (by linarith [hν.2]) a b
  rw [sababhehWeight_one_of_le_half hν, hΔ1] at hrev
  rw [hΔ1]; linarith

/-- Squared additive reversed inequality across `[1 / 2, 1]` formulated with the explicit midpoint
second difference `f a ^ 2 + f b ^ 2 - 2 * f ((a + b) / 2) ^ 2`. -/
theorem logConvex_sq_reverse_half_le_midpoint {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : LogConvexOn (Icc a b) f) (N : ℕ) {ν : ℝ} (hν : ν ∈ Icc ((1 : ℝ) / 2) 1) :
    ((1 - ν) * f a + ν * f b) ^ 2 +
        ∑ j ∈ Finset.Icc 1 N,
          sababhehWeight j (2 - 2 * ν) *
            sababhehDelta (fun t ↦ f t ^ 2) j (2 - 2 * ν) a ((a + b) / 2) ≤
      f ((1 - ν) * a + ν * b) ^ 2 +
        ν ^ 2 * (f a ^ 2 + f b ^ 2 - 2 * f ((a + b) / 2) ^ 2) +
        2 * ν * (1 - ν) * (f a * f b - f ((a + b) / 2) ^ 2) := by
  have hrev := convex_secant_reverse_half_le_midpoint hab hf.sq.convexOn N hν
  rw [sababhehWeight_one_of_half_le hν] at hrev
  linarith

/-- Squared additive reversed inequality on `[1 / 2, 1)` with
`sababhehDelta (fun t ↦ f t ^ 2) 1 ν a b` without boundary assumptions outside `[a, b]`. -/
theorem logConvex_sq_reverse_half_le_lt_one {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : LogConvexOn (Icc a b) f) (N : ℕ) {ν : ℝ} (hν0 : 1 / 2 ≤ ν) (hν1 : ν < 1) :
    ((1 - ν) * f a + ν * f b) ^ 2 +
        ∑ j ∈ Finset.Icc 1 N,
          sababhehWeight j (2 - 2 * ν) *
            sababhehDelta (fun t ↦ f t ^ 2) j (2 - 2 * ν) a ((a + b) / 2) ≤
      f ((1 - ν) * a + ν * b) ^ 2 +
        ν ^ 2 * sababhehDelta (fun t ↦ f t ^ 2) 1 ν a b +
        2 * ν * (1 - ν) * (f a * f b - f ((a + b) / 2) ^ 2) := by
  rw [sababhehDelta_one_of_lt_one (fun t ↦ f t ^ 2) (by linarith) hν1 a b]
  exact logConvex_sq_reverse_half_le_midpoint hab hf N ⟨hν0, hν1.le⟩

/-- Squared additive reversed inequality across the full upper half-interval `[1 / 2, 1]` under the
zero-extension convention `∀ x ∉ Icc a b, f x = 0`. -/
theorem logConvex_sq_reverse_half_le {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : LogConvexOn (Icc a b) f) (hoff : ∀ x ∉ Icc a b, f x = 0) (N : ℕ) {ν : ℝ}
    (hν : ν ∈ Icc ((1 : ℝ) / 2) 1) :
    ((1 - ν) * f a + ν * f b) ^ 2 +
        ∑ j ∈ Finset.Icc 1 N,
          sababhehWeight j (2 - 2 * ν) *
            sababhehDelta (fun t ↦ f t ^ 2) j (2 - 2 * ν) a ((a + b) / 2) ≤
      f ((1 - ν) * a + ν * b) ^ 2 +
        ν ^ 2 * sababhehDelta (fun t ↦ f t ^ 2) 1 ν a b +
        2 * ν * (1 - ν) * (f a * f b - f ((a + b) / 2) ^ 2) := by
  rcases eq_or_lt_of_le hν.2 with rfl | hν1
  · have hsum : ∑ j ∈ Finset.Icc 1 N,
        sababhehWeight j (2 - 2 * (1 : ℝ)) *
          sababhehDelta (fun t ↦ f t ^ 2) j (2 - 2 * (1 : ℝ)) a ((a + b) / 2) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [show (2 : ℝ) - 2 * 1 = 0 by ring, sababhehWeight_zero (Finset.mem_Icc.mp hj).1,
          zero_mul]
    have hk : sababhehK 1 1 = 1 := by rw [sababhehK_def]; norm_num
    have hx : sababhehNodeX 1 1 a b = b := by simp [sababhehNodeX_def, sababhehAlpha_def, hk]
    have hy : sababhehNodeY 1 1 a b = 2 * b - a := by
      rw [sababhehNodeY_def, sababhehBeta_def, hk]; ring
    have hz : sababhehNodeZ 1 1 a b = (3 * b - a) / 2 := by
      rw [sababhehNodeZ_def, sababhehGamma_def, hk]; ring
    rw [hsum, sababhehDelta_def, hx, hy, hz, show (1 - (1 : ℝ)) * a + (1 : ℝ) * b = b by ring]
    rcases eq_or_lt_of_le hab with rfl | hab_lt
    · rw [show 2 * a - a = a by ring, show (3 * a - a) / 2 = a by ring,
        show (a + a) / 2 = a by ring]
      linarith
    · rw [hoff (2 * b - a) (fun h ↦ by linarith [h.2]),
        hoff ((3 * b - a) / 2) (fun h ↦ by linarith [h.2])]
      nlinarith [sq_nonneg (f b)]
  · exact logConvex_sq_reverse_half_le_lt_one hab hf N hν.1 hν1

/-! ### Subsection 3.1: Scalar mean refinements -/

private lemma sababhehDelta_weightedGeomMean_zero_one {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {j : ℕ} (hj : 1 ≤ j) (ν : ℝ) :
    sababhehDelta (fun t ↦ weightedGeomMean t x y) j ν 0 1 =
      ((y ^ (sababhehK j ν : ℝ) * x ^ ((2 : ℝ) ^ (j - 1) - (sababhehK j ν : ℝ))) ^
          ((1 : ℝ) / (2 : ℝ) ^ j) -
        (y ^ ((sababhehK j ν : ℝ) + 1) * x ^ ((2 : ℝ) ^ (j - 1) - (sababhehK j ν : ℝ) - 1)) ^
          ((1 : ℝ) / (2 : ℝ) ^ j)) ^ 2 := by
  set k : ℝ := (sababhehK j ν : ℝ)
  set P : ℝ := (2 : ℝ) ^ (j - 1)
  have hPpos : 0 < P := by positivity
  have hPne : P ≠ 0 := hPpos.ne'
  have h2j : (2 : ℝ) ^ j = 2 * P := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
    simp only [Nat.add_sub_cancel, pow_succ', P]
  set A : ℝ := y ^ k * x ^ (P - k)
  set B : ℝ := y ^ (k + 1) * x ^ (P - k - 1)
  have hApos : 0 < A := mul_pos (rpow_pos_of_pos hy _) (rpow_pos_of_pos hx _)
  have hBpos : 0 < B := mul_pos (rpow_pos_of_pos hy _) (rpow_pos_of_pos hx _)
  have hu_sq : (A ^ ((1 : ℝ) / (2 * P))) ^ 2 = weightedGeomMean (sababhehAlpha j ν) x y := by
    rw [← rpow_natCast, ← rpow_mul hApos.le,
      show (1 : ℝ) / (2 * P) * (2 : ℕ) = 1 / P by push_cast; field_simp,
      mul_rpow (rpow_nonneg hy.le _) (rpow_nonneg hx.le _),
      ← rpow_mul hy.le, ← rpow_mul hx.le, weightedGeomMean_def, sababhehAlpha_def,
      show (P - k) * (1 / P) = 1 - k / P by field_simp,
      show k * (1 / P) = k / P by ring, mul_comm]
  have hv_sq : (B ^ ((1 : ℝ) / (2 * P))) ^ 2 = weightedGeomMean (sababhehBeta j ν) x y := by
    rw [← rpow_natCast, ← rpow_mul hBpos.le,
      show (1 : ℝ) / (2 * P) * (2 : ℕ) = 1 / P by push_cast; field_simp,
      mul_rpow (rpow_nonneg hy.le _) (rpow_nonneg hx.le _),
      ← rpow_mul hy.le, ← rpow_mul hx.le, weightedGeomMean_def, sababhehBeta_def,
      show (P - k - 1) * (1 / P) = 1 - (k + 1) / P by field_simp; ring,
      show (k + 1) * (1 / P) = (k + 1) / P by ring, mul_comm]
  have huv : A ^ ((1 : ℝ) / (2 * P)) * B ^ ((1 : ℝ) / (2 * P)) =
      weightedGeomMean (sababhehGamma j ν) x y := by
    rw [← mul_rpow hApos.le hBpos.le]
    have hAB : A * B = y ^ (2 * k + 1) * x ^ (2 * P - (2 * k + 1)) := by
      simp only [A, B]
      calc (y ^ k * x ^ (P - k)) * (y ^ (k + 1) * x ^ (P - k - 1))
          = (y ^ k * y ^ (k + 1)) * (x ^ (P - k) * x ^ (P - k - 1)) := by ring
        _ = y ^ (2 * k + 1) * x ^ (2 * P - (2 * k + 1)) := by
            rw [← rpow_add hy, ← rpow_add hx]; congr 1 <;> congr 1 <;> ring
    rw [hAB, mul_rpow (rpow_nonneg hy.le _) (rpow_nonneg hx.le _),
      ← rpow_mul hy.le, ← rpow_mul hx.le, weightedGeomMean_def, sababhehGamma_def, h2j,
      show (2 * P - (2 * k + 1)) * (1 / (2 * P)) = 1 - (2 * k + 1) / (2 * P) by field_simp,
      show (2 * k + 1) * (1 / (2 * P)) = (2 * k + 1) / (2 * P) by ring, mul_comm]
  rw [sababhehDelta_zero_one, h2j, sub_sq, hu_sq, hv_sq, ← huv]; ring

/-- `N`-term dyadic refinement of Young's inequality for `0 < x`, `0 < y`, `N : ℕ`, and
`ν ∈ [0, 1]`. -/
theorem young_refinement {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (N : ℕ) {ν : ℝ}
    (hν : ν ∈ Icc (0 : ℝ) 1) :
    weightedGeomMean ν x y +
        ∑ j ∈ Finset.Icc 1 N,
          sababhehWeight j ν *
            ((y ^ (sababhehK j ν : ℝ) * x ^ ((2 : ℝ) ^ (j - 1) - (sababhehK j ν : ℝ))) ^
                ((1 : ℝ) / (2 : ℝ) ^ j) -
              (y ^ ((sababhehK j ν : ℝ) + 1) *
                  x ^ ((2 : ℝ) ^ (j - 1) - (sababhehK j ν : ℝ) - 1)) ^
                ((1 : ℝ) / (2 : ℝ) ^ j)) ^ 2 ≤
      weightedArithMean ν x y := by
  have href := convex_refinement_unit_interval (convexOn_Icc_weightedGeomMean hx hy) N hν
  rw [weightedGeomMean_zero, weightedGeomMean_one, ← weightedArithMean_def,
    Finset.sum_congr rfl fun j hj ↦ by
      rw [sababhehDelta_weightedGeomMean_zero_one hx hy (Finset.mem_Icc.mp hj).1 ν]] at href
  exact href

/-- `N`-term additive dyadic refinement of the weighted arithmetic--harmonic mean inequality for
`0 < x`, `0 < y`, `N : ℕ`, and `ν ∈ [0, 1]`. -/
theorem arith_harm_refinement {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (N : ℕ) {ν : ℝ}
    (hν : ν ∈ Icc (0 : ℝ) 1) :
    weightedHarmMean ν x y +
        ∑ j ∈ Finset.Icc 1 N,
          sababhehWeight j ν *
            (weightedHarmMean (sababhehAlpha j ν) x y +
              weightedHarmMean (sababhehBeta j ν) x y -
              2 * weightedHarmMean (sababhehGamma j ν) x y) ≤
      weightedArithMean ν x y := by
  have href := convex_refinement_unit_interval (convexOn_Icc_weightedHarmMean hx hy) N hν
  simpa only [sababhehDelta_zero_one, weightedHarmMean_zero, weightedHarmMean_one,
    weightedArithMean_def] using href

/-- `N`-term multiplicative dyadic refinement of the weighted geometric--harmonic mean inequality
for `0 < x`, `0 < y`, `N : ℕ`, and `ν ∈ [0, 1]`. -/
theorem geom_harm_multiplicative_refinement {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (N : ℕ)
    {ν : ℝ} (hν : ν ∈ Icc (0 : ℝ) 1) :
    weightedHarmMean ν x y *
        ∏ j ∈ Finset.Icc 1 N,
          (weightedHarmMean (sababhehAlpha j ν) x y *
              weightedHarmMean (sababhehBeta j ν) x y /
            weightedHarmMean (sababhehGamma j ν) x y ^ 2) ^ sababhehWeight j ν ≤
      weightedGeomMean ν x y := by
  have href := logConvex_multiplicative_refinement zero_le_one
    (logConvexOn_Icc_weightedHarmMean hx hy) (fun _ ht ↦ weightedHarmMean_pos hx hy ht) N hν
  simpa only [mul_zero, zero_add, mul_one, sababhehNodeX_zero_one, sababhehNodeY_zero_one,
    sababhehNodeZ_zero_one, weightedHarmMean_zero, weightedHarmMean_one,
    weightedGeomMean_def] using href

private lemma geomMean_sq_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : geomMean x y ^ 2 = x * y := by
  rw [geomMean_eq_sqrt_mul hx hy, sq_sqrt (mul_nonneg hx hy)]

private lemma kantorovich_ratio_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * y / harmMean x y ^ 2 = (arithMean x y / geomMean x y) ^ 2 := by
  have hx0 : x ≠ 0 := hx.ne'
  have hy0 : y ≠ 0 := hy.ne'
  have hxy : x + y ≠ 0 := (add_pos hx hy).ne'
  rw [harmMean_eq_two_mul_div_add hx hy, arithMean_eq_add_div_two, div_pow, div_pow,
    geomMean_sq_eq hx.le hy.le]
  field_simp

/-- One-term Kantorovich multiplicative refinement of the geometric--harmonic mean inequality on
`[0, 1 / 2]`: `weightedHarmMean ν x y * (arithMean x y / geomMean x y) ^ (2 * ν) ≤
weightedGeomMean ν x y`. -/
theorem geom_harm_kantorovich_le_half {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {ν : ℝ}
    (hν : ν ∈ Icc (0 : ℝ) (1 / 2)) :
    weightedHarmMean ν x y * (arithMean x y / geomMean x y) ^ (2 * ν) ≤
      weightedGeomMean ν x y := by
  have href := geom_harm_multiplicative_refinement hx hy 1 ⟨hν.1, by linarith [hν.2]⟩
  have hIcc : (Finset.Icc 1 1 : Finset ℕ) = {1} := by decide
  have hk : sababhehK 1 ν = 0 := by
    rw [sababhehK_def, Nat.sub_self, pow_zero, one_mul]
    exact Int.floor_eq_iff.mpr ⟨by simpa using hν.1, by norm_num; linarith [hν.2]⟩
  have hα : sababhehAlpha 1 ν = 0 := by simp [sababhehAlpha_def, hk]
  have hβ : sababhehBeta 1 ν = 1 := by simp [sababhehBeta_def, hk]
  have hγ : sababhehGamma 1 ν = 1 / 2 := by rw [sababhehGamma_def, hk]; norm_num
  have hratio_nonneg : 0 ≤ arithMean x y / geomMean x y :=
    div_nonneg (arithMean_pos hx hy).le (geomMean_pos hx hy).le
  rw [hIcc, Finset.prod_singleton, hα, hβ, hγ, weightedHarmMean_zero, weightedHarmMean_one,
    ← harmMean_def, sababhehWeight_one_of_le_half hν, kantorovich_ratio_eq hx hy, ← rpow_natCast,
    ← rpow_mul hratio_nonneg, show ((2 : ℕ) : ℝ) * ν = 2 * ν by push_cast; rfl] at href
  exact href

/-- One-term Kantorovich multiplicative refinement of the geometric--harmonic mean inequality on
`[1 / 2, 1]`: `weightedHarmMean ν x y * (arithMean x y / geomMean x y) ^ (2 * (1 - ν)) ≤
weightedGeomMean ν x y`. -/
theorem geom_harm_kantorovich_half_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {ν : ℝ}
    (hν : ν ∈ Icc ((1 : ℝ) / 2) 1) :
    weightedHarmMean ν x y * (arithMean x y / geomMean x y) ^ (2 * (1 - ν)) ≤
      weightedGeomMean ν x y := by
  have hsym := geom_harm_kantorovich_le_half hy hx
    (ν := 1 - ν) ⟨by linarith [hν.2], by linarith [hν.1]⟩
  rwa [weightedHarmMean_one_sub, weightedGeomMean_one_sub, arithMean_comm, geomMean_comm] at hsym

/-- Squared `N`-term dyadic refinement of Young's inequality for `0 < x`, `0 < y`, `N : ℕ`, and
`ν ∈ [0, 1]`. -/
theorem young_sq_refinement {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (N : ℕ) {ν : ℝ}
    (hν : ν ∈ Icc (0 : ℝ) 1) :
    weightedGeomMean ν x y ^ 2 + sababhehWeight 1 ν ^ 2 * (x - y) ^ 2 +
        ∑ j ∈ Finset.Icc 2 N,
          sababhehWeight j ν *
            (x ^ (1 - sababhehAlpha j ν) * y ^ sababhehAlpha j ν -
              x ^ (1 - sababhehBeta j ν) * y ^ sababhehBeta j ν) ^ 2 ≤
      weightedArithMean ν x y ^ 2 := by
  rcases eq_or_lt_of_le hν.2 with rfl | hν1
  · rw [sababhehWeight_one le_rfl, sum_Icc_two_sababhehWeight_one_mul _ N, weightedGeomMean_one,
      weightedArithMean_one]; linarith
  · have href := logConvex_sq_refinement zero_le_one
      (logConvexOn_Icc_weightedGeomMean hx hy) N hν
    simp only [mul_zero, zero_add, mul_one, weightedGeomMean_zero, weightedGeomMean_one,
      ← weightedArithMean_def] at href
    have hΔ1 : sababhehDelta (fun t ↦ weightedGeomMean t x y ^ 2) 1 ν 0 1 = (x - y) ^ 2 := by
      rw [sababhehDelta_one_of_lt_one _ hν.1 hν1 0 1, weightedGeomMean_zero, weightedGeomMean_one,
        show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num, ← geomMean_def, geomMean_sq_eq hx.le hy.le]
      ring
    have hsum : ∑ j ∈ Finset.Icc 2 N,
        sababhehWeight j ν * sababhehDelta (fun t ↦ weightedGeomMean t x y ^ 2) j ν 0 1 =
        ∑ j ∈ Finset.Icc 2 N,
          sababhehWeight j ν *
            (x ^ (1 - sababhehAlpha j ν) * y ^ sababhehAlpha j ν -
              x ^ (1 - sababhehBeta j ν) * y ^ sababhehBeta j ν) ^ 2 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
      rw [sababhehDelta_zero_one, sababhehGamma_eq_midpoint hj1 ν]
      have hmid_sq : weightedGeomMean ((sababhehAlpha j ν + sababhehBeta j ν) / 2) x y ^ 2 =
          (x ^ (1 - sababhehAlpha j ν) * y ^ sababhehAlpha j ν) *
            (x ^ (1 - sababhehBeta j ν) * y ^ sababhehBeta j ν) := by
        rw [weightedGeomMean_def, mul_pow, ← rpow_natCast, ← rpow_natCast,
          ← rpow_mul hx.le, ← rpow_mul hy.le]
        calc x ^ ((1 - (sababhehAlpha j ν + sababhehBeta j ν) / 2) * (2 : ℕ)) *
              y ^ (((sababhehAlpha j ν + sababhehBeta j ν) / 2) * (2 : ℕ))
            = x ^ ((1 - sababhehAlpha j ν) + (1 - sababhehBeta j ν)) *
                y ^ (sababhehAlpha j ν + sababhehBeta j ν) := by
                congr 1 <;> congr 1 <;> (push_cast; ring)
          _ = (x ^ (1 - sababhehAlpha j ν) * y ^ sababhehAlpha j ν) *
                (x ^ (1 - sababhehBeta j ν) * y ^ sababhehBeta j ν) := by
                rw [rpow_add hx, rpow_add hy]; ring
      rw [hmid_sq, weightedGeomMean_def, weightedGeomMean_def]; ring
    rwa [hΔ1, hsum] at href

/-- Squared `N`-term dyadic refinement of the weighted arithmetic--harmonic mean inequality for
`0 < x`, `0 < y`, `N : ℕ`, and `ν ∈ [0, 1]`. -/
theorem arith_harm_sq_refinement {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (N : ℕ) {ν : ℝ}
    (hν : ν ∈ Icc (0 : ℝ) 1) :
    weightedHarmMean ν x y ^ 2 +
        2 * sababhehWeight 1 ν ^ 2 * (arithMean (x ^ 2) (y ^ 2) - harmMean x y ^ 2) +
        ∑ j ∈ Finset.Icc 2 N,
          sababhehWeight j ν *
            (weightedHarmMean (sababhehAlpha j ν) x y ^ 2 +
              weightedHarmMean (sababhehBeta j ν) x y ^ 2 -
              2 * weightedHarmMean (sababhehGamma j ν) x y ^ 2) ≤
      weightedArithMean ν x y ^ 2 := by
  rcases eq_or_lt_of_le hν.2 with rfl | hν1
  · rw [sababhehWeight_one le_rfl, sum_Icc_two_sababhehWeight_one_mul _ N, weightedHarmMean_one,
      weightedArithMean_one]; linarith
  · have href := logConvex_sq_refinement zero_le_one
      (logConvexOn_Icc_weightedHarmMean hx hy) N hν
    simp only [mul_zero, zero_add, mul_one, weightedHarmMean_zero, weightedHarmMean_one,
      ← weightedArithMean_def, sababhehDelta_zero_one] at href
    have hΔ1 : weightedHarmMean (sababhehAlpha 1 ν) x y ^ 2 +
        weightedHarmMean (sababhehBeta 1 ν) x y ^ 2 -
        2 * weightedHarmMean (sababhehGamma 1 ν) x y ^ 2 =
        2 * (arithMean (x ^ 2) (y ^ 2) - harmMean x y ^ 2) := by
      have h := sababhehDelta_one_of_lt_one (fun t ↦ weightedHarmMean t x y ^ 2) hν.1 hν1 0 1
      rw [sababhehDelta_zero_one] at h
      rw [h, weightedHarmMean_zero, weightedHarmMean_one,
        show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num, ← harmMean_def, arithMean_eq_add_div_two]
      ring
    rw [hΔ1] at href; linarith

/-! ### Subsection 3.2: Reversed scalar mean inequalities and sharpness counterexamples -/

/-- Reversed `N`-term dyadic Young inequality on `[0, 1 / 2]` for `0 < x`, `0 < y`, and `N : ℕ`. -/
theorem young_reverse_le_half {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (N : ℕ) {ν : ℝ}
    (hν : ν ∈ Icc (0 : ℝ) (1 / 2)) :
    weightedArithMean ν x y +
        ∑ j ∈ Finset.Icc 1 N,
          sababhehWeight j (1 - 2 * ν) *
            sababhehDelta (fun t ↦ weightedGeomMean t x y) j (1 - 2 * ν) (1 / 2) 1 ≤
      weightedGeomMean ν x y + (1 - ν) * (√x - √y) ^ 2 := by
  have hrev := convex_secant_reverse_le_half zero_le_one
    (convexOn_Icc_weightedGeomMean hx hy) N hν
  rw [sababhehWeight_one_of_le_half hν,
    sababhehDelta_one_of_lt_one _ hν.1 (by linarith [hν.2]) 0 1] at hrev
  simp only [weightedGeomMean_zero, weightedGeomMean_one, ← weightedArithMean_def, mul_zero,
    zero_add, mul_one, ← geomMean_def] at hrev
  have hsq : x + y - 2 * geomMean x y = (√x - √y) ^ 2 := by
    rw [geomMean_eq_sqrt_mul_sqrt hx.le hy.le, sub_sq, sq_sqrt hx.le, sq_sqrt hy.le]; ring
  rwa [hsq] at hrev

/-- Reversed `N`-term dyadic Young inequality on `[1 / 2, 1]` for `0 < x`, `0 < y`, and `N : ℕ`. -/
theorem young_reverse_half_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (N : ℕ) {ν : ℝ}
    (hν : ν ∈ Icc ((1 : ℝ) / 2) 1) :
    weightedArithMean ν x y +
        ∑ j ∈ Finset.Icc 1 N,
          sababhehWeight j (2 - 2 * ν) *
            sababhehDelta (fun t ↦ weightedGeomMean t x y) j (2 - 2 * ν) 0 (1 / 2) ≤
      weightedGeomMean ν x y + ν * (√x - √y) ^ 2 := by
  have hrev := convex_secant_reverse_half_le_midpoint zero_le_one
    (convexOn_Icc_weightedGeomMean hx hy) N hν
  rw [sababhehWeight_one_of_half_le hν] at hrev
  simp only [weightedGeomMean_zero, weightedGeomMean_one, ← weightedArithMean_def, mul_zero,
    zero_add, mul_one, ← geomMean_def] at hrev
  have hsq : x + y - 2 * geomMean x y = (√x - √y) ^ 2 := by
    rw [geomMean_eq_sqrt_mul_sqrt hx.le hy.le, sub_sq, sq_sqrt hx.le, sq_sqrt hy.le]; ring
  rw [hsq] at hrev; linarith

/-- Reversed `N`-term dyadic arithmetic--harmonic mean inequality on `[0, 1 / 2]` for `0 < x`,
`0 < y`, and `N : ℕ`. -/
theorem arith_harm_reverse_le_half {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (N : ℕ) {ν : ℝ}
    (hν : ν ∈ Icc (0 : ℝ) (1 / 2)) :
    weightedArithMean ν x y +
        ∑ j ∈ Finset.Icc 1 N,
          sababhehWeight j (1 - 2 * ν) *
            sababhehDelta (fun t ↦ weightedHarmMean t x y) j (1 - 2 * ν) (1 / 2) 1 ≤
      weightedHarmMean ν x y + (1 - ν) * (x + y - 2 * harmMean x y) := by
  have hrev := convex_secant_reverse_le_half zero_le_one
    (convexOn_Icc_weightedHarmMean hx hy) N hν
  rw [sababhehWeight_one_of_le_half hν,
    sababhehDelta_one_of_lt_one _ hν.1 (by linarith [hν.2]) 0 1] at hrev
  simpa only [weightedHarmMean_zero, weightedHarmMean_one, ← weightedArithMean_def, mul_zero,
    zero_add, mul_one, ← harmMean_def] using hrev

/-- Reversed `N`-term dyadic arithmetic--harmonic mean inequality on `[1 / 2, 1]` for `0 < x`,
`0 < y`, and `N : ℕ`. -/
theorem arith_harm_reverse_half_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (N : ℕ) {ν : ℝ}
    (hν : ν ∈ Icc ((1 : ℝ) / 2) 1) :
    weightedArithMean ν x y +
        ∑ j ∈ Finset.Icc 1 N,
          sababhehWeight j (2 - 2 * ν) *
            sababhehDelta (fun t ↦ weightedHarmMean t x y) j (2 - 2 * ν) 0 (1 / 2) ≤
      weightedHarmMean ν x y + ν * (x + y - 2 * harmMean x y) := by
  have hrev := convex_secant_reverse_half_le_midpoint zero_le_one
    (convexOn_Icc_weightedHarmMean hx hy) N hν
  rw [sababhehWeight_one_of_half_le hν] at hrev
  simp only [weightedHarmMean_zero, weightedHarmMean_one, ← weightedArithMean_def, mul_zero,
    zero_add, mul_one, ← harmMean_def] at hrev
  linarith

private lemma sababhehDelta_eval_of_sababhehK (f : ℝ → ℝ) {j : ℕ} {μ a b : ℝ} {m : ℤ}
    (hm : sababhehK j μ = m) :
    sababhehDelta f j μ a b =
      f ((1 - (m : ℝ) / (2 : ℝ) ^ (j - 1)) * a + ((m : ℝ) / (2 : ℝ) ^ (j - 1)) * b) +
        f ((1 - ((m : ℝ) + 1) / (2 : ℝ) ^ (j - 1)) * a +
            (((m : ℝ) + 1) / (2 : ℝ) ^ (j - 1)) * b) -
        2 * f ((1 - (2 * (m : ℝ) + 1) / (2 : ℝ) ^ j) * a +
            ((2 * (m : ℝ) + 1) / (2 : ℝ) ^ j) * b) := by
  rw [sababhehDelta_def, sababhehNodeX_def, sababhehNodeY_def, sababhehNodeZ_def,
    sababhehAlpha_def, sababhehBeta_def, sababhehGamma_def, hm]

private lemma pow_rpow_eq {c r s : ℝ} (hc : 0 ≤ c) (n : ℕ) (h : (n : ℝ) * r = s) :
    (c ^ n) ^ r = c ^ s := by
  rw [← rpow_natCast, ← rpow_mul hc, h]

private lemma sababhehK_one_at_three_quarters :
    sababhehK 1 (1 - 2 * ((3 : ℝ) / 4)) = -1 := by
  rw [sababhehK_def, show (2 : ℝ) ^ (1 - 1) * (1 - 2 * (3 / 4)) = -1 / 2 by norm_num,
    Int.floor_eq_iff]
  norm_num

private lemma sababhehWeight_one_at_three_quarters :
    sababhehWeight 1 (1 - 2 * ((3 : ℝ) / 4)) = 1 / 2 := by
  rw [show (1 : ℝ) - 2 * (3 / 4) = -(1 / 2) by norm_num, sababhehWeight_neg le_rfl]
  exact sababhehWeight_one_of_le_half ⟨by norm_num, by norm_num⟩

/-- Counterexample showing that if `f(t) = x #_t y` is used in place of `t ↦ x !_t y` on the
right-hand side of the reversed arithmetic--harmonic inequality on `[0, 1 / 2]`, the inequality
fails at `x = 81`, `y = 1`, `ν = 3 / 8`, `N = 1`. -/
theorem exists_reversed_arith_harm_literal_false :
    ∃ x y ν : ℝ, 0 < x ∧ 0 < y ∧ ν ∈ Icc (0 : ℝ) (1 / 2) ∧
      weightedHarmMean ν x y + (1 - ν) * (x + y - 2 * harmMean x y) <
        weightedArithMean ν x y +
          ∑ j ∈ Finset.Icc 1 1,
            sababhehWeight j (1 - 2 * ν) *
              sababhehDelta (fun t ↦ weightedGeomMean t x y) j (1 - 2 * ν) (1 / 2) 1 := by
  refine ⟨81, 1, 3 / 8, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ?_⟩
  have hIcc : (Finset.Icc 1 1 : Finset ℕ) = {1} := by decide
  have hA1 : sababhehWeight 1 (1 - 2 * ((3 : ℝ) / 8)) = 1 / 4 := by
    rw [show (1 : ℝ) - 2 * (3 / 8) = 1 / 4 by norm_num]
    exact sababhehWeight_one_of_le_half ⟨by norm_num, by norm_num⟩
  have h81_half : (81 : ℝ) ^ ((1 : ℝ) - 1 / 2) = 9 := by
    rw [show (81 : ℝ) = (3 : ℝ) ^ (4 : ℕ) by norm_num,
      pow_rpow_eq (by norm_num) 4 (show (4 : ℝ) * (1 - 1 / 2) = 2 by norm_num)]; norm_num
  have h81_quarter : (81 : ℝ) ^ ((1 : ℝ) - 3 / 4) = 3 := by
    rw [show (81 : ℝ) = (3 : ℝ) ^ (4 : ℕ) by norm_num,
      pow_rpow_eq (by norm_num) 4 (show (4 : ℝ) * (1 - 3 / 4) = 1 by norm_num)]; norm_num
  have hΔ : sababhehDelta (fun t ↦ weightedGeomMean t 81 1) 1
      (1 - 2 * ((3 : ℝ) / 8)) (1 / 2) 1 = 4 := by
    rw [show (1 : ℝ) - 2 * (3 / 8) = 1 / 4 by norm_num,
      sababhehDelta_one_of_lt_one _ (by norm_num) (by norm_num) (1 / 2) 1,
      show ((1 : ℝ) / 2 + 1) / 2 = 3 / 4 by norm_num,
      weightedGeomMean_one, weightedGeomMean_def, weightedGeomMean_def, h81_half, h81_quarter]
    norm_num
  rw [hIcc, Finset.sum_singleton, hA1, hΔ, harmMean_def, weightedHarmMean_def,
    weightedHarmMean_def, weightedArithMean_def]
  norm_num

/-- Squared reversed `N`-term dyadic Young inequality on `[0, 1 / 2]` for `0 < x`, `0 < y`, and
`N : ℕ`. -/
theorem young_sq_reverse_le_half {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (N : ℕ) {ν : ℝ}
    (hν : ν ∈ Icc (0 : ℝ) (1 / 2)) :
    weightedArithMean ν x y ^ 2 +
        ∑ j ∈ Finset.Icc 1 N,
          sababhehWeight j (1 - 2 * ν) *
            sababhehDelta (fun t ↦ weightedGeomMean t x y ^ 2) j (1 - 2 * ν) (1 / 2) 1 ≤
      weightedGeomMean ν x y ^ 2 + (1 - ν) ^ 2 * (x - y) ^ 2 := by
  have hrev := logConvex_sq_reverse_le_half zero_le_one
    (logConvexOn_Icc_weightedGeomMean hx hy) N hν
  rw [sababhehDelta_one_of_lt_one _ hν.1 (by linarith [hν.2]) 0 1] at hrev
  simp only [weightedGeomMean_zero, weightedGeomMean_one, ← weightedArithMean_def, mul_zero,
    zero_add, mul_one, ← geomMean_def] at hrev
  rw [geomMean_sq_eq hx.le hy.le] at hrev; linarith

/-- Squared reversed `N`-term dyadic Young inequality on `[1 / 2, 1]` for `0 < x`, `0 < y`, and
`N : ℕ`. -/
theorem young_sq_reverse_half_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (N : ℕ) {ν : ℝ}
    (hν : ν ∈ Icc ((1 : ℝ) / 2) 1) :
    weightedArithMean ν x y ^ 2 +
        ∑ j ∈ Finset.Icc 1 N,
          sababhehWeight j (2 - 2 * ν) *
            sababhehDelta (fun t ↦ weightedGeomMean t x y ^ 2) j (2 - 2 * ν) 0 (1 / 2) ≤
      weightedGeomMean ν x y ^ 2 + ν ^ 2 * (x - y) ^ 2 := by
  have hrev := logConvex_sq_reverse_half_le_midpoint zero_le_one
    (logConvexOn_Icc_weightedGeomMean hx hy) N hν
  simp only [weightedGeomMean_zero, weightedGeomMean_one, ← weightedArithMean_def, mul_zero,
    zero_add, mul_one, ← geomMean_def] at hrev
  rw [geomMean_sq_eq hx.le hy.le] at hrev; linarith

/-- Counterexample showing that the `[0, 1 / 2]` squared reversed Young inequality fails if
extended to `0 ≤ ν ≤ 1`, witnessed at `x = 1`, `y = 4`, `ν = 3 / 4`, `N = 1` both for
`t ↦ weightedGeomMean t x y ^ 2` and for its `[0, 1]`-indicator extension. -/
theorem exists_young_sq_reverse_first_gt_half_false :
    ∃ x y ν : ℝ, 0 < x ∧ 0 < y ∧ ν ∈ Icc (0 : ℝ) 1 ∧
      weightedGeomMean ν x y ^ 2 + (1 - ν) ^ 2 * (x - y) ^ 2 <
        weightedArithMean ν x y ^ 2 +
          ∑ j ∈ Finset.Icc 1 1,
            sababhehWeight j (1 - 2 * ν) *
              sababhehDelta (fun t ↦ weightedGeomMean t x y ^ 2) j (1 - 2 * ν) (1 / 2) 1 ∧
      weightedGeomMean ν x y ^ 2 + (1 - ν) ^ 2 * (x - y) ^ 2 <
        weightedArithMean ν x y ^ 2 +
          ∑ j ∈ Finset.Icc 1 1,
            sababhehWeight j (1 - 2 * ν) *
              sababhehDelta ((Icc 0 1).indicator (fun t ↦ weightedGeomMean t x y ^ 2))
                j (1 - 2 * ν) (1 / 2) 1 := by
  refine ⟨1, 4, 3 / 4, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ?_⟩
  have hIcc : (Finset.Icc 1 1 : Finset ℕ) = {1} := by decide
  have hg_lhs : weightedGeomMean (3 / 4) 1 4 ^ 2 = 8 := by
    rw [weightedGeomMean_def, one_rpow, one_mul, ← rpow_natCast _ 2, ← rpow_mul (by norm_num),
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
      pow_rpow_eq (by norm_num) 2
        (show (2 : ℝ) * (3 / (2 : ℝ) ^ 2 * (2 : ℕ)) = 3 by norm_num)]; norm_num
  have hg_quarter : weightedGeomMean (1 / 4) 1 4 ^ 2 = 2 := by
    rw [weightedGeomMean_def, one_rpow, one_mul, ← rpow_natCast _ 2, ← rpow_mul (by norm_num),
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
      pow_rpow_eq (by norm_num) 2
        (show (2 : ℝ) * (1 / (2 : ℝ) ^ 2 * (2 : ℕ)) = 1 by norm_num)]; norm_num
  have hg_half : weightedGeomMean (1 / 2) 1 4 ^ 2 = 4 := by
    rw [← geomMean_def, geomMean_sq_eq (by norm_num) (by norm_num)]; norm_num
  have hΔ_raw : sababhehDelta (fun t ↦ weightedGeomMean t 1 4 ^ 2)
      1 (1 - 2 * ((3 : ℝ) / 4)) (1 / 2) 1 = 1 := by
    rw [sababhehDelta_eval_of_sababhehK _ sababhehK_one_at_three_quarters]
    norm_num [weightedGeomMean_zero, hg_half, hg_quarter]
  have hΔ_ind : sababhehDelta ((Icc 0 1).indicator (fun t ↦ weightedGeomMean t 1 4 ^ 2))
      1 (1 - 2 * ((3 : ℝ) / 4)) (1 / 2) 1 = 1 := by
    rw [sababhehDelta_eval_of_sababhehK _ sababhehK_one_at_three_quarters]
    norm_num [weightedGeomMean_zero, hg_half, hg_quarter]
  rw [hIcc, Finset.sum_singleton, Finset.sum_singleton, sababhehWeight_one_at_three_quarters,
    hΔ_raw, hΔ_ind, hg_lhs, weightedArithMean_def]
  exact ⟨by norm_num, by norm_num⟩

/-- Counterexample showing that writing `1 - 2 * ν` instead of `2 - 2 * ν` inside `sababhehDelta`
in the `[1 / 2, 1]` squared reversed Young inequality fails at `x = 16`, `y = 1`, `ν = 3 / 4`,
`N = 1`, both for `t ↦ weightedGeomMean t x y ^ 2` and for its `[0, 1]`-indicator extension. -/
theorem exists_young_sq_reverse_second_literal_false :
    ∃ x y ν : ℝ, 0 < x ∧ 0 < y ∧ ν ∈ Icc ((1 : ℝ) / 2) 1 ∧
      weightedGeomMean ν x y ^ 2 + ν ^ 2 * (x - y) ^ 2 <
        weightedArithMean ν x y ^ 2 +
          ∑ j ∈ Finset.Icc 1 1,
            sababhehWeight j (2 - 2 * ν) *
              sababhehDelta (fun t ↦ weightedGeomMean t x y ^ 2) j (1 - 2 * ν) 0 (1 / 2) ∧
      weightedGeomMean ν x y ^ 2 + ν ^ 2 * (x - y) ^ 2 <
        weightedArithMean ν x y ^ 2 +
          ∑ j ∈ Finset.Icc 1 1,
            sababhehWeight j (2 - 2 * ν) *
              sababhehDelta ((Icc 0 1).indicator (fun t ↦ weightedGeomMean t x y ^ 2))
                j (1 - 2 * ν) 0 (1 / 2) := by
  refine ⟨16, 1, 3 / 4, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ?_⟩
  have hIcc : (Finset.Icc 1 1 : Finset ℕ) = {1} := by decide
  have hA1 : sababhehWeight 1 (2 - 2 * ((3 : ℝ) / 4)) = 1 / 2 := by
    rw [show (2 : ℝ) - 2 * (3 / 4) = 1 / 2 by norm_num]
    exact sababhehWeight_one_of_le_half ⟨by norm_num, by norm_num⟩
  have hg_lhs : weightedGeomMean (3 / 4) 16 1 ^ 2 = 4 := by
    rw [weightedGeomMean_def, one_rpow, mul_one, show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num,
      pow_rpow_eq (by norm_num) 4 (show (4 : ℝ) * (1 - 3 / 4) = 1 by norm_num)]; norm_num
  have hg_neg_half : weightedGeomMean (-(1 / 2)) 16 1 ^ 2 = 4096 := by
    rw [weightedGeomMean_def, one_rpow, mul_one, show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num,
      pow_rpow_eq (by norm_num) 4 (show (4 : ℝ) * (1 - -(1 / 2)) = 6 by norm_num)]; norm_num
  have hg_neg_quarter : weightedGeomMean (-(1 / 4)) 16 1 ^ 2 = 1024 := by
    rw [weightedGeomMean_def, one_rpow, mul_one, show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num,
      pow_rpow_eq (by norm_num) 4 (show (4 : ℝ) * (1 - -(1 / 4)) = 5 by norm_num)]; norm_num
  have hΔ_raw : sababhehDelta (fun t ↦ weightedGeomMean t 16 1 ^ 2)
      1 (1 - 2 * ((3 : ℝ) / 4)) 0 (1 / 2) = 2304 := by
    rw [sababhehDelta_eval_of_sababhehK _ sababhehK_one_at_three_quarters]
    norm_num [weightedGeomMean_zero, hg_neg_half, hg_neg_quarter]
  have hΔ_ind : sababhehDelta ((Icc 0 1).indicator (fun t ↦ weightedGeomMean t 16 1 ^ 2))
      1 (1 - 2 * ((3 : ℝ) / 4)) 0 (1 / 2) = 256 := by
    rw [sababhehDelta_eval_of_sababhehK _ sababhehK_one_at_three_quarters]
    norm_num [weightedGeomMean_zero]
  rw [hIcc, Finset.sum_singleton, Finset.sum_singleton, hA1, hΔ_raw, hΔ_ind, hg_lhs,
    weightedArithMean_def]; exact ⟨by norm_num, by norm_num⟩

/-- Squared reversed `N`-term dyadic arithmetic--harmonic mean inequality on `[0, 1 / 2]` for
`0 < x`, `0 < y`, and `N : ℕ`. -/
theorem arith_harm_sq_reverse_le_half {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (N : ℕ) {ν : ℝ}
    (hν : ν ∈ Icc (0 : ℝ) (1 / 2)) :
    weightedArithMean ν x y ^ 2 +
        ∑ j ∈ Finset.Icc 1 N,
          sababhehWeight j (1 - 2 * ν) *
            sababhehDelta (fun t ↦ weightedHarmMean t x y ^ 2) j (1 - 2 * ν) (1 / 2) 1 ≤
      weightedHarmMean ν x y ^ 2 +
        2 * (1 - ν) ^ 2 * (arithMean (x ^ 2) (y ^ 2) - harmMean x y ^ 2) +
        2 * ν * (1 - ν) * (x * y - (2 * x * y / (x + y)) ^ 2) := by
  have hrev := logConvex_sq_reverse_le_half zero_le_one
    (logConvexOn_Icc_weightedHarmMean hx hy) N hν
  rw [sababhehDelta_one_of_lt_one _ hν.1 (by linarith [hν.2]) 0 1] at hrev
  simp only [weightedHarmMean_zero, weightedHarmMean_one, ← weightedArithMean_def, mul_zero,
    zero_add, mul_one, ← harmMean_def] at hrev
  have h1 : (1 - ν) ^ 2 * (x ^ 2 + y ^ 2 - 2 * harmMean x y ^ 2) =
      2 * (1 - ν) ^ 2 * (arithMean (x ^ 2) (y ^ 2) - harmMean x y ^ 2) := by
    rw [arithMean_eq_add_div_two]; ring
  rw [h1] at hrev; nth_rw 2 [harmMean_eq_two_mul_div_add hx hy] at hrev; exact hrev

/-- Squared reversed `N`-term dyadic arithmetic--harmonic mean inequality on `[1 / 2, 1]` for
`0 < x`, `0 < y`, and `N : ℕ`. -/
theorem arith_harm_sq_reverse_half_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (N : ℕ) {ν : ℝ}
    (hν : ν ∈ Icc ((1 : ℝ) / 2) 1) :
    weightedArithMean ν x y ^ 2 +
        ∑ j ∈ Finset.Icc 1 N,
          sababhehWeight j (2 - 2 * ν) *
            sababhehDelta (fun t ↦ weightedHarmMean t x y ^ 2) j (2 - 2 * ν) 0 (1 / 2) ≤
      weightedHarmMean ν x y ^ 2 +
        2 * ν ^ 2 * (arithMean (x ^ 2) (y ^ 2) - harmMean x y ^ 2) +
        2 * ν * (1 - ν) * (x * y - (2 * x * y / (x + y)) ^ 2) := by
  have hrev := logConvex_sq_reverse_half_le_midpoint zero_le_one
    (logConvexOn_Icc_weightedHarmMean hx hy) N hν
  simp only [weightedHarmMean_zero, weightedHarmMean_one, ← weightedArithMean_def, mul_zero,
    zero_add, mul_one, ← harmMean_def] at hrev
  have h1 : ν ^ 2 * (x ^ 2 + y ^ 2 - 2 * harmMean x y ^ 2) =
      2 * ν ^ 2 * (arithMean (x ^ 2) (y ^ 2) - harmMean x y ^ 2) := by
    rw [arithMean_eq_add_div_two]; ring
  rw [h1] at hrev; nth_rw 2 [harmMean_eq_two_mul_div_add hx hy] at hrev; exact hrev

/-- Counterexample showing that the `[0, 1 / 2]` squared reversed arithmetic--harmonic inequality
fails if extended to `0 ≤ ν ≤ 1`, witnessed at `x = 1`, `y = 4`, `ν = 3 / 4`, `N = 1` both for
`t ↦ weightedHarmMean t x y ^ 2` and for its `[0, 1]`-indicator extension. -/
theorem exists_arith_harm_sq_reverse_first_gt_half_false :
    ∃ x y ν : ℝ, 0 < x ∧ 0 < y ∧ ν ∈ Icc (0 : ℝ) 1 ∧
      weightedHarmMean ν x y ^ 2 +
          2 * (1 - ν) ^ 2 * (arithMean (x ^ 2) (y ^ 2) - harmMean x y ^ 2) +
          2 * ν * (1 - ν) * (x * y - (2 * x * y / (x + y)) ^ 2) <
        weightedArithMean ν x y ^ 2 +
          ∑ j ∈ Finset.Icc 1 1,
            sababhehWeight j (1 - 2 * ν) *
              sababhehDelta (fun t ↦ weightedHarmMean t x y ^ 2) j (1 - 2 * ν) (1 / 2) 1 ∧
      weightedHarmMean ν x y ^ 2 +
          2 * (1 - ν) ^ 2 * (arithMean (x ^ 2) (y ^ 2) - harmMean x y ^ 2) +
          2 * ν * (1 - ν) * (x * y - (2 * x * y / (x + y)) ^ 2) <
        weightedArithMean ν x y ^ 2 +
          ∑ j ∈ Finset.Icc 1 1,
            sababhehWeight j (1 - 2 * ν) *
              sababhehDelta ((Icc 0 1).indicator (fun t ↦ weightedHarmMean t x y ^ 2))
                j (1 - 2 * ν) (1 / 2) 1 := by
  refine ⟨1, 4, 3 / 4, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ?_⟩
  have hIcc : (Finset.Icc 1 1 : Finset ℕ) = {1} := by decide
  rw [hIcc, Finset.sum_singleton, Finset.sum_singleton, sababhehWeight_one_at_three_quarters,
    sababhehDelta_eval_of_sababhehK _ sababhehK_one_at_three_quarters,
    sababhehDelta_eval_of_sababhehK _ sababhehK_one_at_three_quarters]
  constructor <;>
    (simp only [arithMean_def, harmMean_def, weightedHarmMean_def, weightedArithMean_def]; norm_num)

/-- Counterexample showing that writing `1 - 2 * ν` instead of `2 - 2 * ν` inside `sababhehDelta`
in the `[1 / 2, 1]` squared reversed arithmetic--harmonic inequality fails at `x = 100`, `y = 1`,
`ν = 5 / 8`, `N = 2`, both for `t ↦ weightedHarmMean t x y ^ 2` and for its `[0, 1]`-indicator
extension. -/
theorem exists_arith_harm_sq_reverse_second_literal_false :
    ∃ x y ν : ℝ, 0 < x ∧ 0 < y ∧ ν ∈ Icc ((1 : ℝ) / 2) 1 ∧
      weightedHarmMean ν x y ^ 2 +
          2 * ν ^ 2 * (arithMean (x ^ 2) (y ^ 2) - harmMean x y ^ 2) +
          2 * ν * (1 - ν) * (x * y - (2 * x * y / (x + y)) ^ 2) <
        weightedArithMean ν x y ^ 2 +
          ∑ j ∈ Finset.Icc 1 2,
            sababhehWeight j (2 - 2 * ν) *
              sababhehDelta (fun t ↦ weightedHarmMean t x y ^ 2) j (1 - 2 * ν) 0 (1 / 2) ∧
      weightedHarmMean ν x y ^ 2 +
          2 * ν ^ 2 * (arithMean (x ^ 2) (y ^ 2) - harmMean x y ^ 2) +
          2 * ν * (1 - ν) * (x * y - (2 * x * y / (x + y)) ^ 2) <
        weightedArithMean ν x y ^ 2 +
          ∑ j ∈ Finset.Icc 1 2,
            sababhehWeight j (2 - 2 * ν) *
              sababhehDelta ((Icc 0 1).indicator (fun t ↦ weightedHarmMean t x y ^ 2))
                j (1 - 2 * ν) 0 (1 / 2) := by
  refine ⟨100, 1, 5 / 8, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ?_⟩
  have hIcc : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
  have hk1 : sababhehK 1 (1 - 2 * ((5 : ℝ) / 8)) = -1 := by
    rw [sababhehK_def, show (2 : ℝ) ^ (1 - 1) * (1 - 2 * (5 / 8)) = -1 / 4 by norm_num,
      Int.floor_eq_iff]; norm_num
  have hk2 : sababhehK 2 (1 - 2 * ((5 : ℝ) / 8)) = -1 := by
    rw [sababhehK_def, show (2 : ℝ) ^ (2 - 1) * (1 - 2 * (5 / 8)) = -1 / 2 by norm_num,
      Int.floor_eq_iff]; norm_num
  have hA1 : sababhehWeight 1 (2 - 2 * ((5 : ℝ) / 8)) = 1 / 4 := by
    rw [show (2 : ℝ) - 2 * (5 / 8) = 3 / 4 by norm_num,
      sababhehWeight_one_of_half_le ⟨by norm_num, by norm_num⟩]; norm_num
  have hA2 : sababhehWeight 2 (2 - 2 * ((5 : ℝ) / 8)) = 1 / 2 := by
    rw [sababhehWeight_eq_distToInt (by decide),
      show (2 : ℝ) ^ (2 - 1) * (2 - 2 * (5 / 8)) = 1 / 2 + (1 : ℤ) by push_cast; norm_num,
      distToInt_add_intCast, distToInt_half]
  rw [hIcc, Finset.sum_pair (by decide), Finset.sum_pair (by decide), hA1, hA2,
    sababhehDelta_eval_of_sababhehK _ hk1, sababhehDelta_eval_of_sababhehK _ hk2,
    sababhehDelta_eval_of_sababhehK _ hk1, sababhehDelta_eval_of_sababhehK _ hk2]
  constructor <;>
    (simp only [arithMean_def, harmMean_def, weightedHarmMean_def, weightedArithMean_def]; norm_num)

end Papers.arxiv_1606_06845
