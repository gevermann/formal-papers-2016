module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhijit Banerjee, Bikash Chakraborty, "On
   the Generalizations of Br\"{u}ck Conjecture", arXiv:1608.02543,
   https://arxiv.org/abs/1608.02543, DOI: https://doi.org/10.4134/CKMS.2016.31.2.311. Original
   paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1608_02543.CountingDefs
public import Papers.arxiv_1608_02543.DiffPolyDefs
public import Papers.arxiv_1608_02543.ExampleHelpers

import PaperLib.Analysis.MeromorphicDifference.GrowthOrder
import PaperLib.Analysis.Nevanlinna.Yamanoi
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Special Function Analytic and Nevanlinna Helpers for Examples and Refutations

Provides shared analyticity, non-constancy, characteristic, and counting bounds for:
* `Complex.sin`, `Complex.cos`, and `fun z ↦ Complex.sin z ^ 2`;
* `fun z ↦ c * Complex.exp (k * z)` and `fun z ↦ Complex.exp ((a : ℂ) * Complex.I * z)`;
* `fun z ↦ (Complex.exp z + 1)⁻¹` and `fun z ↦ Complex.exp z / (Complex.exp z + 1)`.

## Main declarations

* `analyticOnNhd_csin`, `analyticOnNhd_ccos`, `nonConstantMeromorphic_csin`,
  `nonConstantMeromorphic_ccos`, `nonConstantMeromorphic_csin_sq`,
  `analyticOrderAt_csin`, `analyticOrderAt_ccos`,
  `characteristic_csin_top_le`, `logCounting_csin_zero_ge`, `logCounting_ccos_zero_ge`.
* `characteristic_cexp_mul_I_top`, `characteristic_const_mul_cexp_linear_ge`.
* `codiscrete_exp_add_one_ne_zero`, `nonConstantMeromorphic_inv_exp_add_one`,
  `nonConstantMeromorphic_exp_div_exp_add_one`, `hasDerivAt_inv_exp_add_one`,
  `iteratedDeriv_two_inv_exp_add_one`, `hasDerivAt_exp_div_exp_add_one`,
  `iteratedDeriv_two_exp_div_exp_add_one_eventuallyEq`, `characteristic_inv_exp_add_one_le`,
  `characteristic_exp_div_exp_add_one_le`, `poleMultiplicity_inv_exp_add_one`,
  `truncatedLogCounting_inv_exp_add_one_eq`, `truncatedLogCounting_exp_div_exp_add_one_eq`,
  `logCounting_inv_exp_add_one_ge`.

## Source correspondence

* Supports `main.tex` (Examples 1.4–1.15 and Lemma 2.8 refutation).
-/

public section

open Filter MeasureTheory MeromorphicOn Metric Real Set Topology ValueDistribution

namespace Papers.arxiv_1608_02543

/-! ### Section 1: Trigonometric Helpers (`sin`, `cos`, `sin^2`) -/

/-- `Complex.sin` is analytic everywhere on `ℂ`. -/
theorem analyticOnNhd_csin : AnalyticOnNhd ℂ Complex.sin univ :=
  Complex.differentiable_sin.differentiableOn.analyticOnNhd isOpen_univ

/-- `Complex.cos` is analytic everywhere on `ℂ`. -/
theorem analyticOnNhd_ccos : AnalyticOnNhd ℂ Complex.cos univ :=
  Complex.differentiable_cos.differentiableOn.analyticOnNhd isOpen_univ

/-- `Complex.sin` is a non-constant meromorphic function. -/
theorem nonConstantMeromorphic_csin : NonConstantMeromorphic Complex.sin := by
  refine nonConstantMeromorphic_of_values (meromorphic_of_analyticOnNhd analyticOnNhd_csin)
    (Complex.differentiable_sin.analyticAt 0)
    (Complex.differentiable_sin.analyticAt (Real.pi / 2 : ℂ)) ?_
  simp

/-- `Complex.cos` is a non-constant meromorphic function. -/
theorem nonConstantMeromorphic_ccos : NonConstantMeromorphic Complex.cos := by
  refine nonConstantMeromorphic_of_values (meromorphic_of_analyticOnNhd analyticOnNhd_ccos)
    (Complex.differentiable_cos.analyticAt 0)
    (Complex.differentiable_cos.analyticAt (Real.pi / 2 : ℂ)) ?_
  simp

/-- `fun z ↦ Complex.sin z ^ 2` is a non-constant meromorphic function. -/
theorem nonConstantMeromorphic_csin_sq :
    NonConstantMeromorphic (fun z : ℂ ↦ Complex.sin z ^ 2) := by
  have hd : Differentiable ℂ (fun z : ℂ ↦ Complex.sin z ^ 2) := Complex.differentiable_sin.pow 2
  refine nonConstantMeromorphic_of_values
    (meromorphic_of_analyticOnNhd (hd.differentiableOn.analyticOnNhd isOpen_univ))
    (hd.analyticAt 0) (hd.analyticAt (Real.pi / 2 : ℂ)) ?_
  simp

/-- Analytic order of `Complex.sin` at any `z : ℂ`. -/
theorem analyticOrderAt_csin (z : ℂ) :
    analyticOrderAt Complex.sin z = if Complex.sin z = 0 then 1 else 0 := by
  by_cases hz : Complex.sin z = 0
  · simp only [hz, ↓reduceIte]
    have hcos : Complex.cos z ≠ 0 := by
      rcases Complex.sin_eq_zero_iff_cos_eq.mp hz with hc | hc <;> simp [hc]
    exact Complex.analyticAt_sin.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz
      (by rw [Complex.deriv_sin]; exact hcos)
  · simp only [hz, ↓reduceIte]
    exact Complex.analyticAt_sin.analyticOrderAt_eq_zero.mpr hz

/-- Analytic order of `Complex.cos` at any `z : ℂ`. -/
theorem analyticOrderAt_ccos (z : ℂ) :
    analyticOrderAt Complex.cos z = if Complex.cos z = 0 then 1 else 0 := by
  by_cases hz : Complex.cos z = 0
  · simp only [hz, ↓reduceIte]
    have hsin : Complex.sin z ≠ 0 := by
      intro hs
      have h1 := Complex.sin_sq_add_cos_sq z
      rw [hs, hz] at h1
      norm_num at h1
    exact Complex.analyticAt_cos.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz
      (by rw [Complex.deriv_cos]; exact neg_ne_zero.mpr hsin)
  · simp only [hz, ↓reduceIte]
    exact Complex.analyticAt_cos.analyticOrderAt_eq_zero.mpr hz

/-- Linear upper bound on `characteristic Complex.sin ⊤ r`. -/
theorem characteristic_csin_top_le {r : ℝ} (hr : 0 ≤ r) :
    characteristic Complex.sin ⊤ r ≤ r + Real.log 2 := by
  rw [characteristic_top_eq_proximity_of_differentiable Complex.differentiable_sin r, proximity_top]
  have hnorm : ∀ z : ℂ, ‖Complex.sin z‖ ≤ 2 * Real.exp ‖z‖ := fun z ↦ by
    rw [Complex.sin_eq]
    have hre1 : |Real.sin z.re| ≤ 1 := Real.abs_sin_le_one z.re
    have hre2 : |Real.cos z.re| ≤ 1 := Real.abs_cos_le_one z.re
    have him : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    have hcosh : ‖(Real.cosh z.im : ℂ)‖ ≤ Real.exp ‖z‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos z.im).le, Real.cosh_eq]
      have h1 : Real.exp z.im ≤ Real.exp ‖z‖ :=
        Real.exp_le_exp.mpr ((le_abs_self z.im).trans him)
      have h2 : Real.exp (-z.im) ≤ Real.exp ‖z‖ :=
        Real.exp_le_exp.mpr ((neg_le_abs z.im).trans him)
      linarith
    have hsinh : ‖(Real.sinh z.im : ℂ)‖ ≤ Real.exp ‖z‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, Real.sinh_eq, abs_div, abs_two,
        div_le_iff₀ two_pos, abs_le]
      have h1 : Real.exp z.im ≤ Real.exp ‖z‖ :=
        Real.exp_le_exp.mpr ((le_abs_self z.im).trans him)
      have h2 : Real.exp (-z.im) ≤ Real.exp ‖z‖ :=
        Real.exp_le_exp.mpr ((neg_le_abs z.im).trans him)
      constructor <;> linarith [Real.exp_pos z.im, Real.exp_pos (-z.im)]
    have htri :
        ‖(Complex.sin ↑z.re * Complex.cosh ↑z.im : ℂ) +
          Complex.cos ↑z.re * Complex.sinh ↑z.im * Complex.I‖ ≤
          ‖(Complex.sin ↑z.re * Complex.cosh ↑z.im : ℂ)‖ +
            ‖Complex.cos ↑z.re * Complex.sinh ↑z.im * Complex.I‖ :=
      norm_add_le _ _
    have hterm1 : ‖(Complex.sin ↑z.re * Complex.cosh ↑z.im : ℂ)‖ =
        |Real.sin z.re| * ‖(Real.cosh z.im : ℂ)‖ := by
      rw [norm_mul, ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_cosh]
    have hterm2 : ‖Complex.cos ↑z.re * Complex.sinh ↑z.im * Complex.I‖ =
        |Real.cos z.re| * ‖(Real.sinh z.im : ℂ)‖ := by
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_cos, Complex.norm_real,
        Real.norm_eq_abs, Complex.ofReal_sinh]
    rw [hterm1, hterm2] at htri
    calc ‖Complex.sin ↑z.re * Complex.cosh ↑z.im +
          Complex.cos ↑z.re * Complex.sinh ↑z.im * Complex.I‖
        ≤ |Real.sin z.re| * ‖(Real.cosh z.im : ℂ)‖ +
          |Real.cos z.re| * ‖(Real.sinh z.im : ℂ)‖ := htri
      _ ≤ 1 * Real.exp ‖z‖ + 1 * Real.exp ‖z‖ :=
          add_le_add (mul_le_mul hre1 hcosh (norm_nonneg _) zero_le_one)
            (mul_le_mul hre2 hsinh (norm_nonneg _) zero_le_one)
      _ = 2 * Real.exp ‖z‖ := by ring
  have hle : ∀ z ∈ sphere (0 : ℂ) |r|,
      Real.posLog ‖Complex.sin z‖ ≤ r + Real.log 2 := fun z hz ↦ by
    rw [mem_sphere_zero_iff_norm, abs_of_nonneg hr] at hz
    have hbd : ‖Complex.sin z‖ ≤ 2 * Real.exp r := by simpa [hz] using hnorm z
    have hge1 : 1 ≤ 2 * Real.exp r := by linarith [Real.one_le_exp hr]
    refine (Real.posLog_le_posLog (by linarith [norm_nonneg (Complex.sin z)]) hbd).trans_eq ?_
    rw [Real.posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; exact hge1),
      Real.log_mul two_ne_zero (Real.exp_pos r).ne', Real.log_exp, add_comm]
  have hint : CircleIntegrable (fun z ↦ Real.posLog ‖Complex.sin z‖) 0 r :=
    (Real.continuous_posLog.comp Complex.continuous_sin.norm).continuousOn.circleIntegrable'
  calc circleAverage (fun z ↦ Real.posLog ‖Complex.sin z‖) 0 r
      ≤ circleAverage (fun _ ↦ r + Real.log 2) 0 r :=
        circleAverage_mono hint (circleIntegrable_const _ _ _) hle
    _ = r + Real.log 2 := circleAverage_const _ _ _

/-- Linear lower bound on `logCounting Complex.sin 0 r` for `4 * π ≤ r`. -/
theorem logCounting_csin_zero_ge {r : ℝ} (hr : 4 * Real.pi ≤ r) :
    (r / Real.pi - 1) / 2 ≤ ValueDistribution.logCounting Complex.sin 0 r := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : 2 < Real.pi := by linarith [Real.pi_gt_three]
  let ρ : ℝ := r / 2
  have hρ1 : 1 ≤ ρ := by dsimp [ρ]; linarith
  have hρr : ρ < r := by dsimp [ρ]; linarith
  let N : ℕ := Nat.floor (ρ / Real.pi)
  let s : Finset ℂ := (Finset.Icc (-(N : ℤ)) (N : ℤ)).image fun n : ℤ ↦ ((n * Real.pi : ℝ) : ℂ)
  have hs_card : (r / Real.pi - 1) ≤ (s.card : ℝ) := by
    have hinj : Function.Injective fun n : ℤ ↦ ((n * Real.pi : ℝ) : ℂ) := by
      intro m n h
      have hre := congrArg Complex.re h
      rw [Complex.ofReal_re, Complex.ofReal_re] at hre
      exact_mod_cast (mul_right_cancel₀ hpi.ne' hre)
    rw [Finset.card_image_of_injective _ hinj, Int.card_Icc]
    have hfl : ρ / Real.pi - 1 < (N : ℝ) := Nat.sub_one_lt_floor (ρ / Real.pi)
    have hcast : (((N : ℤ) + 1 - -(N : ℤ)).toNat : ℝ) = 2 * (N : ℝ) + 1 := by
      have h0 : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
      exact_mod_cast h0
    have h2rho : 2 * (ρ / Real.pi) = r / Real.pi := by dsimp [ρ]; ring
    rw [hcast]
    linarith [hfl, h2rho]
  have hs_ball : ∀ z ∈ s, ‖z‖ ≤ ρ := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨n, hn, rfl⟩
    rw [Finset.mem_Icc] at hn
    have hn_abs : |(n : ℝ)| ≤ (N : ℝ) := by
      rw [abs_le]
      exact ⟨by exact_mod_cast hn.1, by exact_mod_cast hn.2⟩
    have hN_le : (N : ℝ) ≤ ρ / Real.pi := Nat.floor_le (div_nonneg (by positivity) hpi.le)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hpi]
    calc |(n : ℝ)| * Real.pi ≤ (N : ℝ) * Real.pi := mul_le_mul_of_nonneg_right hn_abs hpi.le
      _ ≤ (ρ / Real.pi) * Real.pi := mul_le_mul_of_nonneg_right hN_le hpi.le
      _ = ρ := div_mul_cancel₀ ρ hpi.ne'
  have hs_pos : ∀ z ∈ s, 1 ≤ divisor Complex.sin univ z := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨n, _, rfl⟩
    have hsin : Complex.sin ((n * Real.pi : ℝ) : ℂ) = 0 := by
      rw [Complex.sin_eq_zero_iff]
      exact ⟨n, by push_cast; rfl⟩
    have hord : analyticOrderAt Complex.sin ((n * Real.pi : ℝ) : ℂ) = 1 := by
      rw [analyticOrderAt_csin]
      simp only [hsin, ↓reduceIte]
    rw [analyticOnNhd_csin.divisor_apply (mem_univ _), hord]
    rfl
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log (r / ρ) := by
    have hdiv : r / ρ = 2 := by dsimp [ρ]; field_simp [show r ≠ 0 by linarith]
    rw [hdiv]
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hbd := card_subset_le_logCounting_zero hρ1 hρr hs_ball hs_pos
  have hmul : (r / Real.pi - 1) / 2 ≤ (s.card : ℝ) * Real.log (r / ρ) := by
    have hcs : 0 ≤ (s.card : ℝ) := Nat.cast_nonneg _
    nlinarith [hs_card, hlog2]
  exact hmul.trans hbd

/-- Linear lower bound on `logCounting Complex.cos 0 r` for `4 * π ≤ r`. -/
theorem logCounting_ccos_zero_ge {r : ℝ} (hr : 4 * Real.pi ≤ r) :
    (r / Real.pi - 3) / 2 ≤ ValueDistribution.logCounting Complex.cos 0 r := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : 2 < Real.pi := by linarith [Real.pi_gt_three]
  let ρ : ℝ := r / 2
  have hρ1 : 1 ≤ ρ := by dsimp [ρ]; linarith
  have hρr : ρ < r := by dsimp [ρ]; linarith
  let N : ℕ := Nat.floor (ρ / Real.pi - 1)
  let s : Finset ℂ := (Finset.Icc (-(N : ℤ)) (N : ℤ)).image
    fun n : ℤ ↦ (((2 * (n : ℝ) + 1) * Real.pi / 2 : ℝ) : ℂ)
  have hs_card : (r / Real.pi - 3) ≤ (s.card : ℝ) := by
    have hinj : Function.Injective fun n : ℤ ↦ (((2 * (n : ℝ) + 1) * Real.pi / 2 : ℝ) : ℂ) := by
      intro m n h
      have hre := congrArg Complex.re h
      rw [Complex.ofReal_re, Complex.ofReal_re] at hre
      have h1 : (2 * (m : ℝ) + 1) * Real.pi = (2 * (n : ℝ) + 1) * Real.pi := by linarith
      have h2 := mul_right_cancel₀ hpi.ne' h1
      exact_mod_cast (by linarith : (m : ℝ) = n)
    rw [Finset.card_image_of_injective _ hinj, Int.card_Icc]
    have hfl : ρ / Real.pi - 2 < (N : ℝ) := by
      linarith [Nat.sub_one_lt_floor (ρ / Real.pi - 1)]
    have hcast : (((N : ℤ) + 1 - -(N : ℤ)).toNat : ℝ) = 2 * (N : ℝ) + 1 := by
      have h0 : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
      exact_mod_cast h0
    have h2rho : 2 * (ρ / Real.pi) = r / Real.pi := by dsimp [ρ]; ring
    rw [hcast]
    linarith [hfl, h2rho]
  have hs_ball : ∀ z ∈ s, ‖z‖ ≤ ρ := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨n, hn, rfl⟩
    rw [Finset.mem_Icc] at hn
    have hn_abs : |2 * (n : ℝ) + 1| ≤ 2 * (N : ℝ) + 1 := by
      rw [abs_le]
      have h1 : -(N : ℝ) ≤ n := by exact_mod_cast hn.1
      have h2 : (n : ℝ) ≤ N := by exact_mod_cast hn.2
      constructor <;> linarith
    have hN_le : (N : ℝ) ≤ ρ / Real.pi - 1 := by
      refine Nat.floor_le ?_
      have : 2 * Real.pi ≤ ρ := by dsimp [ρ]; linarith
      have : 1 ≤ ρ / Real.pi := (one_le_div hpi).mpr (by linarith)
      linarith
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two, abs_mul, abs_of_pos hpi]
    calc |2 * (n : ℝ) + 1| * Real.pi / 2 ≤ (2 * (N : ℝ) + 1) * Real.pi / 2 := by gcongr
      _ ≤ (2 * (ρ / Real.pi - 1) + 1) * Real.pi / 2 := by gcongr
      _ = ρ - Real.pi / 2 := by field_simp [hpi.ne']; ring
      _ ≤ ρ := by linarith
  have hs_pos : ∀ z ∈ s, 1 ≤ divisor Complex.cos univ z := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨n, _, rfl⟩
    have hcos : Complex.cos (((2 * (n : ℝ) + 1) * Real.pi / 2 : ℝ) : ℂ) = 0 := by
      rw [Complex.cos_eq_zero_iff]
      exact ⟨n, by push_cast; ring⟩
    have hord : analyticOrderAt Complex.cos (((2 * (n : ℝ) + 1) * Real.pi / 2 : ℝ) : ℂ) = 1 := by
      rw [analyticOrderAt_ccos]
      simp only [hcos, ↓reduceIte]
    rw [analyticOnNhd_ccos.divisor_apply (mem_univ _), hord]
    rfl
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log (r / ρ) := by
    have hdiv : r / ρ = 2 := by dsimp [ρ]; field_simp [show r ≠ 0 by linarith]
    rw [hdiv]
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hbd := card_subset_le_logCounting_zero hρ1 hρr hs_ball hs_pos
  have hmul : (r / Real.pi - 3) / 2 ≤ (s.card : ℝ) * Real.log (r / ρ) := by
    have hcs : 0 ≤ (s.card : ℝ) := Nat.cast_nonneg _
    nlinarith [hs_card, hlog2]
  exact hmul.trans hbd

/-! ### Section 2: Exponential Characteristic Helpers -/

/-- Exact characteristic `T(r, exp (a * I * z)) = |a| * r / π` for `a : ℝ` and `0 ≤ r`. -/
theorem characteristic_cexp_mul_I_top (a : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    characteristic (fun z : ℂ ↦ Complex.exp ((a : ℂ) * Complex.I * z)) ⊤ r =
      |a| * r / Real.pi := by
  have hdiff : Differentiable ℂ (fun z : ℂ ↦ Complex.exp ((a : ℂ) * Complex.I * z)) :=
    Complex.differentiable_exp.comp (differentiable_const _ |>.mul differentiable_id)
  rw [characteristic_top_eq_proximity_of_differentiable hdiff r, proximity_top, circleAverage_def,
    smul_eq_mul]
  have hre : ∀ θ : ℝ, ((a : ℂ) * Complex.I * circleMap 0 r θ).re = -(a * r * Real.sin θ) :=
    fun θ ↦ by
      simp [circleMap, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      ring
  have hfn : (fun θ : ℝ ↦ Real.posLog ‖Complex.exp ((a : ℂ) * Complex.I * circleMap 0 r θ)‖) =
      fun θ : ℝ ↦ max (-(a * r * Real.sin θ)) 0 := by
    ext θ
    rw [Complex.norm_exp, hre θ, Real.posLog_def, Pi.sup_apply, Pi.zero_apply, Real.log_exp,
      max_comm]
  rw [hfn]
  have hcont : Continuous fun θ : ℝ ↦ max (-(a * r * Real.sin θ)) 0 :=
    ((continuous_const.mul continuous_sin).neg).max continuous_const
  have h1 : IntervalIntegrable (fun θ : ℝ ↦ max (-(a * r * Real.sin θ)) 0)
      MeasureTheory.volume 0 Real.pi := hcont.intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun θ : ℝ ↦ max (-(a * r * Real.sin θ)) 0)
      MeasureTheory.volume Real.pi (2 * Real.pi) := hcont.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  rcases le_or_gt 0 a with ha | ha
  · have hi1 : ∫ θ in (0 : ℝ)..Real.pi, max (-(a * r * Real.sin θ)) 0 = 0 := by
      have hcongr : ∫ θ in (0 : ℝ)..Real.pi, max (-(a * r * Real.sin θ)) 0 =
          ∫ _ in (0 : ℝ)..Real.pi, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
        rw [uIcc_of_le Real.pi_pos.le] at hθ
        exact max_eq_right (neg_nonpos.mpr (mul_nonneg (mul_nonneg ha hr)
          (Real.sin_nonneg_of_mem_Icc ⟨hθ.1, hθ.2⟩)))
      rw [hcongr, intervalIntegral.integral_zero]
    have hi2 : ∫ θ in Real.pi..(2 * Real.pi), max (-(a * r * Real.sin θ)) 0 = 2 * a * r := by
      have hcongr : ∫ θ in Real.pi..(2 * Real.pi), max (-(a * r * Real.sin θ)) 0 =
          ∫ θ in Real.pi..(2 * Real.pi), -(a * r) * Real.sin θ := by
        refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
        rw [uIcc_of_le (by linarith [Real.pi_pos] : Real.pi ≤ 2 * Real.pi)] at hθ
        have hsin : Real.sin θ ≤ 0 := by
          have hs := Real.sin_nonneg_of_mem_Icc (x := θ - Real.pi)
            ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
          rwa [Real.sin_sub_pi, neg_nonneg] at hs
        have hnn : 0 ≤ -(a * r * Real.sin θ) := by
          simpa [mul_neg] using mul_nonneg (mul_nonneg ha hr) (neg_nonneg.mpr hsin)
        rw [max_eq_left hnn]
        ring
      rw [hcongr, intervalIntegral.integral_const_mul, integral_sin, Real.cos_pi,
        Real.cos_two_pi]
      ring
    rw [hi1, hi2, zero_add, abs_of_nonneg ha]
    field_simp [Real.pi_pos.ne']
  · have hi1 : ∫ θ in (0 : ℝ)..Real.pi, max (-(a * r * Real.sin θ)) 0 = 2 * (-a) * r := by
      have hcongr : ∫ θ in (0 : ℝ)..Real.pi, max (-(a * r * Real.sin θ)) 0 =
          ∫ θ in (0 : ℝ)..Real.pi, (-a * r) * Real.sin θ := by
        refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
        rw [uIcc_of_le Real.pi_pos.le] at hθ
        have hsin := Real.sin_nonneg_of_mem_Icc ⟨hθ.1, hθ.2⟩
        have hnn : 0 ≤ -(a * r * Real.sin θ) := by
          simpa using mul_nonneg (mul_nonneg (neg_nonneg.mpr ha.le) hr) hsin
        rw [max_eq_left hnn]
        ring
      rw [hcongr, intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero,
        Real.cos_pi]
      ring
    have hi2 : ∫ θ in Real.pi..(2 * Real.pi), max (-(a * r * Real.sin θ)) 0 = 0 := by
      have hcongr : ∫ θ in Real.pi..(2 * Real.pi), max (-(a * r * Real.sin θ)) 0 =
          ∫ _ in Real.pi..(2 * Real.pi), (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
        rw [uIcc_of_le (by linarith [Real.pi_pos] : Real.pi ≤ 2 * Real.pi)] at hθ
        have hsin : Real.sin θ ≤ 0 := by
          have hs := Real.sin_nonneg_of_mem_Icc (x := θ - Real.pi)
            ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
          rwa [Real.sin_sub_pi, neg_nonneg] at hs
        have hnp : -(a * r * Real.sin θ) ≤ 0 := by
          simpa using neg_nonpos.mpr
            (mul_nonneg (mul_nonneg (neg_nonneg.mpr ha.le) hr) (neg_nonneg.mpr hsin))
        exact max_eq_right hnp
      rw [hcongr, intervalIntegral.integral_zero]
    rw [hi1, hi2, add_zero, abs_of_neg ha]
    field_simp [Real.pi_pos.ne']

/-- Linear lower bound on `characteristic (fun z ↦ c * Complex.exp (k * z)) ⊤ r` for `c, k ≠ 0`. -/
theorem characteristic_const_mul_cexp_linear_ge {c k : ℂ} (hc : c ≠ 0) (hk : k ≠ 0) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ r : ℝ, R₀ ≤ r →
      (‖k‖ / 12 : ℝ) * r ≤ characteristic (fun z : ℂ ↦ c * Complex.exp (k * z)) ⊤ r := by
  have hk_pos : 0 < ‖k‖ := norm_pos_iff.mpr hk
  let R₀ : ℝ := max 1 (4 * (|Real.log ‖c‖| + 1) / ‖k‖)
  refine ⟨R₀, le_max_left _ _, fun r hr ↦ ?_⟩
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
  have hr_bd : 4 * (|Real.log ‖c‖| + 1) / ‖k‖ ≤ r := (le_max_right _ _).trans hr
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hdiff : Differentiable ℂ (fun z : ℂ ↦ c * Complex.exp (k * z)) :=
    differentiable_const c |>.mul (Complex.differentiable_exp.comp (differentiable_const k |>.mul
      differentiable_id))
  let w : ℂ := ((r / (2 * ‖k‖) : ℝ) : ℂ) * starRingEnd ℂ k
  have hw_norm : ‖w‖ = r / 2 := by
    dsimp [w]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_conj]
    field_simp [hk_pos.ne']
  have hbound := posLog_norm_le_characteristic_of_differentiable hdiff w (R := r)
    (by rw [hw_norm]; linarith)
  have hrat : (r + ‖w‖) / (r - ‖w‖) = 3 := by
    rw [hw_norm]
    field_simp [hr_pos.ne']
    ring
  have hkw : k * w = ((r / 2 * ‖k‖ : ℝ) : ℂ) := by
    dsimp [w]
    calc k * (((r / (2 * ‖k‖) : ℝ) : ℂ) * starRingEnd ℂ k)
        = ((r / (2 * ‖k‖) : ℝ) : ℂ) * (k * starRingEnd ℂ k) := by ring
      _ = ((r / (2 * ‖k‖) : ℝ) : ℂ) * ((‖k‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj', ← Complex.ofReal_pow]
      _ = ((r / 2 * ‖k‖ : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul]
          congr 1
          field_simp [hk_pos.ne']
  have hnorm_gw : ‖c * Complex.exp (k * w)‖ = ‖c‖ * Real.exp (r / 2 * ‖k‖) := by
    rw [norm_mul, hkw, Complex.norm_exp, Complex.ofReal_re]
  have hlog_ge : r * ‖k‖ / 4 ≤ Real.log ‖c * Complex.exp (k * w)‖ := by
    rw [hnorm_gw, Real.log_mul (norm_ne_zero_iff.mpr hc) (Real.exp_pos _).ne', Real.log_exp]
    have hmul : 4 * (|Real.log ‖c‖| + 1) ≤ r * ‖k‖ := (div_le_iff₀ hk_pos).mp hr_bd
    have hneg : -|Real.log ‖c‖| ≤ Real.log ‖c‖ := neg_abs_le _
    linarith
  have hpos_ge : r * ‖k‖ / 4 ≤ Real.posLog ‖c * Complex.exp (k * w)‖ := by
    rw [Real.posLog_def, Pi.sup_apply, Pi.zero_apply]
    exact hlog_ge.trans (le_max_right _ _)
  rw [hrat] at hbound
  linarith

/-! ### Section 3: Logistic Helpers `(exp z + 1)⁻¹` and `exp z / (exp z + 1)` -/

/-- `Complex.exp z + 1 ≠ 0` codiscretely on `ℂ`. -/
theorem codiscrete_exp_add_one_ne_zero :
    ∀ᶠ z : ℂ in codiscrete ℂ, Complex.exp z + 1 ≠ 0 := by
  have hm : Meromorphic (fun z : ℂ ↦ Complex.exp z + 1) :=
    fun z ↦ ((Complex.differentiable_exp.add (differentiable_const 1)).analyticAt z).meromorphicAt
  refine codiscrete_ne_zero_of_ne_top hm (z := 0) ?_
  have h0 : Complex.exp 0 + 1 ≠ 0 := by norm_num
  have ha : AnalyticAt ℂ (fun z : ℂ ↦ Complex.exp z + 1) 0 :=
    (Complex.differentiable_exp.add (differentiable_const 1)).analyticAt 0
  rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_zero.mpr h0]
  simp

/-- `(Complex.exp z + 1)⁻¹` is non-constant meromorphic on `ℂ`. -/
theorem nonConstantMeromorphic_inv_exp_add_one :
    NonConstantMeromorphic (fun z : ℂ ↦ (Complex.exp z + 1)⁻¹) := by
  have h0 : Complex.exp 0 + 1 ≠ 0 := by norm_num
  have h1 : Complex.exp 1 + 1 ≠ 0 := by
    intro heq
    have hre := congr_arg Complex.re heq
    rw [Complex.add_re, Complex.one_re, ← Complex.ofReal_one, ← Complex.ofReal_exp,
      Complex.ofReal_re, Complex.zero_re] at hre
    linarith [Real.exp_pos 1]
  have hm : Meromorphic (fun z : ℂ ↦ (Complex.exp z + 1)⁻¹) :=
    Meromorphic.inv fun z ↦
      ((Complex.differentiable_exp.add (differentiable_const 1)).analyticAt z).meromorphicAt
  have ha_den : ∀ z : ℂ, AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp w + 1) z := fun z ↦
    (Complex.differentiable_exp.add (differentiable_const 1)).analyticAt z
  refine nonConstantMeromorphic_of_values hm ((ha_den 0).inv h0) ((ha_den 1).inv h1) ?_
  rw [Complex.exp_zero]
  intro heq
  have hmul := congr_arg (fun x : ℂ ↦ x * (2 * (Complex.exp 1 + 1))) heq
  field_simp [h1] at hmul
  have hce : Complex.exp 1 = 1 := by linear_combination hmul
  have hnorm : ‖Complex.exp 1‖ = Real.exp 1 := by rw [Complex.norm_exp, Complex.one_re]
  rw [hce, norm_one] at hnorm
  linarith [Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)]

/-- `Complex.exp z / (Complex.exp z + 1)` is non-constant meromorphic on `ℂ`. -/
theorem nonConstantMeromorphic_exp_div_exp_add_one :
    NonConstantMeromorphic (fun z : ℂ ↦ Complex.exp z / (Complex.exp z + 1)) := by
  have h0 : Complex.exp 0 + 1 ≠ 0 := by norm_num
  have h1 : Complex.exp 1 + 1 ≠ 0 := by
    intro heq
    have hre := congr_arg Complex.re heq
    rw [Complex.add_re, Complex.one_re, ← Complex.ofReal_one, ← Complex.ofReal_exp,
      Complex.ofReal_re, Complex.zero_re] at hre
    linarith [Real.exp_pos 1]
  have hm : Meromorphic (fun z : ℂ ↦ Complex.exp z / (Complex.exp z + 1)) :=
    meromorphic_cexp.div (fun z ↦ ((Complex.differentiable_exp.add
      (differentiable_const 1)).analyticAt z).meromorphicAt)
  have ha_num : ∀ z : ℂ, AnalyticAt ℂ Complex.exp z := fun z ↦
    Complex.differentiable_exp.analyticAt z
  have ha_den : ∀ z : ℂ, AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp w + 1) z := fun z ↦
    (Complex.differentiable_exp.add (differentiable_const 1)).analyticAt z
  refine nonConstantMeromorphic_of_values hm
    ((ha_num 0).div (ha_den 0) h0) ((ha_num 1).div (ha_den 1) h1) ?_
  rw [Complex.exp_zero]
  intro heq
  have hmul := congr_arg (fun x : ℂ ↦ x * (2 * (Complex.exp 1 + 1))) heq
  field_simp [h1] at hmul
  have hce : Complex.exp 1 = 1 := by linear_combination -hmul
  have hnorm : ‖Complex.exp 1‖ = Real.exp 1 := by rw [Complex.norm_exp, Complex.one_re]
  rw [hce, norm_one] at hnorm
  linarith [Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)]

/-- Derivative of `g(z) = (exp z + 1)⁻¹`: `g' = g^2 - g`. -/
theorem hasDerivAt_inv_exp_add_one {z : ℂ} (hz : Complex.exp z + 1 ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ (Complex.exp w + 1)⁻¹)
      ((Complex.exp z + 1)⁻¹ ^ 2 - (Complex.exp z + 1)⁻¹) z := by
  have hd : HasDerivAt (fun w : ℂ ↦ Complex.exp w + 1) (Complex.exp z) z := by
    convert (Complex.hasDerivAt_exp z).add (hasDerivAt_const z (1 : ℂ)) using 1
    ring
  convert hd.inv hz using 1
  field_simp [hz]
  ring

private lemma deriv_inv_exp_add_one_eventuallyEq {z : ℂ} (hz : Complex.exp z + 1 ≠ 0) :
    deriv (fun w : ℂ ↦ (Complex.exp w + 1)⁻¹) =ᶠ[𝓝 z]
      fun w ↦ (Complex.exp w + 1)⁻¹ ^ 2 - (Complex.exp w + 1)⁻¹ := by
  have hopen : IsOpen {w : ℂ | Complex.exp w + 1 ≠ 0} :=
    isOpen_ne.preimage (Complex.continuous_exp.add continuous_const)
  filter_upwards [hopen.mem_nhds hz] with w hw
  exact (hasDerivAt_inv_exp_add_one hw).deriv

/-- Second derivative of `g(z) = (exp z + 1)⁻¹`: `g'' = 2 g^3 - 3 g^2 + g`. -/
theorem iteratedDeriv_two_inv_exp_add_one {z : ℂ} (hz : Complex.exp z + 1 ≠ 0) :
    iteratedDeriv 2 (fun w : ℂ ↦ (Complex.exp w + 1)⁻¹) z =
      2 * (Complex.exp z + 1)⁻¹ ^ 3 - 3 * (Complex.exp z + 1)⁻¹ ^ 2 +
        (Complex.exp z + 1)⁻¹ := by
  let g : ℂ → ℂ := fun w ↦ (Complex.exp w + 1)⁻¹
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    (deriv_inv_exp_add_one_eventuallyEq hz).deriv_eq]
  have hg := hasDerivAt_inv_exp_add_one hz
  have hd : HasDerivAt (fun w ↦ g w ^ 2 - g w)
      (2 * g z ^ 3 - 3 * g z ^ 2 + g z) z := by
    convert ((hg.pow 2).sub hg) using 1
    ring
  exact hd.deriv

/-- Derivative of `f(z) = exp z / (exp z + 1)`: `f' = f - f^2`. -/
theorem hasDerivAt_exp_div_exp_add_one {z : ℂ} (hz : Complex.exp z + 1 ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ Complex.exp w / (Complex.exp w + 1))
      (Complex.exp z / (Complex.exp z + 1) - (Complex.exp z / (Complex.exp z + 1)) ^ 2) z := by
  have hden : HasDerivAt (fun w : ℂ ↦ Complex.exp w + 1) (Complex.exp z) z := by
    convert (Complex.hasDerivAt_exp z).add (hasDerivAt_const z (1 : ℂ)) using 1
    ring
  have hd := (Complex.hasDerivAt_exp z).div hden hz
  convert hd using 1
  field_simp [hz]

private lemma deriv_exp_div_exp_add_one_eventuallyEq {z : ℂ} (hz : Complex.exp z + 1 ≠ 0) :
    deriv (fun w : ℂ ↦ Complex.exp w / (Complex.exp w + 1)) =ᶠ[𝓝 z]
      fun w ↦ Complex.exp w / (Complex.exp w + 1) -
        (Complex.exp w / (Complex.exp w + 1)) ^ 2 := by
  have hopen : IsOpen {w : ℂ | Complex.exp w + 1 ≠ 0} :=
    isOpen_ne.preimage (Complex.continuous_exp.add continuous_const)
  filter_upwards [hopen.mem_nhds hz] with w hw
  exact (hasDerivAt_exp_div_exp_add_one hw).deriv

/-- Local identity for second derivative of `f(z) = exp z / (exp z + 1)`:
`f'' = (1 - 2f)(f - f^2)`. -/
theorem iteratedDeriv_two_exp_div_exp_add_one_eventuallyEq {z : ℂ}
    (hz : Complex.exp z + 1 ≠ 0) :
    iteratedDeriv 2 (fun w : ℂ ↦ Complex.exp w / (Complex.exp w + 1)) =ᶠ[𝓝 z]
      fun w ↦ (1 - 2 * (Complex.exp w / (Complex.exp w + 1))) *
        (Complex.exp w / (Complex.exp w + 1) - (Complex.exp w / (Complex.exp w + 1)) ^ 2) := by
  let g : ℂ → ℂ := fun w ↦ Complex.exp w / (Complex.exp w + 1)
  have hopen : IsOpen {w : ℂ | Complex.exp w + 1 ≠ 0} :=
    isOpen_ne.preimage (Complex.continuous_exp.add continuous_const)
  filter_upwards [hopen.mem_nhds hz] with w hw
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    (deriv_exp_div_exp_add_one_eventuallyEq hw).deriv_eq]
  have hg := hasDerivAt_exp_div_exp_add_one hw
  have hd : HasDerivAt (fun x ↦ g x - g x ^ 2) ((1 - 2 * g w) * (g w - g w ^ 2)) w := by
    convert hg.sub (hg.pow 2) using 1
    ring
  exact hd.deriv

/-- Characteristic upper bound for `(exp z + 1)⁻¹`. -/
theorem characteristic_inv_exp_add_one_le :
    ∃ C : ℝ, ∀ r : ℝ, 0 ≤ r →
      characteristic (fun z : ℂ ↦ (Complex.exp z + 1)⁻¹) ⊤ r ≤ r / Real.pi + C := by
  let h : ℂ → ℂ := fun z ↦ Complex.exp z + 1
  have hm_h : Meromorphic h :=
    fun z ↦ ((Complex.differentiable_exp.add (differentiable_const 1)).analyticAt z).meromorphicAt
  set C₁ := Real.log 2 + max |Real.log ‖h 0‖| |Real.log ‖meromorphicTrailingCoeffAt h 0‖|
  refine ⟨C₁, fun r hr ↦ ?_⟩
  have h1 : |characteristic Complex.exp ⊤ r - characteristic h ⊤ r| ≤ Real.log 2 := by
    have hs := abs_characteristic_sub_characteristic_shift_le (a₀ := (-1 : ℂ)) meromorphic_cexp
      (r := r)
    simpa [h, sub_neg_eq_add] using hs
  have h2 : |characteristic h ⊤ r - characteristic h⁻¹ ⊤ r| ≤
      max |Real.log ‖h 0‖| |Real.log ‖meromorphicTrailingCoeffAt h 0‖| :=
    characteristic_sub_characteristic_inv_le hm_h
  have hle1 := (abs_le.mp h1).1
  have hle2 := (abs_le.mp h2).1
  rw [characteristic_cexp_top hr] at hle1
  have hinv : h⁻¹ = fun z : ℂ ↦ (Complex.exp z + 1)⁻¹ := rfl
  rw [hinv] at hle2
  linarith

/-- Characteristic upper bound for `exp z / (exp z + 1)`. -/
theorem characteristic_exp_div_exp_add_one_le :
    ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
      characteristic (fun z : ℂ ↦ Complex.exp z / (Complex.exp z + 1)) ⊤ r ≤ r / Real.pi + C := by
  obtain ⟨C, hC⟩ := characteristic_inv_exp_add_one_le
  refine ⟨C + Real.log 2, fun r hr ↦ ?_⟩
  have heq : (fun z : ℂ ↦ Complex.exp z / (Complex.exp z + 1)) =ᶠ[codiscrete ℂ]
      fun z ↦ 1 - (Complex.exp z + 1)⁻¹ := by
    filter_upwards [codiscrete_exp_add_one_ne_zero] with z hz
    field_simp [hz]
    ring
  rw [characteristic_congr_codiscrete heq (by linarith)]
  have hneg : characteristic (fun z : ℂ ↦ 1 - (Complex.exp z + 1)⁻¹) ⊤ r =
      characteristic (fun z : ℂ ↦ (Complex.exp z + 1)⁻¹ - 1) ⊤ r := by
    have hfun : (fun z : ℂ ↦ 1 - (Complex.exp z + 1)⁻¹) =
        -(fun z : ℂ ↦ (Complex.exp z + 1)⁻¹ - 1) := by ext z; simp [Pi.neg_apply]
    rw [hfun, characteristic_neg_top]
  rw [hneg]
  have hs := abs_characteristic_sub_characteristic_shift_le
    (f := fun z : ℂ ↦ (Complex.exp z + 1)⁻¹) (a₀ := (1 : ℂ))
    nonConstantMeromorphic_inv_exp_add_one.meromorphic (r := r)
  have h1 := (abs_le.mp hs).1
  simp only [norm_one, Real.posLog_one] at h1
  linarith [hC r (by linarith)]

/-- Pole multiplicity of `(exp z + 1)⁻¹`. -/
theorem poleMultiplicity_inv_exp_add_one (z : ℂ) :
    poleMultiplicity (fun w : ℂ ↦ (Complex.exp w + 1)⁻¹) z =
      if Complex.exp z + 1 = 0 then 1 else 0 := by
  let h : ℂ → ℂ := fun w ↦ Complex.exp w + 1
  have han : AnalyticOnNhd ℂ h univ :=
    (Complex.differentiable_exp.add (differentiable_const 1)).differentiableOn.analyticOnNhd
      isOpen_univ
  rw [poleMultiplicity_def, show (fun w : ℂ ↦ (Complex.exp w + 1)⁻¹) = h⁻¹ from rfl,
    divisor_inv, Function.locallyFinsuppWithin.coe_neg, Pi.neg_apply,
    neg_neg, han.divisor_apply (mem_univ z)]
  by_cases hz : Complex.exp z + 1 = 0
  · have hderiv : deriv h z = -1 := by
      have hd : HasDerivAt h (Complex.exp z) z := by
        convert (Complex.hasDerivAt_exp z).add (hasDerivAt_const z (1 : ℂ)) using 1
        ring
      rw [hd.deriv]
      linear_combination hz
    have hord : analyticOrderAt h z = 1 :=
      (han z (mem_univ z)).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz (by simp [hderiv])
    simp only [hz, ↓reduceIte, hord]
    rfl
  · simp only [hz, ↓reduceIte, (han z (mem_univ z)).analyticOrderAt_eq_zero.mpr hz]
    rfl

/-- `truncatedLogCounting` equals `logCounting` for `(exp z + 1)⁻¹` at `⊤`. -/
theorem truncatedLogCounting_inv_exp_add_one_eq (r : ℝ) :
    truncatedLogCounting (fun z : ℂ ↦ (Complex.exp z + 1)⁻¹) ⊤ r =
      ValueDistribution.logCounting (fun z : ℂ ↦ (Complex.exp z + 1)⁻¹) ⊤ r := by
  let g : ℂ → ℂ := fun z ↦ (Complex.exp z + 1)⁻¹
  have htr : (divisor g univ)⁻.truncate₁ = (divisor g univ)⁻ := by
    ext z
    rw [Function.locallyFinsuppWithin.truncate_apply]
    have hnn : 0 ≤ (divisor g univ)⁻ z :=
      Function.locallyFinsuppWithin.le_def.1 (negPart_nonneg (divisor g univ)) z
    have hle1 : (divisor g univ)⁻ z ≤ 1 := by
      have hp : (poleMultiplicity g z : ℤ) = (divisor g univ)⁻ z := by
        rw [poleMultiplicity_def, Function.locallyFinsuppWithin.negPart_apply, negPart_def]
        omega
      rw [← hp, poleMultiplicity_inv_exp_add_one]
      split_ifs <;> norm_num
    exact min_eq_left hle1
  rw [truncatedLogCounting_top, ValueDistribution.logCounting_top, htr]

/-- `truncatedLogCounting` of `exp z / (exp z + 1)` at `⊤` equals `logCounting (exp z + 1)⁻¹ ⊤`. -/
theorem truncatedLogCounting_exp_div_exp_add_one_eq (r : ℝ) :
    truncatedLogCounting (fun z : ℂ ↦ Complex.exp z / (Complex.exp z + 1)) ⊤ r =
      ValueDistribution.logCounting (fun z : ℂ ↦ (Complex.exp z + 1)⁻¹) ⊤ r := by
  let g₁ : ℂ → ℂ := fun z ↦ (Complex.exp z + 1)⁻¹
  have heq : (fun z : ℂ ↦ Complex.exp z / (Complex.exp z + 1)) =ᶠ[codiscrete ℂ]
      (-g₁ + fun _ ↦ (1 : ℂ)) := by
    filter_upwards [codiscrete_exp_add_one_ne_zero] with z hz
    change Complex.exp z / (Complex.exp z + 1) = -g₁ z + 1
    dsimp only [g₁]
    field_simp [hz]
    ring
  rw [truncatedLogCounting_congr_codiscrete heq, truncatedLogCounting_top,
    MeromorphicOn.negPart_divisor_add_of_analyticNhdOn_right
      nonConstantMeromorphic_inv_exp_add_one.meromorphic.neg.meromorphicOn
      analyticOnNhd_const,
    divisor_neg_univ, ← truncatedLogCounting_top, truncatedLogCounting_inv_exp_add_one_eq]

private lemma unintegratedCounting_inv_exp_add_one_ge {t : ℝ} (ht : 0 ≤ t) :
    t / Real.pi - 1 ≤ unintegratedCounting (fun z : ℂ ↦ (Complex.exp z + 1)⁻¹) t := by
  classical
  let g : ℂ → ℂ := fun z ↦ (Complex.exp z + 1)⁻¹
  let zPos : ℕ → ℂ := fun n ↦ ((2 * n + 1 : ℕ) : ℂ) * Real.pi * Complex.I
  let zNeg : ℕ → ℂ := fun n ↦ -zPos n
  let N : ℕ := Nat.floor ((t / Real.pi + 1) / 2)
  let S : Finset ℂ := (Finset.range N).image zPos ∪ (Finset.range N).image zNeg
  have hzPos_im : ∀ n : ℕ, (zPos n).im = ((2 * n + 1 : ℕ) : ℝ) * Real.pi := fun n ↦ by
    simp [zPos, mul_assoc]
  have hzNeg_im : ∀ n : ℕ, (zNeg n).im = -(((2 * n + 1 : ℕ) : ℝ) * Real.pi) := fun n ↦ by
    simp [zNeg, hzPos_im]
  have hinj_pos : Function.Injective zPos := fun m n h ↦ by
    have him := congr_arg Complex.im h
    rw [hzPos_im, hzPos_im] at him
    have hnat : ((2 * m + 1 : ℕ) : ℝ) = ((2 * n + 1 : ℕ) : ℝ) :=
      mul_right_cancel₀ Real.pi_ne_zero him
    exact_mod_cast (by omega : 2 * m + 1 = 2 * n + 1 → m = n) (by exact_mod_cast hnat)
  have hinj_neg : Function.Injective zNeg := fun m n h ↦ hinj_pos (neg_inj.mp h)
  have hdisj : Disjoint ((Finset.range N).image zPos) ((Finset.range N).image zNeg) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hz1
    obtain ⟨n, _, hn⟩ := Finset.mem_image.mp hz2
    have him := congr_arg Complex.im hn
    rw [hzNeg_im, hzPos_im] at him
    have hp1 : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) * Real.pi := by positivity
    have hp2 : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) * Real.pi := by positivity
    linarith
  have hcard : S.card = 2 * N := by
    dsimp [S]
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj_pos,
      Finset.card_image_of_injective _ hinj_neg, Finset.card_range]
    ring
  have hexp_pos : ∀ n : ℕ, Complex.exp (zPos n) + 1 = 0 := fun n ↦ by
    have hz : zPos n = ↑n * (2 * ↑Real.pi * Complex.I) + ↑Real.pi * Complex.I := by
      dsimp [zPos]; push_cast; ring
    rw [hz, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
    ring
  have hexp_neg : ∀ n : ℕ, Complex.exp (zNeg n) + 1 = 0 := fun n ↦ by
    dsimp [zNeg]
    rw [Complex.exp_neg, show Complex.exp (zPos n) = -1 from eq_neg_of_add_eq_zero_left
      (hexp_pos n)]
    norm_num
  have hmult : ∀ z ∈ S, poleMultiplicity g z = 1 := fun z hz ↦ by
    rw [poleMultiplicity_inv_exp_add_one]
    rcases Finset.mem_union.mp hz with hz1 | hz2
    · obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hz1
      simp [hexp_pos n]
    · obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hz2
      simp [hexp_neg n]
  have hmem : ∀ z ∈ S, z ∈ closedBall (0 : ℂ) t := fun z hz ↦ by
    rw [mem_closedBall_zero_iff]
    have hfl : (N : ℝ) ≤ (t / Real.pi + 1) / 2 := Nat.floor_le (by positivity)
    rcases Finset.mem_union.mp hz with hz1 | hz2
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz1
      have hn' : (n : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Finset.mem_range.mp hn
      have hnorm : ‖zPos n‖ = ((2 * n + 1 : ℕ) : ℝ) * Real.pi := by
        dsimp [zPos]
        rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_of_nonneg Real.pi_pos.le]
      rw [hnorm]
      have hle : ((2 * n + 1 : ℕ) : ℝ) ≤ t / Real.pi := by push_cast; linarith
      calc ((2 * n + 1 : ℕ) : ℝ) * Real.pi ≤ (t / Real.pi) * Real.pi :=
            mul_le_mul_of_nonneg_right hle Real.pi_pos.le
        _ = t := div_mul_cancel₀ t Real.pi_ne_zero
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz2
      have hn' : (n : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Finset.mem_range.mp hn
      have hnorm : ‖zNeg n‖ = ((2 * n + 1 : ℕ) : ℝ) * Real.pi := by
        dsimp [zNeg, zPos]
        rw [norm_neg, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Complex.norm_I,
          mul_one, Real.norm_of_nonneg Real.pi_pos.le]
      rw [hnorm]
      have hle : ((2 * n + 1 : ℕ) : ℝ) ≤ t / Real.pi := by push_cast; linarith
      calc ((2 * n + 1 : ℕ) : ℝ) * Real.pi ≤ (t / Real.pi) * Real.pi :=
            mul_le_mul_of_nonneg_right hle Real.pi_pos.le
        _ = t := div_mul_cancel₀ t Real.pi_ne_zero
  let f_ind : ℂ → ℝ := (closedBall (0 : ℂ) t).indicator fun w ↦ (poleMultiplicity g w : ℝ)
  have hsupp : f_ind.support.Finite := by
    refine ((divisor g univ).toClosedBall t |>.finiteSupport
      (isCompact_closedBall (0 : ℂ) |t|)).subset fun z hz ↦ ?_
    rw [Function.mem_support] at hz
    have hmz : z ∈ closedBall (0 : ℂ) t := by
      by_contra hnot
      exact hz (Set.indicator_of_notMem hnot _)
    have hzr : z ∈ closedBall (0 : ℂ) |t| := closedBall_subset_closedBall (le_abs_self t) hmz
    rw [Function.mem_support, Function.locallyFinsuppWithin.toClosedBall_eval_within _ hzr]
    intro h0
    apply hz
    dsimp only [f_ind]
    rw [Set.indicator_of_mem hmz, poleMultiplicity_def, h0]
    simp
  let T : Finset ℂ := S ∪ hsupp.toFinset
  have hsum : unintegratedCounting g t = ∑ z ∈ T, f_ind z := by
    rw [unintegratedCounting_def, finsum_mem_def]
    exact finsum_eq_sum_of_support_subset f_ind fun z hz ↦
      Finset.mem_coe.mpr (Finset.mem_union_right S (hsupp.mem_toFinset.mpr hz))
  have hge_card : (S.card : ℝ) ≤ unintegratedCounting g t := by
    rw [hsum]
    calc (S.card : ℝ) = ∑ _z ∈ S, (1 : ℝ) := by simp
      _ = ∑ z ∈ S, f_ind z := by
          refine Finset.sum_congr rfl fun z hz ↦ ?_
          dsimp only [f_ind]
          rw [Set.indicator_of_mem (hmem z hz), hmult z hz, Nat.cast_one]
      _ ≤ ∑ z ∈ T, f_ind z :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
            fun _ _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ Nat.cast_nonneg _) _
  have hlt : (t / Real.pi + 1) / 2 < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hcard_ge : t / Real.pi - 1 ≤ (S.card : ℝ) := by
    rw [hcard]; push_cast; linarith
  exact hcard_ge.trans hge_card

/-- Pole-counting lower bound for `(exp z + 1)⁻¹` when `1 ≤ r`. -/
theorem logCounting_inv_exp_add_one_ge {r : ℝ} (hr : 1 ≤ r) :
    r / Real.pi - Real.log r - 1 / Real.pi ≤
      ValueDistribution.logCounting (fun z : ℂ ↦ (Complex.exp z + 1)⁻¹) ⊤ r := by
  let g : ℂ → ℂ := fun z ↦ (Complex.exp z + 1)⁻¹
  have h1 : 0 ≤ ValueDistribution.logCounting g ⊤ 1 := logCounting_nonneg le_rfl
  have hint := integral_unintegratedCounting_div_eq_logCounting_sub g zero_lt_one hr
  have hmono : IntervalIntegrable (fun t : ℝ ↦ unintegratedCounting g t / t) volume 1 r := by
    simpa [div_eq_mul_inv] using ((unintegratedCounting_mono g).monotoneOn
      (uIcc 1 r)).intervalIntegrable.mul_continuousOn fun x hx ↦
      (continuousAt_inv₀ (by rw [uIcc_of_le hr] at hx; linarith [hx.1])).continuousWithinAt
  have hint_low : IntervalIntegrable (fun t : ℝ ↦ 1 / Real.pi - t⁻¹) volume 1 r :=
    ContinuousOn.intervalIntegrable fun x hx ↦ continuousWithinAt_const.sub
      (continuousAt_inv₀ (by rw [uIcc_of_le hr] at hx; linarith [hx.1])).continuousWithinAt
  have hle : ∫ t in (1 : ℝ)..r, (1 / Real.pi - t⁻¹) ≤
      ∫ t in (1 : ℝ)..r, unintegratedCounting g t / t := by
    refine intervalIntegral.integral_mono_on hr hint_low hmono fun t ht ↦ ?_
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    have hdiv := div_le_div_of_nonneg_right (unintegratedCounting_inv_exp_add_one_ge ht0.le) ht0.le
    refine le_trans ?_ hdiv
    field_simp [ht0.ne', Real.pi_ne_zero]
    exact le_rfl
  have hcalc : ∫ t in (1 : ℝ)..r, (1 / Real.pi - t⁻¹) = r / Real.pi - Real.log r - 1 / Real.pi := by
    have hc1 : IntervalIntegrable (fun _ : ℝ ↦ 1 / Real.pi) volume 1 r := intervalIntegrable_const
    have hc2 : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume 1 r :=
      ContinuousOn.intervalIntegrable fun x hx ↦
        (continuousAt_inv₀ (by rw [uIcc_of_le hr] at hx; linarith [hx.1])).continuousWithinAt
    rw [intervalIntegral.integral_sub hc1 hc2, intervalIntegral.integral_const, smul_eq_mul,
      integral_inv_of_pos zero_lt_one (zero_lt_one.trans_le hr), div_one]
    ring
  linarith

end Papers.arxiv_1608_02543
