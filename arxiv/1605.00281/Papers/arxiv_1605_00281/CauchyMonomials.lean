module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. El Hamyani, A. Ghanmi, and A. Intissar,
   "Generalized Zernike polynomials: Integral representation and Cauchy transform",
   arXiv:1605.00281 (v1), https://arxiv.org/abs/1605.00281 (2016). Original paper copyright (c)
   2016 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Zernike.Orthogonality

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import TauCeti.Analysis.Complex.CauchyKernel

/-!
# Weighted Planar Cauchy Transform and Mixed-Monomial Evaluation on the Unit Disk

Formalizes the weighted planar Cauchy transform `Complex.weightedDiskCauchyTransform` and Lemma 4.2
of El Hamyani, Ghanmi, and Intissar, *Generalized Zernike polynomials: Integral representation and
Cauchy transform* (`main.tex`, `arXiv:1605.00281v1`, Section 4):

1. **Incomplete Beta `₂F₁` integrals**: proves the Gauss `₂F₁` incomplete Beta integral
   `Real.intervalIntegral_rpow_mul_one_sub_rpow_eq_ordinaryHypergeometric` and its Euler-transformed
   counterpart `Real.intervalIntegral_rpow_mul_one_sub_rpow_eq_euler_ordinaryHypergeometric` on
   `[0, x]` (`0 ≤ x < 1`).
2. **Weighted planar Cauchy transform** `Complex.weightedDiskCauchyTransform`: defines
   `[C_γ(f)](z) = π⁻¹ ∫ w, f w / (w - z) ∂zernikeDiskMeasure γ`, establishes its set-integral
   expansion on `Metric.ball (0 : ℂ) 1`, proves interior kernel integrability
   `Complex.integrable_inv_sub_zernikeDiskMeasure`, continuous-data integrability
   `Complex.integrable_div_sub_zernikeDiskMeasure_of_continuousOn`, and `L²(D, dμ_γ)` almost
   everywhere integrability `Complex.ae_integrable_div_sub_zernikeDiskMeasure_of_memLp_two`,
   together with linearity and complex conjugation symmetry
   `Complex.conj_weightedDiskCauchyTransform`.
3. **Angular Fourier Cauchy integral and mixed-monomial evaluation**: evaluates both branches of
   the angular Fourier Cauchy integral (`Complex.intervalIntegral_exp_sub_div_circle_of_lt` for
   `0 < r < ‖z‖` and `Complex.intervalIntegral_exp_sub_div_circle_of_gt` for `‖z‖ < r`),
   deduces the radial incomplete Beta reduction
   `Complex.weightedDiskCauchyTransform_monomial_eq_radial_integral`, and proves both the pole-free
   evaluation `Complex.weightedDiskCauchyTransform_monomial_poleFree` (valid across all
   `z ∈ Metric.ball (0 : ℂ) 1` including `z = 0`) and the quotient form
   `Complex.weightedDiskCauchyTransform_monomial` (`z ≠ 0`).

## Main declarations

* `Real.intervalIntegral_rpow_mul_one_sub_rpow_eq_ordinaryHypergeometric`,
  `Real.intervalIntegral_rpow_mul_one_sub_rpow_eq_euler_ordinaryHypergeometric`.
* `Complex.weightedDiskCauchyTransform`, `Complex.weightedDiskCauchyTransform_def`,
  `Complex.weightedDiskCauchyTransform_apply`,
  `Complex.weightedDiskCauchyTransform_eq_setIntegral`,
  `Complex.integrable_inv_sub_zernikeDiskMeasure`,
  `Complex.integrable_div_sub_zernikeDiskMeasure_of_continuousOn`,
  `Complex.ae_integrable_div_sub_zernikeDiskMeasure_of_memLp_two`,
  `Complex.weightedDiskCauchyTransform_add`,
  `Complex.weightedDiskCauchyTransform_const_mul`,
  `Complex.weightedDiskCauchyTransform_sum`,
  `Complex.conj_weightedDiskCauchyTransform`.
* `Complex.intervalIntegral_exp_sub_div_circle_of_lt`,
  `Complex.intervalIntegral_exp_sub_div_circle_of_gt`,
  `Complex.weightedDiskCauchyTransform_monomial_eq_radial_integral`,
  `Complex.weightedDiskCauchyTransform_monomial_poleFree`,
  `Complex.weightedDiskCauchyTransform_monomial`.

## Source correspondence

* `main.tex` (`arXiv:1605.00281v1`):
  - Section 1 (`lines 99–107`) and Section 4 (`lines 249–254`):
    `Complex.weightedDiskCauchyTransform` through `Complex.conj_weightedDiskCauchyTransform`.
  - Section 4, Lemma 4.2 (Eq. (10), with Eqs. (11)–(13), `lines 267–322`):
    `Real.intervalIntegral_rpow_mul_one_sub_rpow_eq_ordinaryHypergeometric` through
    `Complex.weightedDiskCauchyTransform_monomial`.
-/

@[expose] public section

namespace Papers.arxiv_1605_00281

noncomputable section

open Filter Finset Function MeasureTheory Metric Polynomial Set
open scoped ENNReal Interval Nat Real ComplexConjugate Topology

/-! ### 1. Incomplete Beta `₂F₁` Integrals -/

namespace Real

open _root_.Real

/-- **Incomplete Beta integral in Gauss `₂F₁` form**:
for `0 < a`, real `b`, and `0 ≤ x < 1`,
`∫ u in 0..x, u ^ (a - 1) * (1 - u) ^ (b - 1) = (x ^ a / a) * ₂F₁(a, 1 - b; a + 1; x)`. -/
theorem intervalIntegral_rpow_mul_one_sub_rpow_eq_ordinaryHypergeometric
    {a b x : ℝ} (ha : 0 < a) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∫ u in (0 : ℝ)..x, u ^ (a - 1) * (1 - u) ^ (b - 1) =
      x ^ a / a * ordinaryHypergeometric a (1 - b) (a + 1) x := by
  rcases hx0.eq_or_lt with rfl | hx_pos
  · simp [Real.zero_rpow ha.ne']
  · have hcomp := intervalIntegral.smul_integral_comp_mul_left
      (fun u : ℝ ↦ u ^ (a - 1) * (1 - u) ^ (b - 1)) x (a := 0) (b := 1)
    simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
    have hcongr : ∫ t in (0 : ℝ)..1, (x * t) ^ (a - 1) * (1 - x * t) ^ (b - 1) =
        x ^ (a - 1) * ∫ t in (0 : ℝ)..1,
          t ^ (a - 1) * (1 - t) ^ ((a + 1) - a - 1) * (1 - x * t) ^ (-(1 - b)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      have hae : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → t ∈ Ioo (0 : ℝ) 1 := by
        rw [uIoc_of_le zero_le_one]
        filter_upwards [ae_iff.mpr (show volume {t : ℝ | ¬ t ≠ 1} = 0 by simp)] with t ht1 ht
        exact ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
      filter_upwards [hae] with t ht hmem
      obtain ⟨ht0, _⟩ := ht hmem
      rw [Real.mul_rpow hx_pos.le ht0.le, show (a + 1) - a - 1 = (0 : ℝ) by ring,
        Real.rpow_zero, mul_one, show -(1 - b) = b - 1 by ring]
      ring
    have heuler := Real.ordinaryHypergeometric_eq_euler_integral (a := a) (1 - b)
      (c := a + 1) (x := x) ha (by linarith) (by rwa [abs_of_pos hx_pos])
    have hgamma : Real.Gamma (a + 1) / (Real.Gamma a * Real.Gamma ((a + 1) - a)) = a := by
      rw [show (a + 1) - a = 1 by ring, Real.Gamma_one, mul_one, Real.Gamma_add_one ha.ne',
        mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos ha).ne']
    rw [hgamma] at heuler
    have hint_eq : ∫ t in (0 : ℝ)..1,
          t ^ (a - 1) * (1 - t) ^ ((a + 1) - a - 1) * (1 - x * t) ^ (-(1 - b)) =
        ordinaryHypergeometric a (1 - b) (a + 1) x / a := by
      rw [heuler, mul_div_cancel_left₀ _ ha.ne']
    have hx_pow : x * x ^ (a - 1) = x ^ a := by
      have h1 := (Real.rpow_add hx_pos 1 (a - 1)).symm
      rwa [Real.rpow_one, add_sub_cancel] at h1
    rw [← hcomp, hcongr, hint_eq, ← mul_assoc, hx_pow]
    ring

/-- **Incomplete Beta integral in Euler-transformed Gauss `₂F₁` form**:
for `0 < a`, real `b`, and `0 ≤ x < 1`,
`∫ u in 0..x, u ^ (a - 1) * (1 - u) ^ (b - 1) =
  (x ^ a * (1 - x) ^ b / a) * ₂F₁(1, a + b; a + 1; x)`. -/
theorem intervalIntegral_rpow_mul_one_sub_rpow_eq_euler_ordinaryHypergeometric
    {a b x : ℝ} (ha : 0 < a) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∫ u in (0 : ℝ)..x, u ^ (a - 1) * (1 - u) ^ (b - 1) =
      x ^ a * (1 - x) ^ b / a * ordinaryHypergeometric 1 (a + b) (a + 1) x := by
  rw [intervalIntegral_rpow_mul_one_sub_rpow_eq_ordinaryHypergeometric ha hx0 hx1]
  have hx_abs : |x| < 1 := by rwa [abs_of_nonneg hx0]
  have hc_ne : ∀ k : ℕ, (a + 1) + (k : ℝ) ≠ 0 :=
    fun k ↦ (by linarith [Nat.cast_nonneg (α := ℝ) k] : 0 < a + 1 + (k : ℝ)).ne'
  rw [Real.ordinaryHypergeometric_euler_transform a (1 - b) hc_ne hx_abs,
    show (a + 1) - a - (1 - b) = b by ring,
    show (a + 1) - a = 1 by ring,
    show (a + 1) - (1 - b) = a + b by ring]
  ring

end Real

/-! ### 2. Weighted Planar Cauchy Transform: Definition, Integrability, and Symmetries -/

namespace Complex

open _root_.Complex

section Helpers

private lemma map_eval_ascPochhammer_real_complex (n : ℕ) (x : ℝ) :
    (((ascPochhammer ℝ n).eval x : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (x : ℂ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ofReal_mul, ih]; push_cast; rfl

private lemma map_ordinaryHypergeometric_real_complex (a b c x : ℝ) (hx : |x| < 1) :
    ((ordinaryHypergeometric a b c x : ℝ) : ℂ) =
      ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ) := by
  have hx_real : ‖x‖ < 1 := by simpa [Real.norm_eq_abs] using hx
  have hx_c : ‖(x : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  have hs_real := Complex.ofRealCLM.hasSum (hasSum_ordinaryHypergeometric a b c hx_real)
  have hs_c := hasSum_ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) hx_c
  refine hs_real.unique (hs_c.congr_fun fun k ↦ ?_)
  simp only [ofRealCLM_apply, ordinaryHypergeometricCoefficient, ofReal_mul, ofReal_inv,
    ofReal_natCast, ofReal_pow, map_eval_ascPochhammer_real_complex]

private lemma one_sub_norm_sq_pos_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 < 1 - ‖z‖ ^ 2 := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  nlinarith [norm_nonneg z]

private lemma measurePreserving_conj_zernikeDiskMeasure (γ : ℝ) :
    MeasurePreserving (conj : ℂ → ℂ) (zernikeDiskMeasure γ) (zernikeDiskMeasure γ) := by
  rw [zernikeDiskMeasure_eq_smul_weightedDiskAreaMeasure]
  exact (measurePreserving_star_weightedDiskAreaMeasure γ).smul_measure _

end Helpers

/-- **Weighted planar Cauchy transform**
`[C_γ(f)](z) = π⁻¹ ∫ w, f w / (w - z) ∂zernikeDiskMeasure γ` with respect to the unnormalized
weighted disk measure `dμ_γ(w) = (1 - ‖w‖²) ^ γ dx dy` on `Metric.ball (0 : ℂ) 1`. -/
noncomputable def weightedDiskCauchyTransform (γ : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (Real.pi : ℂ)⁻¹ * ∫ w, f w / (w - z) ∂zernikeDiskMeasure γ

/-- Function-level unfolding of `Complex.weightedDiskCauchyTransform`. -/
theorem weightedDiskCauchyTransform_def (γ : ℝ) (f : ℂ → ℂ) :
    weightedDiskCauchyTransform γ f =
      fun z ↦ (Real.pi : ℂ)⁻¹ * ∫ w, f w / (w - z) ∂zernikeDiskMeasure γ :=
  rfl

/-- Pointwise evaluation of `Complex.weightedDiskCauchyTransform`. -/
@[simp, grind =]
theorem weightedDiskCauchyTransform_apply (γ : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    weightedDiskCauchyTransform γ f z =
      (Real.pi : ℂ)⁻¹ * ∫ w, f w / (w - z) ∂zernikeDiskMeasure γ :=
  rfl

/-- Explicit set-integral representation of `Complex.weightedDiskCauchyTransform` on the open unit
disk `Metric.ball (0 : ℂ) 1`. -/
theorem weightedDiskCauchyTransform_eq_setIntegral (γ : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    weightedDiskCauchyTransform γ f z =
      (Real.pi : ℂ)⁻¹ *
        ∫ w in Metric.ball (0 : ℂ) 1, (f w / (w - z)) * (((1 - ‖w‖ ^ 2) ^ γ : ℝ) : ℂ) := by
  rw [weightedDiskCauchyTransform_apply, integral_zernikeDiskMeasure_eq]
  congr 1
  refine setIntegral_congr_fun isOpen_ball.measurableSet fun w _ ↦ ?_
  rw [Complex.real_smul, mul_comm]

/-- For `-1 < γ` and every `z` in the open unit disk `Metric.ball (0 : ℂ) 1`, the Cauchy kernel
`w ↦ (w - z)⁻¹` is integrable with respect to `Complex.zernikeDiskMeasure γ`. -/
theorem integrable_inv_sub_zernikeDiskMeasure {γ : ℝ} (hγ : -1 < γ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Integrable (fun w : ℂ ↦ (w - z)⁻¹) (zernikeDiskMeasure γ) := by
  have : Fact (-1 < γ) := ⟨hγ⟩
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  set δ : ℝ := (1 - ‖z‖) / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hδ_lt_one : δ < 1 := by dsimp only [δ]; linarith [norm_nonneg z]
  have hball_sub : closedBall z δ ⊆ ball (0 : ℂ) 1 := fun w hw ↦ by
    have hdist : ‖w - z‖ ≤ δ := by simpa [dist_eq_norm] using mem_closedBall.mp hw
    rw [mem_ball_zero_iff]
    calc ‖w‖ = ‖z + (w - z)‖ := by ring_nf
      _ ≤ ‖z‖ + ‖w - z‖ := norm_add_le _ _
      _ ≤ ‖z‖ + δ := by linarith
      _ < 1 := by dsimp only [δ]; linarith
  have hmeas_S : MeasurableSet (closedBall z δ) := measurableSet_closedBall
  have hmeas_compl : MeasurableSet (closedBall z δ)ᶜ := hmeas_S.compl
  rw [← integrableOn_univ, ← union_compl_self (closedBall z δ), integrableOn_union]
  refine ⟨?_, ?_⟩
  · let M : ℝ := max 1 ((δ * (2 - δ)) ^ γ)
    have hw_bound : ∀ w ∈ closedBall z δ, (1 - ‖w‖ ^ 2) ^ γ ≤ M := fun w hw ↦ by
      have hw_norm : ‖w‖ ≤ 1 - δ := by
        have hdist : ‖w - z‖ ≤ δ := by simpa [dist_eq_norm] using mem_closedBall.mp hw
        have htri : ‖w‖ ≤ ‖z‖ + ‖w - z‖ := by simpa using norm_add_le z (w - z)
        have hsum : ‖z‖ + δ = 1 - δ := by dsimp only [δ]; ring
        linarith
      have h1mw_ge : δ * (2 - δ) ≤ 1 - ‖w‖ ^ 2 := by
        have hsq : ‖w‖ ^ 2 ≤ (1 - δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hw_norm 2
        linarith
      have h1mw_le : 1 - ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
      have hmin_pos : 0 < δ * (2 - δ) := mul_pos hδ_pos (by linarith)
      rcases le_or_gt 0 γ with hγ0 | hγ0
      · exact (Real.rpow_le_one (by linarith) h1mw_le hγ0).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow_of_nonpos hmin_pos h1mw_ge hγ0.le).trans (le_max_right _ _)
    have hloc : IntegrableOn (fun w : ℂ ↦ (w - z)⁻¹) (closedBall z δ) volume :=
      ((Complex.locallyIntegrable_sub_inv z).integrableOn_isCompact
        (isCompact_closedBall z δ)).neg.congr_fun
          (fun w _ ↦ by rw [Pi.neg_apply, ← inv_neg, neg_sub]) hmeas_S
    have hmeas_w : Measurable (fun u : ℂ ↦ ENNReal.ofReal ((1 - ‖u‖ ^ 2) ^ γ)) :=
      ((continuous_const.sub (continuous_norm.pow 2)).measurable.pow_const γ).ennreal_ofReal
    have hmeas_k : Measurable (fun u : ℂ ↦ ‖(u - z)⁻¹‖ₑ) :=
      (measurable_id.sub measurable_const).inv.eNorm
    refine ⟨(measurable_id.sub measurable_const).inv.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, zernikeDiskMeasure_def, restrict_withDensity hmeas_S,
      lintegral_withDensity_eq_lintegral_mul _ hmeas_w hmeas_k,
      Measure.restrict_restrict hmeas_S, inter_eq_self_of_subset_left hball_sub]
    calc ∫⁻ w in closedBall z δ, ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ γ) * ‖(w - z)⁻¹‖ₑ
        ≤ ∫⁻ w in closedBall z δ, ENNReal.ofReal M * ‖(w - z)⁻¹‖ₑ := by
          refine setLIntegral_mono (measurable_const.mul hmeas_k) fun w hw ↦ ?_
          gcongr; exact hw_bound w hw
      _ = ENNReal.ofReal M * ∫⁻ w in closedBall z δ, ‖(w - z)⁻¹‖ₑ :=
          lintegral_const_mul _ hmeas_k
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hloc.2
  · rw [← integrable_indicator_iff hmeas_compl]
    refine Integrable.of_bound
      ((measurable_id.sub measurable_const).inv.indicator hmeas_compl).aestronglyMeasurable δ⁻¹
      (Eventually.of_forall fun w ↦ ?_)
    by_cases hw : w ∈ (closedBall z δ)ᶜ
    · rw [indicator_of_mem hw, norm_inv]
      rw [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le] at hw
      exact inv_anti₀ hδ_pos hw.le
    · rw [indicator_of_notMem hw, norm_zero]; positivity

/-- For `-1 < γ`, any `z ∈ Metric.ball (0 : ℂ) 1`, and any `f : ℂ → ℂ` continuous on the closed
unit disk `Metric.closedBall (0 : ℂ) 1`, `w ↦ f w / (w - z)` is integrable against
`Complex.zernikeDiskMeasure γ`. -/
theorem integrable_div_sub_zernikeDiskMeasure_of_continuousOn {γ : ℝ} (hγ : -1 < γ)
    {f : ℂ → ℂ} (hf : ContinuousOn f (closedBall (0 : ℂ) 1)) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Integrable (fun w : ℂ ↦ f w / (w - z)) (zernikeDiskMeasure γ) := by
  obtain ⟨C, hC⟩ := (ProperSpace.isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hf
  have hC0 : 0 ≤ C := (norm_nonneg (f 0)).trans (hC 0 (mem_closedBall_self zero_le_one))
  have hmeas_f : AEStronglyMeasurable f (zernikeDiskMeasure γ) :=
    aestronglyMeasurable_zernikeDiskMeasure_of_continuousOn (hf.mono ball_subset_closedBall)
  have hker := integrable_inv_sub_zernikeDiskMeasure hγ hz
  refine (hker.norm.const_mul C).mono
    (hmeas_f.mul (measurable_id.sub measurable_const).inv.aestronglyMeasurable |>.congr
      (Eventually.of_forall fun w ↦ (div_eq_mul_inv (f w) (w - z)).symm)) ?_
  filter_upwards [ae_mem_ball_zernikeDiskMeasure γ] with w hw
  rw [norm_div, Real.norm_of_nonneg (mul_nonneg hC0 (norm_nonneg _)), norm_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (hC w (ball_subset_closedBall hw))
    (inv_nonneg.mpr (norm_nonneg _))

/-- **`L²(D, dμ_γ)` almost-everywhere integrability of the Cauchy integrand**:
for `-1 < γ` and any `f : ℂ → ℂ` with `MemLp f 2 (zernikeDiskMeasure γ)`, for `zernikeDiskMeasure γ`
almost every `z`, `w ↦ f w / (w - z)` is integrable with respect to `zernikeDiskMeasure γ`. -/
theorem ae_integrable_div_sub_zernikeDiskMeasure_of_memLp_two {γ : ℝ} (hγ : -1 < γ)
    {f : ℂ → ℂ} (hf : MemLp f 2 (zernikeDiskMeasure γ)) :
    ∀ᵐ z ∂zernikeDiskMeasure γ,
      Integrable (fun w : ℂ ↦ f w / (w - z)) (zernikeDiskMeasure γ) := by
  have : Fact (-1 < γ) := ⟨hγ⟩
  have hf_int : Integrable f (zernikeDiskMeasure γ) :=
    memLp_one_iff_integrable.mp (hf.mono_exponent one_le_two)
  rw [ae_zernikeDiskMeasure_iff]
  let g : ℂ → ℂ := hf_int.1.mk f
  have hg_meas : Measurable g := hf_int.1.measurable_mk
  have hfg_ae : f =ᵐ[zernikeDiskMeasure γ] g := hf_int.1.ae_eq_mk
  have hg_lint : ∫⁻ w, ‖g w‖ₑ ∂zernikeDiskMeasure γ < ⊤ := by
    rw [lintegral_congr_ae (hfg_ae.symm.mono fun _ hw ↦ congrArg ENorm.eNorm hw)]
    exact hf_int.2
  let ν : Measure ℂ := volume.restrict (ball (0 : ℂ) 1)
  have hswap : ∫⁻ z, (∫⁻ w, ‖g w / (w - z)‖ₑ ∂zernikeDiskMeasure γ) ∂ν =
      ∫⁻ w, (∫⁻ z, ‖g w / (w - z)‖ₑ ∂ν) ∂zernikeDiskMeasure γ :=
    lintegral_lintegral_swap
      ((hg_meas.comp measurable_snd).div (measurable_snd.sub measurable_fst)).eNorm.aemeasurable
  let K : ℝ≥0∞ := ENNReal.ofReal (2 * Real.pi) + volume (ball (0 : ℂ) 1)
  have hK_lt : K < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, measure_ball_lt_top⟩
  have hinner_le : ∀ w : ℂ, ∫⁻ z, ‖g w / (w - z)‖ₑ ∂ν ≤ ‖g w‖ₑ * K := fun w ↦ by
    have hinv_meas : Measurable (fun z : ℂ ↦ ‖(z - w)⁻¹‖ₑ) :=
      (measurable_id.sub measurable_const).inv.eNorm
    have heq : (fun z : ℂ ↦ ‖g w / (w - z)‖ₑ) = fun z : ℂ ↦ ‖g w‖ₑ * ‖(z - w)⁻¹‖ₑ := by
      ext z
      have hn : ‖(w - z)⁻¹‖ₑ = ‖(z - w)⁻¹‖ₑ := by rw [← eNorm_neg, ← inv_neg, neg_sub]
      rw [div_eq_mul_inv, eNorm_mul, hn]
    rw [heq, lintegral_const_mul _ hinv_meas]
    gcongr
    exact TauCeti.setLIntegral_enorm_sub_inv_le (ball (0 : ℂ) 1) w
  have htot_lt : ∫⁻ z, (∫⁻ w, ‖g w / (w - z)‖ₑ ∂zernikeDiskMeasure γ) ∂ν < ⊤ := by
    rw [hswap]
    calc ∫⁻ w, (∫⁻ z, ‖g w / (w - z)‖ₑ ∂ν) ∂zernikeDiskMeasure γ
        ≤ ∫⁻ w, ‖g w‖ₑ * K ∂zernikeDiskMeasure γ := lintegral_mono hinner_le
      _ = (∫⁻ w, ‖g w‖ₑ ∂zernikeDiskMeasure γ) * K := lintegral_mul_const K hg_meas.eNorm
      _ < ⊤ := ENNReal.mul_lt_top hg_lint hK_lt
  have hae_fin : ∀ᵐ z ∂ν, ∫⁻ w, ‖g w / (w - z)‖ₑ ∂zernikeDiskMeasure γ < ⊤ :=
    ae_lt_top
      (Measurable.lintegral_prod_right'
        ((hg_meas.comp measurable_snd).div (measurable_snd.sub measurable_fst)).eNorm)
      htot_lt.ne
  filter_upwards [hae_fin] with z hz_fin
  have hg_int_z : Integrable (fun w : ℂ ↦ g w / (w - z)) (zernikeDiskMeasure γ) :=
    ⟨(hg_meas.div (measurable_id.sub measurable_const)).aestronglyMeasurable, hz_fin⟩
  exact hg_int_z.congr (hfg_ae.symm.mono fun w hw ↦ by dsimp only; rw [hw])

/-- Additivity of `Complex.weightedDiskCauchyTransform` on functions whose Cauchy integrands at `z`
are integrable. -/
theorem weightedDiskCauchyTransform_add (γ : ℝ) {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (hf₁ : Integrable (fun w : ℂ ↦ f₁ w / (w - z)) (zernikeDiskMeasure γ))
    (hf₂ : Integrable (fun w : ℂ ↦ f₂ w / (w - z)) (zernikeDiskMeasure γ)) :
    weightedDiskCauchyTransform γ (fun w ↦ f₁ w + f₂ w) z =
      weightedDiskCauchyTransform γ f₁ z + weightedDiskCauchyTransform γ f₂ z := by
  simp only [weightedDiskCauchyTransform_apply, add_div]
  rw [integral_add hf₁ hf₂, mul_add]

/-- Complex scalar linearity of `Complex.weightedDiskCauchyTransform`. -/
theorem weightedDiskCauchyTransform_const_mul (γ : ℝ) (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    weightedDiskCauchyTransform γ (fun w ↦ c * f w) z =
      c * weightedDiskCauchyTransform γ f z := by
  simp only [weightedDiskCauchyTransform_apply, mul_div_assoc, integral_const_mul]
  ring

/-- Finite-sum linearity of `Complex.weightedDiskCauchyTransform`. -/
theorem weightedDiskCauchyTransform_sum {ι : Type*} (γ : ℝ) (s : Finset ι) (f : ι → ℂ → ℂ)
    {z : ℂ}
    (hf : ∀ i ∈ s, Integrable (fun w : ℂ ↦ f i w / (w - z)) (zernikeDiskMeasure γ)) :
    weightedDiskCauchyTransform γ (fun w ↦ ∑ i ∈ s, f i w) z =
      ∑ i ∈ s, weightedDiskCauchyTransform γ (f i) z := by
  have hsum_int_aux : ∀ (t : Finset ι),
      (∀ i ∈ t, Integrable (fun w : ℂ ↦ f i w / (w - z)) (zernikeDiskMeasure γ)) →
      Integrable (fun w : ℂ ↦ (∑ i ∈ t, f i w) / (w - z)) (zernikeDiskMeasure γ) := by
    intro t ht
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha iht =>
      have h1 := ht a (mem_insert_self a t)
      have h2 := iht fun i hi ↦ ht i (mem_insert_of_mem hi)
      exact (h1.add h2).congr (Eventually.of_forall fun w ↦ by simp [sum_insert ha, add_div])
  classical
  induction s using Finset.induction_on with
  | empty => simp [weightedDiskCauchyTransform_apply]
  | insert a s ha ih =>
    have hfa := hf a (mem_insert_self a s)
    have hfs : ∀ i ∈ s, Integrable (fun w : ℂ ↦ f i w / (w - z)) (zernikeDiskMeasure γ) :=
      fun i hi ↦ hf i (mem_insert_of_mem hi)
    simp only [sum_insert ha]
    rw [weightedDiskCauchyTransform_add γ hfa (hsum_int_aux s hfs), ih hfs]

/-- **Complex conjugation symmetry of `Complex.weightedDiskCauchyTransform`**:
for all `γ : ℝ`, `f : ℂ → ℂ`, and `z : ℂ`,
`conj (weightedDiskCauchyTransform γ f z) =
  weightedDiskCauchyTransform γ (fun u ↦ conj (f (conj u))) (conj z)`. -/
theorem conj_weightedDiskCauchyTransform (γ : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    conj (weightedDiskCauchyTransform γ f z) =
      weightedDiskCauchyTransform γ (fun u ↦ conj (f (conj u))) (conj z) := by
  rw [weightedDiskCauchyTransform_apply, weightedDiskCauchyTransform_apply, map_mul, map_inv₀,
    conj_ofReal, ← integral_conj]
  congr 1
  have hmp := (measurePreserving_conj_zernikeDiskMeasure γ).integral_comp
    Complex.conjCLE.toHomeomorph.measurableEmbedding
    (fun u : ℂ ↦ conj (f u / (u - z)))
  rw [← hmp]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  simp [map_div₀, map_sub]

/-! ### 3. Angular Cauchy Integral and Mixed-Monomial Cauchy Transform -/

private lemma intervalIntegral_exp_int_mul_I (k : ℤ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hk
  · subst hk; simp [Complex.ofReal_mul]
  · set c : ℂ := (k : ℂ) * Complex.I
    have hc : c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c)
          (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) θ := fun θ _ ↦ by
      have ht : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c θ := by
        simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul c
      refine ((ht.cexp).div_const c).congr_deriv ?_
      rw [mul_div_cancel_right₀ _ hc]; dsimp only [c]; ring_nf
    have hcont : Continuous (fun θ : ℝ ↦ Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable 0 (2 * Real.pi))]
    have hper : Complex.exp (c * (2 * ↑Real.pi)) = 1 := by
      dsimp only [c]
      rw [show (k : ℂ) * Complex.I * (2 * ↑Real.pi) =
        (k : ℂ) * (2 * ↑Real.pi * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    simp [Complex.ofReal_mul, hper, div_eq_mul_inv]

/-- **Angular Fourier Cauchy integral for `r < ‖z‖`**:
for `n ≤ m`, `z : ℂ`, and `0 < r < ‖z‖`,
`∫ θ in 0..2π, e^{i (n - m) θ} / (r e^{i θ} - z) = -2π r^{m - n} / z^{m - n + 1}`. -/
theorem intervalIntegral_exp_sub_div_circle_of_lt {m n : ℕ} (hnm : n ≤ m)
    {z : ℂ} {r : ℝ} (hr0 : 0 < r) (hrz : r < ‖z‖) :
    ∫ θ in (0 : ℝ)..2 * Real.pi,
        Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) /
          ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - z) =
      -2 * (Real.pi : ℂ) * (r : ℂ) ^ (m - n) / z ^ (m - n + 1) := by
  have hz_pos : 0 < ‖z‖ := hr0.trans hrz
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
  set q : ℝ := r / ‖z‖
  have hq_nn : 0 ≤ q := div_nonneg hr0.le hz_pos.le
  have hq_lt : q < 1 := (div_lt_one hz_pos).mpr hrz
  let F : ℕ → ℝ → ℂ := fun k θ ↦
    -(z ^ (k + 1))⁻¹ * (r : ℂ) ^ k *
      Complex.exp (((((k : ℤ) + (n : ℤ) - (m : ℤ) : ℤ)) : ℂ) * (θ : ℂ) * Complex.I)
  let B : ℕ → ℝ → ℝ := fun k _ ↦ ‖z‖⁻¹ * q ^ k
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k)
      (volume.restrict (Ι (0 : ℝ) (2 * Real.pi))) := fun k ↦ by
    refine Continuous.aestronglyMeasurable ?_
    dsimp only [F]; fun_prop
  have hF_bound : ∀ k : ℕ, ∀ᵐ θ ∂volume, θ ∈ Ι (0 : ℝ) (2 * Real.pi) → ‖F k θ‖ ≤ B k θ :=
    fun k ↦ Eventually.of_forall fun θ _ ↦ by
      dsimp only [F, B, q]
      rw [norm_mul, norm_mul, norm_neg, norm_inv, norm_pow, norm_pow,
        Complex.norm_of_nonneg hr0.le,
        show (((((k : ℤ) + (n : ℤ) - (m : ℤ) : ℤ)) : ℂ) * (θ : ℂ) * Complex.I) =
          ((((k : ℤ) + (n : ℤ) - (m : ℤ) : ℤ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        norm_exp_ofReal_mul_I, mul_one, pow_succ, div_pow]
      exact le_of_eq (by field_simp [hz_pos.ne', pow_ne_zero k hz_pos.ne'])
  have hB_sum : Summable (fun k : ℕ ↦ ‖z‖⁻¹ * q ^ k) :=
    (summable_geometric_of_lt_one hq_nn hq_lt).mul_left ‖z‖⁻¹
  have hB_int : IntervalIntegrable (fun t ↦ ∑' k : ℕ, B k t) volume 0 (2 * Real.pi) :=
    intervalIntegrable_const (c := ∑' k : ℕ, ‖z‖⁻¹ * q ^ k)
  have h_lim : ∀ᵐ θ ∂volume, θ ∈ Ι (0 : ℝ) (2 * Real.pi) →
      HasSum (fun k : ℕ ↦ F k θ)
        (Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) /
          ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - z)) :=
    Eventually.of_forall fun θ _ ↦ by
      set u : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) / z
      have hu_norm : ‖u‖ < 1 := by
        dsimp only [u]
        rw [norm_div, norm_mul, Complex.norm_of_nonneg hr0.le, norm_exp_ofReal_mul_I, mul_one]
        exact hq_lt
      have hgeom := (hasSum_geometric_of_norm_lt_one hu_norm).mul_left
        (-(Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) / z))
      have hval : -(Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) / z) *
          (1 - u)⁻¹ =
          Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) /
            ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - z) := by
        have hsub_ne : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - z ≠ 0 := by
          intro h0
          have heq : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = z := sub_eq_zero.mp h0
          have hn := congrArg norm heq
          rw [norm_mul, Complex.norm_of_nonneg hr0.le, norm_exp_ofReal_mul_I, mul_one] at hn
          linarith
        have h1mu : 1 - u = (z - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) / z := by
          dsimp only [u]; field_simp [hz_ne]
        have hneg_sub : z - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := by
          intro h0; exact hsub_ne (by linear_combination -h0)
        rw [h1mu, inv_div]
        field_simp [hz_ne, hsub_ne, hneg_sub]
        ring
      rw [hval] at hgeom
      refine hgeom.congr_fun fun k ↦ ?_
      dsimp only [F, u]
      have hexp : Complex.exp (((((k : ℤ) + (n : ℤ) - (m : ℤ) : ℤ)) : ℂ) * (θ : ℂ) * Complex.I) =
          Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) *
            Complex.exp ((θ : ℂ) * Complex.I) ^ k := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hexp, div_pow, mul_pow, pow_succ]
      field_simp [hz_ne, pow_ne_zero k hz_ne]
  have hsum_int := intervalIntegral.hasSum_integral_of_dominated_convergence B hF_meas hF_bound
    (Eventually.of_forall fun _ _ ↦ hB_sum) hB_int h_lim
  have hterm : ∀ k : ℕ, ∫ θ in (0 : ℝ)..2 * Real.pi, F k θ =
      if k = m - n then -2 * (Real.pi : ℂ) * (r : ℂ) ^ (m - n) / z ^ (m - n + 1) else 0 := by
    intro k
    dsimp only [F]
    rw [intervalIntegral.integral_const_mul, intervalIntegral_exp_int_mul_I]
    have hk_iff : ((k : ℤ) + (n : ℤ) - (m : ℤ) = 0) ↔ k = m - n := by omega
    split_ifs with h1 h2 h2
    · subst h2; ring
    · exact absurd (hk_iff.mp h1) h2
    · exact absurd (hk_iff.mpr h2) h1
    · simp
  have hsingle : HasSum (fun k : ℕ ↦ ∫ θ in (0 : ℝ)..2 * Real.pi, F k θ)
      (-2 * (Real.pi : ℂ) * (r : ℂ) ^ (m - n) / z ^ (m - n + 1)) := by
    simp_rw [hterm]
    exact hasSum_ite_eq (m - n) _
  exact hsum_int.unique hsingle

/-- **Angular Fourier Cauchy integral for `‖z‖ < r`**:
for `n ≤ m`, `z : ℂ`, and `‖z‖ < r`,
`∫ θ in 0..2π, e^{i (n - m) θ} / (r e^{i θ} - z) = 0`. -/
theorem intervalIntegral_exp_sub_div_circle_of_gt {m n : ℕ} (hnm : n ≤ m)
    {z : ℂ} {r : ℝ} (hzr : ‖z‖ < r) :
    ∫ θ in (0 : ℝ)..2 * Real.pi,
        Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) /
          ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - z) = 0 := by
  have hr_pos : 0 < r := (norm_nonneg z).trans_lt hzr
  have hr_ne : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr_pos.ne'
  set q : ℝ := ‖z‖ / r
  have hq_nn : 0 ≤ q := div_nonneg (norm_nonneg z) hr_pos.le
  have hq_lt : q < 1 := (div_lt_one hr_pos).mpr hzr
  let F : ℕ → ℝ → ℂ := fun k θ ↦
    ((r : ℂ) ^ (k + 1))⁻¹ * z ^ k *
      Complex.exp (((((n : ℤ) - (m : ℤ) - ((k + 1 : ℕ) : ℤ) : ℤ)) : ℂ) * (θ : ℂ) * Complex.I)
  let B : ℕ → ℝ → ℝ := fun k _ ↦ r⁻¹ * q ^ k
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k)
      (volume.restrict (Ι (0 : ℝ) (2 * Real.pi))) := fun k ↦ by
    refine Continuous.aestronglyMeasurable ?_
    dsimp only [F]; fun_prop
  have hF_bound : ∀ k : ℕ, ∀ᵐ θ ∂volume, θ ∈ Ι (0 : ℝ) (2 * Real.pi) → ‖F k θ‖ ≤ B k θ :=
    fun k ↦ Eventually.of_forall fun θ _ ↦ by
      dsimp only [F, B, q]
      rw [norm_mul, norm_mul, norm_inv, norm_pow, norm_pow,
        Complex.norm_of_nonneg hr_pos.le,
        show (((((n : ℤ) - (m : ℤ) - ((k + 1 : ℕ) : ℤ) : ℤ)) : ℂ) * (θ : ℂ) * Complex.I) =
          ((((n : ℤ) - (m : ℤ) - ((k + 1 : ℕ) : ℤ) : ℤ) * θ : ℝ) : ℂ) * Complex.I by
            push_cast; ring,
        norm_exp_ofReal_mul_I, mul_one, pow_succ, div_pow]
      exact le_of_eq (by field_simp [hr_pos.ne', pow_ne_zero k hr_pos.ne'])
  have hB_sum : Summable (fun k : ℕ ↦ r⁻¹ * q ^ k) :=
    (summable_geometric_of_lt_one hq_nn hq_lt).mul_left r⁻¹
  have hB_int : IntervalIntegrable (fun t ↦ ∑' k : ℕ, B k t) volume 0 (2 * Real.pi) :=
    intervalIntegrable_const (c := ∑' k : ℕ, r⁻¹ * q ^ k)
  have h_lim : ∀ᵐ θ ∂volume, θ ∈ Ι (0 : ℝ) (2 * Real.pi) →
      HasSum (fun k : ℕ ↦ F k θ)
        (Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) /
          ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - z)) :=
    Eventually.of_forall fun θ _ ↦ by
      set u : ℂ := z / ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
      have hexp_ne : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
      have hu_norm : ‖u‖ < 1 := by
        dsimp only [u]
        rw [norm_div, norm_mul, Complex.norm_of_nonneg hr_pos.le, norm_exp_ofReal_mul_I, mul_one]
        exact hq_lt
      have hgeom := (hasSum_geometric_of_norm_lt_one hu_norm).mul_left
        (Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) /
          ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      have hval : (Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) /
            ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) * (1 - u)⁻¹ =
          Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) /
            ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - z) := by
        have hsub_ne : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - z ≠ 0 := by
          intro h0
          have heq : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = z := sub_eq_zero.mp h0
          have hn := congrArg norm heq
          rw [norm_mul, Complex.norm_of_nonneg hr_pos.le, norm_exp_ofReal_mul_I, mul_one] at hn
          linarith
        have h1mu : 1 - u =
            ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - z) /
              ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
          dsimp only [u]; field_simp [hr_ne, hexp_ne]
        rw [h1mu, inv_div]
        field_simp [hr_ne, hexp_ne, hsub_ne]
      rw [hval] at hgeom
      refine hgeom.congr_fun fun k ↦ ?_
      dsimp only [F, u]
      have hexp :
          Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) =
          Complex.exp (((((n : ℤ) - (m : ℤ) - ((k + 1 : ℕ) : ℤ) : ℤ)) : ℂ) * (θ : ℂ) * Complex.I) *
            Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) ^ k := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hexp, div_pow, mul_pow, pow_succ]
      field_simp [hr_ne, hexp_ne, pow_ne_zero k hr_ne, pow_ne_zero k hexp_ne]
  have hsum_int := intervalIntegral.hasSum_integral_of_dominated_convergence B hF_meas hF_bound
    (Eventually.of_forall fun _ _ ↦ hB_sum) hB_int h_lim
  have hterm : ∀ k : ℕ, ∫ θ in (0 : ℝ)..2 * Real.pi, F k θ = 0 := by
    intro k
    dsimp only [F]
    have hk_ne : ((n : ℤ) - (m : ℤ) - ((k + 1 : ℕ) : ℤ)) ≠ 0 := by omega
    rw [intervalIntegral.integral_const_mul, intervalIntegral_exp_int_mul_I,
      ite_eq_right_iff.mpr fun h ↦ absurd h hk_ne, mul_zero]
  have hzero : HasSum (fun k : ℕ ↦ ∫ θ in (0 : ℝ)..2 * Real.pi, F k θ) 0 := by
    simp_rw [hterm]
    exact hasSum_zero
  exact hsum_int.unique hzero

private lemma circleAverage_monomial_div_sub {m n j : ℕ} (hjn : j ≤ n) (hnm : n ≤ m)
    {z : ℂ} {r : ℝ} (hr0 : 0 < r) (hrz : r ≠ ‖z‖) :
    Real.circleAverage
        (fun w ↦ conj w ^ (m - j) * w ^ (n - j) * (((1 - ‖w‖ ^ 2) ^ j : ℝ) : ℂ) / (w - z)) 0 r =
      if r < ‖z‖ then
        -(r : ℂ) ^ (2 * (m - j)) * (((1 - r ^ 2) ^ j : ℝ) : ℂ) / z ^ (m - n + 1)
      else 0 := by
  have hjm : j ≤ m := hjn.trans hnm
  rw [Real.circleAverage_def]
  have hcongr : (fun θ : ℝ ↦
        conj (circleMap 0 r θ) ^ (m - j) * (circleMap 0 r θ) ^ (n - j) *
          (((1 - ‖circleMap 0 r θ‖ ^ 2) ^ j : ℝ) : ℂ) / (circleMap 0 r θ - z)) =
      fun θ : ℝ ↦
        ((r : ℂ) ^ (m - j + (n - j)) * (((1 - r ^ 2) ^ j : ℝ) : ℂ)) *
          (Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) /
            ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - z)) := by
    ext θ
    have hnorm : ‖circleMap 0 r θ‖ = r := by
      rw [circleMap_zero, norm_mul, Complex.norm_of_nonneg hr0.le, norm_exp_ofReal_mul_I, mul_one]
    have hconj : conj (circleMap 0 r θ) = (r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)) := by
      rw [circleMap_zero, map_mul, conj_ofReal, ← Complex.exp_conj, map_mul, conj_ofReal, conj_I,
        mul_neg]
    rw [hnorm, hconj, circleMap_zero, mul_pow, mul_pow, ← Complex.exp_nat_mul,
      ← Complex.exp_nat_mul, pow_add]
    have hexp : Complex.exp (((m - j : ℕ) : ℂ) * -((θ : ℂ) * Complex.I)) *
        Complex.exp (((n - j : ℕ) : ℂ) * ((θ : ℂ) * Complex.I)) =
        Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      rw [Nat.cast_sub hjm, Nat.cast_sub hjn, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
      ring
    calc (r : ℂ) ^ (m - j) * Complex.exp (((m - j : ℕ) : ℂ) * -((θ : ℂ) * Complex.I)) *
            ((r : ℂ) ^ (n - j) * Complex.exp (((n - j : ℕ) : ℂ) * ((θ : ℂ) * Complex.I))) *
            (((1 - r ^ 2) ^ j : ℝ) : ℂ) / ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - z)
        = (r : ℂ) ^ (m - j) * (r : ℂ) ^ (n - j) * (((1 - r ^ 2) ^ j : ℝ) : ℂ) *
            (Complex.exp (((m - j : ℕ) : ℂ) * -((θ : ℂ) * Complex.I)) *
              Complex.exp (((n - j : ℕ) : ℂ) * ((θ : ℂ) * Complex.I))) /
            ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - z) := by ring
      _ = _ := by rw [hexp]; ring
  rw [intervalIntegral.integral_congr fun θ _ ↦ congrFun hcongr θ,
    intervalIntegral.integral_const_mul]
  rcases hrz.lt_or_gt with hlt | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
      intervalIntegral_exp_sub_div_circle_of_lt hnm hr0 hlt, Complex.real_smul]
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hpow_r : (r : ℂ) ^ (m - j + (n - j)) * (r : ℂ) ^ (m - n) = (r : ℂ) ^ (2 * (m - j)) := by
      rw [← pow_add, show m - j + (n - j) + (m - n) = 2 * (m - j) by omega]
    set wj : ℂ := (((1 - r ^ 2) ^ j : ℝ) : ℂ)
    rw [ofReal_inv, ofReal_mul, ofReal_ofNat]
    calc (2 * (Real.pi : ℂ))⁻¹ *
            ((r : ℂ) ^ (m - j + (n - j)) * wj *
              (-2 * (Real.pi : ℂ) * (r : ℂ) ^ (m - n) / z ^ (m - n + 1)))
        = -(((r : ℂ) ^ (m - j + (n - j)) * (r : ℂ) ^ (m - n)) * wj / z ^ (m - n + 1)) := by
          field_simp [hpi_ne]
      _ = -(r : ℂ) ^ (2 * (m - j)) * wj / z ^ (m - n + 1) := by
          rw [hpow_r]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hgt.le),
      intervalIntegral_exp_sub_div_circle_of_gt hnm hgt, mul_zero, smul_zero]

/-- **Radial beta-integral reduction of the mixed-monomial Cauchy transform**:
for `-1 < γ`, `j ≤ n ≤ m`, and `z ∈ Metric.ball (0 : ℂ) 1` with `z ≠ 0`,
`[C_γ(\bar w^{m - j} w^{n - j} (1 - ‖w‖²)^j)](z) =
  -z^{-(m - n + 1)} * ∫ t in 0..‖z‖², t^{m - j} (1 - t)^{γ + j}`. -/
theorem weightedDiskCauchyTransform_monomial_eq_radial_integral {γ : ℝ} (hγ : -1 < γ)
    {m n j : ℕ} (hjn : j ≤ n) (hnm : n ≤ m) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hz0 : z ≠ 0) :
    weightedDiskCauchyTransform γ
        (fun w ↦ conj w ^ (m - j) * w ^ (n - j) * (((1 - ‖w‖ ^ 2) ^ j : ℝ) : ℂ)) z =
      -(1 / z ^ (m - n + 1)) *
        (((∫ t in (0 : ℝ)..‖z‖ ^ 2, t ^ (m - j) * (1 - t) ^ (γ + (j : ℝ))) : ℝ) : ℂ) := by
  let g : ℂ → ℂ := fun w ↦
    conj w ^ (m - j) * w ^ (n - j) * (((1 - ‖w‖ ^ 2) ^ j : ℝ) : ℂ) / (w - z)
  have hg_cont : ContinuousOn
      (fun w : ℂ ↦ conj w ^ (m - j) * w ^ (n - j) * (((1 - ‖w‖ ^ 2) ^ j : ℝ) : ℂ))
      (closedBall (0 : ℂ) 1) :=
    (((continuous_conj.pow (m - j)).mul (continuous_id.pow (n - j))).mul
      (Complex.continuous_ofReal.comp
        ((continuous_const.sub (continuous_norm.pow 2)).pow j))).continuousOn
  have hg_int : Integrable g (zernikeDiskMeasure γ) :=
    integrable_div_sub_zernikeDiskMeasure_of_continuousOn hγ hg_cont hz
  rw [weightedDiskCauchyTransform_apply,
    show (∫ w, conj w ^ (m - j) * w ^ (n - j) * (((1 - ‖w‖ ^ 2) ^ j : ℝ) : ℂ) / (w - z)
        ∂zernikeDiskMeasure γ) = ∫ w, g w ∂zernikeDiskMeasure γ from rfl,
    integral_zernikeDiskMeasure_eq_integral_circleAverage hg_int]
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let h_rad : ℝ → ℝ := fun r ↦ 2 * r * r ^ (2 * (m - j)) * (1 - r ^ 2) ^ (γ + (j : ℝ))
  have hae_eq :
      (fun r : ℝ ↦ (2 * Real.pi * r * (1 - r ^ 2) ^ γ) • Real.circleAverage g 0 r)
        =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      (Ioo (0 : ℝ) ‖z‖).indicator
        (fun r : ℝ ↦ (-(Real.pi : ℂ) / z ^ (m - n + 1)) * (h_rad r : ℂ)) := by
    have hae_ne : ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) 1), r ≠ ‖z‖ := ae_iff.mpr (by simp)
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_ne] with r ⟨hr0, hr1⟩ hrz
    dsimp only [g]
    rw [circleAverage_monomial_div_sub hjn hnm hr0 hrz]
    rcases hrz.lt_or_gt with hlt | hgt
    · have hmem : r ∈ Ioo (0 : ℝ) ‖z‖ := ⟨hr0, hlt⟩
      have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith [hr0, hr1]
      have hrpow_comb : (((1 - r ^ 2) ^ γ : ℝ) : ℂ) * (((1 - r ^ 2) ^ j : ℝ) : ℂ) =
          (((1 - r ^ 2) ^ (γ + (j : ℝ)) : ℝ) : ℂ) := by
        rw [← ofReal_mul, ← Real.rpow_natCast (1 - r ^ 2) j, ← Real.rpow_add h1mr2]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, indicator_of_mem hmem, Complex.real_smul]
      dsimp only [h_rad]
      have hcast_rad : ((2 * r * r ^ (2 * (m - j)) * (1 - r ^ 2) ^ (γ + (j : ℝ)) : ℝ) : ℂ) =
          2 * (r : ℂ) * (r : ℂ) ^ (2 * (m - j)) *
            ((((1 - r ^ 2) ^ γ : ℝ) : ℂ) * (((1 - r ^ 2) ^ j : ℝ) : ℂ)) := by
        rw [hrpow_comb]; push_cast; ring
      rw [hcast_rad]
      push_cast
      ring
    · have hnot : r ∉ Ioo (0 : ℝ) ‖z‖ := fun hm ↦ not_lt.mpr hgt.le hm.2
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hgt.le), indicator_of_notMem hnot,
        smul_zero]
  rw [integral_congr_ae hae_eq, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_self_of_subset_left (Ioo_subset_Ioo_right hz_lt.le), integral_const_mul,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hz_pos.le, intervalIntegral.integral_ofReal]
  let sqMap : ℝ → ℝ := fun r ↦ r ^ 2
  let sqDeriv : ℝ → ℝ := fun r ↦ 2 * r
  let betaIntegrand : ℝ → ℝ := fun t ↦ t ^ (m - j) * (1 - t) ^ (γ + (j : ℝ))
  have hψ_cont : ContinuousOn betaIntegrand (sqMap '' uIcc 0 ‖z‖) := by
    refine ((continuous_pow (m - j)).continuousOn).mul ?_
    refine ((continuous_const.sub continuous_id).continuousOn).rpow_const fun t ht ↦ ?_
    rcases ht with ⟨r, hr, rfl⟩
    rw [uIcc_of_le hz_pos.le] at hr
    exact Or.inl (by nlinarith [hr.1, hr.2, hz_lt] : 0 < 1 - r ^ 2).ne'
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (f := sqMap) (f' := sqDeriv) (g := betaIntegrand) (a := 0) (b := ‖z‖)
    (fun r _ ↦ (hasDerivAt_pow 2 r).congr_deriv (by change 2 * r ^ 1 = 2 * r; ring))
    (continuous_const.mul continuous_id).continuousOn hψ_cont
  have hrew : (fun r : ℝ ↦ h_rad r) = fun r : ℝ ↦ (betaIntegrand ∘ sqMap) r * sqDeriv r := by
    ext r
    dsimp only [h_rad, betaIntegrand, sqMap, sqDeriv, Function.comp_apply]
    rw [← pow_mul, mul_comm 2 (m - j)]
    ring
  have hint_sub : ∫ r in (0 : ℝ)..‖z‖, h_rad r =
      ∫ t in (0 : ℝ)..‖z‖ ^ 2, t ^ (m - j) * (1 - t) ^ (γ + (j : ℝ)) := by
    rw [hrew, hsub, show sqMap 0 = 0 by dsimp only [sqMap]; ring]
  rw [hint_sub]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi_ne]

/-- **Pole-free evaluation of the mixed-monomial weighted Cauchy transform**:
valid for all `z ∈ Metric.ball (0 : ℂ) 1` including `z = 0`, for `-1 < γ` and `j ≤ n ≤ m`,
`[C_γ(\bar w^{m - j} w^{n - j} (1 - ‖w‖²)^j)](z) =
  (-z^{n - j} \bar z^{m - j + 1} / (m - j + 1)) * (1 - ‖z‖²)^{γ + j + 1} *
  ₂F₁(1, γ + m + 2; m - j + 2; ‖z‖²)`. -/
theorem weightedDiskCauchyTransform_monomial_poleFree {γ : ℝ} (hγ : -1 < γ)
    {m n j : ℕ} (hjn : j ≤ n) (hnm : n ≤ m) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    weightedDiskCauchyTransform γ
        (fun w ↦ conj w ^ (m - j) * w ^ (n - j) * (((1 - ‖w‖ ^ 2) ^ j : ℝ) : ℂ)) z =
      (-z ^ (n - j) * conj z ^ (m - j + 1) / ((m - j + 1 : ℕ) : ℂ)) *
        (((1 - ‖z‖ ^ 2) ^ (γ + (j : ℝ) + 1) : ℝ) : ℂ) *
        ordinaryHypergeometric 1 ((γ + (m : ℝ) + 2 : ℝ) : ℂ)
          (((m - j + 2 : ℕ) : ℝ) : ℂ) ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  have hjm : j ≤ m := hjn.trans hnm
  by_cases hz0 : z = 0
  · subst hz0
    simp only [map_zero, zero_pow (Nat.succ_ne_zero (m - j)), mul_zero, zero_div, zero_mul]
    let g0 : ℂ → ℂ := fun w ↦
      conj w ^ (m - j) * w ^ (n - j) * (((1 - ‖w‖ ^ 2) ^ j : ℝ) : ℂ) / (w - 0)
    have hg0_int : Integrable g0 (zernikeDiskMeasure γ) := by
      have hg_cont : ContinuousOn
          (fun w : ℂ ↦ conj w ^ (m - j) * w ^ (n - j) * (((1 - ‖w‖ ^ 2) ^ j : ℝ) : ℂ))
          (closedBall (0 : ℂ) 1) :=
        (((continuous_conj.pow (m - j)).mul (continuous_id.pow (n - j))).mul
          (Complex.continuous_ofReal.comp
            ((continuous_const.sub (continuous_norm.pow 2)).pow j))).continuousOn
      exact integrable_div_sub_zernikeDiskMeasure_of_continuousOn hγ hg_cont hz
    rw [weightedDiskCauchyTransform_apply,
      show (∫ w, conj w ^ (m - j) * w ^ (n - j) * (((1 - ‖w‖ ^ 2) ^ j : ℝ) : ℂ) / (w - 0)
          ∂zernikeDiskMeasure γ) = ∫ w, g0 w ∂zernikeDiskMeasure γ from rfl,
      integral_zernikeDiskMeasure_eq_integral_circleAverage hg0_int]
    have hzero : ∫ r in Ioo (0 : ℝ) 1,
        (2 * Real.pi * r * (1 - r ^ 2) ^ γ) • Real.circleAverage g0 0 r = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
      have hrz : r ≠ ‖(0 : ℂ)‖ := by rw [norm_zero]; exact hr.1.ne'
      dsimp only [g0]
      rw [circleAverage_monomial_div_sub hjn hnm hr.1 hrz, norm_zero,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hr.1.le), smul_zero]
    rw [hzero, mul_zero]
  · rw [weightedDiskCauchyTransform_monomial_eq_radial_integral hγ hjn hnm hz hz0]
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hx0 : 0 ≤ ‖z‖ ^ 2 := sq_nonneg ‖z‖
    have hx1 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    set a : ℝ := ((m - j + 1 : ℕ) : ℝ)
    set b : ℝ := γ + (j : ℝ) + 1
    have ha_pos : 0 < a := by dsimp only [a]; positivity
    have hint_eq : ∫ t in (0 : ℝ)..‖z‖ ^ 2, t ^ (m - j) * (1 - t) ^ (γ + (j : ℝ)) =
        ∫ u in (0 : ℝ)..‖z‖ ^ 2, u ^ (a - 1) * (1 - u) ^ (b - 1) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ ?_)
      rw [uIoc_of_le hx0] at hu
      have ha1 : a - 1 = ((m - j : ℕ) : ℝ) := by dsimp only [a]; push_cast; ring
      have hb1 : b - 1 = γ + (j : ℝ) := by dsimp only [b]; ring
      rw [ha1, hb1, Real.rpow_natCast]
    rw [hint_eq,
      Real.intervalIntegral_rpow_mul_one_sub_rpow_eq_euler_ordinaryHypergeometric
        ha_pos hx0 hx1]
    have ha_pow : (‖z‖ ^ 2) ^ a = (‖z‖ ^ 2) ^ (m - j + 1) := by
      dsimp only [a]; exact Real.rpow_natCast _ _
    have hab : a + b = γ + (m : ℝ) + 2 := by
      dsimp only [a, b]; push_cast; rw [Nat.cast_sub hjm]; ring
    have ha1_eq : a + 1 = ((m - j + 2 : ℕ) : ℝ) := by
      dsimp only [a]; push_cast; ring
    rw [ha_pow, hab, ha1_eq, ofReal_mul, ofReal_div, ofReal_mul,
      map_ordinaryHypergeometric_real_complex 1 (γ + (m : ℝ) + 2) ((m - j + 2 : ℕ) : ℝ) (‖z‖ ^ 2)
        (by rwa [abs_of_nonneg hx0]), ofReal_one]
    set F_val : ℂ := ordinaryHypergeometric 1 ((γ + (m : ℝ) + 2 : ℝ) : ℂ)
      (((m - j + 2 : ℕ) : ℝ) : ℂ) ((‖z‖ ^ 2 : ℝ) : ℂ)
    set W_val : ℂ := (((1 - ‖z‖ ^ 2) ^ b : ℝ) : ℂ)
    have hzz_eq : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
      rw [← normSq_eq_norm_sq, mul_conj]
    have hz_split : z ^ (m - j + 1) = z ^ (n - j) * z ^ (m - n + 1) := by
      rw [← pow_add, show n - j + (m - n + 1) = m - j + 1 by omega]
    have hnorm_z : (((‖z‖ ^ 2) ^ (m - j + 1) : ℝ) : ℂ) =
        z ^ (n - j) * z ^ (m - n + 1) * conj z ^ (m - j + 1) := by
      rw [ofReal_pow, hzz_eq, mul_pow, hz_split]
    have hmj1_ne : ((m - j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have hz_pow_ne : z ^ (m - n + 1) ≠ 0 := pow_ne_zero _ hz0
    have ha_cast : (a : ℂ) = ((m - j + 1 : ℕ) : ℂ) := by dsimp only [a]; exact_mod_cast rfl
    change -(1 / z ^ (m - n + 1)) *
        ((((‖z‖ ^ 2) ^ (m - j + 1) : ℝ) : ℂ) * W_val / (a : ℂ) * F_val) =
      (-z ^ (n - j) * conj z ^ (m - j + 1) / ((m - j + 1 : ℕ) : ℂ)) * W_val * F_val
    rw [hnorm_z, ha_cast]
    field_simp [hz_pow_ne, hmj1_ne]

/-- **Quotient form of the mixed-monomial weighted Cauchy transform**:
for `-1 < γ`, `j ≤ n ≤ m`, and `z ∈ Metric.ball (0 : ℂ) 1` with `z ≠ 0`,
`[C_γ(\bar w^{m - j} w^{n - j} (1 - ‖w‖²)^j)](z) =
  (-z^n \bar z^{m + 1} / (m - j + 1)) * (1 - ‖z‖²)^{γ + 1} * ((1 - ‖z‖²) / ‖z‖²)^j *
  ₂F₁(1, γ + m + 2; m - j + 2; ‖z‖²)`. -/
theorem weightedDiskCauchyTransform_monomial {γ : ℝ} (hγ : -1 < γ)
    {m n j : ℕ} (hjn : j ≤ n) (hnm : n ≤ m) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hz0 : z ≠ 0) :
    weightedDiskCauchyTransform γ
        (fun w ↦ conj w ^ (m - j) * w ^ (n - j) * (((1 - ‖w‖ ^ 2) ^ j : ℝ) : ℂ)) z =
      (-z ^ n * conj z ^ (m + 1) / ((m - j + 1 : ℕ) : ℂ)) *
        (((1 - ‖z‖ ^ 2) ^ (γ + 1) : ℝ) : ℂ) *
        ((((1 - ‖z‖ ^ 2) / ‖z‖ ^ 2) ^ j : ℝ) : ℂ) *
        ordinaryHypergeometric 1 ((γ + (m : ℝ) + 2 : ℝ) : ℂ)
          (((m - j + 2 : ℕ) : ℝ) : ℂ) ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  have hjm : j ≤ m := hjn.trans hnm
  rw [weightedDiskCauchyTransform_monomial_poleFree hγ hjn hnm hz]
  set F_val : ℂ := ordinaryHypergeometric 1 ((γ + (m : ℝ) + 2 : ℝ) : ℂ)
    (((m - j + 2 : ℕ) : ℝ) : ℂ) ((‖z‖ ^ 2 : ℝ) : ℂ)
  change _ * F_val = _ * F_val
  congr 1
  have h1mz_pos : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos_of_mem_ball hz
  have hnorm_sq_ne : ((‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz0))
  have hrpow_split : ((1 - ‖z‖ ^ 2) ^ (γ + (j : ℝ) + 1) : ℝ) =
      (1 - ‖z‖ ^ 2) ^ (γ + 1) * (1 - ‖z‖ ^ 2) ^ j := by
    rw [show γ + (j : ℝ) + 1 = (γ + 1) + (j : ℝ) by ring, Real.rpow_add h1mz_pos,
      Real.rpow_natCast]
  have hzn : z ^ n = z ^ (n - j) * z ^ j := by rw [← pow_add, Nat.sub_add_cancel hjn]
  have hzm : conj z ^ (m + 1) = conj z ^ (m - j + 1) * conj z ^ j := by
    rw [← pow_add, show m - j + 1 + j = m + 1 by omega]
  have hzz : z ^ j * conj z ^ j = ((‖z‖ ^ 2 : ℝ) : ℂ) ^ j := by
    rw [← mul_pow, mul_conj, normSq_eq_norm_sq]
  have hquot : ((((1 - ‖z‖ ^ 2) / ‖z‖ ^ 2) ^ j : ℝ) : ℂ) =
      (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ j) / (((‖z‖ ^ 2 : ℝ) : ℂ) ^ j) := by
    rw [div_pow, ofReal_div, ofReal_pow, ofReal_pow]
  rw [hrpow_split, ofReal_mul, ofReal_pow, hquot, hzn, hzm]
  have hmul : (-(z ^ (n - j) * z ^ j) * (conj z ^ (m - j + 1) * conj z ^ j)) =
      (-z ^ (n - j) * conj z ^ (m - j + 1)) * ((‖z‖ ^ 2 : ℝ) : ℂ) ^ j := by
    rw [← hzz]; ring
  rw [hmul]
  field_simp [pow_ne_zero j hnorm_sq_ne]

end Complex

end

end Papers.arxiv_1605_00281
