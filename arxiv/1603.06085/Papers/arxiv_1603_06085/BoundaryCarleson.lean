module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zipeng Wang, Xianfeng Zhao, "Toeplitz
   operators on the weighted harmonic Bergman spaces", arXiv:1603.06085v1,
   https://arxiv.org/abs/1603.06085v1, DOI: https://doi.org/10.1215/17358787-2017-0049. Original
   paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1603_06085.ReverseCarleson

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.Conformal.Area

/-!
# Boundary-Ball Density and Reverse Carleson Characterization (`arXiv:1603.06085v1`)

Formalizes the boundary-ball density predicate `HasBoundaryBallDensity`, rotational invariance of
`standardRadialWeight α`, boundary-ball area estimates, and Lemma 4.3 (`\label{D-K}`: boundary-ball
polar/angular kernel localization estimates `boundaryBall_analytic_compl_bound`,
`integrableOn_boundaryBall_test_analytic`, and `integrableOn_boundaryBall_test_harmonic`) from
Section 4 of Zipeng Wang and Xianfeng Zhao, *Toeplitz operators on the weighted harmonic Bergman
spaces* (`arXiv:1603.06085v1`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1603_06085

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

/-! ### 1. Boundary-Ball Density Predicate -/

/-- Boundary-ball reverse Carleson density condition (`main.tex:1039–1041`):
`|G ∩ B(u, t)| ≥ δ |𝔻 ∩ B(u, t)|` for every `u ∈ ∂𝔻` (`‖u‖ = 1`) and `t > 0`. -/
def HasBoundaryBallDensity (δ : ℝ) (G : Set ℂ) : Prop :=
  ∀ (u : ℂ) (t : ℝ), ‖u‖ = 1 → 0 < t →
    ENNReal.ofReal δ * Complex.diskAreaMeasure (Metric.ball (0 : ℂ) 1 ∩ Metric.ball u t) ≤
      Complex.diskAreaMeasure (G ∩ Metric.ball u t)

/-- Definitional expansion of `HasBoundaryBallDensity`. -/
theorem hasBoundaryBallDensity_def (δ : ℝ) (G : Set ℂ) :
    HasBoundaryBallDensity δ G =
      (∀ (u : ℂ) (t : ℝ), ‖u‖ = 1 → 0 < t →
        ENNReal.ofReal δ * Complex.diskAreaMeasure (Metric.ball (0 : ℂ) 1 ∩ Metric.ball u t) ≤
          Complex.diskAreaMeasure (G ∩ Metric.ball u t)) := by
  unfold HasBoundaryBallDensity; rfl

/-- Equivalence characterization for `HasBoundaryBallDensity`. -/
@[simp] theorem hasBoundaryBallDensity_iff (δ : ℝ) (G : Set ℂ) :
    HasBoundaryBallDensity δ G ↔
      ∀ (u : ℂ) (t : ℝ), ‖u‖ = 1 → 0 < t →
        ENNReal.ofReal δ * Complex.diskAreaMeasure (Metric.ball (0 : ℂ) 1 ∩ Metric.ball u t) ≤
          Complex.diskAreaMeasure (G ∩ Metric.ball u t) :=
  (hasBoundaryBallDensity_def δ G).to_iff

/-- Real-valued equivalence for `HasBoundaryBallDensity` when `0 ≤ δ`. -/
theorem hasBoundaryBallDensity_iff_real {δ : ℝ} (hδ : 0 ≤ δ) (G : Set ℂ) :
    HasBoundaryBallDensity δ G ↔
      ∀ (u : ℂ) (t : ℝ), ‖u‖ = 1 → 0 < t →
        δ * Complex.diskAreaMeasure.real (Metric.ball (0 : ℂ) 1 ∩ Metric.ball u t) ≤
          Complex.diskAreaMeasure.real (G ∩ Metric.ball u t) := by
  rw [hasBoundaryBallDensity_iff]
  refine forall₄_congr fun u t _ _ ↦ ?_
  have h1 : Complex.diskAreaMeasure (Metric.ball (0 : ℂ) 1 ∩ Metric.ball u t) ≠ ∞ :=
    (measure_lt_top _ _).ne
  have h2 : Complex.diskAreaMeasure (G ∩ Metric.ball u t) ≠ ∞ := (measure_lt_top _ _).ne
  rw [Measure.real_def, Measure.real_def, ← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
    ENNReal.ofReal_mul hδ, ENNReal.ofReal_toReal h1, ENNReal.ofReal_toReal h2]

/-! ### 2. Unit-Circle Rotations and Boundary-Ball Area Bounds -/

private lemma measurePreserving_mul_unit_volume {u : ℂ} (hu : ‖u‖ = 1) :
    MeasurePreserving (fun z : ℂ ↦ u * z) volume volume := by
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  have hstar_u : ‖star u‖ = 1 := by rw [norm_star, hu]
  have hsu : star u * u = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hu, Complex.ofReal_one, one_pow]
  have hus : u * star u = 1 := by rw [mul_comm, hsu]
  refine ⟨by fun_prop, ?_⟩
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs]
  have hpre : (fun z : ℂ ↦ u * z) ⁻¹' s = (fun z : ℂ ↦ star u * z) '' s := by
    ext z; constructor
    · intro hz
      refine ⟨u * z, hz, ?_⟩
      dsimp only
      rw [← mul_assoc, hsu, one_mul]
    · rintro ⟨w, hw, rfl⟩
      change u * (star u * w) ∈ s
      rwa [← mul_assoc, hus, one_mul]
  rw [hpre, TauCeti.volume_image_eq_lintegral_enorm_deriv_sq (f := fun z : ℂ ↦ star u * z)
      (fun _ _ ↦ DifferentiableAt.const_mul differentiableAt_id (star u)) hs.nullMeasurableSet
      (fun _ _ _ _ h ↦ mul_left_cancel₀ (star_ne_zero.mpr hu0) h)]
  have hderiv : ∀ z : ℂ, ‖deriv (fun w : ℂ ↦ star u * w) z‖ₑ ^ 2 = 1 := fun z ↦ by
    rw [deriv_const_mul_id, ← ofReal_norm, hstar_u, ENNReal.ofReal_one, one_pow]
  simp_rw [hderiv, setLIntegral_one]

/-- Unit-circle multiplication preserves `Complex.diskAreaMeasure`. -/
theorem measurePreserving_mul_unit_diskArea {u : ℂ} (hu : ‖u‖ = 1) :
    MeasurePreserving (fun z : ℂ ↦ u * z) Complex.diskAreaMeasure Complex.diskAreaMeasure := by
  have hpre : (fun z : ℂ ↦ u * z) ⁻¹' Metric.ball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
    ext z; simp [hu]
  refine ⟨by fun_prop, ?_⟩
  ext s hs
  have hcap : ((fun z : ℂ ↦ u * z) ⁻¹' s) ∩ Metric.ball (0 : ℂ) 1 =
      (fun z : ℂ ↦ u * z) ⁻¹' (s ∩ Metric.ball (0 : ℂ) 1) := by
    rw [preimage_inter, hpre]
  rw [Measure.map_apply (by fun_prop) hs, Complex.diskAreaMeasure_def, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.restrict_apply ((continuous_const_mul u).measurable hs),
    Measure.restrict_apply hs, hcap,
    (measurePreserving_mul_unit_volume hu).measure_preimage
      (hs.inter isOpen_ball.measurableSet).nullMeasurableSet]

/-- Unit-circle multiplication preserves `diskWeightMeasure (standardRadialWeight α)`. -/
theorem measurePreserving_mul_unit_standardRadial (α : ℝ) {u : ℂ} (hu : ‖u‖ = 1) :
    MeasurePreserving (fun z : ℂ ↦ u * z)
      (Complex.diskWeightMeasure (Complex.standardRadialWeight α))
      (Complex.diskWeightMeasure (Complex.standardRadialWeight α)) := by
  refine ⟨by fun_prop, ?_⟩
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs]
  have hmp := measurePreserving_mul_unit_diskArea hu
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  rw [Complex.diskWeightMeasure_def,
    withDensity_apply _ ((continuous_const_mul u).measurable hs),
    withDensity_apply _ hs,
    ← lintegral_indicator ((continuous_const_mul u).measurable hs),
    ← lintegral_indicator hs,
    ← hmp.lintegral_comp_emb (Homeomorph.mulLeft₀ u hu0).measurableEmbedding
      (s.indicator (Complex.standardRadialWeight α))]
  refine lintegral_congr fun z ↦ ?_
  change (((fun x : ℂ ↦ u * x) ⁻¹' s).indicator (Complex.standardRadialWeight α)) z =
    (s.indicator (Complex.standardRadialWeight α)) (u * z)
  by_cases hz : u * z ∈ s
  · have hz' : z ∈ (fun w : ℂ ↦ u * w) ⁻¹' s := hz
    simp only [indicator_of_mem hz, indicator_of_mem hz',
      Complex.standardRadialWeight_apply, norm_mul, hu, one_mul]
  · have hz' : z ∉ (fun w : ℂ ↦ u * w) ⁻¹' s := hz
    simp only [indicator_of_notMem hz, indicator_of_notMem hz']

/-- Two-sided Euclidean area bounds `t^2 / 4 ≤ |𝔻 ∩ B(u, t)| ≤ t^2` (`‖u‖ = 1`, `0 < t ≤ 1`). -/
theorem diskAreaMeasure_real_inter_ball_unit_bounds {u : ℂ} (hu : ‖u‖ = 1)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    t ^ 2 / 4 ≤ Complex.diskAreaMeasure.real (Metric.ball (0 : ℂ) 1 ∩ Metric.ball u t) ∧
      Complex.diskAreaMeasure.real (Metric.ball (0 : ℂ) 1 ∩ Metric.ball u t) ≤ t ^ 2 := by
  set c : ℂ := ((1 - t / 2 : ℝ) : ℂ) * u
  have hsub : Metric.ball c (t / 2) ⊆ Metric.ball (0 : ℂ) 1 ∩ Metric.ball u t := fun z hz ↦ by
    rw [mem_ball_iff_norm] at hz
    have h1 : ‖c‖ = 1 - t / 2 := by
      dsimp [c]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hu, mul_one]
    have h2 : ‖c - u‖ = t / 2 := by
      rw [show c - u = ((-(t / 2) : ℝ) : ℂ) * u by dsimp [c]; push_cast; ring,
        norm_mul, Complex.norm_real, norm_neg, Real.norm_of_nonneg (by positivity), hu, mul_one]
    have ht1' := norm_add_le (z - c) c; rw [sub_add_cancel] at ht1'
    have ht2' := norm_add_le (z - c) (c - u); rw [sub_add_sub_cancel] at ht2'
    exact ⟨mem_ball_zero_iff.mpr (by linarith), mem_ball_iff_norm.mpr (by linarith)⟩
  have hlow : t ^ 2 / 4 ≤
      Complex.diskAreaMeasure.real (Metric.ball (0 : ℂ) 1 ∩ Metric.ball u t) := by
    have harea : Complex.diskAreaMeasure (Metric.ball c (t / 2)) = ENNReal.ofReal ((t / 2) ^ 2) :=
      diskAreaMeasure_ball_of_subset (by positivity) (hsub.trans inter_subset_left)
    have hmono := ENNReal.toReal_mono (measure_lt_top Complex.diskAreaMeasure _).ne
      (measure_mono hsub)
    rw [harea, ENNReal.toReal_ofReal (sq_nonneg _), ← Measure.real_def] at hmono
    linarith [show (t / 2) ^ 2 = t ^ 2 / 4 by ring]
  have hup : Complex.diskAreaMeasure.real (Metric.ball (0 : ℂ) 1 ∩ Metric.ball u t) ≤ t ^ 2 := by
    have hmono := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((measure_mono (inter_subset_right : Metric.ball (0 : ℂ) 1 ∩ Metric.ball u t ⊆
        Metric.ball u t)).trans (diskAreaMeasure_ball_le u ht0.le))
    rwa [ENNReal.toReal_ofReal (sq_nonneg _), ← Measure.real_def] at hmono
  exact ⟨hlow, hup⟩

/-! ### 3. Lemma 4.3 (`\label{D-K}`): Boundary-Ball Localized Kernel Test Functions -/

/-- Pointwise comparability `(1 - ‖ζ‖)^α ≍ (1 - ‖ζ‖^2)^α` on `𝔻`. -/
theorem one_sub_norm_rpow_le_factor (α : ℝ) {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    (1 - ‖ζ‖) ^ α ≤ max 1 ((2 : ℝ) ^ (-α)) * (1 - ‖ζ‖ ^ 2) ^ α ∧
      (1 - ‖ζ‖ ^ 2) ^ α ≤ max 1 ((2 : ℝ) ^ α) * (1 - ‖ζ‖) ^ α := by
  have hζ1 : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
  have h1pos : 0 < 1 - ‖ζ‖ := sub_pos.mpr hζ1
  have h2pos : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
  have hle1 : 1 - ‖ζ‖ ≤ 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
  have hle2 : 1 - ‖ζ‖ ^ 2 ≤ 2 * (1 - ‖ζ‖) := by nlinarith [norm_nonneg ζ]
  by_cases hα : 0 ≤ α
  · have h1 : (1 - ‖ζ‖) ^ α ≤ 1 * (1 - ‖ζ‖ ^ 2) ^ α := by
      simpa only [one_mul] using Real.rpow_le_rpow h1pos.le hle1 hα
    have h2 : (1 - ‖ζ‖ ^ 2) ^ α ≤ (2 : ℝ) ^ α * (1 - ‖ζ‖) ^ α := by
      rw [← Real.mul_rpow (by positivity) h1pos.le]
      exact Real.rpow_le_rpow h2pos.le hle2 hα
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg h2pos.le _)),
      h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg h1pos.le _))⟩
  · push Not at hα
    have h1 : (1 - ‖ζ‖) ^ α ≤ (2 : ℝ) ^ (-α) * (1 - ‖ζ‖ ^ 2) ^ α := by
      have hmul : (1 - ‖ζ‖ ^ 2) ^ α ≥ (2 * (1 - ‖ζ‖)) ^ α :=
        Real.rpow_le_rpow_of_nonpos h2pos hle2 hα.le
      rw [Real.mul_rpow (by positivity) h1pos.le] at hmul
      calc (1 - ‖ζ‖) ^ α = (2 : ℝ) ^ (-α) * ((2 : ℝ) ^ α * (1 - ‖ζ‖) ^ α) := by
            rw [← mul_assoc, ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, one_mul]
        _ ≤ (2 : ℝ) ^ (-α) * (1 - ‖ζ‖ ^ 2) ^ α :=
            mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg (by positivity) _)
    have h2 : (1 - ‖ζ‖ ^ 2) ^ α ≤ 1 * (1 - ‖ζ‖) ^ α := by
      simpa only [one_mul] using Real.rpow_le_rpow_of_nonpos h1pos hle1 hα.le
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg h2pos.le _)),
      h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg h1pos.le _))⟩

/-- Integrability of `ζ ↦ (1 - ‖ζ‖)^α` against `Complex.diskAreaMeasure` (`α > -1`). -/
theorem integrable_one_sub_norm_rpow_diskAreaMeasure (α : ℝ) [Fact (-1 < α)] :
    Integrable (fun ζ : ℂ ↦ (1 - ‖ζ‖) ^ α) Complex.diskAreaMeasure := by
  have hm : AEStronglyMeasurable (fun ζ : ℂ ↦ (1 - ‖ζ‖) ^ α) Complex.diskAreaMeasure :=
    ((continuous_const.sub continuous_norm).measurable.pow_const α).aestronglyMeasurable
  refine (Complex.integrable_one_sub_norm_sq_rpow_diskAreaMeasure α).const_mul
    (max 1 ((2 : ℝ) ^ (-α))) |>.mono' hm ?_
  filter_upwards [Complex.ae_mem_ball_diskAreaMeasure] with ζ hζ
  have hnn : 0 ≤ (1 - ‖ζ‖) ^ α :=
    Real.rpow_nonneg (sub_nonneg.mpr (mem_ball_zero_iff.mp hζ).le) _
  rw [Real.norm_of_nonneg hnn]
  exact (one_sub_norm_rpow_le_factor α hζ).1

private lemma norm_analyticStandardKernel_sq_of_real (α : ℝ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    ‖Complex.analyticStandardKernel α (a : ℂ) ζ‖ ^ 2 =
      (‖1 - (a : ℂ) * ζ‖ ^ 2) ^ (-(2 + α)) := by
  have ha_ball : (a : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ha0]; exact ha1
  have hmul : ‖(a : ℂ) * ζ‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0]
    nlinarith [norm_nonneg ζ, mem_ball_zero_iff.mp hζ]
  have hne : 1 - star (a : ℂ) * ζ ≠ 0 := by
    intro h0
    have := congrArg norm (sub_eq_zero.mp h0)
    rw [norm_one, Complex.star_def, Complex.conj_ofReal] at this; linarith
  rw [Complex.analyticStandardKernel_def, Complex.norm_cpow_of_ne_zero hne]
  have him : (-((2 + α : ℝ) : ℂ)).im = 0 := by simp
  have hre : (-((2 + α : ℝ) : ℂ)).re = -(2 + α) := by simp
  rw [him, hre, mul_zero, Real.exp_zero, div_one, Complex.star_def, Complex.conj_ofReal,
    ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _),
    ← Real.rpow_natCast ‖1 - (a : ℂ) * ζ‖ 2, ← Real.rpow_mul (norm_nonneg _)]
  congr 1; push_cast; ring

/-- Upper bound `(1 - a)^{-2(2+α)}` on `‖analyticStandardKernel α a ζ‖^2` (`a ∈ [0, 1)`). -/
theorem norm_analyticStandardKernel_sq_le_of_real (α : ℝ) [Fact (-1 < α)] {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    ‖Complex.analyticStandardKernel α (a : ℂ) ζ‖ ^ 2 ≤ (1 - a) ^ (-2 * (2 + α)) := by
  rw [norm_analyticStandardKernel_sq_of_real α ha0 ha1 hζ]
  have hpos : 0 < 1 - a := sub_pos.mpr ha1
  have hlow : (1 - a) ^ 2 ≤ ‖1 - (a : ℂ) * ζ‖ ^ 2 := by
    have htri := norm_sub_norm_le (1 : ℂ) ((a : ℂ) * ζ)
    have hmul : ‖(a : ℂ) * ζ‖ ≤ a := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0]
      exact mul_le_of_le_one_right ha0 (mem_ball_zero_iff.mp hζ).le
    rw [norm_one] at htri
    exact pow_le_pow_left₀ hpos.le (by linarith) 2
  have hexp : -(2 + α) ≤ 0 := by linarith [(Fact.out : -1 < α)]
  calc (‖1 - (a : ℂ) * ζ‖ ^ 2) ^ (-(2 + α))
    _ ≤ ((1 - a) ^ 2) ^ (-(2 + α)) :=
        Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hpos) hlow hexp
    _ = (1 - a) ^ (-2 * (2 + α)) := by
        rw [← Real.rpow_natCast (1 - a) 2, ← Real.rpow_mul hpos.le]; congr 1; push_cast; ring

private lemma norm_harmonicStandardKernel_le_analytic (α : ℝ) [Fact (-1 < α)] {z₀ ζ : ℂ}
    (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    ‖Complex.harmonicStandardKernel α z₀ ζ‖ ≤
      (2 + (2 : ℝ) ^ (2 + α)) * ‖Complex.analyticStandardKernel α z₀ ζ‖ := by
  have h1z : ‖1 - star z₀ * ζ‖ ≤ 2 := by
    calc ‖1 - star z₀ * ζ‖ ≤ ‖(1 : ℂ)‖ + ‖star z₀ * ζ‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by
          rw [norm_one, norm_mul, norm_star]
          nlinarith [norm_nonneg z₀, norm_nonneg ζ, mem_ball_zero_iff.mp hz₀,
            mem_ball_zero_iff.mp hζ]
      _ = 2 := by norm_num
  have hne : 1 - star z₀ * ζ ≠ 0 := by
    intro h0; have := congrArg norm (sub_eq_zero.mp h0)
    rw [norm_one, norm_mul, norm_star] at this
    nlinarith [norm_nonneg z₀, norm_nonneg ζ, mem_ball_zero_iff.mp hz₀, mem_ball_zero_iff.mp hζ]
  have hlow : (2 : ℝ) ^ (-(2 + α)) ≤ ‖Complex.analyticStandardKernel α z₀ ζ‖ := by
    rw [Complex.analyticStandardKernel_def, Complex.norm_cpow_of_ne_zero hne]
    have him : (-((2 + α : ℝ) : ℂ)).im = 0 := by simp
    have hre : (-((2 + α : ℝ) : ℂ)).re = -(2 + α) := by simp
    rw [him, hre, mul_zero, Real.exp_zero, div_one]
    exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hne) h1z
      (by linarith [(Fact.out : -1 < α)])
  have hone : 1 ≤ (2 : ℝ) ^ (2 + α) * ‖Complex.analyticStandardKernel α z₀ ζ‖ := by
    have h2 : (2 : ℝ) ^ (2 + α) * (2 : ℝ) ^ (-(2 + α)) = 1 := by
      rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
    calc (1 : ℝ) = (2 : ℝ) ^ (2 + α) * (2 : ℝ) ^ (-(2 + α)) := h2.symm
      _ ≤ (2 : ℝ) ^ (2 + α) * ‖Complex.analyticStandardKernel α z₀ ζ‖ :=
          mul_le_mul_of_nonneg_left hlow (Real.rpow_nonneg (by positivity) _)
  have hadd := norm_add_le (Complex.analyticStandardKernel α z₀ ζ)
    (star (Complex.analyticStandardKernel α z₀ ζ))
  calc ‖Complex.harmonicStandardKernel α z₀ ζ‖
    _ = ‖Complex.analyticStandardKernel α z₀ ζ + star (Complex.analyticStandardKernel α z₀ ζ) -
          1‖ := by rw [Complex.harmonicStandardKernel_def]
    _ ≤ ‖Complex.analyticStandardKernel α z₀ ζ + star (Complex.analyticStandardKernel α z₀ ζ)‖ +
          ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ ≤ ‖Complex.analyticStandardKernel α z₀ ζ‖ + ‖star (Complex.analyticStandardKernel α z₀ ζ)‖ +
          1 := by rw [norm_one]; linarith
    _ = 2 * ‖Complex.analyticStandardKernel α z₀ ζ‖ + 1 := by rw [norm_star]; ring
    _ ≤ 2 * ‖Complex.analyticStandardKernel α z₀ ζ‖ +
          (2 : ℝ) ^ (2 + α) * ‖Complex.analyticStandardKernel α z₀ ζ‖ := by linarith
    _ = (2 + (2 : ℝ) ^ (2 + α)) * ‖Complex.analyticStandardKernel α z₀ ζ‖ := by ring

private lemma continuousOn_analyticStandardKernel (α : ℝ) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) :
    ContinuousOn (fun ζ ↦ Complex.analyticStandardKernel α z₀ ζ) (Metric.ball (0 : ℂ) 1) := by
  intro ζ hζ
  simp_rw [Complex.analyticStandardKernel_def]
  have hd : DifferentiableAt ℂ (fun w : ℂ ↦ (1 - star z₀ * w) ^ (-((2 + α : ℝ) : ℂ))) ζ :=
    ((differentiableAt_const (1 : ℂ)).sub ((differentiableAt_const (star z₀)).mul
      (differentiableAt_id (𝕜 := ℂ)))).cpow_const
        (Complex.ball_one_subset_slitPlane (mem_ball_iff_norm.mpr <| by
          change ‖(1 - star z₀ * ζ) - 1‖ < 1
          rw [show (1 : ℂ) - star z₀ * ζ - 1 = -(star z₀ * ζ) by ring,
            norm_neg, norm_mul, norm_star]
          nlinarith [norm_nonneg z₀, norm_nonneg ζ, mem_ball_zero_iff.mp hz₀,
            mem_ball_zero_iff.mp hζ]))
  exact hd.differentiableWithinAt.continuousWithinAt

/-- Integrability of the Lemma 4.3 analytic kernel test function on `𝔻` against
`(1 - ‖ζ‖) ^ α dA(ζ)`. -/
theorem integrableOn_boundaryBall_test_analytic (α : ℝ) [Fact (-1 < α)] {z₀ : ℂ}
    (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) :
    IntegrableOn (fun ζ ↦ ‖(Real.sqrt (1 + α) : ℂ) * Complex.analyticStandardKernel α z₀ ζ *
        ((1 - ‖z₀‖ ^ 2) ^ ((2 + α) / 2) : ℝ)‖ ^ 2 * (1 - ‖ζ‖) ^ α)
      (Metric.ball (0 : ℂ) 1) Complex.diskAreaMeasure := by
  have hz₀_norm : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  have h1z₀ : 0 < 1 - ‖z₀‖ := sub_pos.mpr hz₀_norm
  have hbd : ∀ᵐ ζ ∂Complex.diskAreaMeasure.restrict (Metric.ball (0 : ℂ) 1),
      ‖‖(Real.sqrt (1 + α) : ℂ) * Complex.analyticStandardKernel α z₀ ζ *
          ((1 - ‖z₀‖ ^ 2) ^ ((2 + α) / 2) : ℝ)‖ ^ 2 * (1 - ‖ζ‖) ^ α‖ ≤
        (1 + α) * (1 - ‖z₀‖ ^ 2) ^ (2 + α) * (1 - ‖z₀‖) ^ (-2 * (2 + α)) * (1 - ‖ζ‖) ^ α := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with ζ hζ
    have hnn1 : 0 ≤ (1 - ‖ζ‖) ^ α :=
      Real.rpow_nonneg (sub_nonneg.mpr (mem_ball_zero_iff.mp hζ).le) _
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hnn1)]
    have hK_le : ‖Complex.analyticStandardKernel α z₀ ζ‖ ^ 2 ≤ (1 - ‖z₀‖) ^ (-2 * (2 + α)) := by
      have hmul : ‖star z₀ * ζ‖ ≤ ‖z₀‖ := by
        rw [norm_mul, norm_star]; exact mul_le_of_le_one_right (norm_nonneg _)
          (mem_ball_zero_iff.mp hζ).le
      have htri := norm_sub_norm_le (1 : ℂ) (star z₀ * ζ); rw [norm_one] at htri
      have hne : 1 - star z₀ * ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at htri; linarith
      rw [Complex.analyticStandardKernel_def, Complex.norm_cpow_of_ne_zero hne]
      have him : (-((2 + α : ℝ) : ℂ)).im = 0 := by simp
      have hre : (-((2 + α : ℝ) : ℂ)).re = -(2 + α) := by simp
      rw [him, hre, mul_zero, Real.exp_zero, div_one, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (norm_nonneg _)]
      calc ‖1 - star z₀ * ζ‖ ^ (-(2 + α) * (2 : ℕ))
        _ = ‖1 - star z₀ * ζ‖ ^ (-2 * (2 + α)) := by congr 1; push_cast; ring
        _ ≤ (1 - ‖z₀‖) ^ (-2 * (2 + α)) :=
            Real.rpow_le_rpow_of_nonpos h1z₀ (by linarith)
              (by linarith [(Fact.out : -1 < α)])
    have h1z₀_sq : 0 < 1 - ‖z₀‖ ^ 2 := by nlinarith [norm_nonneg z₀]
    have hα1 : 0 ≤ 1 + α := by linarith [(Fact.out : -1 < α)]
    have hf_le : ‖(Real.sqrt (1 + α) : ℂ) * Complex.analyticStandardKernel α z₀ ζ *
          ((1 - ‖z₀‖ ^ 2) ^ ((2 + α) / 2) : ℝ)‖ ^ 2 ≤
        (1 + α) * (1 - ‖z₀‖ ^ 2) ^ (2 + α) * (1 - ‖z₀‖) ^ (-2 * (2 + α)) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.norm_of_nonneg (Real.rpow_nonneg h1z₀_sq.le _), mul_pow, mul_pow,
        Real.sq_sqrt hα1, ← Real.rpow_natCast ((1 - ‖z₀‖ ^ 2) ^ _) 2,
        ← Real.rpow_mul h1z₀_sq.le, show (2 + α) / 2 * (2 : ℕ) = 2 + α by push_cast; ring]
      rw [mul_right_comm (1 + α)]
      exact mul_le_mul_of_nonneg_left hK_le (mul_nonneg hα1 (Real.rpow_nonneg h1z₀_sq.le _))
    exact mul_le_mul_of_nonneg_right hf_le hnn1
  have hm : AEStronglyMeasurable (fun ζ ↦ ‖(Real.sqrt (1 + α) : ℂ) *
      Complex.analyticStandardKernel α z₀ ζ * ((1 - ‖z₀‖ ^ 2) ^ ((2 + α) / 2) : ℝ)‖ ^ 2 *
      (1 - ‖ζ‖) ^ α) (Complex.diskAreaMeasure.restrict (Metric.ball (0 : ℂ) 1)) :=
    (((Complex.aestronglyMeasurable_diskAreaMeasure_of_continuousOn
      ((continuousOn_const.mul (continuousOn_analyticStandardKernel α hz₀)).mul
        continuousOn_const)).norm.pow 2).mul
      ((continuous_const.sub continuous_norm).measurable.pow_const α).aestronglyMeasurable).restrict
  exact ((integrable_one_sub_norm_rpow_diskAreaMeasure α).const_mul _).integrableOn.mono' hm hbd

/-- Integrability of the Lemma 4.3 harmonic kernel test function on `𝔻` against
`(1 - ‖ζ‖) ^ α dA(ζ)`. -/
theorem integrableOn_boundaryBall_test_harmonic (α : ℝ) [Fact (-1 < α)] {z₀ : ℂ}
    (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) :
    IntegrableOn (fun ζ ↦ ‖(Real.sqrt (1 + α) : ℂ) * Complex.harmonicStandardKernel α z₀ ζ *
        ((1 - ‖z₀‖ ^ 2) ^ ((2 + α) / 2) : ℝ)‖ ^ 2 * (1 - ‖ζ‖) ^ α)
      (Metric.ball (0 : ℂ) 1) Complex.diskAreaMeasure := by
  set C := (2 + (2 : ℝ) ^ (2 + α)) ^ 2
  have hm : AEStronglyMeasurable (fun ζ ↦ ‖(Real.sqrt (1 + α) : ℂ) *
      Complex.harmonicStandardKernel α z₀ ζ * ((1 - ‖z₀‖ ^ 2) ^ ((2 + α) / 2) : ℝ)‖ ^ 2 *
      (1 - ‖ζ‖) ^ α) (Complex.diskAreaMeasure.restrict (Metric.ball (0 : ℂ) 1)) := by
    have hK_cont := continuousOn_analyticStandardKernel α hz₀
    have hR_cont : ContinuousOn (fun ζ ↦ Complex.harmonicStandardKernel α z₀ ζ)
        (Metric.ball (0 : ℂ) 1) := by
      simp_rw [Complex.harmonicStandardKernel_def]
      exact (hK_cont.add (continuous_star.comp_continuousOn hK_cont)).sub continuousOn_const
    exact (((Complex.aestronglyMeasurable_diskAreaMeasure_of_continuousOn
      ((continuousOn_const.mul hR_cont).mul continuousOn_const)).norm.pow 2).mul
      ((continuous_const.sub continuous_norm).measurable.pow_const α).aestronglyMeasurable).restrict
  refine ((integrableOn_boundaryBall_test_analytic α hz₀).const_mul C).mono' hm ?_
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with ζ hζ
  have hnn1 : 0 ≤ (1 - ‖ζ‖) ^ α :=
    Real.rpow_nonneg (sub_nonneg.mpr (mem_ball_zero_iff.mp hζ).le) _
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hnn1)]
  have hle := norm_harmonicStandardKernel_le_analytic α hz₀ hζ
  have hsq : ‖(Real.sqrt (1 + α) : ℂ) * Complex.harmonicStandardKernel α z₀ ζ *
        ((1 - ‖z₀‖ ^ 2) ^ ((2 + α) / 2) : ℝ)‖ ^ 2 ≤
      C * ‖(Real.sqrt (1 + α) : ℂ) * Complex.analyticStandardKernel α z₀ ζ *
        ((1 - ‖z₀‖ ^ 2) ^ ((2 + α) / 2) : ℝ)‖ ^ 2 := by
    simp only [norm_mul, mul_pow]
    calc ‖(Real.sqrt (1 + α) : ℂ)‖ ^ 2 * ‖Complex.harmonicStandardKernel α z₀ ζ‖ ^ 2 *
          ‖(((1 - ‖z₀‖ ^ 2) ^ ((2 + α) / 2) : ℝ) : ℂ)‖ ^ 2
      _ ≤ ‖(Real.sqrt (1 + α) : ℂ)‖ ^ 2 *
            (((2 + (2 : ℝ) ^ (2 + α)) * ‖Complex.analyticStandardKernel α z₀ ζ‖) ^ 2) *
            ‖(((1 - ‖z₀‖ ^ 2) ^ ((2 + α) / 2) : ℝ) : ℂ)‖ ^ 2 := by
          gcongr
      _ = C * (‖(Real.sqrt (1 + α) : ℂ)‖ ^ 2 * ‖Complex.analyticStandardKernel α z₀ ζ‖ ^ 2 *
            ‖(((1 - ‖z₀‖ ^ 2) ^ ((2 + α) / 2) : ℝ) : ℂ)‖ ^ 2) := by
          dsimp [C]; ring
  calc ‖(Real.sqrt (1 + α) : ℂ) * Complex.harmonicStandardKernel α z₀ ζ *
        ((1 - ‖z₀‖ ^ 2) ^ ((2 + α) / 2) : ℝ)‖ ^ 2 * (1 - ‖ζ‖) ^ α
    _ ≤ C * ‖(Real.sqrt (1 + α) : ℂ) * Complex.analyticStandardKernel α z₀ ζ *
          ((1 - ‖z₀‖ ^ 2) ^ ((2 + α) / 2) : ℝ)‖ ^ 2 * (1 - ‖ζ‖) ^ α :=
        mul_le_mul_of_nonneg_right hsq hnn1
    _ = C * (‖(Real.sqrt (1 + α) : ℂ) * Complex.analyticStandardKernel α z₀ ζ *
          ((1 - ‖z₀‖ ^ 2) ^ ((2 + α) / 2) : ℝ)‖ ^ 2 * (1 - ‖ζ‖) ^ α) := by ring

private lemma norm_sq_one_sub_mul_circleMap (a r θ : ℝ) :
    ‖1 - (a : ℂ) * circleMap 0 r θ‖ ^ 2 =
      (1 - a * r) ^ 2 + 4 * a * r * Real.sin (θ / 2) ^ 2 := by
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (θ / 2)
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h2; linarith
  have hre : (1 - (a : ℂ) * circleMap 0 r θ).re = 1 - a * r * Real.cos θ := by
    simp [circleMap, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re]; ring
  have him : (1 - (a : ℂ) * circleMap 0 r θ).im = -(a * r * Real.sin θ) := by
    simp [circleMap, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re]; ring
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
  have hsc := Real.sin_sq_add_cos_sq θ
  calc (1 - a * r * Real.cos θ) * (1 - a * r * Real.cos θ) +
        -(a * r * Real.sin θ) * -(a * r * Real.sin θ)
    _ = 1 - 2 * a * r * Real.cos θ + (a * r) ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = 1 - 2 * a * r * (1 - 2 * Real.sin (θ / 2) ^ 2) + (a * r) ^ 2 * 1 := by rw [hsc, hcos]
    _ = (1 - a * r) ^ 2 + 4 * a * r * Real.sin (θ / 2) ^ 2 := by ring

private lemma norm_sq_one_sub_mul_circleMap_ge {a r θ : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    (1 - a * r) ^ 2 + (4 / Real.pi ^ 2) * a * r * θ ^ 2 ≤
      ‖1 - (a : ℂ) * circleMap 0 r θ‖ ^ 2 := by
  rw [norm_sq_one_sub_mul_circleMap]
  have hle : |θ / 2| ≤ Real.pi / 2 := abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hj := Real.mul_abs_le_abs_sin hle
  have hsq : θ ^ 2 / Real.pi ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
    have hsq' := pow_le_pow_left₀ (by positivity) hj 2
    rw [mul_pow, sq_abs, sq_abs,
      show (2 / Real.pi) ^ 2 * (θ / 2) ^ 2 = θ ^ 2 / Real.pi ^ 2 by ring] at hsq'
    exact hsq'
  have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 4 * a * r)
  rw [show 4 * a * r * (θ ^ 2 / Real.pi ^ 2) = 4 / Real.pi ^ 2 * a * r * θ ^ 2 by ring] at hmul
  exact add_le_add_right hmul _

private lemma norm_sq_one_sub_mul_circleMap_ge_sixteenth {a r θ : ℝ} (ha : 1 / 2 ≤ a)
    (hr : 1 / 2 ≤ r) (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    (1 - a * r) ^ 2 + θ ^ 2 / 16 ≤ ‖1 - (a : ℂ) * circleMap 0 r θ‖ ^ 2 := by
  have hge := norm_sq_one_sub_mul_circleMap_ge (a := a) (r := r) (by linarith) (by linarith) hθ
  have hpi2 : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
  have h4 : (1 / 16 : ℝ) ≤ (4 / Real.pi ^ 2) * (1 / 4) := by
    rw [show (4 / Real.pi ^ 2) * (1 / 4) = (Real.pi ^ 2)⁻¹ by ring, one_div]
    exact (inv_le_inv₀ (by norm_num) (sq_pos_of_pos Real.pi_pos)).mpr hpi2.le
  have har : 1 / 4 ≤ a * r := by nlinarith
  have hcoef : 1 / 16 ≤ (4 / Real.pi ^ 2) * a * r := by
    calc (1 / 16 : ℝ) ≤ (4 / Real.pi ^ 2) * (1 / 4) := h4
      _ ≤ (4 / Real.pi ^ 2) * (a * r) := mul_le_mul_of_nonneg_left har (by positivity)
      _ = (4 / Real.pi ^ 2) * a * r := by ring
  have hθ2 : θ ^ 2 / 16 ≤ (4 / Real.pi ^ 2) * a * r * θ ^ 2 := by
    rw [show θ ^ 2 / 16 = (1 / 16) * θ ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg θ)
  exact (add_le_add_right hθ2 _).trans hge

private lemma lintegral_Ioo_inv_add_sq_div_le (v : ℝ) (hv : 0 < v) :
    ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal ((1 + (θ / (4 * v)) ^ 2)⁻¹) ≤
      ENNReal.ofReal (4 * Real.pi * v) := by
  let g : ℝ → ℝ := fun θ ↦ (1 + (θ / (4 * v)) ^ 2)⁻¹
  have hg_cont : Continuous g := by
    refine Continuous.inv₀ (by fun_prop) fun θ ↦ ?_
    positivity
  have hle : ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal (g θ) ≤
      ∫⁻ θ in Set.Ioc (-Real.pi) Real.pi, ENNReal.ofReal (g θ) :=
    lintegral_mono_set Ioo_subset_Ioc_self
  have hreal : ∫⁻ θ in Set.Ioc (-Real.pi) Real.pi, ENNReal.ofReal (g θ) =
      ENNReal.ofReal (∫ θ in Set.Ioc (-Real.pi) Real.pi, g θ) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((hg_cont.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
      (Eventually.of_forall fun _ ↦ by dsimp [g]; positivity)]
  have hint : ∫ θ in Set.Ioc (-Real.pi) Real.pi, g θ ≤ 4 * Real.pi * v := by
    rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have heq : (fun θ : ℝ ↦ g θ) = fun θ : ℝ ↦ (1 + ((4 * v)⁻¹ * θ) ^ 2)⁻¹ := by
      ext θ; dsimp [g]; rw [div_eq_inv_mul]
    rw [heq, intervalIntegral.integral_comp_mul_left (fun u : ℝ ↦ (1 + u ^ 2)⁻¹)
        (inv_ne_zero (by positivity)), smul_eq_mul, inv_inv, integral_inv_one_add_sq]
    have h1 := Real.arctan_lt_pi_div_two ((4 * v)⁻¹ * Real.pi)
    have h2 := Real.neg_pi_div_two_lt_arctan ((4 * v)⁻¹ * -Real.pi)
    have hdiff : Real.arctan ((4 * v)⁻¹ * Real.pi) -
        Real.arctan ((4 * v)⁻¹ * -Real.pi) ≤ Real.pi := by
      linarith
    calc 4 * v * (Real.arctan ((4 * v)⁻¹ * Real.pi) - Real.arctan ((4 * v)⁻¹ * -Real.pi))
      _ ≤ 4 * v * Real.pi := mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = 4 * Real.pi * v := by ring
  exact hle.trans (hreal.le.trans (ENNReal.ofReal_le_ofReal hint))

private lemma lintegral_Ico_one_sub_rpow_le {a b p : ℝ} (hab : a ≤ b) (hb1 : b < 1)
    (hp : p < -1) :
    ∫⁻ r in Set.Ico a b, ENNReal.ofReal ((1 - r) ^ p) ≤
      ENNReal.ofReal ((1 - b) ^ (p + 1) / (-(p + 1))) := by
  have h1b : 0 < 1 - b := sub_pos.mpr hb1
  have hcont : ContinuousOn (fun r : ℝ ↦ (1 - r) ^ p) (Set.Icc a b) := by
    intro r hr
    exact (ContinuousAt.rpow (continuousAt_const.sub continuousAt_id) continuousAt_const
      (Or.inl (by simp only [Pi.sub_apply, id_eq]; linarith [hr.2]))).continuousWithinAt
  have hle : ∫⁻ r in Set.Ico a b, ENNReal.ofReal ((1 - r) ^ p) ≤
      ∫⁻ r in Set.Icc a b, ENNReal.ofReal ((1 - r) ^ p) :=
    lintegral_mono_set Ico_subset_Icc_self
  have hreal : ∫⁻ r in Set.Icc a b, ENNReal.ofReal ((1 - r) ^ p) =
      ENNReal.ofReal (∫ r in Set.Icc a b, (1 - r) ^ p) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc
      (ae_restrict_of_forall_mem measurableSet_Icc fun _ hr ↦
        Real.rpow_nonneg (by linarith [hr.2]) _)]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_sub_left (fun v : ℝ ↦ v ^ p) 1,
    integral_rpow (Or.inr ⟨by linarith, fun h0 ↦ by
      rw [mem_uIcc] at h0
      rcases h0 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith⟩)] at hreal
  have hval : ((1 - a) ^ (p + 1) - (1 - b) ^ (p + 1)) / (p + 1) ≤
      (1 - b) ^ (p + 1) / (-(p + 1)) := by
    have hp1 : 0 < -(p + 1) := by linarith
    have hnn : 0 ≤ (1 - a) ^ (p + 1) := Real.rpow_nonneg (by linarith) _
    rw [show ((1 - a) ^ (p + 1) - (1 - b) ^ (p + 1)) / (p + 1) =
        ((1 - b) ^ (p + 1) - (1 - a) ^ (p + 1)) / (-(p + 1)) by
      field_simp [hp1.ne']; ring]
    exact div_le_div_of_nonneg_right (by linarith) hp1.le
  exact hle.trans (hreal.le.trans (ENNReal.ofReal_le_ofReal hval))

private lemma lintegral_Ioo_rpow_le {a b p : ℝ} (ha : 0 < a) (hab : a ≤ b) (hp : p < -1) :
    ∫⁻ θ in Set.Ioo a b, ENNReal.ofReal (θ ^ p) ≤ ENNReal.ofReal (a ^ (p + 1) / (-(p + 1))) := by
  have hcont : ContinuousOn (fun θ : ℝ ↦ θ ^ p) (Set.Icc a b) := fun θ hθ ↦
    (ContinuousAt.rpow continuousAt_id continuousAt_const
      (Or.inl (by simp only [id_eq]; linarith [hθ.1]))).continuousWithinAt
  have hle : ∫⁻ θ in Set.Ioo a b, ENNReal.ofReal (θ ^ p) ≤
      ∫⁻ θ in Set.Ioc a b, ENNReal.ofReal (θ ^ p) :=
    lintegral_mono_set Ioo_subset_Ioc_self
  have hreal : ∫⁻ θ in Set.Ioc a b, ENNReal.ofReal (θ ^ p) =
      ENNReal.ofReal (∫ θ in Set.Ioc a b, θ ^ p) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun _ hθ ↦
        Real.rpow_nonneg (by linarith [hθ.1]) _)]
  rw [← intervalIntegral.integral_of_le hab,
    integral_rpow (Or.inr ⟨by linarith, fun h0 ↦ by
      rw [mem_uIcc] at h0; rcases h0 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith⟩)] at hreal
  have hval : (b ^ (p + 1) - a ^ (p + 1)) / (p + 1) ≤ a ^ (p + 1) / (-(p + 1)) := by
    have hp1 : 0 < -(p + 1) := by linarith
    have hnn : 0 ≤ b ^ (p + 1) := Real.rpow_nonneg (by linarith) _
    rw [show (b ^ (p + 1) - a ^ (p + 1)) / (p + 1) = (a ^ (p + 1) - b ^ (p + 1)) / (-(p + 1)) by
      field_simp [hp1.ne']; ring]
    exact div_le_div_of_nonneg_right (by linarith) hp1.le
  exact hle.trans (hreal.le.trans (ENNReal.ofReal_le_ofReal hval))

private lemma lintegral_Ico_one_sub_rpow_pos_le {a p : ℝ} (ha1 : a ≤ 1)
    (hp : -1 < p) :
    ∫⁻ r in Set.Ico a 1, ENNReal.ofReal ((1 - r) ^ p) ≤
      ENNReal.ofReal ((1 - a) ^ (p + 1) / (p + 1)) := by
  have hint : IntegrableOn (fun r : ℝ ↦ (1 - r) ^ p) (Set.Ioc a 1) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le ha1]
    have h := intervalIntegral.intervalIntegrable_rpow' (a := 1 - 1) (b := 1 - a) hp
    simpa [sub_self] using (h.comp_sub_left 1).symm
  have hle : ∫⁻ r in Set.Ico a 1, ENNReal.ofReal ((1 - r) ^ p) ≤
      ∫⁻ r in Set.Ioc a 1, ENNReal.ofReal ((1 - r) ^ p) := by
    calc ∫⁻ r in Set.Ico a 1, ENNReal.ofReal ((1 - r) ^ p)
      _ ≤ ∫⁻ r in Set.Icc a 1, ENNReal.ofReal ((1 - r) ^ p) :=
          lintegral_mono_set Ico_subset_Icc_self
      _ ≤ ∫⁻ r in Set.Ioc a 1, ENNReal.ofReal ((1 - r) ^ p) := by
          have hs : Set.Icc a 1 ⊆ Set.Ioc a 1 ∪ {a} := fun x ⟨h1, h2⟩ ↦ by
            rcases eq_or_lt_of_le h1 with rfl | hlt
            · exact Or.inr rfl
            · exact Or.inl ⟨hlt, h2⟩
          calc ∫⁻ r in Set.Icc a 1, ENNReal.ofReal ((1 - r) ^ p)
            _ ≤ ∫⁻ r in Set.Ioc a 1 ∪ {a}, ENNReal.ofReal ((1 - r) ^ p) := lintegral_mono_set hs
            _ ≤ (∫⁻ r in Set.Ioc a 1, ENNReal.ofReal ((1 - r) ^ p)) +
                  ∫⁻ r in ({a} : Set ℝ), ENNReal.ofReal ((1 - r) ^ p) := lintegral_union_le _ _ _
            _ = ∫⁻ r in Set.Ioc a 1, ENNReal.ofReal ((1 - r) ^ p) := by
                rw [setLIntegral_measure_zero ({a} : Set ℝ) _ Real.volume_singleton, add_zero]
  have hreal : ∫⁻ r in Set.Ioc a 1, ENNReal.ofReal ((1 - r) ^ p) =
      ENNReal.ofReal (∫ r in Set.Ioc a 1, (1 - r) ^ p) :=
    (ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioc fun _ hr ↦
        Real.rpow_nonneg (by linarith [hr.2]) _)).symm
  rw [← intervalIntegral.integral_of_le ha1,
    intervalIntegral.integral_comp_sub_left (fun v : ℝ ↦ v ^ p) 1, sub_self,
    integral_rpow (Or.inl hp), Real.zero_rpow (by linarith), sub_zero] at hreal
  exact hle.trans hreal.le

/-- Uniform exterior polar-integral bound on `𝔻 \ B(1, t)` for the analytic test kernel. -/
theorem boundaryBall_analytic_compl_bound (α : ℝ) [Fact (-1 < α)] :
    ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ (s t : ℝ), s ∈ Set.Ioo (0 : ℝ) (1 / 2) → t ∈ Set.Ioo (0 : ℝ) 1 →
      let z₀ : ℂ := ((1 - s * t : ℝ) : ℂ)
      let g : ℂ → ℂ := fun ζ ↦ (Real.sqrt (1 + α) : ℂ) * Complex.analyticStandardKernel α z₀ ζ *
        ((1 - ‖z₀‖ ^ 2) ^ ((2 + α) / 2) : ℝ)
      ∫ ζ in Metric.ball (0 : ℂ) 1 \ Metric.ball (1 : ℂ) t,
        ‖g ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α ∂Complex.diskAreaMeasure ≤ K₁ * s ^ (2 + α) := by
  have hα : -1 < α := Fact.out
  have hα1 : 0 < 1 + α := by linarith
  have hα2 : 0 < 2 + α := by linarith
  have h3a2 : 0 < 3 + 2 * α := by linarith
  set c_half : ℝ := max 1 ((2 : ℝ) ^ (-α)) * (2 : ℝ) ^ (2 * (2 + α))
  set C₁ : ℝ := 4 * Real.pi * ((2 : ℝ) ^ (2 + α) / (2 + α))
  set C₂ : ℝ := 2 * (16 : ℝ) ^ (2 + α) * ((2 : ℝ) ^ (3 + 2 * α) / (3 + 2 * α)) *
    ((2 : ℝ) ^ (-(1 + α)) / (1 + α))
  set K₁ : ℝ := (1 + α) * (2 : ℝ) ^ (2 + α) * (c_half + 2 * C₁ + 2 * C₂)
  refine ⟨K₁, by positivity, fun s t ⟨hs0, hs1⟩ ⟨ht0, ht1⟩ ↦ ?_⟩
  set a : ℝ := 1 - s * t
  have ha0 : 0 ≤ a := by nlinarith
  have ha_half : 1 / 2 ≤ a := by nlinarith
  have ha1 : a < 1 := by nlinarith
  set z₀ : ℂ := (a : ℂ)
  set g : ℂ → ℂ := fun ζ ↦ (Real.sqrt (1 + α) : ℂ) * Complex.analyticStandardKernel α z₀ ζ *
    ((1 - ‖z₀‖ ^ 2) ^ ((2 + α) / 2) : ℝ)
  have hz₀_mem : z₀ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ha0]; exact ha1
  have hz₀_norm : ‖z₀‖ = a := by rw [Complex.norm_real, Real.norm_of_nonneg ha0]
  have h1z₀ : 1 - ‖z₀‖ ^ 2 ≤ 2 * s * t := by rw [hz₀_norm]; nlinarith
  have h1z₀_pos : 0 < 1 - ‖z₀‖ ^ 2 := by rw [hz₀_norm]; nlinarith
  set H : ℂ → ℝ := fun ζ ↦ (‖1 - (a : ℂ) * ζ‖ ^ 2) ^ (-(2 + α)) * (1 - ‖ζ‖) ^ α
  have hHm : Measurable H :=
    ((((continuous_const.sub (continuous_const.mul continuous_id)).norm.pow 2).measurable.pow_const
      (-(2 + α))).mul ((continuous_const.sub continuous_norm).measurable.pow_const α))
  have hg_eq : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      ‖g ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α =
        (1 + α) * (1 - ‖z₀‖ ^ 2) ^ (2 + α) * H ζ := fun ζ hζ ↦ by
    dsimp [g, H]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg h1z₀_pos.le _), mul_pow, mul_pow,
      Real.sq_sqrt hα1.le, ← Real.rpow_natCast ((1 - ‖z₀‖ ^ 2) ^ _) 2,
      ← Real.rpow_mul h1z₀_pos.le, show (2 + α) / 2 * (2 : ℕ) = 2 + α by push_cast; ring,
      norm_analyticStandardKernel_sq_of_real α ha0 ha1 hζ]
    ring
  set T : Set ℂ := Metric.ball (0 : ℂ) 1 \ Metric.ball (1 : ℂ) t
  have hTm : MeasurableSet T := isOpen_ball.measurableSet.diff isOpen_ball.measurableSet
  have hint_T : IntegrableOn (fun ζ ↦ ‖g ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α) T Complex.diskAreaMeasure :=
    (integrableOn_boundaryBall_test_analytic α hz₀_mem).mono_set sdiff_subset
  have hL : ENNReal.ofReal (∫ ζ in T, ‖g ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α ∂Complex.diskAreaMeasure) ≤
      ENNReal.ofReal ((1 + α) * (2 * s * t) ^ (2 + α)) *
        ∫⁻ ζ, T.indicator (fun ζ ↦ ENNReal.ofReal (H ζ)) ζ ∂Complex.diskAreaMeasure := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_T
        (ae_restrict_of_forall_mem hTm fun ζ hζ ↦ mul_nonneg (sq_nonneg _)
          (Real.rpow_nonneg (sub_nonneg.mpr (mem_ball_zero_iff.mp hζ.1).le) _)),
      ← lintegral_indicator hTm]
    have hcoef : (1 + α) * (1 - ‖z₀‖ ^ 2) ^ (2 + α) ≤ (1 + α) * (2 * s * t) ^ (2 + α) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h1z₀_pos.le h1z₀ hα2.le) hα1.le
    calc ∫⁻ ζ, T.indicator (fun ζ ↦ ENNReal.ofReal (‖g ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α)) ζ
          ∂Complex.diskAreaMeasure
      _ ≤ ∫⁻ ζ, ENNReal.ofReal ((1 + α) * (2 * s * t) ^ (2 + α)) *
            T.indicator (fun ζ ↦ ENNReal.ofReal (H ζ)) ζ ∂Complex.diskAreaMeasure := by
          refine lintegral_mono fun ζ ↦ ?_
          by_cases hζ : ζ ∈ T
          · rw [indicator_of_mem hζ, indicator_of_mem hζ, hg_eq ζ hζ.1,
              ← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcoef
              (mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _)
                (Real.rpow_nonneg (sub_nonneg.mpr (mem_ball_zero_iff.mp hζ.1).le) _)))
          · rw [indicator_of_notMem hζ, indicator_of_notMem hζ, mul_zero]
      _ = ENNReal.ofReal ((1 + α) * (2 * s * t) ^ (2 + α)) *
            ∫⁻ ζ, T.indicator (fun ζ ↦ ENNReal.ofReal (H ζ)) ζ ∂Complex.diskAreaMeasure :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hpol : ∫⁻ ζ, T.indicator (fun ζ ↦ ENNReal.ofReal (H ζ)) ζ ∂Complex.diskAreaMeasure =
      ENNReal.ofReal Real.pi⁻¹ * ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal r *
        ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
          T.indicator (fun ζ ↦ ENNReal.ofReal (H ζ)) (circleMap 0 r θ) :=
    Complex.lintegral_diskAreaMeasure_eq_polar _
      ((ENNReal.measurable_ofReal.comp hHm).indicator hTm)
  set F : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal r *
    ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
      T.indicator (fun ζ ↦ ENNReal.ofReal (H ζ)) (circleMap 0 r θ)
  have h1t_half : 1 / 2 < 1 - t / 2 := by linarith
  have hIoo_sub : Set.Ioo (0 : ℝ) 1 ⊆
      Set.Ioo 0 (1 / 2) ∪ (Set.Ico (1 / 2) (1 - t / 2) ∪ Set.Ico (1 - t / 2) 1) := by
    intro r ⟨hr0, hr1⟩
    by_cases h1 : r < 1 / 2
    · exact Or.inl ⟨hr0, h1⟩
    · by_cases h2 : r < 1 - t / 2
      · exact Or.inr (Or.inl ⟨not_lt.mp h1, h2⟩)
      · exact Or.inr (Or.inr ⟨not_lt.mp h2, hr1⟩)
  have hsplit : ∫⁻ r in Set.Ioo (0 : ℝ) 1, F r ≤
      (∫⁻ r in Set.Ioo 0 (1 / 2), F r) + (∫⁻ r in Set.Ico (1 / 2) (1 - t / 2), F r) +
        ∫⁻ r in Set.Ico (1 - t / 2) 1, F r := by
    calc ∫⁻ r in Set.Ioo (0 : ℝ) 1, F r
      _ ≤ ∫⁻ r in Set.Ioo 0 (1 / 2) ∪
            (Set.Ico (1 / 2) (1 - t / 2) ∪ Set.Ico (1 - t / 2) 1), F r :=
          lintegral_mono_set hIoo_sub
      _ ≤ (∫⁻ r in Set.Ioo 0 (1 / 2), F r) +
            ∫⁻ r in Set.Ico (1 / 2) (1 - t / 2) ∪ Set.Ico (1 - t / 2) 1, F r :=
          lintegral_union_le _ _ _
      _ ≤ (∫⁻ r in Set.Ioo 0 (1 / 2), F r) +
            ((∫⁻ r in Set.Ico (1 / 2) (1 - t / 2), F r) + ∫⁻ r in Set.Ico (1 - t / 2) 1, F r) :=
          add_le_add_right (lintegral_union_le _ _ _) _
      _ = _ := (add_assoc _ _ _).symm
  have hP1 : ENNReal.ofReal Real.pi⁻¹ * ∫⁻ r in Set.Ioo 0 (1 / 2), F r ≤
      ENNReal.ofReal (c_half * t ^ (-(2 + α))) := by
    have hpt : ∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2), F r ≤
        ENNReal.ofReal (2 * Real.pi * (max 1 ((2 : ℝ) ^ (-α)) * (2 : ℝ) ^ (2 * (2 + α)))) := by
      intro r hr
      have hθ : ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
            T.indicator (fun ζ ↦ ENNReal.ofReal (H ζ)) (circleMap 0 r θ) ≤
          ENNReal.ofReal (2 * Real.pi * (max 1 ((2 : ℝ) ^ (-α)) * (2 : ℝ) ^ (2 * (2 + α)))) := by
        have hθ_pt : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi,
            T.indicator (fun ζ ↦ ENNReal.ofReal (H ζ)) (circleMap 0 r θ) ≤
              ENNReal.ofReal (max 1 ((2 : ℝ) ^ (-α)) * (2 : ℝ) ^ (2 * (2 + α))) := fun θ _ ↦ by
          by_cases hc : circleMap 0 r θ ∈ T
          · rw [indicator_of_mem hc]
            have hzn : ‖circleMap 0 r θ‖ = r := by simp [abs_of_pos hr.1]
            have hK : (‖1 - (a : ℂ) * circleMap 0 r θ‖ ^ 2) ^ (-(2 + α)) ≤
                (2 : ℝ) ^ (2 * (2 + α)) := by
              have hsq_ge : (1 / 4 : ℝ) ≤ ‖1 - (a : ℂ) * circleMap 0 r θ‖ ^ 2 := by
                rw [norm_sq_one_sub_mul_circleMap]
                have har_lt : a * r ≤ 1 / 2 := by nlinarith [ha0, ha1, hr.1, hr.2]
                have h1ar : (1 / 4 : ℝ) ≤ (1 - a * r) ^ 2 := by
                  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
                    (by linarith : (1 / 2 : ℝ) ≤ 1 - a * r) 2
                  linarith
                have hsin_nn : 0 ≤ 4 * a * r * Real.sin (θ / 2) ^ 2 :=
                  mul_nonneg (mul_nonneg (by positivity) hr.1.le) (sq_nonneg _)
                linarith
              have h4eq : ((1 / 4 : ℝ)) ^ (-(2 + α)) = (2 : ℝ) ^ (2 * (2 + α)) := by
                rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ))⁻¹ by norm_num,
                  Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
                  ← Real.rpow_natCast 2 2, ← Real.rpow_mul two_pos.le]
                congr 1; push_cast; ring
              rw [← h4eq]
              exact Real.rpow_le_rpow_of_nonpos (by norm_num) hsq_ge (by linarith)
            have hw : (1 - ‖circleMap 0 r θ‖) ^ α ≤ max 1 ((2 : ℝ) ^ (-α)) := by
              rw [hzn]
              by_cases hα0 : 0 ≤ α
              · exact (Real.rpow_le_one (by linarith [hr.1, hr.2]) (by linarith [hr.1])
                  hα0).trans (le_max_left _ _)
              · push Not at hα0
                have h2 : (1 - r) ^ α ≤ (1 / 2 : ℝ) ^ α :=
                  Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hr.2]) hα0.le
                rw [one_div, Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le] at h2
                exact h2.trans (le_max_right _ _)
            exact ENNReal.ofReal_le_ofReal (by
              dsimp [H]; rw [mul_comm]; exact mul_le_mul hw hK
                (Real.rpow_nonneg (sq_nonneg _) _) (by positivity))
          · rw [indicator_of_notMem hc]; exact bot_le
        calc ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
              T.indicator (fun ζ ↦ ENNReal.ofReal (H ζ)) (circleMap 0 r θ)
          _ ≤ ∫⁻ _θ in Set.Ioo (-Real.pi) Real.pi,
                ENNReal.ofReal (max 1 ((2 : ℝ) ^ (-α)) * (2 : ℝ) ^ (2 * (2 + α))) :=
              setLIntegral_mono' measurableSet_Ioo hθ_pt
          _ = ENNReal.ofReal (max 1 ((2 : ℝ) ^ (-α)) * (2 : ℝ) ^ (2 * (2 + α))) *
                volume (Set.Ioo (-Real.pi) Real.pi) := setLIntegral_const _ _
          _ = ENNReal.ofReal
                (2 * Real.pi * (max 1 ((2 : ℝ) ^ (-α)) * (2 : ℝ) ^ (2 * (2 + α)))) := by
              rw [Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
              congr 1; ring
      have hr1 : ENNReal.ofReal r ≤ 1 := ENNReal.ofReal_le_one.mpr (by linarith [hr.2])
      calc F r ≤ 1 * ENNReal.ofReal
            (2 * Real.pi * (max 1 ((2 : ℝ) ^ (-α)) * (2 : ℝ) ^ (2 * (2 + α)))) :=
            mul_le_mul' hr1 hθ
        _ = ENNReal.ofReal (2 * Real.pi * (max 1 ((2 : ℝ) ^ (-α)) * (2 : ℝ) ^ (2 * (2 + α)))) :=
            one_mul _
    calc ENNReal.ofReal Real.pi⁻¹ * ∫⁻ r in Set.Ioo 0 (1 / 2), F r
      _ ≤ ENNReal.ofReal Real.pi⁻¹ * ∫⁻ _r in Set.Ioo (0 : ℝ) (1 / 2),
            ENNReal.ofReal (2 * Real.pi * (max 1 ((2 : ℝ) ^ (-α)) * (2 : ℝ) ^ (2 * (2 + α)))) :=
          mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioo hpt)
      _ = ENNReal.ofReal (c_half * 1) := by
          rw [setLIntegral_const, Real.volume_Ioo, sub_zero,
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le)]
          congr 1; dsimp [c_half]; field_simp [Real.pi_pos.ne']
      _ ≤ ENNReal.ofReal (c_half * t ^ (-(2 + α))) := by
          apply ENNReal.ofReal_le_ofReal
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1.le (by linarith)
  have hP2 : ENNReal.ofReal Real.pi⁻¹ * ∫⁻ r in Set.Ico (1 / 2) (1 - t / 2), F r ≤
      ENNReal.ofReal (2 * C₁ * t ^ (-(2 + α))) := by
    have hpt : ∀ r ∈ Set.Ico (1 / 2) (1 - t / 2), F r ≤
        ENNReal.ofReal (4 * Real.pi) * ENNReal.ofReal ((1 - r) ^ (-(3 + α))) := by
      intro r hr
      have hr0 : 0 < r := by linarith [hr.1]
      have hr1 : r < 1 := by linarith [hr.2]
      have hv : 0 < 1 - r := sub_pos.mpr hr1
      have hθ : ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
            T.indicator (fun ζ ↦ ENNReal.ofReal (H ζ)) (circleMap 0 r θ) ≤
          ENNReal.ofReal (4 * Real.pi * (1 - r) ^ (-(3 + α))) := by
        have hθ_pt : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi,
            T.indicator (fun ζ ↦ ENNReal.ofReal (H ζ)) (circleMap 0 r θ) ≤
              ENNReal.ofReal ((1 - r) ^ (-2 * (2 + α) + α)) *
                ENNReal.ofReal ((1 + (θ / (4 * (1 - r))) ^ 2)⁻¹) := fun θ hθm ↦ by
          by_cases hc : circleMap 0 r θ ∈ T
          · rw [indicator_of_mem hc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hv.le _)]
            have hzn : ‖circleMap 0 r θ‖ = r := by simp [abs_of_pos hr0]
            have hlow1 : (1 - r) ^ 2 + θ ^ 2 / 16 ≤ ‖1 - (a : ℂ) * circleMap 0 r θ‖ ^ 2 := by
              have hge := norm_sq_one_sub_mul_circleMap_ge_sixteenth ha_half hr.1 hθm
              have h1r : (1 - r) ^ 2 ≤ (1 - a * r) ^ 2 :=
                pow_le_pow_left₀ hv.le (by nlinarith [ha1, hr0]) 2
              linarith
            have hfact : (1 - r) ^ 2 + θ ^ 2 / 16 =
                (1 - r) ^ 2 * (1 + (θ / (4 * (1 - r))) ^ 2) := by
              field_simp [hv.ne']; ring
            have hK : (‖1 - (a : ℂ) * circleMap 0 r θ‖ ^ 2) ^ (-(2 + α)) ≤
                (1 - r) ^ (-2 * (2 + α)) * (1 + (θ / (4 * (1 - r))) ^ 2)⁻¹ := by
              calc (‖1 - (a : ℂ) * circleMap 0 r θ‖ ^ 2) ^ (-(2 + α))
                _ ≤ ((1 - r) ^ 2 * (1 + (θ / (4 * (1 - r))) ^ 2)) ^ (-(2 + α)) :=
                    Real.rpow_le_rpow_of_nonpos (by positivity) (hfact ▸ hlow1) (by linarith)
                _ = ((1 - r) ^ 2) ^ (-(2 + α)) * (1 + (θ / (4 * (1 - r))) ^ 2) ^ (-(2 + α)) :=
                    Real.mul_rpow (sq_nonneg _) (by positivity)
                _ ≤ (1 - r) ^ (-2 * (2 + α)) * (1 + (θ / (4 * (1 - r))) ^ 2) ^ (-1 : ℝ) := by
                    rw [← Real.rpow_natCast (1 - r) 2, ← Real.rpow_mul hv.le,
                      show (2 : ℕ) * -(2 + α) = -2 * (2 + α) by push_cast; ring]
                    exact mul_le_mul_of_nonneg_left
                      (Real.rpow_le_rpow_of_exponent_le
                        (by linarith [sq_nonneg (θ / (4 * (1 - r)))])
                        (by linarith)) (Real.rpow_nonneg hv.le _)
                _ = (1 - r) ^ (-2 * (2 + α)) * (1 + (θ / (4 * (1 - r))) ^ 2)⁻¹ := by
                    rw [Real.rpow_neg_one]
            exact ENNReal.ofReal_le_ofReal (by
              dsimp [H]; rw [hzn, Real.rpow_add hv]; calc
                (‖1 - (a : ℂ) * circleMap 0 r θ‖ ^ 2) ^ (-(2 + α)) * (1 - r) ^ α
                  ≤ ((1 - r) ^ (-2 * (2 + α)) * (1 + (θ / (4 * (1 - r))) ^ 2)⁻¹) *
                      (1 - r) ^ α := mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hv.le _)
                _ = ((1 - r) ^ (-2 * (2 + α)) * (1 - r) ^ α) *
                      (1 + (θ / (4 * (1 - r))) ^ 2)⁻¹ := by ring)
          · rw [indicator_of_notMem hc]; exact bot_le
        calc ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
              T.indicator (fun ζ ↦ ENNReal.ofReal (H ζ)) (circleMap 0 r θ)
          _ ≤ ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal ((1 - r) ^ (-2 * (2 + α) + α)) *
                ENNReal.ofReal ((1 + (θ / (4 * (1 - r))) ^ 2)⁻¹) :=
              setLIntegral_mono' measurableSet_Ioo hθ_pt
          _ = ENNReal.ofReal ((1 - r) ^ (-2 * (2 + α) + α)) *
                ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
                  ENNReal.ofReal ((1 + (θ / (4 * (1 - r))) ^ 2)⁻¹) :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal ((1 - r) ^ (-2 * (2 + α) + α)) *
                ENNReal.ofReal (4 * Real.pi * (1 - r)) :=
              mul_le_mul' le_rfl (lintegral_Ioo_inv_add_sq_div_le (1 - r) hv)
          _ = ENNReal.ofReal (4 * Real.pi * (1 - r) ^ (-(3 + α))) := by
              rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hv.le _)]
              congr 1
              calc (1 - r) ^ (-2 * (2 + α) + α) * (4 * Real.pi * (1 - r))
                _ = 4 * Real.pi * ((1 - r) ^ (-2 * (2 + α) + α) * (1 - r) ^ (1 : ℝ)) := by
                    rw [Real.rpow_one]; ring
                _ = 4 * Real.pi * (1 - r) ^ (-(3 + α)) := by
                    rw [← Real.rpow_add hv]; congr 2; ring
      calc F r ≤ 1 * ENNReal.ofReal (4 * Real.pi * (1 - r) ^ (-(3 + α))) :=
            mul_le_mul' (ENNReal.ofReal_le_one.mpr hr1.le) hθ
        _ = ENNReal.ofReal (4 * Real.pi) * ENNReal.ofReal ((1 - r) ^ (-(3 + α))) := by
            rw [one_mul, ENNReal.ofReal_mul (by positivity)]
    calc ENNReal.ofReal Real.pi⁻¹ * ∫⁻ r in Set.Ico (1 / 2) (1 - t / 2), F r
      _ ≤ ENNReal.ofReal Real.pi⁻¹ * ∫⁻ r in Set.Ico (1 / 2) (1 - t / 2),
            ENNReal.ofReal (4 * Real.pi) * ENNReal.ofReal ((1 - r) ^ (-(3 + α))) :=
          mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ico hpt)
      _ = ENNReal.ofReal Real.pi⁻¹ * (ENNReal.ofReal (4 * Real.pi) *
            ∫⁻ r in Set.Ico (1 / 2) (1 - t / 2), ENNReal.ofReal ((1 - r) ^ (-(3 + α)))) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal Real.pi⁻¹ * (ENNReal.ofReal (4 * Real.pi) *
            ENNReal.ofReal ((1 - (1 - t / 2)) ^ (-(3 + α) + 1) / (-(-(3 + α) + 1)))) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl
            (lintegral_Ico_one_sub_rpow_le h1t_half.le (by linarith) (by linarith)))
      _ ≤ ENNReal.ofReal (2 * C₁ * t ^ (-(2 + α))) := by
          rw [← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le)]
          apply ENNReal.ofReal_le_ofReal
          have ht2 : (t / 2) ^ (-(2 + α)) = (2 : ℝ) ^ (2 + α) * t ^ (-(2 + α)) := by
            rw [Real.div_rpow ht0.le two_pos.le, Real.rpow_neg two_pos.le, div_inv_eq_mul,
              mul_comm]
          rw [show 1 - (1 - t / 2) = t / 2 by ring,
            show -(3 + α) + 1 = -(2 + α) by ring, neg_neg, ht2]
          have hpi_1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
          have hnn : 0 ≤ ((2 : ℝ) ^ (2 + α) / (2 + α)) * t ^ (-(2 + α)) := by positivity
          calc Real.pi⁻¹ * (4 * Real.pi * ((2 : ℝ) ^ (2 + α) * t ^ (-(2 + α)) / (2 + α)))
            _ = 4 * (((2 : ℝ) ^ (2 + α) / (2 + α)) * t ^ (-(2 + α))) := by
                field_simp [Real.pi_pos.ne']
            _ ≤ (2 * (4 * Real.pi)) * (((2 : ℝ) ^ (2 + α) / (2 + α)) * t ^ (-(2 + α))) :=
                mul_le_mul_of_nonneg_right (by linarith) hnn
            _ = 2 * C₁ * t ^ (-(2 + α)) := by dsimp [C₁]; ring
  have hP3 : ENNReal.ofReal Real.pi⁻¹ * ∫⁻ r in Set.Ico (1 - t / 2) 1, F r ≤
      ENNReal.ofReal (2 * C₂ * t ^ (-(2 + α))) := by
    have hpt : ∀ r ∈ Set.Ico (1 - t / 2) 1, F r ≤
        ENNReal.ofReal (2 * (16 : ℝ) ^ (2 + α) * ((2 : ℝ) ^ (3 + 2 * α) / (3 + 2 * α)) *
          t ^ (-(3 + 2 * α))) * ENNReal.ofReal ((1 - r) ^ α) := by
      intro r hr
      have hr12 : 1 / 2 ≤ r := by linarith [hr.1]
      have hr0 : 0 < r := by linarith
      have hr1 : r < 1 := hr.2
      have hv : 0 < 1 - r := sub_pos.mpr hr1
      have hθ_sub : ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
            T.indicator (fun ζ ↦ ENNReal.ofReal (H ζ)) (circleMap 0 r θ) ≤
          ENNReal.ofReal (2 * (16 : ℝ) ^ (2 + α) * ((2 : ℝ) ^ (3 + 2 * α) / (3 + 2 * α)) *
            t ^ (-(3 + 2 * α))) * ENNReal.ofReal ((1 - r) ^ α) := by
        let Sθ : Set ℝ := Set.Ioo (-Real.pi) (-(t / 2)) ∪ Set.Ioo (t / 2) Real.pi
        have hθ_pt : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi,
            T.indicator (fun ζ ↦ ENNReal.ofReal (H ζ)) (circleMap 0 r θ) ≤
              Sθ.indicator (fun θ ↦ ENNReal.ofReal ((16 : ℝ) ^ (2 + α) *
                |θ| ^ (-(4 + 2 * α)) * (1 - r) ^ α)) θ := fun θ hθm ↦ by
          by_cases hc : circleMap 0 r θ ∈ T
          · rw [indicator_of_mem hc]
            have hnot : t ≤ ‖1 - circleMap 0 r θ‖ := by
              have hnb := hc.2
              rw [mem_ball_iff_norm, norm_sub_rev, not_lt] at hnb; exact hnb
            have hsq : t ^ 2 ≤ (1 - r) ^ 2 + θ ^ 2 := by
              have h1 := norm_sq_one_sub_mul_circleMap 1 r θ
              simp only [Complex.ofReal_one, one_mul] at h1
              have hsin : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
                have := Real.abs_sin_le_abs (x := θ / 2)
                have hsq' := pow_le_pow_left₀ (abs_nonneg _) this 2
                rwa [sq_abs, sq_abs] at hsq'
              have hr_sq : 4 * 1 * r * Real.sin (θ / 2) ^ 2 ≤ θ ^ 2 := by
                calc 4 * 1 * r * Real.sin (θ / 2) ^ 2
                  _ ≤ 4 * 1 * 1 * (θ / 2) ^ 2 := by gcongr
                  _ = θ ^ 2 := by ring
              have h2 : t ^ 2 ≤ ‖1 - circleMap 0 r θ‖ ^ 2 :=
                pow_le_pow_left₀ ht0.le hnot 2
              linarith
            have h1r_sq : (1 - r) ^ 2 ≤ t ^ 2 / 4 := by
              have := pow_le_pow_left₀ hv.le (by linarith [hr.1] : 1 - r ≤ t / 2) 2
              linarith [show (t / 2) ^ 2 = t ^ 2 / 4 by ring]
            have hθ_gt : t / 2 < |θ| := by
              have h34 : (t / 2) ^ 2 < θ ^ 2 := by nlinarith
              rw [← sq_abs θ] at h34
              nlinarith [abs_nonneg θ]
            have hmem_Sθ : θ ∈ Sθ := by
              rcases lt_or_ge θ 0 with hneg | hnn
              · rw [abs_of_neg hneg] at hθ_gt
                exact Or.inl ⟨hθm.1, by linarith⟩
              · rw [abs_of_nonneg hnn] at hθ_gt
                exact Or.inr ⟨hθ_gt, hθm.2⟩
            rw [indicator_of_mem hmem_Sθ]
            have hlow1 : θ ^ 2 / 16 ≤ ‖1 - (a : ℂ) * circleMap 0 r θ‖ ^ 2 := by
              have hge := norm_sq_one_sub_mul_circleMap_ge_sixteenth ha_half hr12 hθm
              linarith [sq_nonneg (1 - a * r)]
            have hθ_pos : 0 < |θ| := by linarith
            have hθ2_pos : 0 < θ ^ 2 := by rw [← sq_abs]; exact sq_pos_of_pos hθ_pos
            have hK : (‖1 - (a : ℂ) * circleMap 0 r θ‖ ^ 2) ^ (-(2 + α)) ≤
                (16 : ℝ) ^ (2 + α) * |θ| ^ (-(4 + 2 * α)) := by
              have h16eq : (θ ^ 2 / 16) ^ (-(2 + α)) =
                  (16 : ℝ) ^ (2 + α) * |θ| ^ (-(4 + 2 * α)) := by
                rw [Real.div_rpow (sq_nonneg _) (by positivity),
                  Real.rpow_neg (by positivity : (0 : ℝ) ≤ 16), div_inv_eq_mul,
                  ← sq_abs θ, ← Real.rpow_natCast |θ| 2, ← Real.rpow_mul (abs_nonneg _),
                  show (2 : ℕ) * -(2 + α) = -(4 + 2 * α) by push_cast; ring, mul_comm]
              rw [← h16eq]
              exact Real.rpow_le_rpow_of_nonpos (by positivity) hlow1 (by linarith)
            have hzn : ‖circleMap 0 r θ‖ = r := by simp [abs_of_pos hr0]
            apply ENNReal.ofReal_le_ofReal
            dsimp [H]; rw [hzn]
            exact mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hv.le _)
          · rw [indicator_of_notMem hc]; exact bot_le
        have hIoo_half : t / 2 < Real.pi := by linarith [Real.two_le_pi]
        have hSθ_int : ∫⁻ θ in Sθ, ENNReal.ofReal ((16 : ℝ) ^ (2 + α) * |θ| ^ (-(4 + 2 * α)) *
              (1 - r) ^ α) ≤
            ENNReal.ofReal (2 * (16 : ℝ) ^ (2 + α) * ((2 : ℝ) ^ (3 + 2 * α) / (3 + 2 * α)) *
              t ^ (-(3 + 2 * α))) * ENNReal.ofReal ((1 - r) ^ α) := by
          have hv_nn : 0 ≤ (1 - r) ^ α := Real.rpow_nonneg hv.le _
          have hfact : ∀ θ : ℝ, ENNReal.ofReal ((16 : ℝ) ^ (2 + α) * |θ| ^ (-(4 + 2 * α)) *
                (1 - r) ^ α) =
              ENNReal.ofReal ((16 : ℝ) ^ (2 + α)) * ENNReal.ofReal ((1 - r) ^ α) *
                ENNReal.ofReal (|θ| ^ (-(4 + 2 * α))) := fun θ ↦ by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
          simp_rw [hfact, lintegral_const_mul' _ _
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
          have hneg : ∫⁻ θ in Set.Ioo (-Real.pi) (-(t / 2)),
                ENNReal.ofReal (|θ| ^ (-(4 + 2 * α))) =
              ∫⁻ θ in Set.Ioo (t / 2) Real.pi, ENNReal.ofReal (θ ^ (-(4 + 2 * α))) := by
            have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
            rw [← lintegral_indicator measurableSet_Ioo,
              ← lintegral_indicator measurableSet_Ioo,
              ← hmp.lintegral_comp_emb (Homeomorph.neg ℝ).measurableEmbedding]
            refine lintegral_congr fun θ ↦ ?_
            change (Set.Ioo (-Real.pi) (-(t / 2))).indicator
                (fun x ↦ ENNReal.ofReal (|x| ^ (-(4 + 2 * α)))) (-θ) =
              (Set.Ioo (t / 2) Real.pi).indicator (fun x ↦ ENNReal.ofReal (x ^ (-(4 + 2 * α)))) θ
            by_cases hθ : θ ∈ Set.Ioo (t / 2) Real.pi
            · have hθ' : -θ ∈ Set.Ioo (-Real.pi) (-(t / 2)) :=
                ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
              rw [indicator_of_mem hθ', indicator_of_mem hθ, abs_neg,
                abs_of_pos (by linarith [hθ.1])]
            · have hθ' : -θ ∉ Set.Ioo (-Real.pi) (-(t / 2)) := fun h ↦
                hθ ⟨by linarith [h.2], by linarith [h.1]⟩
              rw [indicator_of_notMem hθ', indicator_of_notMem hθ]
          have hpos_int := lintegral_Ioo_rpow_le (a := t / 2) (b := Real.pi) (p := -(4 + 2 * α))
            (by positivity) hIoo_half.le (by linarith)
          have hSθ_le : ∫⁻ θ in Sθ, ENNReal.ofReal (|θ| ^ (-(4 + 2 * α))) ≤
              ENNReal.ofReal 2 * ENNReal.ofReal ((t / 2) ^ (-(3 + 2 * α)) / (3 + 2 * α)) := by
            calc ∫⁻ θ in Sθ, ENNReal.ofReal (|θ| ^ (-(4 + 2 * α)))
              _ ≤ (∫⁻ θ in Set.Ioo (-Real.pi) (-(t / 2)), ENNReal.ofReal (|θ| ^ (-(4 + 2 * α)))) +
                    ∫⁻ θ in Set.Ioo (t / 2) Real.pi, ENNReal.ofReal (|θ| ^ (-(4 + 2 * α))) :=
                  lintegral_union_le _ _ _
              _ = ENNReal.ofReal 2 * ∫⁻ θ in Set.Ioo (t / 2) Real.pi,
                    ENNReal.ofReal (θ ^ (-(4 + 2 * α))) := by
                  rw [hneg]
                  have hcon : ∫⁻ θ in Set.Ioo (t / 2) Real.pi,
                        ENNReal.ofReal (|θ| ^ (-(4 + 2 * α))) =
                      ∫⁻ θ in Set.Ioo (t / 2) Real.pi, ENNReal.ofReal (θ ^ (-(4 + 2 * α))) :=
                    setLIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ by
                      rw [abs_of_pos (by linarith [hθ.1])]
                  rw [hcon, show ENNReal.ofReal 2 = 2 by norm_num]
                  exact (two_mul _).symm
              _ ≤ ENNReal.ofReal 2 *
                    ENNReal.ofReal ((t / 2) ^ (-(3 + 2 * α)) / (3 + 2 * α)) := by
                  have h := mul_le_mul' le_rfl hpos_int (a := ENNReal.ofReal 2)
                  rwa [show -(-(4 + 2 * α) + 1) = 3 + 2 * α by ring,
                    show -(4 + 2 * α) + 1 = -(3 + 2 * α) by ring] at h
          calc ENNReal.ofReal ((16 : ℝ) ^ (2 + α)) * ENNReal.ofReal ((1 - r) ^ α) *
                ∫⁻ θ in Sθ, ENNReal.ofReal (|θ| ^ (-(4 + 2 * α)))
            _ ≤ ENNReal.ofReal ((16 : ℝ) ^ (2 + α)) * ENNReal.ofReal ((1 - r) ^ α) *
                  (ENNReal.ofReal 2 * ENNReal.ofReal ((t / 2) ^ (-(3 + 2 * α)) / (3 + 2 * α))) :=
                mul_le_mul' le_rfl hSθ_le
            _ = ENNReal.ofReal (2 * (16 : ℝ) ^ (2 + α) * ((2 : ℝ) ^ (3 + 2 * α) / (3 + 2 * α)) *
                  t ^ (-(3 + 2 * α))) * ENNReal.ofReal ((1 - r) ^ α) := by
                have ht2 : (t / 2) ^ (-(3 + 2 * α)) =
                    (2 : ℝ) ^ (3 + 2 * α) * t ^ (-(3 + 2 * α)) := by
                  rw [Real.div_rpow ht0.le two_pos.le, Real.rpow_neg two_pos.le, div_inv_eq_mul,
                    mul_comm]
                rw [ht2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
                  mul_right_comm (ENNReal.ofReal ((16 : ℝ) ^ (2 + α))),
                  ← ENNReal.ofReal_mul (by positivity)]
                congr 2; ring
        calc ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
              T.indicator (fun ζ ↦ ENNReal.ofReal (H ζ)) (circleMap 0 r θ)
          _ ≤ ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, Sθ.indicator (fun θ ↦ ENNReal.ofReal
                ((16 : ℝ) ^ (2 + α) * |θ| ^ (-(4 + 2 * α)) * (1 - r) ^ α)) θ :=
              setLIntegral_mono' measurableSet_Ioo hθ_pt
          _ ≤ ∫⁻ θ, Sθ.indicator (fun θ ↦ ENNReal.ofReal
                ((16 : ℝ) ^ (2 + α) * |θ| ^ (-(4 + 2 * α)) * (1 - r) ^ α)) θ :=
              setLIntegral_le_lintegral _ _
          _ = ∫⁻ θ in Sθ, ENNReal.ofReal
                ((16 : ℝ) ^ (2 + α) * |θ| ^ (-(4 + 2 * α)) * (1 - r) ^ α) :=
              lintegral_indicator (measurableSet_Ioo.union measurableSet_Ioo) _
          _ ≤ _ := hSθ_int
      calc F r ≤ 1 * (ENNReal.ofReal (2 * (16 : ℝ) ^ (2 + α) *
              ((2 : ℝ) ^ (3 + 2 * α) / (3 + 2 * α)) * t ^ (-(3 + 2 * α))) *
            ENNReal.ofReal ((1 - r) ^ α)) :=
          mul_le_mul' (ENNReal.ofReal_le_one.mpr hr1.le) hθ_sub
        _ = _ := one_mul _
    calc ENNReal.ofReal Real.pi⁻¹ * ∫⁻ r in Set.Ico (1 - t / 2) 1, F r
      _ ≤ ENNReal.ofReal Real.pi⁻¹ * ∫⁻ r in Set.Ico (1 - t / 2) 1,
            ENNReal.ofReal (2 * (16 : ℝ) ^ (2 + α) * ((2 : ℝ) ^ (3 + 2 * α) / (3 + 2 * α)) *
              t ^ (-(3 + 2 * α))) * ENNReal.ofReal ((1 - r) ^ α) :=
          mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ico hpt)
      _ = ENNReal.ofReal Real.pi⁻¹ *
            (ENNReal.ofReal (2 * (16 : ℝ) ^ (2 + α) * ((2 : ℝ) ^ (3 + 2 * α) / (3 + 2 * α)) *
              t ^ (-(3 + 2 * α))) *
            ∫⁻ r in Set.Ico (1 - t / 2) 1, ENNReal.ofReal ((1 - r) ^ α)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal Real.pi⁻¹ *
            (ENNReal.ofReal (2 * (16 : ℝ) ^ (2 + α) * ((2 : ℝ) ^ (3 + 2 * α) / (3 + 2 * α)) *
              t ^ (-(3 + 2 * α))) *
            ENNReal.ofReal ((1 - (1 - t / 2)) ^ (α + 1) / (α + 1))) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl
            (lintegral_Ico_one_sub_rpow_pos_le (by linarith) hα))
      _ ≤ ENNReal.ofReal (2 * C₂ * t ^ (-(2 + α))) := by
          rw [← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le)]
          apply ENNReal.ofReal_le_ofReal
          have ht2 : (t / 2) ^ (1 + α) = t ^ (1 + α) * (2 : ℝ) ^ (-(1 + α)) := by
            rw [Real.div_rpow ht0.le two_pos.le, Real.rpow_neg two_pos.le, div_eq_mul_inv]
          rw [show 1 - (1 - t / 2) = t / 2 by ring, show α + 1 = 1 + α by ring, ht2]
          have hpi_inv : Real.pi⁻¹ ≤ 2 := by
            nlinarith [Real.pi_pos, inv_mul_cancel₀ Real.pi_pos.ne', Real.two_le_pi]
          have htrpow : t ^ (-(3 + 2 * α)) * t ^ (1 + α) = t ^ (-(2 + α)) := by
            rw [← Real.rpow_add ht0]; congr 1; ring
          calc Real.pi⁻¹ * (2 * (16 : ℝ) ^ (2 + α) * ((2 : ℝ) ^ (3 + 2 * α) / (3 + 2 * α)) *
                t ^ (-(3 + 2 * α)) * (t ^ (1 + α) * (2 : ℝ) ^ (-(1 + α)) / (1 + α)))
            _ = Real.pi⁻¹ * (C₂ * (t ^ (-(3 + 2 * α)) * t ^ (1 + α))) := by dsimp [C₂]; ring
            _ = Real.pi⁻¹ * (C₂ * t ^ (-(2 + α))) := by rw [htrpow]
            _ ≤ 2 * (C₂ * t ^ (-(2 + α))) :=
                mul_le_mul_of_nonneg_right hpi_inv (by positivity)
            _ = 2 * C₂ * t ^ (-(2 + α)) := by ring
  have hpol_le : ∫⁻ ζ, T.indicator (fun ζ ↦ ENNReal.ofReal (H ζ)) ζ ∂Complex.diskAreaMeasure ≤
      ENNReal.ofReal ((c_half + 2 * C₁ + 2 * C₂) * t ^ (-(2 + α))) := by
    rw [hpol]
    calc ENNReal.ofReal Real.pi⁻¹ * ∫⁻ r in Set.Ioo (0 : ℝ) 1, F r
      _ ≤ ENNReal.ofReal Real.pi⁻¹ * ((∫⁻ r in Set.Ioo 0 (1 / 2), F r) +
            (∫⁻ r in Set.Ico (1 / 2) (1 - t / 2), F r) +
            ∫⁻ r in Set.Ico (1 - t / 2) 1, F r) := mul_le_mul' le_rfl hsplit
      _ = (ENNReal.ofReal Real.pi⁻¹ * ∫⁻ r in Set.Ioo 0 (1 / 2), F r) +
            (ENNReal.ofReal Real.pi⁻¹ * ∫⁻ r in Set.Ico (1 / 2) (1 - t / 2), F r) +
            (ENNReal.ofReal Real.pi⁻¹ * ∫⁻ r in Set.Ico (1 - t / 2) 1, F r) := by
          rw [mul_add, mul_add]
      _ ≤ ENNReal.ofReal (c_half * t ^ (-(2 + α))) +
            ENNReal.ofReal (2 * C₁ * t ^ (-(2 + α))) +
            ENNReal.ofReal (2 * C₂ * t ^ (-(2 + α))) := add_le_add (add_le_add hP1 hP2) hP3
      _ = ENNReal.ofReal ((c_half + 2 * C₁ + 2 * C₂) * t ^ (-(2 + α))) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have hfin : ENNReal.ofReal (∫ ζ in T, ‖g ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α ∂Complex.diskAreaMeasure) ≤
      ENNReal.ofReal (K₁ * s ^ (2 + α)) := by
    calc ENNReal.ofReal (∫ ζ in T, ‖g ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α ∂Complex.diskAreaMeasure)
      _ ≤ ENNReal.ofReal ((1 + α) * (2 * s * t) ^ (2 + α)) *
            ENNReal.ofReal ((c_half + 2 * C₁ + 2 * C₂) * t ^ (-(2 + α))) :=
          hL.trans (mul_le_mul' le_rfl hpol_le)
      _ = ENNReal.ofReal (K₁ * s ^ (2 + α)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [show 2 * s * t = 2 * (s * t) by ring, Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow hs0.le ht0.le]
          calc (1 + α) * ((2 : ℝ) ^ (2 + α) * (s ^ (2 + α) * t ^ (2 + α))) *
                ((c_half + 2 * C₁ + 2 * C₂) * t ^ (-(2 + α)))
            _ = K₁ * s ^ (2 + α) * (t ^ (2 + α) * t ^ (-(2 + α))) := by dsimp [K₁]; ring
            _ = K₁ * s ^ (2 + α) * 1 := by
                rw [← Real.rpow_add ht0, add_neg_cancel, Real.rpow_zero]
            _ = K₁ * s ^ (2 + α) := mul_one _
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hfin

/-- Boundary-ball radial power integral bound `∫_{𝔻 ∩ B(1, t)} (1 - ‖ζ‖)^p dA ≤ C t^{2+p}`. -/
theorem integral_one_sub_norm_rpow_inter_ball_one_le {p : ℝ} (hp1 : -1 < p) (hp0 : p < 0)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∫ ζ in Metric.ball (0 : ℂ) 1 ∩ Metric.ball (1 : ℂ) t,
      (1 - ‖ζ‖) ^ p ∂Complex.diskAreaMeasure ≤
      (4 * (1 + p)⁻¹) * t ^ (2 + p) := by
  set D_t : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ Metric.ball (1 : ℂ) t
  have hDm : MeasurableSet D_t := isOpen_ball.measurableSet.inter isOpen_ball.measurableSet
  have hint : IntegrableOn (fun ζ : ℂ ↦ (1 - ‖ζ‖) ^ p) D_t Complex.diskAreaMeasure := by
    have : Fact (-1 < p) := ⟨hp1⟩
    exact (integrable_one_sub_norm_rpow_diskAreaMeasure p).integrableOn
  have hL : ENNReal.ofReal (∫ ζ in D_t, (1 - ‖ζ‖) ^ p ∂Complex.diskAreaMeasure) =
      ENNReal.ofReal Real.pi⁻¹ * ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal r *
        ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
          D_t.indicator (fun ζ : ℂ ↦ ENNReal.ofReal ((1 - ‖ζ‖) ^ p)) (circleMap 0 r θ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem hDm fun _ hζ ↦
          Real.rpow_nonneg (sub_nonneg.mpr (mem_ball_zero_iff.mp hζ.1).le) _),
      ← lintegral_indicator hDm]
    refine Complex.lintegral_diskAreaMeasure_eq_polar _ ?_
    exact (ENNReal.measurable_ofReal.comp
      ((continuous_const.sub continuous_norm).measurable.pow_const p)).indicator hDm
  have hpol_le : ENNReal.ofReal Real.pi⁻¹ * ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal r *
        ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
          D_t.indicator (fun ζ : ℂ ↦ ENNReal.ofReal ((1 - ‖ζ‖) ^ p)) (circleMap 0 r θ) ≤
      ENNReal.ofReal ((4 * (1 + p)⁻¹) * t ^ (2 + p)) := by
    set F : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal r *
      ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
        D_t.indicator (fun ζ : ℂ ↦ ENNReal.ofReal ((1 - ‖ζ‖) ^ p)) (circleMap 0 r θ)
    have hr_vanish : ∀ r ∈ Set.Ioo (0 : ℝ) (1 - t), F r = 0 := fun r hr ↦ by
      have h0 : ∀ θ : ℝ,
          D_t.indicator (fun ζ : ℂ ↦ ENNReal.ofReal ((1 - ‖ζ‖) ^ p)) (circleMap 0 r θ) = 0 :=
        fun θ ↦ by
        apply indicator_of_notMem
        intro hmem
        have htri := norm_sub_norm_le (1 : ℂ) (circleMap 0 r θ)
        have hzn : ‖circleMap 0 r θ‖ = r := by simp [abs_of_pos hr.1]
        have hdist : ‖circleMap 0 r θ - 1‖ < t := mem_ball_iff_norm.mp hmem.2
        rw [norm_sub_rev] at hdist; rw [norm_one, hzn] at htri; linarith [hr.2]
      simp [F, h0]
    have h1mt_pos : 0 < 1 - t := sub_pos.mpr ht1
    have hp1_pos : 0 < 1 + p := by linarith
    have hsplit : ∫⁻ r in Set.Ioo (0 : ℝ) 1, F r ≤
        (∫⁻ r in Set.Ioo 0 (1 - t), F r) + ∫⁻ r in Set.Ico (1 - t) 1, F r := by
      have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioo 0 (1 - t) ∪ Set.Ico (1 - t) 1 := fun r hr ↦ by
        by_cases h : r < 1 - t
        · exact Or.inl ⟨hr.1, h⟩
        · exact Or.inr ⟨not_lt.mp h, hr.2⟩
      exact (lintegral_mono_set hsub).trans (lintegral_union_le _ _ _)
    have hzero1 : ∫⁻ r in Set.Ioo 0 (1 - t), F r = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Ioo hr_vanish, lintegral_zero]
    have hpt : ∀ r ∈ Set.Ico (1 - t) 1,
        F r ≤ ENNReal.ofReal (4 * Real.pi * t) * ENNReal.ofReal ((1 - r) ^ p) := fun r hr ↦ by
      have hr0 : 0 < r := by linarith [hr.1, h1mt_pos]
      have hr1 : r < 1 := hr.2
      have hzn : ∀ θ, ‖circleMap 0 r θ‖ = r := fun _ ↦ by simp [abs_of_pos hr0]
      have hθ : ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
            D_t.indicator (fun ζ : ℂ ↦ ENNReal.ofReal ((1 - ‖ζ‖) ^ p)) (circleMap 0 r θ) ≤
          ENNReal.ofReal (4 * Real.pi * t) * ENNReal.ofReal ((1 - r) ^ p) := by
        by_cases ht_half : t ≤ 1 / 2
        · have hr12 : 1 / 2 ≤ r := by linarith [hr.1]
          let J : Set ℝ := Set.Ioo (-(Real.pi * t)) (Real.pi * t)
          have hJ_pt : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi,
              D_t.indicator (fun ζ : ℂ ↦ ENNReal.ofReal ((1 - ‖ζ‖) ^ p)) (circleMap 0 r θ) ≤
                J.indicator (fun _ ↦ ENNReal.ofReal ((1 - r) ^ p)) θ := fun θ hθm ↦ by
            by_cases hc : circleMap 0 r θ ∈ D_t
            · rw [indicator_of_mem hc]
              have hsq : 2 / Real.pi ^ 2 * θ ^ 2 < t ^ 2 := by
                have hge := norm_sq_one_sub_mul_circleMap_ge zero_le_one hr0.le hθm
                simp only [Complex.ofReal_one, one_mul] at hge
                have hlt : ‖1 - circleMap 0 r θ‖ ^ 2 < t ^ 2 := by
                  have hnb := mem_ball_iff_norm.mp hc.2
                  rw [norm_sub_rev] at hnb
                  exact pow_lt_pow_left₀ hnb (norm_nonneg _) (by norm_num)
                have h2 : 2 / Real.pi ^ 2 * θ ^ 2 ≤ 4 / Real.pi ^ 2 * 1 * r * θ ^ 2 := by
                  have hpi_nn : 0 ≤ θ ^ 2 / Real.pi ^ 2 := by positivity
                  have h1 : 2 * (θ ^ 2 / Real.pi ^ 2) ≤ 4 * r * (θ ^ 2 / Real.pi ^ 2) :=
                    mul_le_mul_of_nonneg_right (by linarith) hpi_nn
                  linarith [show 2 / Real.pi ^ 2 * θ ^ 2 = 2 * (θ ^ 2 / Real.pi ^ 2) by ring,
                    show 4 / Real.pi ^ 2 * 1 * r * θ ^ 2 = 4 * r * (θ ^ 2 / Real.pi ^ 2) by ring]
                linarith [sq_nonneg (1 - r)]
              have hθ_lt : |θ| < Real.pi * t := by
                have hsq2 : θ ^ 2 < (Real.pi * t) ^ 2 := by
                  have hmul := mul_lt_mul_of_pos_left hsq (sq_pos_of_pos Real.pi_pos)
                  have heq : Real.pi ^ 2 * (2 / Real.pi ^ 2 * θ ^ 2) = 2 * θ ^ 2 := by
                    field_simp [Real.pi_pos.ne']
                  rw [heq] at hmul
                  nlinarith [sq_nonneg θ]
                rw [← sq_abs θ, ← sq_abs (Real.pi * t)] at hsq2
                have habs := (sq_lt_sq.mp (by simpa only [sq_abs] using hsq2))
                rwa [abs_of_pos (mul_pos Real.pi_pos ht0)] at habs
              have hmemJ : θ ∈ J := abs_lt.mp hθ_lt
              rw [indicator_of_mem hmemJ, hzn]
            · rw [indicator_of_notMem hc]; exact bot_le
          calc ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
                D_t.indicator (fun ζ : ℂ ↦ ENNReal.ofReal ((1 - ‖ζ‖) ^ p)) (circleMap 0 r θ)
            _ ≤ ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
                  J.indicator (fun _ ↦ ENNReal.ofReal ((1 - r) ^ p)) θ :=
                setLIntegral_mono' measurableSet_Ioo hJ_pt
            _ ≤ ∫⁻ θ, J.indicator (fun _ ↦ ENNReal.ofReal ((1 - r) ^ p)) θ :=
                setLIntegral_le_lintegral _ _
            _ = ENNReal.ofReal ((1 - r) ^ p) * volume J := by
                rw [lintegral_indicator measurableSet_Ioo _, setLIntegral_const]
            _ ≤ ENNReal.ofReal (4 * Real.pi * t) * ENNReal.ofReal ((1 - r) ^ p) := by
                rw [Real.volume_Ioo,
                  show Real.pi * t - -(Real.pi * t) = 2 * Real.pi * t by ring, mul_comm]
                exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by nlinarith [Real.pi_pos, ht0]))
                  le_rfl
        · push Not at ht_half
          have hpt' : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi,
              D_t.indicator (fun ζ : ℂ ↦ ENNReal.ofReal ((1 - ‖ζ‖) ^ p)) (circleMap 0 r θ) ≤
                ENNReal.ofReal ((1 - r) ^ p) := fun θ _ ↦ by
            by_cases hc : circleMap 0 r θ ∈ D_t
            · rw [indicator_of_mem hc, hzn]
            · rw [indicator_of_notMem hc]; exact bot_le
          calc ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
                D_t.indicator (fun ζ : ℂ ↦ ENNReal.ofReal ((1 - ‖ζ‖) ^ p)) (circleMap 0 r θ)
            _ ≤ ∫⁻ _θ in Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal ((1 - r) ^ p) :=
                setLIntegral_mono' measurableSet_Ioo hpt'
            _ = ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal ((1 - r) ^ p) := by
                rw [setLIntegral_const, Real.volume_Ioo, mul_comm]; congr 2; ring
            _ ≤ ENNReal.ofReal (4 * Real.pi * t) * ENNReal.ofReal ((1 - r) ^ p) :=
                mul_le_mul' (ENNReal.ofReal_le_ofReal (by nlinarith [Real.pi_pos])) le_rfl
      calc F r ≤ 1 * (ENNReal.ofReal (4 * Real.pi * t) * ENNReal.ofReal ((1 - r) ^ p)) :=
            mul_le_mul' (ENNReal.ofReal_le_one.mpr hr1.le) hθ
        _ = _ := one_mul _
    calc ENNReal.ofReal Real.pi⁻¹ * ∫⁻ r in Set.Ioo (0 : ℝ) 1, F r
      _ ≤ ENNReal.ofReal Real.pi⁻¹ * ∫⁻ r in Set.Ico (1 - t) 1, F r :=
          mul_le_mul' le_rfl (by simpa [hzero1] using hsplit)
      _ ≤ ENNReal.ofReal Real.pi⁻¹ * ∫⁻ r in Set.Ico (1 - t) 1,
            ENNReal.ofReal (4 * Real.pi * t) * ENNReal.ofReal ((1 - r) ^ p) :=
          mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ico hpt)
      _ = ENNReal.ofReal Real.pi⁻¹ * (ENNReal.ofReal (4 * Real.pi * t) *
            ∫⁻ r in Set.Ico (1 - t) 1, ENNReal.ofReal ((1 - r) ^ p)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal Real.pi⁻¹ * (ENNReal.ofReal (4 * Real.pi * t) *
            ENNReal.ofReal ((1 - (1 - t)) ^ (p + 1) / (p + 1))) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl
            (lintegral_Ico_one_sub_rpow_pos_le (by linarith) hp1))
      _ = ENNReal.ofReal ((4 * (1 + p)⁻¹) * t ^ (2 + p)) := by
          rw [show 1 - (1 - t) = t by ring,
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le)]
          congr 1
          have ht_pow : t * t ^ (p + 1) = t ^ (2 + p) := by
            rw [← Real.rpow_one_add' ht0.le (by linarith)]; congr 1; ring
          have h1p : p + 1 = 1 + p := by ring
          rw [h1p] at ht_pow ⊢
          calc Real.pi⁻¹ * (4 * Real.pi * t * (t ^ (1 + p) / (1 + p)))
            _ = 4 * (1 + p)⁻¹ * (t * t ^ (1 + p)) := by
                field_simp [Real.pi_pos.ne', hp1_pos.ne']
            _ = 4 * (1 + p)⁻¹ * t ^ (2 + p) := by rw [ht_pow]
  have hp1_pos : 0 < 1 + p := by linarith
  rw [← hL] at hpol_le
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hpol_le

end Papers.arxiv_1603_06085
