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


public import Papers.arxiv_1603_06085.KernelEstimates
public import PaperLib.Analysis.OperatorIdeal.QuasiSchatten

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Positive
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Boundedness and Compactness of Measure Toeplitz Operators (`arXiv:1603.06085v1`)

Formalizes Theorem 3.1 and Theorem 3.3 of Zipeng Wang and Xianfeng Zhao,
*Toeplitz operators on the weighted harmonic Bergman spaces* (`arXiv:1603.06085v1`), under
standard Lean axioms:

* **Theorem 3.1 (`\label{Boundedness1}`, `main.tex:802–808`)**:
  `bounded_toeplitzMeasure_tfae` and uniqueness `eq_toeplitzMeasure_of_isToeplitzOperatorFor`.
* **Theorem 3.3 (`\label{Comapctness1}`, `main.tex:885–892`)**:
  `compact_toeplitzMeasure_tfae` characterizing compactness of `T_ν` via vanishing Carleson
  measures and boundary vanishing of the Berezin transform `\widetilde{ν}`.
-/

public section

namespace Papers.arxiv_1603_06085

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate

/-! ### 4. Theorem 3.1 (`\label{Boundedness1}`): Boundedness and Uniqueness of `T_ν` -/

private lemma integrableOn_kernel_sq_of_finiteMeasure (ν : Measure ℂ) [IsFiniteMeasure ν]
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    IntegrableOn (fun ζ ↦ ‖Complex.harmonicBergmanKernel z ζ‖ ^ 2) (Metric.ball (0 : ℂ) 1) ν :=
  IntegrableOn.of_bound (measure_lt_top _ _)
    (((Complex.harmonicOnNhd_harmonicBergmanKernel hz).continuousOn.norm.pow 2).aestronglyMeasurable
      isOpen_ball.measurableSet)
    ((2 * (1 - ‖z‖)⁻¹ ^ 2 + 1) ^ 2)
    (ae_restrict_of_forall_mem isOpen_ball.measurableSet fun ζ hζ ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (Complex.norm_harmonicBergmanKernel_le hz hζ) 2)

private lemma berezinMeasure_ge_pseudoDisk_quarter (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    (ν : Measure ℂ) [IsFiniteMeasure ν] :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ν.real (pseudoDisk z (1 / 4)) /
          (Complex.diskWeightMeasure ω).real (pseudoDisk z (1 / 4)) ≤
        C * berezinMeasure ω ν z := by
  obtain ⟨C₂, hC₂, hR_bd⟩ := unweightedKernelElem_norm_sq_bounds ω
    ⟨by norm_num, le_rfl⟩
  refine ⟨16 * C₂, by positivity, fun z hz ↦ ?_⟩
  have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1mz : 0 < 1 - ‖z‖ := sub_pos.mpr hzn
  have hw_pos : 0 < (Complex.diskWeightMeasure ω).real (pseudoDisk z (1 / 4)) :=
    ENNReal.toReal_pos (diskWeightMeasure_pseudoDisk_pos ω hz (by norm_num)).ne'
      (diskWeightMeasure_pseudoDisk_lt_top ω z (1 / 4)).ne
  have hR_pos : 0 < ‖unweightedKernelElem ω z‖ ^ 2 :=
    sq_pos_of_pos (norm_unweightedKernelElem_pos ω hz)
  have hms := measurableSet_pseudoDisk hz (1 / 4)
  have hint_ball := integrableOn_kernel_sq_of_finiteMeasure ν hz
  have hpt : ∀ ζ ∈ pseudoDisk z (1 / 4),
      ((16 * (1 - ‖z‖) ^ 4)⁻¹ : ℝ) ≤ ‖Complex.harmonicBergmanKernel z ζ‖ ^ 2 := fun ζ hζ ↦ by
    have hlo := (unweightedKernel_norm_bounds ⟨by norm_num, le_rfl⟩ hz hζ).1
    have hid : (16 * (1 - ‖z‖) ^ 4)⁻¹ = ((1 / 4 : ℝ) / (1 - ‖z‖) ^ 2) ^ 2 := by
      rw [mul_inv, ← inv_pow, div_eq_mul_inv, ← inv_pow,
        show (16 : ℝ)⁻¹ = (1 / 4 : ℝ) ^ 2 by norm_num]; ring
    exact hid ▸ pow_le_pow_left₀ (by positivity) hlo 2
  have hnu_lo : (16 * (1 - ‖z‖) ^ 4)⁻¹ * ν.real (pseudoDisk z (1 / 4)) ≤
      ∫ ζ in Metric.ball (0 : ℂ) 1, ‖Complex.harmonicBergmanKernel z ζ‖ ^ 2 ∂ν := by
    have h1 := setIntegral_mono_on (integrableOn_const (hs := (measure_lt_top _ _).ne))
      (hint_ball.mono_set (pseudoDisk_subset_unitDisc z (1 / 4))) hms hpt
    rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
    exact h1.trans (setIntegral_mono_set hint_ball (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall (pseudoDisk_subset_unitDisc z (1 / 4))))
  have hR_hi := (hR_bd z hz).2
  rw [berezinMeasure_apply_of_mem ω ν hz]
  have hdiv : ((16 * (1 - ‖z‖) ^ 4)⁻¹ * ν.real (pseudoDisk z (1 / 4))) /
      (C₂ * ((Complex.diskWeightMeasure ω).real (pseudoDisk z (1 / 4)) / (1 - ‖z‖) ^ 4)) ≤
      (∫ ζ in Metric.ball (0 : ℂ) 1, ‖Complex.harmonicBergmanKernel z ζ‖ ^ 2 ∂ν) /
        ‖unweightedKernelElem ω z‖ ^ 2 := by
    calc ((16 * (1 - ‖z‖) ^ 4)⁻¹ * ν.real (pseudoDisk z (1 / 4))) /
            (C₂ * ((Complex.diskWeightMeasure ω).real (pseudoDisk z (1 / 4)) / (1 - ‖z‖) ^ 4))
        ≤ (∫ ζ in Metric.ball (0 : ℂ) 1, ‖Complex.harmonicBergmanKernel z ζ‖ ^ 2 ∂ν) /
            (C₂ * ((Complex.diskWeightMeasure ω).real (pseudoDisk z (1 / 4)) / (1 - ‖z‖) ^ 4)) :=
          div_le_div_of_nonneg_right hnu_lo (by positivity)
      _ ≤ (∫ ζ in Metric.ball (0 : ℂ) 1, ‖Complex.harmonicBergmanKernel z ζ‖ ^ 2 ∂ν) /
            ‖unweightedKernelElem ω z‖ ^ 2 :=
          div_le_div_of_nonneg_left
            (setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _) hR_pos hR_hi
  calc ν.real (pseudoDisk z (1 / 4)) /
        (Complex.diskWeightMeasure ω).real (pseudoDisk z (1 / 4))
      = (16 * C₂) * (((16 * (1 - ‖z‖) ^ 4)⁻¹ * ν.real (pseudoDisk z (1 / 4))) /
          (C₂ * ((Complex.diskWeightMeasure ω).real (pseudoDisk z (1 / 4)) /
            (1 - ‖z‖) ^ 4))) := by
        field_simp [hC₂.ne', hw_pos.ne', h1mz.ne']
    _ ≤ (16 * C₂) * ((∫ ζ in Metric.ball (0 : ℂ) 1, ‖Complex.harmonicBergmanKernel z ζ‖ ^ 2 ∂ν) /
          ‖unweightedKernelElem ω z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hdiv (by positivity)

/-- Uniqueness of the bounded measure Toeplitz operator: if `T` satisfies
`IsToeplitzOperatorFor ω ν T` for a finite Borel measure `ν`, then `ν` is an `L_h^2(ω)` Carleson
measure and `T = toeplitzMeasure ω ν`. -/
theorem eq_toeplitzMeasure_of_isToeplitzOperatorFor (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    (ν : Measure ℂ) [IsFiniteMeasure ν]
    {T : Complex.DiskMeasureHarmonicBergmanSpace 2 ω →L[ℂ]
      Complex.DiskMeasureHarmonicBergmanSpace 2 ω}
    (hT : IsToeplitzOperatorFor ω ν T) :
    IsCarlesonMeasureFor 2 ω ν ∧ T = toeplitzMeasure ω ν := by
  -- Step 1: Berezin transform is bounded by `‖T‖`
  have hber : ∀ z ∈ Metric.ball (0 : ℂ) 1, berezinMeasure ω ν z ≤ ‖T‖ := fun z hz ↦ by
    set Rz := unweightedKernelElem ω z
    have hbdd := isBoundedOnDisc_unweightedKernelElem ω z
    have hinner := (isToeplitzOperatorFor_iff ω ν T).mp hT Rz Rz hbdd hbdd
    have hint_k := integrableOn_kernel_sq_of_finiteMeasure ν hz
    have hcongr : ∫ ζ in Metric.ball (0 : ℂ) 1, star (Rz ζ) * Rz ζ ∂ν =
        ((∫ ζ in Metric.ball (0 : ℂ) 1, ‖Complex.harmonicBergmanKernel z ζ‖ ^ 2 ∂ν : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine setIntegral_congr_fun isOpen_ball.measurableSet fun ζ hζ ↦ ?_
      rw [unweightedKernelElem_apply_of_mem ω hz hζ, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow]
    rw [hcongr] at hinner
    have hnum_le : ∫ ζ in Metric.ball (0 : ℂ) 1, ‖Complex.harmonicBergmanKernel z ζ‖ ^ 2 ∂ν ≤
        ‖T‖ * ‖Rz‖ ^ 2 := by
      have h1 : |∫ ζ in Metric.ball (0 : ℂ) 1, ‖Complex.harmonicBergmanKernel z ζ‖ ^ 2 ∂ν| =
          ‖⟪Rz, T Rz⟫_ℂ‖ := by rw [hinner, Complex.norm_real, Real.norm_eq_abs]
      calc ∫ ζ in Metric.ball (0 : ℂ) 1, ‖Complex.harmonicBergmanKernel z ζ‖ ^ 2 ∂ν
          ≤ |∫ ζ in Metric.ball (0 : ℂ) 1, ‖Complex.harmonicBergmanKernel z ζ‖ ^ 2 ∂ν| :=
            le_abs_self _
        _ = ‖⟪Rz, T Rz⟫_ℂ‖ := h1
        _ ≤ ‖Rz‖ * ‖T Rz‖ := norm_inner_le_norm Rz (T Rz)
        _ ≤ ‖Rz‖ * (‖T‖ * ‖Rz‖) :=
            mul_le_mul_of_nonneg_left (T.le_opNorm Rz) (norm_nonneg _)
        _ = ‖T‖ * ‖Rz‖ ^ 2 := by ring
    rw [berezinMeasure_apply_of_mem ω ν hz,
      div_le_iff₀ (sq_pos_of_pos (norm_unweightedKernelElem_pos ω hz))]
    exact hnum_le
  -- Step 2: `ν(D(z, 1/4)) ≤ C |D(z, 1/4)|_ω` -> `IsCarlesonMeasureFor 2 ω ν`
  obtain ⟨C₀, hC₀, hpd⟩ := berezinMeasure_ge_pseudoDisk_quarter ω ν
  set C₁ : ℝ := C₀ * (‖T‖ + 1)
  have hC₁ : 0 < C₁ := mul_pos hC₀ (lt_add_of_le_of_pos (norm_nonneg _) zero_lt_one)
  have hnu_le : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ν (pseudoDisk z (1 / 4)) ≤
        ENNReal.ofReal C₁ * Complex.diskWeightMeasure ω (pseudoDisk z (1 / 4)) := fun z hz ↦ by
    have hw_pos : 0 < (Complex.diskWeightMeasure ω).real (pseudoDisk z (1 / 4)) :=
      ENNReal.toReal_pos (diskWeightMeasure_pseudoDisk_pos ω hz (by norm_num)).ne'
        (diskWeightMeasure_pseudoDisk_lt_top ω z (1 / 4)).ne
    have hreal : ν.real (pseudoDisk z (1 / 4)) ≤
        C₁ * (Complex.diskWeightMeasure ω).real (pseudoDisk z (1 / 4)) := by
      rw [← div_le_iff₀ hw_pos]
      exact (hpd z hz).trans (mul_le_mul_of_nonneg_left (by linarith [hber z hz]) hC₀.le)
    rw [← ENNReal.ofReal_toReal (measure_lt_top ν _).ne,
      ← ENNReal.ofReal_toReal (diskWeightMeasure_pseudoDisk_lt_top ω z (1 / 4)).ne,
      ← ENNReal.ofReal_mul hC₁.le]
    exact ENNReal.ofReal_le_ofReal hreal
  have hcarl : IsCarlesonMeasureFor 2 ω ν :=
    isCarlesonMeasureFor_of_pseudoDisk_le ω ν two_pos ⟨by norm_num, by norm_num⟩ hC₁ hnu_le
  refine ⟨hcarl, ?_⟩
  -- Step 3: `T = toeplitzMeasure ω ν` by density of `IsBoundedOnDisc`
  have hT₀ := isToeplitzOperatorFor_toeplitzMeasure ω hcarl
  have hd := dense_isBoundedOnDisc ω
  ext f
  refine ext_inner_left ℂ fun g ↦ ?_
  -- First fix `f` in `{u | IsBoundedOnDisc u}` and vary `g` by density, then vary `f` by density
  have hfix_b : ∀ u : Complex.DiskMeasureHarmonicBergmanSpace 2 ω, IsBoundedOnDisc u →
      T u = toeplitzMeasure ω ν u := fun u hu ↦ by
    refine ext_inner_left ℂ fun v ↦ ?_
    -- Use `Continuous.ext_on` on the dense subspace `{w | IsBoundedOnDisc w}`:
    have hc₁ : Continuous (fun w : Complex.DiskMeasureHarmonicBergmanSpace 2 ω ↦ ⟪w, T u⟫_ℂ) :=
      continuous_id.inner continuous_const
    have hc₂ : Continuous (fun w : Complex.DiskMeasureHarmonicBergmanSpace 2 ω ↦
        ⟪w, toeplitzMeasure ω ν u⟫_ℂ) :=
      continuous_id.inner continuous_const
    have heq_on : Set.EqOn (fun w ↦ ⟪w, T u⟫_ℂ) (fun w ↦ ⟪w, toeplitzMeasure ω ν u⟫_ℂ)
        {w | IsBoundedOnDisc w} := fun w hw ↦
      ((isToeplitzOperatorFor_iff ω ν T).mp hT u w hu hw).trans
        ((isToeplitzOperatorFor_iff ω ν (toeplitzMeasure ω ν)).mp hT₀ u w hu hw).symm
    exact congrFun (Continuous.ext_on hd hc₁ hc₂ heq_on) v
  have heq_T : T = toeplitzMeasure ω ν := by
    apply ContinuousLinearMap.ext
    intro x
    exact congrFun (Continuous.ext_on hd T.continuous (toeplitzMeasure ω ν).continuous hfix_b) x
  rw [heq_T]

/-- **Theorem 3.1 (`\label{Boundedness1}`, `main.tex:802–808`)**:
for a positive finite Borel measure `ν` and `ω ∈ 𝒜_2`, boundedness of `T_ν` on `L_h^2(ω)`, the
`L_h^2(ω)` Carleson property of `ν`, uniform pseudohyperbolic disc domination
`ν(D(z, r)) ≤ C |D(z, r)|_ω` (`0 < r ≤ 1 / 4`), and boundedness of `\widetilde{ν}` are all
equivalent. -/
theorem bounded_toeplitzMeasure_tfae (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    (ν : Measure ℂ) [IsFiniteMeasure ν] :
    List.TFAE
      [HasBoundedToeplitzMeasure ω ν,
       IsCarlesonMeasureFor 2 ω ν,
       ∃ r ∈ Set.Ioc (0 : ℝ) (1 / 4), ∃ C > 0, ∀ z ∈ Metric.ball (0 : ℂ) 1,
         ν (pseudoDisk z r) ≤ ENNReal.ofReal C * Complex.diskWeightMeasure ω (pseudoDisk z r),
       ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, berezinMeasure ω ν z ≤ C] := by
  tfae_have 1 → 2
  | h => by
      obtain ⟨T, hT⟩ := (hasBoundedToeplitzMeasure_iff ω ν).mp h
      exact (eq_toeplitzMeasure_of_isToeplitzOperatorFor ω ν hT).1
  tfae_have 2 → 1
  | hcarl => (hasBoundedToeplitzMeasure_iff ω ν).mpr ⟨toeplitzMeasure ω ν,
      isToeplitzOperatorFor_toeplitzMeasure ω hcarl⟩
  tfae_have 1 → 4
  | h => by
      obtain ⟨T, hT⟩ := (hasBoundedToeplitzMeasure_iff ω ν).mp h
      have hcarl_eq := eq_toeplitzMeasure_of_isToeplitzOperatorFor ω ν hT
      refine ⟨‖T‖, norm_nonneg T, fun z hz ↦ ?_⟩
      set Rz := unweightedKernelElem ω z
      have hbdd := isBoundedOnDisc_unweightedKernelElem ω z
      have hinner := (isToeplitzOperatorFor_iff ω ν T).mp hT Rz Rz hbdd hbdd
      have hcongr : ∫ ζ in Metric.ball (0 : ℂ) 1, star (Rz ζ) * Rz ζ ∂ν =
          ((∫ ζ in Metric.ball (0 : ℂ) 1, ‖Complex.harmonicBergmanKernel z ζ‖ ^ 2 ∂ν : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        refine setIntegral_congr_fun isOpen_ball.measurableSet fun ζ hζ ↦ ?_
        rw [unweightedKernelElem_apply_of_mem ω hz hζ, Complex.star_def, Complex.conj_mul',
          ← Complex.ofReal_pow]
      rw [hcongr] at hinner
      have h1 : |∫ ζ in Metric.ball (0 : ℂ) 1, ‖Complex.harmonicBergmanKernel z ζ‖ ^ 2 ∂ν| =
          ‖⟪Rz, T Rz⟫_ℂ‖ := by rw [hinner, Complex.norm_real, Real.norm_eq_abs]
      rw [berezinMeasure_apply_of_mem ω ν hz,
        div_le_iff₀ (sq_pos_of_pos (norm_unweightedKernelElem_pos ω hz))]
      calc ∫ ζ in Metric.ball (0 : ℂ) 1, ‖Complex.harmonicBergmanKernel z ζ‖ ^ 2 ∂ν
          ≤ ‖⟪Rz, T Rz⟫_ℂ‖ := h1 ▸ le_abs_self _
        _ ≤ ‖Rz‖ * (‖T‖ * ‖Rz‖) :=
            (norm_inner_le_norm Rz (T Rz)).trans
              (mul_le_mul_of_nonneg_left (T.le_opNorm Rz) (norm_nonneg _))
        _ = ‖T‖ * ‖Rz‖ ^ 2 := by ring
  tfae_have 4 → 3
  | ⟨C, hC0, hber⟩ => by
      obtain ⟨C₀, hC₀, hpd⟩ := berezinMeasure_ge_pseudoDisk_quarter ω ν
      set C₁ : ℝ := C₀ * (C + 1)
      have hC₁ : 0 < C₁ := mul_pos hC₀ (by linarith)
      refine ⟨1 / 4, ⟨by norm_num, le_rfl⟩, C₁, hC₁, fun z hz ↦ ?_⟩
      have hw_pos : 0 < (Complex.diskWeightMeasure ω).real (pseudoDisk z (1 / 4)) :=
        ENNReal.toReal_pos (diskWeightMeasure_pseudoDisk_pos ω hz (by norm_num)).ne'
          (diskWeightMeasure_pseudoDisk_lt_top ω z (1 / 4)).ne
      have hreal : ν.real (pseudoDisk z (1 / 4)) ≤
          C₁ * (Complex.diskWeightMeasure ω).real (pseudoDisk z (1 / 4)) := by
        rw [← div_le_iff₀ hw_pos]
        exact (hpd z hz).trans (mul_le_mul_of_nonneg_left (by linarith [hber z hz]) hC₀.le)
      rw [← ENNReal.ofReal_toReal (measure_lt_top ν _).ne,
        ← ENNReal.ofReal_toReal (diskWeightMeasure_pseudoDisk_lt_top ω z (1 / 4)).ne,
        ← ENNReal.ofReal_mul hC₁.le]
      exact ENNReal.ofReal_le_ofReal hreal
  tfae_have 3 → 2
  | ⟨r, hr, C, hC, hnu⟩ =>
      isCarlesonMeasureFor_of_pseudoDisk_le ω ν two_pos
        ⟨hr.1, hr.2.trans_lt (by norm_num)⟩ hC hnu
  tfae_finish

/-- Equivalence `HasBoundedToeplitzMeasure ω ν ↔ IsCarlesonMeasureFor 2 ω ν` (Theorem 3.1). -/
theorem hasBoundedToeplitzMeasure_iff_isCarlesonMeasureFor (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    (ν : Measure ℂ) [IsFiniteMeasure ν] :
    HasBoundedToeplitzMeasure ω ν ↔ IsCarlesonMeasureFor 2 ω ν :=
  (bounded_toeplitzMeasure_tfae ω ν).out 1 2

/-! ### 5. Theorem 3.3 (`\label{Comapctness1}`): Compactness of `T_ν` -/

private lemma diskWeightMeasure_pseudoDisk_ge_of_norm_le (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {s r : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ, ‖z‖ ≤ s →
      c ≤ (Complex.diskWeightMeasure ω).real (pseudoDisk z r) := by
  have : IsDiskA2Weight ω⁻¹ := IsDiskA2Weight.inv ω
  set W_inv : ℝ := (Complex.diskWeightMeasure ω⁻¹).real (Metric.ball (0 : ℂ) 1) + 1
  have hW_pos : 0 < W_inv := lt_add_of_le_of_pos measureReal_nonneg zero_lt_one
  have h1ms : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  set c : ℝ := (r ^ 2 * (1 - s ^ 2) ^ 2) ^ 2 / W_inv
  refine ⟨c, div_pos (sq_pos_of_pos (mul_pos (sq_pos_of_pos hr.1) (sq_pos_of_pos h1ms))) hW_pos,
    fun z hzs ↦ ?_⟩
  have hz : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hzs.trans_lt hs.2)
  have harea_ge : r ^ 2 * (1 - s ^ 2) ^ 2 ≤ Complex.diskAreaMeasure.real (pseudoDisk z r) := by
    rw [Measure.real_def, diskAreaMeasure_pseudoDisk_explicit hz hr.1.le hr.2.le,
      ENNReal.toReal_ofReal (sq_nonneg _)]
    have hr2_lt : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
    have hz2_le : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z, hzs.trans_lt hs.2]
    have hden_pos : 0 < 1 - r ^ 2 * ‖z‖ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hz2_le (sq_nonneg r)
      linarith
    have hden_le : 1 - r ^ 2 * ‖z‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg (r * ‖z‖)]
    have h1 : r * (1 - s ^ 2) ≤ (1 - ‖z‖ ^ 2) / (1 - r ^ 2 * ‖z‖ ^ 2) * r := by
      have hz_sq : ‖z‖ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hzs 2
      have hinv : (1 : ℝ) ≤ (1 - r ^ 2 * ‖z‖ ^ 2)⁻¹ := one_le_inv₀ hden_pos |>.mpr hden_le
      calc r * (1 - s ^ 2) ≤ (1 - ‖z‖ ^ 2) * 1 * r := by nlinarith [hr.1, hz_sq]
        _ ≤ (1 - ‖z‖ ^ 2) * (1 - r ^ 2 * ‖z‖ ^ 2)⁻¹ * r :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hinv (by linarith [h1ms, hz_sq])) hr.1.le
        _ = (1 - ‖z‖ ^ 2) / (1 - r ^ 2 * ‖z‖ ^ 2) * r := by rw [div_eq_mul_inv]
    exact (by ring_nf : r ^ 2 * (1 - s ^ 2) ^ 2 = (r * (1 - s ^ 2)) ^ 2) ▸
      pow_le_pow_left₀ (mul_nonneg hr.1.le h1ms.le) h1 2
  have hcs_enn := diskAreaMeasure_sq_le_diskWeightMeasure_mul_inv ω IsDiskA2Weight.measurable
    IsDiskA2Weight.ae_pos IsDiskA2Weight.ae_lt_top (measurableSet_pseudoDisk hz r)
  have hcs : (Complex.diskAreaMeasure.real (pseudoDisk z r)) ^ 2 ≤
      (Complex.diskWeightMeasure ω).real (pseudoDisk z r) * W_inv := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top
      (diskWeightMeasure_pseudoDisk_lt_top ω z r).ne
      (diskWeightMeasure_pseudoDisk_lt_top ω⁻¹ z r).ne) hcs_enn
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ← Measure.real_def, ← Measure.real_def] at h
    have hle_ball : (Complex.diskWeightMeasure ω⁻¹).real (pseudoDisk z r) ≤ W_inv := by
      have hm := ENNReal.toReal_mono (measure_lt_top (Complex.diskWeightMeasure ω⁻¹) _).ne
        (measure_mono (pseudoDisk_subset_unitDisc z r))
      rw [← Measure.real_def, ← Measure.real_def] at hm
      dsimp [W_inv]; linarith
    exact h.trans (mul_le_mul_of_nonneg_left hle_ball measureReal_nonneg)
  rw [div_le_iff₀ hW_pos]
  exact (pow_le_pow_left₀ (mul_nonneg (sq_nonneg r) (sq_nonneg _)) harea_ge 2).trans hcs

private lemma norm_sq_mem_pseudoDisk_le {z w : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    {r s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hzs : ‖z‖ ≤ s) (hw : w ∈ pseudoDisk z r) :
    1 - ‖w‖ ^ 2 ≥ (1 - r ^ 2) * (1 - s) ^ 2 := by
  rcases (mem_pseudoDisk_iff z w r).mp hw with ⟨hw_ball, hph⟩
  have hwn : ‖w‖ < 1 := mem_ball_zero_iff.mp hw_ball
  have hden_ne : 1 - (starRingEnd ℂ) z * w ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hwn.le
      (mem_ball_zero_iff.mp hz)
  have hph_sq : ‖w - z‖ ^ 2 ≤ r ^ 2 * ‖1 - star z * w‖ ^ 2 := by
    rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm,
      div_lt_iff₀ (norm_pos_iff.mpr hden_ne)] at hph
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hph.le 2
    rwa [mul_pow, ← Complex.star_def] at h1
  have hre_eq : (z * (starRingEnd ℂ) w).re = (w * (starRingEnd ℂ) z).re := by
    rw [← Complex.conj_re (z * _), map_mul, Complex.conj_conj, mul_comm]
  have hid : ‖1 - star z * w‖ ^ 2 - ‖w - z‖ ^ 2 = (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_one,
      map_mul, Complex.normSq_conj, Complex.star_def, one_mul, Complex.conj_conj, hre_eq]
    ring
  have hden_lo : 1 - s ≤ ‖1 - star z * w‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (star z * w)
    rw [norm_one, norm_mul, norm_star] at htri
    linarith [mul_le_of_le_one_right (norm_nonneg z) hwn.le]
  have hden_sq : (1 - s) ^ 2 ≤ ‖1 - star z * w‖ ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hs.2.le) hden_lo 2
  have h1z_le : 1 - ‖z‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖z‖]
  have h1w_nn : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w, hwn]
  have hprod : (1 - r ^ 2) * ‖1 - star z * w‖ ^ 2 ≤ 1 * (1 - ‖w‖ ^ 2) := by
    nlinarith [hid, hph_sq, mul_le_mul_of_nonneg_right h1z_le h1w_nn]
  have hr2 : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  nlinarith [mul_le_mul_of_nonneg_left hden_sq hr2]

private lemma isCompactOperator_toeplitzMeasure_restrict_closedBall (ω : ℂ → ℝ≥0∞)
    [IsDiskA2Weight ω] (ν : Measure ℂ) [IsFiniteMeasure ν] {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    IsCompactOperator (toeplitzMeasure ω (ν.restrict (Metric.closedBall (0 : ℂ) s))) := by
  set μ := ν.restrict (Metric.closedBall (0 : ℂ) s)
  have hs_co : s ∈ Set.Ico (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
  set δ : ℝ := (1 - (1 / 4 : ℝ) ^ 2) * (1 - s) ^ 2
  have hδ_pos : 0 < δ := mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hs.2))
  have hδ_le1 : δ ≤ 1 := by
    dsimp [δ]
    have h1 : (1 - s) ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    nlinarith
  set s₁ : ℝ := Real.sqrt (1 - δ / 2)
  have hs₁_nn : 0 ≤ s₁ := Real.sqrt_nonneg _
  have hs₁_lt1 : s₁ < 1 := by
    by_contra hge
    have h1 : (1 : ℝ) ^ 2 ≤ s₁ ^ 2 := pow_le_pow_left₀ zero_le_one (not_lt.mp hge) 2
    dsimp [s₁] at h1
    rw [Real.sq_sqrt (by linarith), one_pow] at h1
    linarith
  obtain ⟨c₀, hc₀, hlo_s⟩ := diskWeightMeasure_pseudoDisk_ge_of_norm_le ω hs_co
    ⟨by norm_num, by norm_num⟩ (r := 1 / 4)
  obtain ⟨c₁, hc₁, hlo_s1⟩ := diskWeightMeasure_pseudoDisk_ge_of_norm_le ω ⟨hs₁_nn, hs₁_lt1⟩
    ⟨by norm_num, by norm_num⟩ (r := 1 / 4)
  -- `μ` is a Carleson measure because `μ(D(z, 1/4)) = 0` when `‖z‖ > s₁`
  have hμ_supp : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ w ∈ pseudoDisk z (1 / 4),
      z ∈ Metric.closedBall (0 : ℂ) s → w ∈ Metric.closedBall (0 : ℂ) s₁ := fun z hz w hw hzs ↦ by
    rw [mem_closedBall_zero_iff] at hzs ⊢
    have hge := norm_sq_mem_pseudoDisk_le hz hs_co ⟨by norm_num, by norm_num⟩ hzs hw
    change δ ≤ 1 - ‖w‖ ^ 2 at hge
    have hw_sq : ‖w‖ ^ 2 ≤ 1 - δ / 2 := by linarith
    exact Real.le_sqrt_of_sq_le hw_sq
  have hμ_carl : IsCarlesonMeasureFor 2 ω μ := by
    set C_μ : ℝ := (μ.real Set.univ + 1) / c₁
    have hC_μ_pos : 0 < C_μ :=
      div_pos (lt_add_of_le_of_pos measureReal_nonneg zero_lt_one) hc₁
    refine isCarlesonMeasureFor_of_pseudoDisk_le ω μ (r := 1 / 4) two_pos
      ⟨by norm_num, by norm_num⟩ hC_μ_pos fun z hz ↦ ?_
    by_cases hzs₁ : ‖z‖ ≤ s₁
    · have h1 : μ.real (pseudoDisk z (1 / 4)) ≤ C_μ *
          (Complex.diskWeightMeasure ω).real (pseudoDisk z (1 / 4)) := by
        have hmu_le : μ.real (pseudoDisk z (1 / 4)) ≤ μ.real Set.univ + 1 := by
          have hm := ENNReal.toReal_mono (measure_lt_top μ _).ne
            (measure_mono (subset_univ (pseudoDisk z (1 / 4))))
          rw [← Measure.real_def, ← Measure.real_def] at hm; linarith
        calc μ.real (pseudoDisk z (1 / 4)) ≤ μ.real Set.univ + 1 := hmu_le
          _ = C_μ * c₁ := (div_mul_cancel₀ _ hc₁.ne').symm
          _ ≤ C_μ * (Complex.diskWeightMeasure ω).real (pseudoDisk z (1 / 4)) :=
              mul_le_mul_of_nonneg_left (hlo_s1 z hzs₁) hC_μ_pos.le
      rw [← ENNReal.ofReal_toReal (measure_lt_top μ _).ne,
        ← ENNReal.ofReal_toReal (diskWeightMeasure_pseudoDisk_lt_top ω z (1 / 4)).ne,
        ← ENNReal.ofReal_mul hC_μ_pos.le]
      exact ENNReal.ofReal_le_ofReal h1
    · push Not at hzs₁
      have hempty : pseudoDisk z (1 / 4) ∩ Metric.closedBall (0 : ℂ) s = ∅ := by
        ext w; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        intro hw hws
        have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := ((mem_pseudoDisk_iff z w _).mp hw).1
        have hzw : z ∈ pseudoDisk w (1 / 4) := (mem_pseudoDisk_comm hw_ball hz _).mp hw
        have hzs₁' := mem_closedBall_zero_iff.mp (hμ_supp w hw_ball z hzw hws)
        linarith
      rw [Measure.restrict_apply (measurableSet_pseudoDisk hz (1 / 4)), hempty, measure_empty]
      exact bot_le
  -- Show `toeplitzMeasure ω μ` is trace class (`MemSchatten 1`), hence compact
  set T_s := toeplitzMeasure ω μ
  obtain ⟨C_35, hC_35, hK_bd⟩ := reproducingKernel_diag_mul_pseudoDisk_bounds ω
    ⟨by norm_num, le_rfl⟩
  set C_sub : ℝ := ((1 - (1 / 4 : ℝ)) ^ 4)⁻¹ * diskA2Const ω * c₀⁻¹
  have hC_sub_pos : 0 < C_sub :=
    mul_pos (mul_pos (by norm_num) (diskA2Const_pos ω)) (inv_pos.mpr hc₀)
  set B_s : ℝ := μ.real (Metric.ball (0 : ℂ) 1) * C_sub * (C_35 * c₁⁻¹) *
    (Complex.diskWeightMeasure ω).real (Metric.closedBall (0 : ℂ) s₁)
  have hpos_Ts : T_s.IsPositive := isPositive_toeplitzMeasure ω μ
  have hky : ∀ k : ℕ, (T_s.kyFanGauge k : ℝ) ≤ B_s := fun k ↦ by
    rw [hpos_Ts.kyFanGauge_le_iff]
    intro m _ v hv
    have hpt_z : ∀ i : Fin m, ∀ z ∈ Metric.ball (0 : ℂ) 1 ∩ Metric.closedBall (0 : ℂ) s,
        ‖v i z‖ ^ 2 ≤ C_sub *
          ∫ ξ in Metric.closedBall (0 : ℂ) s₁, ‖v i ξ‖ ^ 2 ∂Complex.diskWeightMeasure ω :=
      fun i z ⟨hz_b, hz_cb⟩ ↦ by
        have hsub := (norm_sq_le_setIntegral_pseudoDisk_weight ω (r := 1 / 4)
          ⟨by norm_num, by norm_num⟩ hz_b (v i)).2
        have hinv : ((Complex.diskWeightMeasure ω).real (pseudoDisk z (1 / 4)))⁻¹ ≤ c₀⁻¹ :=
          inv_anti₀ hc₀ (hlo_s z (mem_closedBall_zero_iff.mp hz_cb))
        have hpd_sub : pseudoDisk z (1 / 4) ⊆ Metric.closedBall (0 : ℂ) s₁ :=
          fun w hw ↦ hμ_supp z hz_b w hw hz_cb
        have hmono_i : ∫ ξ in pseudoDisk z (1 / 4), ‖v i ξ‖ ^ 2 ∂Complex.diskWeightMeasure ω ≤
            ∫ ξ in Metric.closedBall (0 : ℂ) s₁, ‖v i ξ‖ ^ 2 ∂Complex.diskWeightMeasure ω :=
          setIntegral_mono_set (v i).integrable_norm_sq.integrableOn
            (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall hpd_sub)
        calc ‖v i z‖ ^ 2
            ≤ (((1 - (1 / 4 : ℝ)) ^ 4)⁻¹ * diskA2Const ω * c₀⁻¹) *
                ∫ ξ in Metric.closedBall (0 : ℂ) s₁, ‖v i ξ‖ ^ 2 ∂Complex.diskWeightMeasure ω :=
              hsub.trans (mul_le_mul
                (mul_le_mul_of_nonneg_left hinv
                  (mul_nonneg (by positivity) (diskA2Const_pos ω).le))
                hmono_i
                (setIntegral_nonneg (measurableSet_pseudoDisk hz_b _) fun _ _ ↦ sq_nonneg _)
                (mul_nonneg (mul_nonneg (by positivity) (diskA2Const_pos ω).le)
                  (inv_nonneg.mpr hc₀.le)))
          _ = _ := rfl
    have hterm_le : ∀ i : Fin m, RCLike.re ⟪v i, T_s (v i)⟫_ℂ ≤
        μ.real (Metric.ball (0 : ℂ) 1) * C_sub *
          ∫ ξ in Metric.closedBall (0 : ℂ) s₁, ‖v i ξ‖ ^ 2 ∂Complex.diskWeightMeasure ω :=
      fun i ↦ by
        rw [re_inner_toeplitzMeasure_self ω hμ_carl (v i)]
        set K_i : ℝ := C_sub *
          ∫ ξ in Metric.closedBall (0 : ℂ) s₁, ‖v i ξ‖ ^ 2 ∂Complex.diskWeightMeasure ω
        have hae : ∀ᵐ z ∂μ.restrict (Metric.ball (0 : ℂ) 1), ‖v i z‖ ^ 2 ≤ K_i := by
          have hmem : ∀ᵐ z ∂μ.restrict (Metric.ball (0 : ℂ) 1),
              z ∈ Metric.ball (0 : ℂ) 1 ∩ Metric.closedBall (0 : ℂ) s := by
            filter_upwards [ae_restrict_mem isOpen_ball.measurableSet,
              ae_restrict_of_ae (ae_restrict_mem isClosed_closedBall.measurableSet)] with z h1 h2
            exact ⟨h1, h2⟩
          exact hmem.mono (hpt_z i)
        obtain ⟨_, _, hC_μ⟩ := (isCarlesonMeasureFor_two_iff_norm_sq ω μ).mp hμ_carl
        have hm := integral_mono_ae (hC_μ (v i)).1
          (integrableOn_const (hs := (measure_lt_top μ _).ne)) hae
        rw [setIntegral_const, smul_eq_mul] at hm
        exact hm.trans_eq (by ring)
    have hbessel : ∀ ξ ∈ Metric.closedBall (0 : ℂ) s₁,
        ∑ i : Fin m, ‖v i ξ‖ ^ 2 ≤ C_35 * c₁⁻¹ := fun ξ hξ ↦ by
      have hξ_b : ξ ∈ Metric.ball (0 : ℂ) 1 :=
        mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hξ).trans_lt hs₁_lt1)
      have hev : ∀ i : Fin m, ‖v i ξ‖ ^ 2 =
          ‖⟪v i, Complex.DiskMeasureHarmonicBergmanSpace.reproducingKernel ω ξ⟫_ℂ‖ ^ 2 :=
        fun i ↦ by
          rw [Complex.DiskMeasureHarmonicBergmanSpace.inner_reproducingKernel_right hξ_b (v i),
            norm_star]
      simp_rw [hev]
      have hsum_le := hv.sum_inner_products_le (s := Finset.univ)
        (x := Complex.DiskMeasureHarmonicBergmanSpace.reproducingKernel ω ξ)
      have hK_hi := (hK_bd ξ hξ_b).2.1
      have hw_pos : 0 < (Complex.diskWeightMeasure ω).real (pseudoDisk ξ (1 / 4)) :=
        lt_of_lt_of_le hc₁ (hlo_s1 ξ (mem_closedBall_zero_iff.mp hξ))
      have hdiv : ‖Complex.DiskMeasureHarmonicBergmanSpace.reproducingKernel ω ξ‖ ^ 2 ≤
          C_35 * ((Complex.diskWeightMeasure ω).real (pseudoDisk ξ (1 / 4)))⁻¹ :=
        (le_div_iff₀ hw_pos).mpr hK_hi |>.trans_eq (div_eq_mul_inv _ _)
      exact hsum_le.trans (hdiv.trans (mul_le_mul_of_nonneg_left
        (inv_anti₀ hc₁ (hlo_s1 ξ (mem_closedBall_zero_iff.mp hξ))) hC_35.le))
    calc ∑ i : Fin m, RCLike.re ⟪v i, T_s (v i)⟫_ℂ
        ≤ ∑ i : Fin m, (μ.real (Metric.ball (0 : ℂ) 1) * C_sub *
            ∫ ξ in Metric.closedBall (0 : ℂ) s₁, ‖v i ξ‖ ^ 2 ∂Complex.diskWeightMeasure ω) :=
          Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ = μ.real (Metric.ball (0 : ℂ) 1) * C_sub *
            ∫ ξ in Metric.closedBall (0 : ℂ) s₁,
              (∑ i : Fin m, ‖v i ξ‖ ^ 2) ∂Complex.diskWeightMeasure ω := by
          rw [← Finset.mul_sum, ← integral_finsetSum _ fun i _ ↦
            (v i).integrable_norm_sq.integrableOn]
      _ ≤ μ.real (Metric.ball (0 : ℂ) 1) * C_sub *
            ∫ _ in Metric.closedBall (0 : ℂ) s₁, (C_35 * c₁⁻¹) ∂Complex.diskWeightMeasure ω := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg measureReal_nonneg hC_sub_pos.le)
          exact setIntegral_mono_on
            (integrable_finsetSum _ fun i _ ↦ (v i).integrable_norm_sq.integrableOn)
            (integrableOn_const (hs := (measure_lt_top _ _).ne))
            isClosed_closedBall.measurableSet hbessel
      _ = B_s := by rw [setIntegral_const, smul_eq_mul]; dsimp [B_s]; ring
  have hsch1 : T_s.MemSchatten 1 := by
    rw [ContinuousLinearMap.memSchatten_iff]
    refine ⟨zero_lt_one, summable_of_sum_range_le (c := B_s) (fun _ ↦ by positivity) fun k ↦ ?_⟩
    simpa only [Real.rpow_one, ContinuousLinearMap.kyFanGauge_def, NNReal.coe_sum] using hky k
  exact hsch1.isCompactOperator

private lemma tendsto_pseudoDisk_inv_weight_zero (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] :
    Filter.Tendsto (fun z : ℂ ↦ (Complex.diskWeightMeasure ω⁻¹).real (pseudoDisk z (1 / 4)))
      (Filter.comap (fun z : ℂ ↦ ‖z‖) (nhdsWithin 1 (Set.Iio 1))) (nhds 0) := by
  have : IsDiskA2Weight ω⁻¹ := IsDiskA2Weight.inv ω
  have hfin : IsFiniteMeasure (Complex.diskWeightMeasure ω⁻¹) :=
    isFiniteMeasure_diskWeightMeasure_inv ω
  -- Exhaust `𝔻` by `closedBall 0 (1 - 1/(n+2))`; complement measure tends to `0`
  set s_seq : ℕ → ℝ := fun n ↦ 1 - ((n : ℝ) + 2)⁻¹
  have hs_mono : Antitone fun n ↦ (Metric.closedBall (0 : ℂ) (s_seq n))ᶜ := fun m n hmn ↦
    compl_subset_compl.mpr (closedBall_subset_closedBall (by
      dsimp [s_seq]
      have hle : ((n : ℝ) + 2)⁻¹ ≤ ((m : ℝ) + 2)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2)
      linarith))
  have hInter : (⋂ n : ℕ, (Metric.closedBall (0 : ℂ) (s_seq n))ᶜ) =
      (Metric.ball (0 : ℂ) 1)ᶜ := by
    ext w; simp only [mem_iInter, mem_compl_iff, mem_closedBall_zero_iff, mem_ball_zero_iff,
      not_le, not_lt]
    refine ⟨fun hall ↦ ?_, fun hw n ↦ ?_⟩
    · by_contra hlt; push Not at hlt
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - ‖w‖))
      have h1 : ((n : ℝ) + 2)⁻¹ < 1 - ‖w‖ :=
        one_div ((n : ℝ) + 2) ▸ (one_div_lt (sub_pos.mpr hlt) (by positivity)).mp (by linarith)
      have h2 := hall n; dsimp [s_seq] at h2; linarith
    · dsimp [s_seq]; linarith [show (0 : ℝ) < ((n : ℝ) + 2)⁻¹ by positivity]
  have hcompl_zero : Complex.diskWeightMeasure ω⁻¹ (Metric.ball (0 : ℂ) 1)ᶜ = 0 :=
    ae_iff.mp (Complex.ae_mem_ball_diskWeightMeasure ω⁻¹)
  have htend_enn : Filter.Tendsto
      (fun n ↦ Complex.diskWeightMeasure ω⁻¹ (Metric.closedBall (0 : ℂ) (s_seq n))ᶜ)
      atTop (nhds 0) := by
    have ht := MeasureTheory.tendsto_measure_iInter_atTop (μ := Complex.diskWeightMeasure ω⁻¹)
      (fun n ↦ isClosed_closedBall.measurableSet.compl.nullMeasurableSet) hs_mono
      ⟨0, (measure_lt_top _ _).ne⟩
    rwa [hInter, hcompl_zero] at ht
  have htend_real : Filter.Tendsto
      (fun n ↦ (Complex.diskWeightMeasure ω⁻¹).real (Metric.closedBall (0 : ℂ) (s_seq n))ᶜ)
      atTop (nhds 0) :=
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_enn).congr fun _ ↦ rfl
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend_real) ε hε
  set s := s_seq N
  have hs_pos : 0 < s := by
    dsimp [s, s_seq]
    linarith [inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < (N : ℝ) + 2)]
  have hs_lt : s < 1 := sub_lt_self 1 (inv_pos.mpr (by positivity))
  set δ : ℝ := (1 - (1 / 4 : ℝ) ^ 2) * (1 - s) ^ 2
  have hδ_pos : 0 < δ := mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hs_lt))
  have hδ_le1 : δ ≤ 1 := by
    dsimp [δ]; nlinarith [show (1 - s) ^ 2 ≤ 1 by nlinarith]
  set r₁ : ℝ := Real.sqrt (1 - δ / 2)
  have hr₁_lt : r₁ < 1 := by
    by_contra hge
    have h1 : (1 : ℝ) ^ 2 ≤ r₁ ^ 2 := pow_le_pow_left₀ zero_le_one (not_lt.mp hge) 2
    dsimp [r₁] at h1
    rw [Real.sq_sqrt (by linarith), one_pow] at h1
    linarith
  refine Filter.mem_comap.mpr ⟨Set.Ioo r₁ 1, Ioo_mem_nhdsLT hr₁_lt, fun z hz ↦ ?_⟩
  have hzb : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz.2
  have hsub : pseudoDisk z (1 / 4) ⊆ (Metric.closedBall (0 : ℂ) s)ᶜ := fun w hw hws ↦ by
    rw [mem_closedBall_zero_iff] at hws
    have hw_b : w ∈ Metric.ball (0 : ℂ) 1 := ((mem_pseudoDisk_iff z w _).mp hw).1
    have hzw : z ∈ pseudoDisk w (1 / 4) := (mem_pseudoDisk_comm hw_b hzb _).mp hw
    have hge := norm_sq_mem_pseudoDisk_le hw_b ⟨hs_pos.le, hs_lt⟩ ⟨by norm_num, by norm_num⟩
      hws hzw
    change δ ≤ 1 - ‖z‖ ^ 2 at hge
    have hz_sq : ‖z‖ ^ 2 ≤ 1 - δ / 2 := by linarith
    exact not_le.mpr hz.1 (Real.le_sqrt_of_sq_le hz_sq)
  have hle : (Complex.diskWeightMeasure ω⁻¹).real (pseudoDisk z (1 / 4)) ≤
      (Complex.diskWeightMeasure ω⁻¹).real (Metric.closedBall (0 : ℂ) s)ᶜ := by
    simpa only [Measure.real_def] using ENNReal.toReal_mono (measure_lt_top _ _).ne
      (measure_mono hsub)
  change dist ((Complex.diskWeightMeasure ω⁻¹).real (pseudoDisk z (1 / 4))) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact hle.trans_lt (by simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hN N le_rfl)

/-- **Theorem 3.3 (`\label{Comapctness1}`, `main.tex:885–892`)**:
for a positive finite Borel measure `ν` and `ω ∈ 𝒜_2`, the following are equivalent:
(1) `T_ν` extends to a compact linear operator on `L_h^2(ω)`;
(2) `ν` is a vanishing Carleson measure for `L_h^2(ω)`;
(3) `\lim_{|z| → 1^-} \widetilde{ν}(z) = 0`. -/
theorem compact_toeplitzMeasure_tfae (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    (ν : Measure ℂ) [IsFiniteMeasure ν] :
    List.TFAE
      [HasBoundedToeplitzMeasure ω ν ∧ IsCompactOperator (toeplitzMeasure ω ν),
       IsVanishingCarlesonMeasure ω ν,
       Filter.Tendsto (berezinMeasure ω ν)
         (Filter.comap (fun z : ℂ ↦ ‖z‖) (nhdsWithin 1 (Set.Iio 1))) (nhds 0)] := by
  tfae_have 2 → 1
  | hvan => by
      obtain ⟨r, hr, htend⟩ := (isVanishingCarlesonMeasure_iff ω ν).mp hvan
      -- First prove `IsCarlesonMeasureFor 2 ω ν`
      obtain ⟨S_nhd, hS_nhd, hS_le⟩ := Filter.mem_comap.mp
        (Metric.tendsto_nhds.mp htend 1 zero_lt_one)
      obtain ⟨s₀, hs₀_lt, hs₀_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hS_nhd
      set s_int : ℝ := max (1 / 2) s₀
      have hs_int : s_int ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) hs₀_lt⟩
      obtain ⟨c_int, hc_int, hlo_int⟩ :=
        diskWeightMeasure_pseudoDisk_ge_of_norm_le ω ⟨hs_int.1.le, hs_int.2⟩ hr
      set C_gl : ℝ := max 1 ((ν.real Set.univ + 1) / c_int)
      have hC_gl : 0 < C_gl := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hnu_gl : ∀ z ∈ Metric.ball (0 : ℂ) 1,
          ν (pseudoDisk z r) ≤ ENNReal.ofReal C_gl * Complex.diskWeightMeasure ω (pseudoDisk z r) :=
        fun z hz ↦ by
          have hw_pos : 0 < (Complex.diskWeightMeasure ω).real (pseudoDisk z r) :=
            ENNReal.toReal_pos (diskWeightMeasure_pseudoDisk_pos ω hz hr.1).ne'
              (diskWeightMeasure_pseudoDisk_lt_top ω z r).ne
          have hreal : ν.real (pseudoDisk z r) ≤
              C_gl * (Complex.diskWeightMeasure ω).real (pseudoDisk z r) := by
            by_cases hzs : ‖z‖ ≤ s_int
            · have h1 : ν.real (pseudoDisk z r) ≤ ν.real Set.univ + 1 := by
                have hm := ENNReal.toReal_mono (measure_lt_top ν _).ne
                  (measure_mono (subset_univ (pseudoDisk z r)))
                rw [← Measure.real_def, ← Measure.real_def] at hm; linarith
              calc ν.real (pseudoDisk z r) ≤ ((ν.real Set.univ + 1) / c_int) * c_int := by
                    rw [div_mul_cancel₀ _ hc_int.ne']; exact h1
                _ ≤ C_gl * (Complex.diskWeightMeasure ω).real (pseudoDisk z r) :=
                    mul_le_mul (le_max_right _ _) (hlo_int z hzs) hc_int.le hC_gl.le
            · push Not at hzs
              have hz_in : z ∈ (fun w : ℂ ↦ ‖w‖) ⁻¹' S_nhd :=
                hs₀_sub ⟨(le_max_right _ _).trans_lt hzs, mem_ball_zero_iff.mp hz⟩
              have hd : dist (ν.real (pseudoDisk z r) /
                  (Complex.diskWeightMeasure ω).real (pseudoDisk z r)) 0 < 1 := hS_le hz_in
              rw [Real.dist_eq, sub_zero,
                abs_of_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg)] at hd
              have h1 : ν.real (pseudoDisk z r) ≤
                  1 * (Complex.diskWeightMeasure ω).real (pseudoDisk z r) :=
                (div_le_iff₀ hw_pos).mp hd.le
              exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw_pos.le)
          rw [← ENNReal.ofReal_toReal (measure_lt_top ν _).ne,
            ← ENNReal.ofReal_toReal (diskWeightMeasure_pseudoDisk_lt_top ω z r).ne,
            ← ENNReal.ofReal_mul hC_gl.le]
          exact ENNReal.ofReal_le_ofReal hreal
      have hcarl : IsCarlesonMeasureFor 2 ω ν :=
        isCarlesonMeasureFor_of_pseudoDisk_le ω ν two_pos hr hC_gl hnu_gl
      refine ⟨(hasBoundedToeplitzMeasure_iff_isCarlesonMeasureFor ω ν).mpr hcarl, ?_⟩
      -- Norm-approximate `toeplitzMeasure ω ν` by compact interior truncations
      set s_seq : ℕ → ℝ := fun n ↦ 1 - ((n : ℝ) + 2)⁻¹
      have hs_oo : ∀ n, s_seq n ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦
        ⟨by dsimp [s_seq]; linarith [inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < (n : ℝ) + 2)],
         sub_lt_self 1 (inv_pos.mpr (by positivity))⟩
      obtain ⟨C_p2, hC_p2, hp2_bd⟩ := exists_integral_norm_rpow_le_of_pseudoDisk_le two_pos hr
      have htend_op : Filter.Tendsto
          (fun n : ℕ ↦ toeplitzMeasure ω (ν.restrict (Metric.closedBall (0 : ℂ) (s_seq n))))
          atTop (nhds (toeplitzMeasure ω ν)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        set η : ℝ := ε / (2 * (C_p2 * diskA2Const ω ^ 2))
        have hη : 0 < η := div_pos hε (mul_pos zero_lt_two
          (mul_pos hC_p2 (sq_pos_of_pos (diskA2Const_pos ω))))
        obtain ⟨U_nhd, hU_nhd, hU_le⟩ := Filter.mem_comap.mp
          (Metric.tendsto_nhds.mp htend η hη)
        obtain ⟨u₀, hu₀_lt, hu₀_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hU_nhd
        set u₁ : ℝ := max (1 / 2) u₀
        have hu₁ : u₁ ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) hu₀_lt⟩
        set δ₁ : ℝ := (1 - r ^ 2) * (1 - u₁) ^ 2
        have hδ₁ : 0 < δ₁ := mul_pos (by nlinarith [hr.1, hr.2])
          (sq_pos_of_pos (sub_pos.mpr hu₁.2))
        obtain ⟨N, hN_gt⟩ := exists_nat_gt (2 / δ₁)
        refine ⟨N, fun n hn ↦ ?_⟩
        set μ_in := ν.restrict (Metric.closedBall (0 : ℂ) (s_seq n))
        set μ_out := ν.restrict (Metric.closedBall (0 : ℂ) (s_seq n))ᶜ
        have hcarl_in : IsCarlesonMeasureFor 2 ω μ_in := by
          obtain ⟨C_c, hC_c, hbd_c⟩ := (isCarlesonMeasureFor_iff 2 ω ν).mp hcarl
          exact (isCarlesonMeasureFor_iff 2 ω μ_in).mpr ⟨C_c, hC_c, fun f ↦
            (lintegral_mono' (Measure.restrict_mono subset_rfl Measure.restrict_le_self)
              le_rfl).trans (hbd_c f)⟩
        have hμ_out_pd : ∀ z ∈ Metric.ball (0 : ℂ) 1,
            μ_out (pseudoDisk z r) ≤
              ENNReal.ofReal η * Complex.diskWeightMeasure ω (pseudoDisk z r) := fun z hz ↦ by
          by_cases hzu : ‖z‖ ≤ u₁
          · have hempty : pseudoDisk z r ∩ (Metric.closedBall (0 : ℂ) (s_seq n))ᶜ = ∅ := by
              ext w; simp only [mem_inter_iff, mem_compl_iff, mem_closedBall_zero_iff,
                mem_empty_iff_false, iff_false, not_and, not_not]
              intro hw
              have hge := norm_sq_mem_pseudoDisk_le hz ⟨hu₁.1.le, hu₁.2⟩ hr hzu hw
              change δ₁ ≤ 1 - ‖w‖ ^ 2 at hge
              have hsn_lt : ((n : ℝ) + 2)⁻¹ < δ₁ / 2 := by
                have h1 : ((N : ℝ) + 2)⁻¹ < δ₁ / 2 := by
                  rw [inv_lt_comm₀ (by positivity) (half_pos hδ₁), inv_div]
                  linarith
                exact (inv_anti₀ (by positivity)
                  (by exact_mod_cast Nat.add_le_add_right hn 2)).trans_lt h1
              have hsn_sq : 1 - s_seq n ^ 2 < δ₁ := by
                dsimp [s_seq]
                have h2 : 1 - (1 - ((n : ℝ) + 2)⁻¹) ^ 2 ≤ 2 * ((n : ℝ) + 2)⁻¹ := by
                  nlinarith [inv_nonneg.mpr (show (0 : ℝ) ≤ (n : ℝ) + 2 by positivity)]
                linarith
              have hw_sq : ‖w‖ ^ 2 ≤ s_seq n ^ 2 := by linarith
              exact (sq_le_sq₀ (norm_nonneg w) (hs_oo n).1.le).mp hw_sq
            rw [Measure.restrict_apply (measurableSet_pseudoDisk hz r), hempty, measure_empty]
            exact bot_le
          · push Not at hzu
            have hz_in : z ∈ (fun w : ℂ ↦ ‖w‖) ⁻¹' U_nhd :=
              hu₀_sub ⟨(le_max_right _ _).trans_lt hzu, mem_ball_zero_iff.mp hz⟩
            have hd : dist (ν.real (pseudoDisk z r) /
                (Complex.diskWeightMeasure ω).real (pseudoDisk z r)) 0 < η := hU_le hz_in
            rw [Real.dist_eq, sub_zero,
              abs_of_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg)] at hd
            have hw_pos : 0 < (Complex.diskWeightMeasure ω).real (pseudoDisk z r) :=
              ENNReal.toReal_pos (diskWeightMeasure_pseudoDisk_pos ω hz hr.1).ne'
                (diskWeightMeasure_pseudoDisk_lt_top ω z r).ne
            have hreal : ν.real (pseudoDisk z r) ≤
                η * (Complex.diskWeightMeasure ω).real (pseudoDisk z r) :=
              (div_le_iff₀ hw_pos).mp hd.le
            refine (Measure.restrict_apply_le _ (pseudoDisk z r)).trans ?_
            rw [← ENNReal.ofReal_toReal (measure_lt_top ν _).ne,
              ← ENNReal.ofReal_toReal (diskWeightMeasure_pseudoDisk_lt_top ω z r).ne,
              ← ENNReal.ofReal_mul hη.le]
            exact ENNReal.ofReal_le_ofReal hreal
        have hcarl_out : IsCarlesonMeasureFor 2 ω μ_out :=
          isCarlesonMeasureFor_of_pseudoDisk_le ω μ_out two_pos hr hη hμ_out_pd
        have hdiff_eq : toeplitzMeasure ω ν - toeplitzMeasure ω μ_in =
            toeplitzMeasure ω μ_out := by
          apply ContinuousLinearMap.ext; intro f; refine ext_inner_left ℂ fun g ↦ ?_
          change ⟪g, toeplitzMeasure ω ν f - toeplitzMeasure ω μ_in f⟫_ℂ =
            ⟪g, toeplitzMeasure ω μ_out f⟫_ℂ
          rw [inner_sub_right,
            inner_toeplitzMeasure ω hcarl g f, inner_toeplitzMeasure ω hcarl_in g f,
            inner_toeplitzMeasure ω hcarl_out g f]
          obtain ⟨_, _, hC_f⟩ := (isCarlesonMeasureFor_two_iff_norm_sq ω ν).mp hcarl
          have hmf : MemLp (f : ℂ → ℂ) 2 (ν.restrict (Metric.ball (0 : ℂ) 1)) :=
            (memLp_two_iff_integrable_sq_norm
              (f.continuousOn.aestronglyMeasurable isOpen_ball.measurableSet)).mpr (hC_f f).1
          have hmg : MemLp (g : ℂ → ℂ) 2 (ν.restrict (Metric.ball (0 : ℂ) 1)) :=
            (memLp_two_iff_integrable_sq_norm
              (g.continuousOn.aestronglyMeasurable isOpen_ball.measurableSet)).mpr (hC_f g).1
          have hint_gf : IntegrableOn (fun ζ ↦ star (g ζ) * f ζ) (Metric.ball (0 : ℂ) 1) ν :=
            hmg.star.integrable_mul hmf
          have hcb_m := isClosed_closedBall (x := (0 : ℂ)) (ε := s_seq n) |>.measurableSet
          rw [show (μ_in.restrict (Metric.ball (0 : ℂ) 1)) =
                (ν.restrict (Metric.ball (0 : ℂ) 1)).restrict
                  (Metric.closedBall (0 : ℂ) (s_seq n)) by
                dsimp [μ_in]; rw [Measure.restrict_comm hcb_m],
            show (μ_out.restrict (Metric.ball (0 : ℂ) 1)) =
                (ν.restrict (Metric.ball (0 : ℂ) 1)).restrict
                  (Metric.closedBall (0 : ℂ) (s_seq n))ᶜ by
                dsimp [μ_out]; rw [Measure.restrict_comm hcb_m.compl],
            ← integral_add_compl hcb_m hint_gf]
          ring
        rw [dist_comm, dist_eq_norm, hdiff_eq]
        have hop_le : ‖toeplitzMeasure ω μ_out‖ ≤ ε / 2 := by
          refine (toeplitzMeasure ω μ_out).opNorm_le_bound (half_pos hε).le fun f ↦ ?_
          set v := toeplitzMeasure ω μ_out f
          by_cases hv0 : ‖v‖ = 0
          · rw [hv0]; exact mul_nonneg (half_pos hε).le (norm_nonneg f)
          · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
            have hv_sq : ‖v‖ ^ 2 = ‖⟪v, toeplitzMeasure ω μ_out f⟫_ℂ‖ := by
              change ‖v‖ ^ 2 = ‖⟪v, v⟫_ℂ‖
              rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
                abs_of_nonneg (norm_nonneg v)]
            obtain ⟨hmf_i, _, hbd_f⟩ := hp2_bd ω μ_out hη hμ_out_pd f
            obtain ⟨hmv_i, _, hbd_v⟩ := hp2_bd ω μ_out hη hμ_out_pd v
            simp only [Real.rpow_two,
              ← Complex.DiskMeasureHarmonicBergmanSpace.norm_sq_eq_integral]
              at hmf_i hbd_f hmv_i hbd_v
            have hmf_lp : MemLp (f : ℂ → ℂ) (ENNReal.ofReal 2)
                (μ_out.restrict (Metric.ball (0 : ℂ) 1)) := by
              rw [ENNReal.ofReal_ofNat]
              exact (memLp_two_iff_integrable_sq_norm
                (f.continuousOn.aestronglyMeasurable isOpen_ball.measurableSet)).mpr hmf_i
            have hmv_lp : MemLp (v : ℂ → ℂ) (ENNReal.ofReal 2)
                (μ_out.restrict (Metric.ball (0 : ℂ) 1)) := by
              rw [ENNReal.ofReal_ofNat]
              exact (memLp_two_iff_integrable_sq_norm
                (v.continuousOn.aestronglyMeasurable isOpen_ball.measurableSet)).mpr hmv_i
            have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hmv_lp hmf_lp
            simp only [Real.rpow_two] at hcs
            set K_out : ℝ := C_p2 * diskA2Const ω ^ 2 * η
            have hK_out : K_out = ε / 2 := by
              dsimp [K_out, η]
              field_simp [hC_p2.ne', (diskA2Const_pos ω).ne']
            have hK_nn : 0 ≤ K_out := hK_out ▸ (half_pos hε).le
            have hr_f : (∫ z in Metric.ball (0 : ℂ) 1, ‖f z‖ ^ 2 ∂μ_out) ^ (1 / 2 : ℝ) ≤
                K_out ^ (1 / 2 : ℝ) * ‖f‖ := by
              calc (∫ z in Metric.ball (0 : ℂ) 1, ‖f z‖ ^ 2 ∂μ_out) ^ (1 / 2 : ℝ)
                  ≤ (K_out * ‖f‖ ^ 2) ^ (1 / 2 : ℝ) :=
                    Real.rpow_le_rpow (setIntegral_nonneg isOpen_ball.measurableSet
                      fun _ _ ↦ sq_nonneg _) hbd_f (by positivity)
                _ = K_out ^ (1 / 2 : ℝ) * ‖f‖ := by
                    rw [Real.mul_rpow hK_nn (sq_nonneg _), ← Real.rpow_natCast ‖f‖ 2,
                      ← Real.rpow_mul (norm_nonneg _)]; norm_num
            have hr_v : (∫ z in Metric.ball (0 : ℂ) 1, ‖v z‖ ^ 2 ∂μ_out) ^ (1 / 2 : ℝ) ≤
                K_out ^ (1 / 2 : ℝ) * ‖v‖ := by
              calc (∫ z in Metric.ball (0 : ℂ) 1, ‖v z‖ ^ 2 ∂μ_out) ^ (1 / 2 : ℝ)
                  ≤ (K_out * ‖v‖ ^ 2) ^ (1 / 2 : ℝ) :=
                    Real.rpow_le_rpow (setIntegral_nonneg isOpen_ball.measurableSet
                      fun _ _ ↦ sq_nonneg _) hbd_v (by positivity)
                _ = K_out ^ (1 / 2 : ℝ) * ‖v‖ := by
                    rw [Real.mul_rpow hK_nn (sq_nonneg _), ← Real.rpow_natCast ‖v‖ 2,
                      ← Real.rpow_mul (norm_nonneg _)]; norm_num
            have hmul_v : ‖v‖ * ‖v‖ ≤ ‖v‖ * ((ε / 2) * ‖f‖) := by
              calc ‖v‖ * ‖v‖ = ‖v‖ ^ 2 := (sq ‖v‖).symm
                _ = ‖∫ ζ in Metric.ball (0 : ℂ) 1, star (v ζ) * f ζ ∂μ_out‖ := by
                    rw [hv_sq, inner_toeplitzMeasure ω hcarl_out v f]
                _ ≤ ∫ ζ in Metric.ball (0 : ℂ) 1, ‖v ζ‖ * ‖f ζ‖ ∂μ_out :=
                    (norm_integral_le_integral_norm _).trans_eq
                      (by simp_rw [norm_mul, norm_star])
                _ ≤ (K_out ^ (1 / 2 : ℝ) * ‖v‖) * (K_out ^ (1 / 2 : ℝ) * ‖f‖) :=
                    hcs.trans (mul_le_mul hr_v hr_f
                      (Real.rpow_nonneg (setIntegral_nonneg isOpen_ball.measurableSet
                        fun _ _ ↦ sq_nonneg _) _)
                      (mul_nonneg (Real.rpow_nonneg hK_nn _) (norm_nonneg v)))
                _ = ‖v‖ * ((K_out ^ (1 / 2 : ℝ) * K_out ^ (1 / 2 : ℝ)) * ‖f‖) := by ring
                _ = ‖v‖ * ((ε / 2) * ‖f‖) := by
                    have hK_pos : 0 < K_out := hK_out ▸ half_pos hε
                    rw [← Real.rpow_add hK_pos,
                      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one, hK_out]
            exact le_of_mul_le_mul_left hmul_v hv_pos
        exact hop_le.trans_lt (half_lt_self hε)
      exact isCompactOperator_of_tendsto htend_op
        (Eventually.of_forall fun n ↦
          isCompactOperator_toeplitzMeasure_restrict_closedBall ω ν (hs_oo n))
  tfae_have 1 → 3
  | ⟨hbdd, hcomp⟩ => by
      have hcarl := (hasBoundedToeplitzMeasure_iff_isCarlesonMeasureFor ω ν).mp hbdd
      set l := Filter.comap (fun z : ℂ ↦ ‖z‖) (nhdsWithin 1 (Set.Iio 1))
      set k : ℂ → Complex.DiskMeasureHarmonicBergmanSpace 2 ω :=
        fun z ↦ (‖unweightedKernelElem ω z‖⁻¹ : ℝ) • unweightedKernelElem ω z
      have hk_norm : ∀ z, ‖k z‖ ≤ 1 := fun z ↦ by
        dsimp [k]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        by_cases h0 : ‖unweightedKernelElem ω z‖ = 0
        · simp [h0]
        · rw [inv_mul_cancel₀ h0]
      -- Step 1: `‖unweightedKernelElem ω z‖⁻¹ → 0` along `l`
      have hinv_norm_zero : Filter.Tendsto (fun z : ℂ ↦ ‖unweightedKernelElem ω z‖⁻¹)
          l (nhds 0) := by
        have hwinv := tendsto_pseudoDisk_inv_weight_zero ω
        have hle : ∀ᶠ z in l, ‖unweightedKernelElem ω z‖⁻¹ ≤
            128 * ((Complex.diskWeightMeasure ω⁻¹).real (pseudoDisk z (1 / 4))) ^ (1 / 2 : ℝ) := by
          filter_upwards [Filter.mem_comap.mpr ⟨Set.Ioo (0 : ℝ) 1, Ioo_mem_nhdsLT zero_lt_one,
            fun _ h ↦ h⟩] with z hz
          have hzb : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz.2
          obtain ⟨_, _, hR_bd⟩ := unweightedKernelElem_norm_sq_bounds ω ⟨by norm_num, le_rfl⟩
          have hlo := (hR_bd z hzb).1
          have harea_ge : (1 / 16 : ℝ) * (1 - ‖z‖) ^ 2 ≤
              Complex.diskAreaMeasure.real (pseudoDisk z (1 / 4)) := by
            rw [Measure.real_def,
              diskAreaMeasure_pseudoDisk_explicit hzb (by norm_num) (by norm_num),
              ENNReal.toReal_ofReal (sq_nonneg _)]
            have hden_pos : 0 < 1 - (1 / 4 : ℝ) ^ 2 * ‖z‖ ^ 2 := by
              nlinarith [norm_nonneg z, hz.2]
            have hden_le : 1 - (1 / 4 : ℝ) ^ 2 * ‖z‖ ^ 2 ≤ 1 := by
              nlinarith [sq_nonneg ‖z‖]
            have h1 : (1 / 4 : ℝ) * (1 - ‖z‖) ≤
                (1 - ‖z‖ ^ 2) / (1 - (1 / 4 : ℝ) ^ 2 * ‖z‖ ^ 2) * (1 / 4) := by
              have h12 : 1 - ‖z‖ ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, hz.2]
              have hinv : (1 : ℝ) ≤ (1 - (1 / 4 : ℝ) ^ 2 * ‖z‖ ^ 2)⁻¹ :=
                one_le_inv₀ hden_pos |>.mpr hden_le
              calc (1 / 4 : ℝ) * (1 - ‖z‖) ≤ (1 - ‖z‖ ^ 2) * 1 * (1 / 4) := by linarith
                _ ≤ (1 - ‖z‖ ^ 2) * (1 - (1 / 4 : ℝ) ^ 2 * ‖z‖ ^ 2)⁻¹ * (1 / 4) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hinv (by linarith [hz.2])) (by norm_num)
                _ = (1 - ‖z‖ ^ 2) / (1 - (1 / 4 : ℝ) ^ 2 * ‖z‖ ^ 2) * (1 / 4) := by ring
            exact (by ring_nf : (1 / 16 : ℝ) * (1 - ‖z‖) ^ 2 = ((1 / 4 : ℝ) * (1 - ‖z‖)) ^ 2) ▸
              pow_le_pow_left₀ (mul_nonneg (by norm_num) (sub_nonneg.mpr hz.2.le)) h1 2
          have hcs_enn := diskAreaMeasure_sq_le_diskWeightMeasure_mul_inv ω
            IsDiskA2Weight.measurable IsDiskA2Weight.ae_pos IsDiskA2Weight.ae_lt_top
            (measurableSet_pseudoDisk hzb (1 / 4))
          have hcs : ((1 / 16 : ℝ) * (1 - ‖z‖) ^ 2) ^ 2 ≤
              (Complex.diskWeightMeasure ω).real (pseudoDisk z (1 / 4)) *
                (Complex.diskWeightMeasure ω⁻¹).real (pseudoDisk z (1 / 4)) := by
            have : IsDiskA2Weight ω⁻¹ := IsDiskA2Weight.inv ω
            have h := ENNReal.toReal_mono (ENNReal.mul_ne_top
              (diskWeightMeasure_pseudoDisk_lt_top ω z (1 / 4)).ne
              (diskWeightMeasure_pseudoDisk_lt_top ω⁻¹ z (1 / 4)).ne) hcs_enn
            rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ← Measure.real_def, ← Measure.real_def] at h
            exact (pow_le_pow_left₀ (by positivity) harea_ge 2).trans h
          have : IsDiskA2Weight ω⁻¹ := IsDiskA2Weight.inv ω
          have hwinv_pos : 0 < (Complex.diskWeightMeasure ω⁻¹).real (pseudoDisk z (1 / 4)) :=
            ENNReal.toReal_pos (diskWeightMeasure_pseudoDisk_pos ω⁻¹ hzb (by norm_num)).ne'
              (diskWeightMeasure_pseudoDisk_lt_top ω⁻¹ z (1 / 4)).ne
          have hR_sq_lo : (4096 * (Complex.diskWeightMeasure ω⁻¹).real (pseudoDisk z (1 / 4)))⁻¹ ≤
              ‖unweightedKernelElem ω z‖ ^ 2 := by
            have hw_ge : ((1 / 16 : ℝ) * (1 - ‖z‖) ^ 2) ^ 2 /
                (Complex.diskWeightMeasure ω⁻¹).real (pseudoDisk z (1 / 4)) ≤
                (Complex.diskWeightMeasure ω).real (pseudoDisk z (1 / 4)) :=
              (div_le_iff₀ hwinv_pos).mpr hcs
            have hdiv := div_le_div_of_nonneg_right hw_ge
              (show (0 : ℝ) ≤ 16 * (1 - ‖z‖) ^ 4 by positivity)
            refine le_trans ?_ (hdiv.trans hlo)
            have h1mz : 1 - ‖z‖ ≠ 0 := (sub_pos.mpr hz.2).ne'
            field_simp [hwinv_pos.ne', h1mz]; norm_num
          have hsq : (‖unweightedKernelElem ω z‖⁻¹) ^ 2 ≤
              (128 * ((Complex.diskWeightMeasure ω⁻¹).real (pseudoDisk z (1 / 4))) ^
                (1 / 2 : ℝ)) ^ 2 := by
            rw [inv_pow, mul_pow, ← Real.rpow_natCast (_ ^ _) 2,
              ← Real.rpow_mul hwinv_pos.le, show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num,
              Real.rpow_one]
            exact (inv_anti₀ (by positivity) hR_sq_lo).trans
              (by rw [inv_inv]; nlinarith [hwinv_pos.le])
          exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
        have hrhs : Filter.Tendsto (fun z : ℂ ↦
            128 * ((Complex.diskWeightMeasure ω⁻¹).real (pseudoDisk z (1 / 4))) ^ (1 / 2 : ℝ))
            l (nhds 0) := by
          have h0 : (128 : ℝ) * (0 : ℝ) ^ (1 / 2 : ℝ) = 0 := by norm_num
          have hc_half := Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)
          exact h0 ▸ (hc_half.continuousAt.tendsto.comp
            hwinv).const_mul 128
        exact squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) hle hrhs
      -- Step 2: `k z → 0` weakly in `L_h^2(ω)`
      have hweak : ∀ y : Complex.DiskMeasureHarmonicBergmanSpace 2 ω,
          Filter.Tendsto (fun z ↦ ⟪y, k z⟫_ℂ) l (nhds 0) := by
        set S := Submodule.span ℂ
          (Complex.DiskMeasureHarmonicBergmanSpace.reproducingKernel ω '' Metric.ball (0 : ℂ) 1)
        have hS_zero : ∀ y ∈ S, Filter.Tendsto (fun z ↦ ⟪y, k z⟫_ℂ) l (nhds 0) := by
          intro y hy
          refine Submodule.span_induction (p := fun y _ ↦
            Filter.Tendsto (fun z ↦ ⟪y, k z⟫_ℂ) l (nhds 0)) ?_ ?_ ?_ ?_ hy
          · rintro _ ⟨ζ, hζ, rfl⟩
            have hle : ∀ᶠ z in l,
                ‖⟪Complex.DiskMeasureHarmonicBergmanSpace.reproducingKernel ω ζ, k z⟫_ℂ‖ ≤
                  (2 * (1 - ‖ζ‖)⁻¹ ^ 2 + 1) * ‖unweightedKernelElem ω z‖⁻¹ := by
              filter_upwards [Filter.mem_comap.mpr ⟨Set.Ioo (0 : ℝ) 1, Ioo_mem_nhdsLT zero_lt_one,
                fun _ h ↦ h⟩] with z hz
              have hzb : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz.2
              rw [Complex.DiskMeasureHarmonicBergmanSpace.inner_reproducingKernel_left hζ (k z)]
              dsimp [k]
              rw [Complex.DiskMeasureHarmonicBergmanSpace.real_smul_apply,
                unweightedKernelElem_apply_of_mem ω hzb hζ, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (by positivity), mul_comm,
                Complex.harmonicBergmanKernel_symm z ζ]
              exact mul_le_mul_of_nonneg_right
                (Complex.norm_harmonicBergmanKernel_le hζ hzb) (by positivity)
            exact tendsto_zero_iff_norm_tendsto_zero.mpr <|
              squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hle
                (by
                  have ht := hinv_norm_zero.const_mul (2 * (1 - ‖ζ‖)⁻¹ ^ 2 + 1)
                  rwa [mul_zero] at ht)
          · simpa only [inner_zero_left] using tendsto_const_nhds
          · intro u v _ _ hu hv
            simpa only [inner_add_left, add_zero] using hu.add hv
          · intro c u _ hu
            simpa only [inner_smul_left, mul_zero] using hu.const_mul (starRingEnd ℂ c)
        intro y
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨y₀, hy₀_dist, hy₀S⟩ := Metric.dense_iff.mp
          (Complex.DiskMeasureHarmonicBergmanSpace.dense_span_reproducingKernel ω) y (ε / 2)
          (half_pos hε)
        rw [mem_ball, dist_comm, dist_eq_norm] at hy₀_dist
        filter_upwards [Metric.tendsto_nhds.mp (hS_zero y₀ hy₀S) (ε / 2) (half_pos hε)] with z hz
        rw [dist_zero_right] at hz ⊢
        calc ‖⟪y, k z⟫_ℂ‖ = ‖⟪y - y₀, k z⟫_ℂ + ⟪y₀, k z⟫_ℂ‖ := by
              rw [← inner_add_left, sub_add_cancel]
          _ ≤ ‖⟪y - y₀, k z⟫_ℂ‖ + ‖⟪y₀, k z⟫_ℂ‖ := norm_add_le _ _
          _ ≤ ‖y - y₀‖ * ‖k z‖ + ‖⟪y₀, k z⟫_ℂ‖ := by gcongr; exact norm_inner_le_norm _ _
          _ < ε / 2 + ε / 2 := by
              linarith [mul_le_mul_of_nonneg_left (hk_norm z) (norm_nonneg (y - y₀))]
          _ = ε := add_halves ε
      -- Step 3: Schmidt series of `toeplitzMeasure ω ν` yields `‖T (k z)‖ → 0`
      set T := toeplitzMeasure ω ν
      obtain ⟨ι, e, f_vec, σ, _, _, _, _, _, hSchmidt, _⟩ :=
        hcomp.exists_orthonormal_hasSum_rankOne
      have hTk_zero : Filter.Tendsto (fun z ↦ ‖T (k z)‖) l (nhds 0) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨s, hs⟩ := (Metric.tendsto_nhds.mp hSchmidt (ε / 2) (half_pos hε)).exists
        set R_fin := ∑ i ∈ s, (σ i : ℂ) • rankOne ℂ (f_vec i) (e i)
        have hTR : ‖T - R_fin‖ < ε / 2 := by
          dsimp only [R_fin]
          rwa [dist_eq_norm, norm_sub_rev] at hs
        have hR_tend : Filter.Tendsto (fun z ↦ ‖R_fin (k z)‖) l (nhds 0) := by
          have hfin_sum : ∀ z, R_fin (k z) =
              ∑ i ∈ s, ((σ i : ℂ) * ⟪e i, k z⟫_ℂ) • f_vec i := fun z ↦ by
            simp only [R_fin, FunLike.coe_sum, Finset.sum_apply,
              smul_apply, rankOne_apply, smul_smul]
          have h0_sum : Filter.Tendsto
              (fun z ↦ ∑ i ∈ s, ((σ i : ℂ) * ⟪e i, k z⟫_ℂ) • f_vec i) l (nhds 0) := by
            clear hTR hs R_fin hfin_sum
            induction s using Finset.cons_induction with
            | empty => simpa using tendsto_const_nhds
            | cons a t hat ih =>
              simp_rw [Finset.sum_cons]
              simpa only [add_zero, mul_zero, zero_smul] using
                (((hweak (e a)).const_mul (σ a : ℂ)).smul_const (f_vec a)).add ih
          simpa only [← hfin_sum, norm_zero] using h0_sum.norm
        filter_upwards [Metric.tendsto_nhds.mp hR_tend (ε / 2) (half_pos hε)] with z hz
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hz ⊢
        calc ‖T (k z)‖ = ‖(T - R_fin) (k z) + R_fin (k z)‖ := by simp
          _ ≤ ‖(T - R_fin) (k z)‖ + ‖R_fin (k z)‖ := norm_add_le _ _
          _ ≤ ‖T - R_fin‖ * ‖k z‖ + ‖R_fin (k z)‖ := by
              gcongr; exact (T - R_fin).le_opNorm (k z)
          _ < ε / 2 + ε / 2 := by
              linarith [mul_le_mul_of_nonneg_left (hk_norm z) (norm_nonneg (T - R_fin))]
          _ = ε := add_halves ε
      -- Step 4: `berezinMeasure ω ν z ≤ ‖T (k z)‖` for `z ∈ 𝔻`
      have hber_le : ∀ᶠ z in l, berezinMeasure ω ν z ≤ ‖T (k z)‖ := by
        filter_upwards [Filter.mem_comap.mpr ⟨Set.Ioo (0 : ℝ) 1, Ioo_mem_nhdsLT zero_lt_one,
          fun _ h ↦ h⟩] with z hz
        have hzb : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz.2
        have hber_eq : berezinMeasure ω ν z = RCLike.re ⟪k z, T (k z)⟫_ℂ := by
          rw [re_inner_toeplitzMeasure_self ω hcarl (k z), berezinMeasure_apply_of_mem ω ν hzb,
            div_eq_mul_inv, mul_comm]
          have hcongr : ∫ ζ in Metric.ball (0 : ℂ) 1, ‖k z ζ‖ ^ 2 ∂ν =
              (‖unweightedKernelElem ω z‖ ^ 2)⁻¹ *
                ∫ ζ in Metric.ball (0 : ℂ) 1, ‖Complex.harmonicBergmanKernel z ζ‖ ^ 2 ∂ν := by
            rw [← integral_const_mul]
            refine setIntegral_congr_fun isOpen_ball.measurableSet fun ζ hζ ↦ ?_
            dsimp [k]
            rw [Complex.DiskMeasureHarmonicBergmanSpace.real_smul_apply,
              unweightedKernelElem_apply_of_mem ω hzb hζ, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (by positivity), mul_pow, inv_pow]
          exact hcongr.symm
        rw [hber_eq]
        calc RCLike.re ⟪k z, T (k z)⟫_ℂ ≤ ‖⟪k z, T (k z)⟫_ℂ‖ := RCLike.re_le_norm _
          _ ≤ ‖k z‖ * ‖T (k z)‖ := norm_inner_le_norm _ _
          _ ≤ 1 * ‖T (k z)‖ := mul_le_mul_of_nonneg_right (hk_norm z) (norm_nonneg _)
          _ = ‖T (k z)‖ := one_mul _
      exact squeeze_zero' (Eventually.of_forall fun z ↦ berezinMeasure_nonneg ω ν z)
        hber_le hTk_zero
  tfae_have 3 → 2
  | hber_zero => by
      obtain ⟨C₀, hC₀, hpd⟩ := berezinMeasure_ge_pseudoDisk_quarter ω ν
      rw [isVanishingCarlesonMeasure_iff]
      refine ⟨1 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
      set l := Filter.comap (fun z : ℂ ↦ ‖z‖) (nhdsWithin 1 (Set.Iio 1))
      have hle : ∀ᶠ z in l, ν.real (pseudoDisk z (1 / 4)) /
          (Complex.diskWeightMeasure ω).real (pseudoDisk z (1 / 4)) ≤
          C₀ * berezinMeasure ω ν z := by
        filter_upwards [Filter.mem_comap.mpr ⟨Set.Ioo (0 : ℝ) 1, Ioo_mem_nhdsLT zero_lt_one,
          fun _ h ↦ h⟩] with z hz
        exact hpd z (mem_ball_zero_iff.mpr hz.2)
      exact squeeze_zero'
        (Eventually.of_forall fun _ ↦ div_nonneg measureReal_nonneg measureReal_nonneg)
        hle (by have ht := hber_zero.const_mul C₀; rwa [mul_zero] at ht)
  tfae_finish

end Papers.arxiv_1603_06085
