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

public import Papers.arxiv_1603_06085.Operators

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Duality, Two-Disk Doubling, Kernel Estimates, and Gradient Bounds (`arXiv:1603.06085v1`)

Formalizes the Section 2 geometric and duality results from Zipeng Wang and Xianfeng Zhao,
*Toeplitz operators on weighted harmonic Bergman spaces* (`arXiv:1603.06085v1`), under standard
Lean axioms:
* Remark 1 (`evalCLM_bounded_of_isDiskA2Weight`, `norm_evalCLM_le_of_isDiskA2Weight`);
* Lemma 2.2 (`diskDualEquiv`, `diskDualEquiv_apply`);
* Lemma 2.3 (`twoDisks_lemma_false_eight` counterexample, repaired
  `diskWeightMeasure_pseudoDisk_le_of_mem`, and general
  `exists_const_diskWeightMeasure_pseudoDisk_le_of_mem`);
* Remark below Theorem 2.4 (`unweightedKernel_lower_half_false` counterexample and repaired
  `unweightedKernel_norm_bounds`);
* Lemma 2.8 (`norm_sub_eval_zero_le_pseudoDisk`, `norm_sub_sq_le_pseudoDisk_weight`).
-/

public section

namespace Papers.arxiv_1603_06085

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

/-! ### 1. Remark 1: Point-Evaluation Bounds in `L_h^2(ω)` -/

private lemma ofReal_sq_rpow_half {x : ℝ} (hx : 0 ≤ x) :
    (ENNReal.ofReal (x ^ 2)) ^ (1 / 2 : ℝ) = ENNReal.ofReal x := by
  rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg x) (by norm_num), ← Real.rpow_natCast x 2,
    Nat.cast_ofNat, ← Real.rpow_mul hx, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]

private lemma diskAreaMeasure_ac_diskWeightMeasure (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] :
    Complex.diskAreaMeasure ≪ Complex.diskWeightMeasure ω :=
  Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ by
    rw [Complex.diskWeightMeasure_def, withDensity_apply _ hs] at h0
    have hae0 := (lintegral_eq_zero_iff'
      (IsDiskA2Weight.measurable.aemeasurable.mono_measure Measure.restrict_le_self)).mp h0
    have hfalse : ∀ᵐ _ ∂Complex.diskAreaMeasure.restrict s, False := by
      filter_upwards [ae_mono Measure.restrict_le_self (IsDiskA2Weight.ae_pos (ω := ω)),
        hae0] with w hw0 h0'
      simp [h0'] at hw0
    simpa using ae_iff.mp hfalse

private lemma diskBall_complement_radius_mul_inv_le (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (Complex.diskWeightMeasure ω).real (diskBall z (1 - ‖z‖)) *
        (Complex.diskWeightMeasure ω⁻¹).real (diskBall z (1 - ‖z‖)) ≤
      diskA2Const ω * (Complex.diskAreaMeasure.real (diskBall z (1 - ‖z‖))) ^ 2 := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  by_cases hz0 : z = 0
  · subst hz0; simp only [norm_zero, sub_zero]
    have hdb : diskBall 0 1 = Metric.ball (0 : ℂ) 1 := by rw [diskBall_def, inter_self]
    have harea : Complex.diskAreaMeasure.real (diskBall 0 1) = 1 := by
      rw [hdb, Measure.real_def, diskAreaMeasure_ball_of_subset zero_le_one Subset.rfl,
        one_pow, ENNReal.toReal_ofReal zero_le_one]
    rw [harea, one_pow, mul_one, hdb]
    have h := ENNReal.toReal_mono (IsDiskA2Weight.diskA2Char_lt_top (ω := ω)).ne
      (diskWeightMeasure_unitDisc_mul_inv_le_diskA2Char ω)
    rw [ENNReal.toReal_mul] at h
    simpa only [Measure.real_def, diskA2Const_def] using h
  · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    exact diskWeightMeasure_real_mul_inv_le_diskA2Const ω hz ⟨sub_pos.mpr hz1, sub_lt_self 1 hpos⟩

private lemma setIntegral_norm_sq_le_weighted_mul_inv (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {E : Set ℂ} (hE : MeasurableSet E) {f : ℂ → ℂ}
    (hf : MemLp f 2 (Complex.diskWeightMeasure ω)) :
    IntegrableOn (fun w ↦ ‖f w‖) E Complex.diskAreaMeasure ∧
      (∫ w in E, ‖f w‖ ∂Complex.diskAreaMeasure) ^ 2 ≤
        (∫ w in E, ‖f w‖ ^ 2 ∂Complex.diskWeightMeasure ω) *
          (Complex.diskWeightMeasure ω⁻¹).real E := by
  set F₁ : ℂ → ℝ≥0∞ := fun w ↦ ‖f w‖ₑ * (ω w) ^ (1 / 2 : ℝ)
  set F₂ : ℂ → ℝ≥0∞ := fun w ↦ (ω w)⁻¹ ^ (1 / 2 : ℝ)
  have hf_meas_dA : AEStronglyMeasurable f Complex.diskAreaMeasure :=
    hf.aestronglyMeasurable.mono_ac (diskAreaMeasure_ac_diskWeightMeasure ω)
  have hae : (fun w ↦ ‖f w‖ₑ) =ᵐ[Complex.diskAreaMeasure.restrict E] F₁ * F₂ := by
    filter_upwards [ae_restrict_of_ae (IsDiskA2Weight.ae_pos (ω := ω)),
      ae_restrict_of_ae (IsDiskA2Weight.ae_lt_top (ω := ω))] with w hp ht
    simp only [F₁, F₂, Pi.mul_apply, mul_assoc]
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_inv_cancel hp.ne' ht.ne, ENNReal.one_rpow, mul_one]
  have hF₁_m : AEMeasurable F₁ (Complex.diskAreaMeasure.restrict E) :=
    (hf_meas_dA.mono_measure Measure.restrict_le_self).eNorm.mul
      (IsDiskA2Weight.measurable.aemeasurable.pow_const _)
  have hF₂_m : AEMeasurable F₂ (Complex.diskAreaMeasure.restrict E) :=
    (IsDiskA2Weight.measurable.inv.aemeasurable.pow_const _).mono_measure Measure.restrict_le_self
  have hcs := (lintegral_congr_ae hae).trans_le (ENNReal.lintegral_mul_le_Lp_mul_Lq
    (Complex.diskAreaMeasure.restrict E) Real.HolderConjugate.two_two hF₁_m hF₂_m)
  have hsq1 : ∫⁻ w in E, F₁ w ^ (2 : ℝ) ∂Complex.diskAreaMeasure =
      ∫⁻ w in E, ‖f w‖ₑ ^ (2 : ℝ) ∂Complex.diskWeightMeasure ω := by
    rw [Complex.diskWeightMeasure_def, MeasureTheory.restrict_withDensity hE,
      lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _
        (IsDiskA2Weight.measurable.aemeasurable.mono_measure Measure.restrict_le_self)
        (ae_restrict_of_ae (IsDiskA2Weight.ae_lt_top (ω := ω)))]
    refine lintegral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    simp only [F₁, Pi.mul_apply, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, mul_comm]
  have hsq2 : ∫⁻ w in E, F₂ w ^ (2 : ℝ) ∂Complex.diskAreaMeasure =
      Complex.diskWeightMeasure ω⁻¹ E := by
    rw [diskWeightMeasure_apply_eq_setLIntegral _ hE]
    refine lintegral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    simp only [F₂, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
      Pi.inv_apply]
  rw [hsq1, hsq2] at hcs
  have hfin1 : ∫⁻ w in E, ‖f w‖ₑ ^ (2 : ℝ) ∂Complex.diskWeightMeasure ω < ∞ := by
    refine (setLIntegral_le_lintegral _ _).trans_lt ?_
    have hlt := hf.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      hf.aestronglyMeasurable, ENNReal.toReal_ofNat] at hlt
    by_contra htop; push Not at htop
    rw [top_le_iff.mp htop, ENNReal.top_rpow_of_pos (by positivity)] at hlt
    exact lt_irrefl _ hlt
  have : IsFiniteMeasure (Complex.diskWeightMeasure ω⁻¹) :=
    isFiniteMeasure_diskWeightMeasure_inv ω
  have hfin2 : Complex.diskWeightMeasure ω⁻¹ E < ∞ := measure_lt_top _ _
  have hlt_top : ∫⁻ w in E, ‖f w‖ₑ ∂Complex.diskAreaMeasure < ∞ :=
    hcs.trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin1.ne)
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin2.ne))
  have hint : IntegrableOn (fun w ↦ ‖f w‖) E Complex.diskAreaMeasure :=
    ⟨(hf_meas_dA.mono_measure Measure.restrict_le_self).norm, by
      rw [hasFiniteIntegral_iff_eNorm]; simpa only [eNorm_norm] using hlt_top⟩
  refine ⟨hint, ?_⟩
  have hpow := ENNReal.rpow_le_rpow hcs zero_le_two
  rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at hpow
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top hfin1.ne hfin2.ne) hpow
  have hlhs_eq : ((∫⁻ w in E, ‖f w‖ₑ ∂Complex.diskAreaMeasure) ^ (2 : ℝ)).toReal =
      (∫ w in E, ‖f w‖ ∂Complex.diskAreaMeasure) ^ 2 := by
    rw [← ENNReal.toReal_rpow, Real.rpow_two,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hf_meas_dA.mono_measure Measure.restrict_le_self).norm]
    congr 2; refine lintegral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    exact (ofReal_norm (f w)).symm
  have hrhs1 : (∫⁻ w in E, ‖f w‖ₑ ^ (2 : ℝ) ∂Complex.diskWeightMeasure ω).toReal =
      ∫ w in E, ‖f w‖ ^ 2 ∂Complex.diskWeightMeasure ω := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((hf.aestronglyMeasurable.mono_measure Measure.restrict_le_self).norm.pow 2)]
    congr 1; refine lintegral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    dsimp only; rw [ENNReal.rpow_two, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  rwa [hlhs_eq, ENNReal.toReal_mul, hrhs1, ← Measure.real_def] at hreal

/-- **Remark 1 (`main.tex:199`)**: Point evaluations on `L_h^2(ω)` for `ω ∈ 𝒜_2` satisfy the
explicit bound `‖f z‖ ≤ √[ω]_{𝒜_2} |B(z, 1 - ‖z‖)|_ω^{-1/2} ‖f‖`. -/
theorem evalCLM_bounded_of_isDiskA2Weight (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω) :
    ‖f z‖ ≤ Real.sqrt (diskA2Const ω) *
      ((Complex.diskWeightMeasure ω).real (diskBall z (1 - ‖z‖))) ^ (-(1 / 2 : ℝ)) * ‖f‖ := by
  set r : ℝ := 1 - ‖z‖
  have hr_pos : 0 < r := sub_pos.mpr (mem_ball_zero_iff.mp hz)
  have hsub : Metric.ball z r ⊆ Metric.ball (0 : ℂ) 1 := fun w hw ↦ by
    rw [mem_ball_zero_iff]
    have htri := norm_add_le (w - z) z; rw [sub_add_cancel] at htri
    linarith [mem_ball_iff_norm.mp hw]
  obtain ⟨hint_norm, hcs⟩ :=
    setIntegral_norm_sq_le_weighted_mul_inv ω (measurableSet_diskBall z r) f.memLp_two
  have hint_one : IntegrableOn (fun w ↦ ‖f w‖ ^ (1 : ℝ)) (diskBall z r) Complex.diskAreaMeasure :=
    by simpa only [Real.rpow_one] using hint_norm
  have hsubmean := harmonic_submean_ball_of_one_le (p := 1) le_rfl f.harmonicOnNhd hr_pos hsub
    hint_one
  simp only [Real.rpow_one] at hsubmean
  have harea_pos : 0 < Complex.diskAreaMeasure.real (diskBall z r) := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos (diskAreaMeasure_diskBall_pos hz hr_pos).ne'
      (diskAreaMeasure_diskBall_lt_top z r).ne
  have hw_pos : 0 < (Complex.diskWeightMeasure ω).real (diskBall z r) := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos (diskWeightMeasure_diskBall_pos ω hz hr_pos).ne'
      (diskWeightMeasure_diskBall_lt_top ω z r).ne
  have hset_le : ∫ w in diskBall z r, ‖f w‖ ^ 2 ∂Complex.diskWeightMeasure ω ≤ ‖f‖ ^ 2 := by
    rw [Complex.DiskMeasureHarmonicBergmanSpace.norm_sq_eq_integral f]
    exact setIntegral_le_integral f.integrable_norm_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have ha2_div : (Complex.diskWeightMeasure ω⁻¹).real (diskBall z r) /
      (Complex.diskAreaMeasure.real (diskBall z r)) ^ 2 ≤
      diskA2Const ω / (Complex.diskWeightMeasure ω).real (diskBall z r) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos harea_pos) hw_pos,
      mul_comm ((Complex.diskWeightMeasure ω⁻¹).real _)]
    exact diskBall_complement_radius_mul_inv_le ω hz
  have hinv_area_nn : 0 ≤ ((Complex.diskAreaMeasure.real (diskBall z r)) ^ 2)⁻¹ := by positivity
  have h1 : ‖f z‖ ^ 2 ≤
      ((Complex.diskAreaMeasure.real (diskBall z r)) ^ 2)⁻¹ *
        ((∫ w in diskBall z r, ‖f w‖ ^ 2 ∂Complex.diskWeightMeasure ω) *
          (Complex.diskWeightMeasure ω⁻¹).real (diskBall z r)) :=
    ((pow_le_pow_left₀ (norm_nonneg _) hsubmean 2).trans_eq (by rw [mul_pow, inv_pow])).trans
      (mul_le_mul_of_nonneg_left hcs hinv_area_nn)
  have h2 : ‖f z‖ ^ 2 ≤
      ((Complex.diskWeightMeasure ω⁻¹).real (diskBall z r) /
        (Complex.diskAreaMeasure.real (diskBall z r)) ^ 2) * ‖f‖ ^ 2 :=
    (h1.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hset_le ENNReal.toReal_nonneg) hinv_area_nn)).trans_eq
      (by ring)
  have hsq : ‖f z‖ ^ 2 ≤ diskA2Const ω * ((Complex.diskWeightMeasure ω).real (diskBall z r))⁻¹ *
      ‖f‖ ^ 2 :=
    (h2.trans (mul_le_mul_of_nonneg_right ha2_div (sq_nonneg _))).trans_eq (by ring)
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_mul (mul_nonneg (diskA2Const_pos ω).le (by positivity)),
    Real.sqrt_mul (diskA2Const_pos ω).le, Real.sqrt_sq (norm_nonneg _), Real.sqrt_inv,
    Real.sqrt_eq_rpow ((Complex.diskWeightMeasure ω).real _), ← Real.rpow_neg hw_pos.le] at hsqrt
  exact hsqrt

/-- Operator-norm bound on `Complex.DiskMeasureHarmonicBergmanSpace.evalCLM` under
`[IsDiskA2Weight ω]`, confirming `L_h^2(ω)` is a reproducing kernel Hilbert space
(`main.tex:199`). -/
theorem norm_evalCLM_le_of_isDiskA2Weight (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖Complex.DiskMeasureHarmonicBergmanSpace.evalCLM ω z hz‖ ≤
      Real.sqrt (diskA2Const ω) *
        ((Complex.diskWeightMeasure ω).real (diskBall z (1 - ‖z‖))) ^ (-(1 / 2 : ℝ)) :=
  (Complex.DiskMeasureHarmonicBergmanSpace.evalCLM ω z hz).opNorm_le_bound
    (by positivity) fun f ↦ by
    simpa only [Complex.DiskMeasureHarmonicBergmanSpace.evalCLM_apply] using
      evalCLM_bounded_of_isDiskA2Weight ω hz f

/-! ### 2. Lemma 2.2: Duality `(L_h^2(ω))^* ≃ L_h^2(ω⁻¹)` -/

private lemma lintegral_enorm_sq_diskWeightMeasure (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    (h : Complex.DiskMeasureHarmonicBergmanSpace 2 ω) :
    ∫⁻ z, ‖h z‖ₑ ^ (2 : ℝ) ∂Complex.diskWeightMeasure ω = ENNReal.ofReal (‖h‖ ^ 2) := by
  rw [Complex.DiskMeasureHarmonicBergmanSpace.norm_sq_eq_integral h,
    ofReal_integral_eq_lintegral_ofReal h.integrable_norm_sq
      (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  refine lintegral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only; rw [ENNReal.rpow_two, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

private lemma eLpNorm_two_eq_ofReal_norm (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    (h : Complex.DiskMeasureHarmonicBergmanSpace 2 ω) :
    eLpNorm (h : ℂ → ℂ) 2 (Complex.diskWeightMeasure ω) = ENNReal.ofReal ‖h‖ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
    h.memLp_two.aestronglyMeasurable, ENNReal.toReal_ofNat,
    lintegral_enorm_sq_diskWeightMeasure ω h, ofReal_sq_rpow_half (norm_nonneg _)]

private lemma integrable_mul_of_memLp_a2 (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {g : Complex.DiskMeasureHarmonicBergmanSpace 2 ω}
    {f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω⁻¹} :
    Integrable (fun z ↦ g z * f z) Complex.diskAreaMeasure ∧
      ‖∫ z, g z * f z ∂Complex.diskAreaMeasure‖ ≤ ‖g‖ * ‖f‖ := by
  have : IsDiskA2Weight ω⁻¹ := IsDiskA2Weight.inv ω
  set G : ℂ → ℝ≥0∞ := fun z ↦ ‖g z‖ₑ * (ω z) ^ (1 / 2 : ℝ)
  set F : ℂ → ℝ≥0∞ := fun z ↦ ‖f z‖ₑ * (ω z)⁻¹ ^ (1 / 2 : ℝ)
  have hae : (fun z ↦ ‖g z * f z‖ₑ) =ᵐ[Complex.diskAreaMeasure] G * F := by
    filter_upwards [IsDiskA2Weight.ae_pos (ω := ω), IsDiskA2Weight.ae_lt_top (ω := ω)]
      with z hp ht
    simp only [G, F, Pi.mul_apply, eNorm_mul]
    calc ‖g z‖ₑ * ‖f z‖ₑ
      _ = ‖g z‖ₑ * ‖f z‖ₑ * ((ω z) ^ (1 / 2 : ℝ) * (ω z)⁻¹ ^ (1 / 2 : ℝ)) := by
          rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.mul_inv_cancel hp.ne' ht.ne, ENNReal.one_rpow, mul_one]
      _ = _ := by ring
  have hG_m : AEMeasurable G Complex.diskAreaMeasure :=
    (Complex.aestronglyMeasurable_diskAreaMeasure_of_continuousOn g.continuousOn).eNorm.mul
      (IsDiskA2Weight.measurable.aemeasurable.pow_const _)
  have hF_m : AEMeasurable F Complex.diskAreaMeasure :=
    (Complex.aestronglyMeasurable_diskAreaMeasure_of_continuousOn f.continuousOn).eNorm.mul
      (IsDiskA2Weight.measurable.inv.aemeasurable.pow_const _)
  have hcs := (lintegral_congr_ae hae).trans_le (ENNReal.lintegral_mul_le_Lp_mul_Lq
    Complex.diskAreaMeasure Real.HolderConjugate.two_two hG_m hF_m)
  have hsq_eq {ψ : ℂ → ℝ≥0∞} (hm : Measurable ψ) (ht : ∀ᵐ z ∂Complex.diskAreaMeasure, ψ z < ∞)
      (h : Complex.DiskMeasureHarmonicBergmanSpace 2 ψ) [IsDiskA2Weight ψ] :
      (∫⁻ z, (‖h z‖ₑ * (ψ z) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ∂Complex.diskAreaMeasure) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal ‖h‖ := by
    have h1 : ∫⁻ z, (‖h z‖ₑ * (ψ z) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ∂Complex.diskAreaMeasure =
        ∫⁻ z, ‖h z‖ₑ ^ (2 : ℝ) ∂Complex.diskWeightMeasure ψ := by
      rw [Complex.diskWeightMeasure_def, lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _
        hm.aemeasurable ht]
      refine lintegral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      simp only [Pi.mul_apply, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, mul_comm]
    rw [h1, lintegral_enorm_sq_diskWeightMeasure ψ h, ofReal_sq_rpow_half (norm_nonneg _)]
  have hG_eq := hsq_eq IsDiskA2Weight.measurable (IsDiskA2Weight.ae_lt_top (ω := ω)) g
  have hF_eq : (∫⁻ z, F z ^ (2 : ℝ) ∂Complex.diskAreaMeasure) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal ‖f‖ :=
    hsq_eq IsDiskA2Weight.measurable.inv (IsDiskA2Weight.ae_lt_top (ω := ω⁻¹)) f
  rw [hG_eq, hF_eq, ← ENNReal.ofReal_mul (norm_nonneg g)] at hcs
  have hint : Integrable (fun z ↦ g z * f z) Complex.diskAreaMeasure :=
    ⟨(Complex.aestronglyMeasurable_diskAreaMeasure_of_continuousOn g.continuousOn).mul
        (Complex.aestronglyMeasurable_diskAreaMeasure_of_continuousOn f.continuousOn),
      by rw [hasFiniteIntegral_iff_eNorm]; exact hcs.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hint, (norm_integral_le_integral_norm _).trans ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
    hint.norm.aestronglyMeasurable]
  have hle_toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcs
  rw [ENNReal.toReal_ofReal (mul_nonneg (norm_nonneg g) (norm_nonneg f))] at hle_toReal
  refine le_trans (le_of_eq (congrArg ENNReal.toReal
    (lintegral_congr_ae (Eventually.of_forall fun z ↦ ?_)))) hle_toReal
  dsimp only; exact ofReal_norm (g z * f z)

private noncomputable def diskDualFunctional (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    (f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω⁻¹) :
    StrongDual ℂ (Complex.DiskMeasureHarmonicBergmanSpace 2 ω) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ∫ z, g z * f z ∂Complex.diskAreaMeasure
      map_add' := fun g₁ g₂ ↦ by
        simp only [Complex.DiskMeasureHarmonicBergmanSpace.add_apply, add_mul]
        exact integral_add (integrable_mul_of_memLp_a2 ω).1 (integrable_mul_of_memLp_a2 ω).1
      map_smul' := fun c g ↦ by
        simp only [Complex.DiskMeasureHarmonicBergmanSpace.smul_apply, mul_assoc,
          integral_const_mul, RingHom.id_apply, smul_eq_mul] }
    ‖f‖ fun g ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, mul_comm ‖f‖ ‖g‖] using
        (integrable_mul_of_memLp_a2 ω (g := g) (f := f)).2

private noncomputable def diskDualMap (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] :
    Complex.DiskMeasureHarmonicBergmanSpace 2 ω⁻¹ →L[ℂ]
      StrongDual ℂ (Complex.DiskMeasureHarmonicBergmanSpace 2 ω) :=
  LinearMap.mkContinuous
    { toFun := diskDualFunctional ω
      map_add' := fun f₁ f₂ ↦ by
        ext g; simp only [add_apply]
        change ∫ z, g z * (f₁ + f₂) z ∂Complex.diskAreaMeasure =
          (∫ z, g z * f₁ z ∂Complex.diskAreaMeasure) + ∫ z, g z * f₂ z ∂Complex.diskAreaMeasure
        simp only [Complex.DiskMeasureHarmonicBergmanSpace.add_apply, mul_add]
        exact integral_add (integrable_mul_of_memLp_a2 ω).1 (integrable_mul_of_memLp_a2 ω).1
      map_smul' := fun c f ↦ by
        ext g; simp only [smul_apply, RingHom.id_apply, smul_eq_mul]
        change ∫ z, g z * (c • f) z ∂Complex.diskAreaMeasure =
          c * ∫ z, g z * f z ∂Complex.diskAreaMeasure
        simp only [Complex.DiskMeasureHarmonicBergmanSpace.smul_apply]
        simp_rw [mul_left_comm (g _) c, integral_const_mul] }
    1 fun f ↦ by
      rw [one_mul]; change ‖diskDualFunctional ω f‖ ≤ ‖f‖
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun g ↦ by
        change ‖∫ z, g z * f z ∂Complex.diskAreaMeasure‖ ≤ ‖f‖ * ‖g‖
        simpa only [mul_comm ‖f‖ ‖g‖] using (integrable_mul_of_memLp_a2 ω (g := g) (f := f)).2

private lemma diskDualMap_injective (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] :
    Function.Injective (diskDualMap ω) := by
  have : IsDiskA2Weight ω⁻¹ := IsDiskA2Weight.inv ω
  rw [injective_iff_map_eq_zero]
  intro f hf
  apply Complex.DiskMeasureHarmonicBergmanSpace.ext; intro z hz
  have hz0 : (diskDualMap ω f) (unweightedKernelElem ω z) = 0 := by simp [hf]
  have hf_int : Integrable (f : ℂ → ℂ) Complex.diskAreaMeasure := by
    rw [diskAreaMeasure_eq_diskArea]
    exact Complex.integrable_diskArea_of_memLp_two_withDensity
      IsDiskA2Weight.measurable.inv.aemeasurable (IsDiskA2Weight.isBekolleBonamiBp ω⁻¹)
      (by simpa only [Complex.diskWeightMeasure_def, diskAreaMeasure_eq_diskArea] using
        f.memLp_two)
  have hrep : (diskDualMap ω f) (unweightedKernelElem ω z) = f z := by
    change ∫ ζ, unweightedKernelElem ω z ζ * f ζ ∂Complex.diskAreaMeasure = f z
    rw [← Complex.integral_harmonicBergmanKernel_mul f.harmonicOnNhd hf_int hz]
    refine integral_congr_ae (Complex.ae_mem_ball_diskAreaMeasure.mono fun ζ hζ ↦ ?_)
    dsimp only; rw [unweightedKernelElem_apply_of_mem ω hz hζ, mul_comm]
  rw [← hrep, hz0, Complex.DiskMeasureHarmonicBergmanSpace.zero_apply]

private lemma diskDualMap_exists_preimage (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] :
    ∃ C : ℝ, 0 < C ∧ ∀ Λ : StrongDual ℂ (Complex.DiskMeasureHarmonicBergmanSpace 2 ω),
      ∃ f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω⁻¹,
        diskDualMap ω f = Λ ∧ ‖f‖ ≤ C * ‖Λ‖ := by
  have : IsDiskA2Weight ω⁻¹ := IsDiskA2Weight.inv ω
  have hbb := IsDiskA2Weight.isBekolleBonamiBp ω⁻¹
  obtain ⟨C₀, hC₀, hP⟩ := Complex.exists_harmonicBergmanIntegral_memLp_and_eLpNorm_le
    IsDiskA2Weight.measurable.inv.aemeasurable hbb
  refine ⟨(C₀ : ℝ), hC₀, fun Λ ↦ ?_⟩
  set h₀ := (InnerProductSpace.toDual ℂ (Complex.DiskMeasureHarmonicBergmanSpace 2 ω)).symm Λ
  set k : ℂ → ℂ := fun z ↦ ((ω z).toReal : ℂ) * star (h₀ z)
  have hk_meas : AEStronglyMeasurable k Complex.diskArea :=
    diskAreaMeasure_eq_diskArea ▸
      (Complex.continuous_ofReal.measurable.comp
        IsDiskA2Weight.measurable.ennreal_toReal).aestronglyMeasurable.mul
        (continuous_star.comp_aestronglyMeasurable
          (Complex.aestronglyMeasurable_diskAreaMeasure_of_continuousOn h₀.continuousOn))
  have hk_eLp : ∫⁻ z, ‖k z‖ₑ ^ (2 : ℝ) * (ω z)⁻¹ ∂Complex.diskAreaMeasure =
      ∫⁻ z, ‖h₀ z‖ₑ ^ (2 : ℝ) * ω z ∂Complex.diskAreaMeasure := by
    refine lintegral_congr_ae ?_
    filter_upwards [IsDiskA2Weight.ae_pos (ω := ω), IsDiskA2Weight.ae_lt_top (ω := ω)]
      with z hp ht
    have hnorm : ‖((ω z).toReal : ℂ)‖ₑ = ω z := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal ht.ne]
    have hstar : ‖star (h₀ z)‖ₑ = ‖h₀ z‖ₑ := by rw [← ofReal_norm, norm_star, ofReal_norm]
    rw [eNorm_mul, hnorm, hstar, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ENNReal.rpow_two,
      ENNReal.rpow_two, pow_two, mul_assoc, mul_assoc (ω z),
      mul_comm (ω z) (‖h₀ z‖ₑ ^ 2 * (ω z)⁻¹), mul_assoc (‖h₀ z‖ₑ ^ 2),
      ENNReal.inv_mul_cancel hp.ne' ht.ne, mul_one, mul_comm]
  have hh₀_eq : ∫⁻ z, ‖h₀ z‖ₑ ^ (2 : ℝ) * ω z ∂Complex.diskAreaMeasure =
      ENNReal.ofReal (‖h₀‖ ^ 2) := by
    have h1 : ∫⁻ z, ‖h₀ z‖ₑ ^ (2 : ℝ) * ω z ∂Complex.diskAreaMeasure =
        ∫⁻ z, ‖h₀ z‖ₑ ^ (2 : ℝ) ∂Complex.diskWeightMeasure ω := by
      rw [Complex.diskWeightMeasure_def, lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _
        IsDiskA2Weight.measurable.aemeasurable (IsDiskA2Weight.ae_lt_top (ω := ω))]
      exact lintegral_congr_ae (Eventually.of_forall fun z ↦ mul_comm _ _)
    exact h1.trans (lintegral_enorm_sq_diskWeightMeasure ω h₀)
  have hk_norm_eq : ∫⁻ z, (ω⁻¹ * fun z ↦ ‖k z‖ₑ ^ (2 : ℝ)) z ∂Complex.diskArea =
      ENNReal.ofReal (‖h₀‖ ^ 2) := by
    rw [← diskAreaMeasure_eq_diskArea]
    exact (lintegral_congr_ae (Eventually.of_forall fun z ↦ mul_comm _ _)).trans
      (hk_eLp.trans hh₀_eq)
  have hk_meas_w : AEStronglyMeasurable k (Complex.diskArea.withDensity ω⁻¹) :=
    hk_meas.mono_ac (withDensity_absolutelyContinuous _ _)
  have hk_eLp_val : eLpNorm k 2 (Complex.diskArea.withDensity ω⁻¹) = ENNReal.ofReal ‖h₀‖ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hk_meas_w,
      ENNReal.toReal_ofNat, lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _
        IsDiskA2Weight.measurable.inv.aemeasurable
        (diskAreaMeasure_eq_diskArea ▸ IsDiskA2Weight.ae_lt_top (ω := ω⁻¹)),
      hk_norm_eq, ofReal_sq_rpow_half (norm_nonneg _)]
  have hk_memLp : MemLp k 2 (Complex.diskArea.withDensity ω⁻¹) := by
    rw [MemLp, hk_eLp_val]; exact ENNReal.ofReal_lt_top
  have hk_int : Integrable k Complex.diskArea :=
    Complex.integrable_diskArea_of_memLp_two_withDensity
      IsDiskA2Weight.measurable.inv.aemeasurable hbb hk_memLp
  have hPk := hP hk_memLp
  have hf_memLp : MemLp (Complex.harmonicBergmanIntegral k) (ENNReal.ofReal 2)
      (Complex.diskWeightMeasure ω⁻¹) := by
    simpa only [Complex.diskWeightMeasure_def, diskAreaMeasure_eq_diskArea, ENNReal.ofReal_ofNat]
      using hPk.1
  let f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω⁻¹ :=
    Complex.DiskMeasureHarmonicBergmanSpace.mkOfHarmonicOnNhd 2 ω⁻¹
      (Complex.harmonicBergmanIntegral k) (Complex.harmonicOnNhd_harmonicBergmanIntegral hk_int)
      hf_memLp
  have hf_norm : ‖f‖ ≤ (C₀ : ℝ) * ‖Λ‖ := by
    have hfa : (f : ℂ → ℂ) =ᵐ[Complex.diskWeightMeasure ω⁻¹] Complex.harmonicBergmanIntegral k :=
      (Complex.ae_mem_ball_diskWeightMeasure ω⁻¹).mono fun z hz ↦
        Complex.DiskMeasureHarmonicBergmanSpace.mkOfHarmonicOnNhd_apply_of_mem _ _ _ _ _ hz
    have hle : eLpNorm (f : ℂ → ℂ) 2 (Complex.diskWeightMeasure ω⁻¹) ≤
        (C₀ : ℝ≥0∞) * eLpNorm k 2 (Complex.diskArea.withDensity ω⁻¹) := by
      rw [← diskAreaMeasure_eq_diskArea, ← Complex.diskWeightMeasure_def]
      have hp2 := hPk.2
      rw [← diskAreaMeasure_eq_diskArea, ← Complex.diskWeightMeasure_def] at hp2
      exact (eLpNorm_congr_ae hfa).le.trans hp2
    rw [eLpNorm_two_eq_ofReal_norm ω⁻¹ f, hk_eLp_val,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg C₀)] at hle
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_ofReal (norm_nonneg _),
      ENNReal.toReal_ofReal (mul_nonneg (NNReal.coe_nonneg C₀) (norm_nonneg _)),
      LinearIsometryEquiv.norm_map _ Λ] at hreal
    exact hreal
  refine ⟨f, ?_, hf_norm⟩
  ext g
  change ∫ z, g z * f z ∂Complex.diskAreaMeasure = Λ g
  have hstar_g_mem : MemLp (fun z ↦ star (g z)) 2
      (Complex.diskArea.withDensity fun z ↦ (ω z)⁻¹⁻¹) := by
    have h1 : MemLp (g.«conj» : ℂ → ℂ) 2 (Complex.diskArea.withDensity ω) := by
      simpa only [Complex.diskWeightMeasure_def, diskAreaMeasure_eq_diskArea] using
        g.«conj».memLp_two
    have h2 : (g.«conj» : ℂ → ℂ) = fun z ↦ star (g z) := funext fun z ↦
      Complex.DiskMeasureHarmonicBergmanSpace.conj_apply g z
    simpa only [inv_inv, h2] using h1
  have hsym := Complex.integral_harmonicBergmanIntegral_mul_star
    IsDiskA2Weight.measurable.inv.aemeasurable hbb hk_memLp hstar_g_mem
  have hrep_g : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Complex.harmonicBergmanIntegral (fun ζ ↦ star (g ζ)) z = star (g z) := fun z hz ↦ by
    rw [Complex.harmonicBergmanIntegral_apply_of_mem hz, ← diskAreaMeasure_eq_diskArea]
    have hconj_eq : (g.«conj» : ℂ → ℂ) = fun ζ ↦ star (g ζ) := funext fun ζ ↦
      Complex.DiskMeasureHarmonicBergmanSpace.conj_apply g ζ
    have hg_conj_int : Integrable (g.«conj» : ℂ → ℂ) Complex.diskAreaMeasure := by
      rw [diskAreaMeasure_eq_diskArea]
      exact Complex.integrable_diskArea_of_memLp_two_withDensity
        IsDiskA2Weight.measurable.aemeasurable (IsDiskA2Weight.isBekolleBonamiBp ω)
        (by simpa only [Complex.diskWeightMeasure_def, diskAreaMeasure_eq_diskArea] using
          g.«conj».memLp_two)
    have hrep := Complex.integral_harmonicBergmanKernel_mul g.«conj».harmonicOnNhd hg_conj_int hz
    rw [hconj_eq] at hrep; dsimp only at hrep
    rw [← hrep]
    refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
    dsimp only
    rw [Complex.harmonicBergmanKernel_eq_inv_sq, mul_comm (star z) ζ, mul_comm z (star ζ),
      add_comm ((1 - ζ * star z)⁻¹ ^ 2) ((1 - star ζ * z)⁻¹ ^ 2)]
  have hlhs : ∫ z, g z * f z ∂Complex.diskAreaMeasure =
      ∫ z, Complex.harmonicBergmanIntegral k z * star (star (g z)) ∂Complex.diskArea := by
    rw [diskAreaMeasure_eq_diskArea]
    refine integral_congr_ae ((diskAreaMeasure_eq_diskArea ▸
        Complex.ae_mem_ball_diskAreaMeasure).mono fun z hz ↦ ?_)
    dsimp only
    rw [star_star,
      Complex.DiskMeasureHarmonicBergmanSpace.mkOfHarmonicOnNhd_apply_of_mem _ _ _ _ _ hz,
      mul_comm]
  have hrhs : ∫ z, k z * star (Complex.harmonicBergmanIntegral (fun ζ ↦ star (g ζ)) z)
      ∂Complex.diskArea = Λ g := by
    have h1 : ∫ z, k z * star (Complex.harmonicBergmanIntegral (fun ζ ↦ star (g ζ)) z)
        ∂Complex.diskArea = ∫ z, (ω z).toReal • (star (h₀ z) * g z) ∂Complex.diskAreaMeasure := by
      rw [diskAreaMeasure_eq_diskArea]
      refine integral_congr_ae ((diskAreaMeasure_eq_diskArea ▸
          Complex.ae_mem_ball_diskAreaMeasure).mono fun z hz ↦ ?_)
      dsimp only; rw [hrep_g z hz, star_star, Complex.real_smul]; ring
    rw [h1, ← integral_withDensity_eq_integral_toReal_smul IsDiskA2Weight.measurable
      (IsDiskA2Weight.ae_lt_top (ω := ω)), ← Complex.diskWeightMeasure_def,
      ← Complex.DiskMeasureHarmonicBergmanSpace.inner_def h₀ g]
    exact InnerProductSpace.toDual_symm_apply
  rw [hlhs, hsym, hrhs]

/-- **Lemma 2.2 (`\label{duality}`, `main.tex:205–211`)**: For every $\mathcal{A}_2$ weight `ω`,
`L_h^2(ω⁻¹)` is linearly homeomorphic to the strong dual `(L_h^2(ω))^*` via the unweighted
`L^2(dA)` pairing. -/
noncomputable def diskDualEquiv (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] :
    Complex.DiskMeasureHarmonicBergmanSpace 2 ω⁻¹ ≃L[ℂ]
      StrongDual ℂ (Complex.DiskMeasureHarmonicBergmanSpace 2 ω) := by
  classical
  have hbij : Function.Bijective (diskDualMap ω) := by
    refine ⟨diskDualMap_injective ω, fun Λ ↦ ?_⟩
    obtain ⟨f, hf, _⟩ := (diskDualMap_exists_preimage ω).choose_spec.2 Λ
    exact ⟨f, hf⟩
  let e : Complex.DiskMeasureHarmonicBergmanSpace 2 ω⁻¹ ≃ₗ[ℂ]
      StrongDual ℂ (Complex.DiskMeasureHarmonicBergmanSpace 2 ω) :=
    LinearEquiv.ofBijective (diskDualMap ω).toLinearMap hbij
  have hC := (diskDualMap_exists_preimage ω).choose_spec
  let invCLM : StrongDual ℂ (Complex.DiskMeasureHarmonicBergmanSpace 2 ω) →L[ℂ]
      Complex.DiskMeasureHarmonicBergmanSpace 2 ω⁻¹ :=
    LinearMap.mkContinuous e.symm.toLinearMap (diskDualMap_exists_preimage ω).choose fun Λ ↦ by
      obtain ⟨f, hf, hbd⟩ := hC.2 Λ
      have heq : e.symm Λ = f := e.injective (by simp [e, hf])
      rw [LinearEquiv.coe_toLinearMap, heq]; exact hbd
  exact { e with
    continuous_toFun := (diskDualMap ω).continuous
    continuous_invFun := invCLM.continuous }

/-- Exact integral pairing formula for `diskDualEquiv`:
`(diskDualEquiv ω f) g = ∫ z, g z * f z ∂Complex.diskAreaMeasure`. -/
@[simp] theorem diskDualEquiv_apply (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    (f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω⁻¹)
    (g : Complex.DiskMeasureHarmonicBergmanSpace 2 ω) :
    (diskDualEquiv ω f) g = ∫ z, g z * f z ∂Complex.diskAreaMeasure := by
  unfold diskDualEquiv; rfl

/-! ### 3. Lemma 2.3 (`\label{two disks}`): Two-Disk Doubling & Formalization Note 1 -/

private lemma diskWeightMeasure_pseudoDisk_le_of_subset (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {ξ : ℂ} (hξ : ξ ∈ Metric.ball (0 : ℂ) 1) {r s : ℝ} (hr0 : 0 < r) (hrs : r ≤ s) (hs1 : s < 1) :
    (Complex.diskWeightMeasure ω).real (pseudoDisk ξ s) ≤
      diskA2Const ω *
        ((Complex.diskAreaMeasure.real (pseudoDisk ξ s)) ^ 2 /
          (Complex.diskAreaMeasure.real (pseudoDisk ξ r)) ^ 2) *
        (Complex.diskWeightMeasure ω).real (pseudoDisk ξ r) := by
  have : IsDiskA2Weight ω⁻¹ := IsDiskA2Weight.inv ω
  have hξn : ‖ξ‖ < 1 := mem_ball_zero_iff.mp hξ
  set c := TauCeti.pseudoHyperbolicCenter ξ s
  set R := TauCeti.pseudoHyperbolicRadius ξ s
  have hcR_lt : ‖c‖ + R < 1 :=
    TauCeti.norm_pseudoHyperbolicCenter_add_pseudoHyperbolicRadius_lt_one hξn (by linarith) hs1
  have hR_pos : 0 < R := TauCeti.pseudoHyperbolicRadius_pos hξn
    (TauCeti.one_sub_sq_mul_sq_norm_pos hξn (by linarith) hs1.le) (by linarith)
  have hps_eq : pseudoDisk ξ s = diskBall c R := by
    rw [pseudoDisk_eq_ball hξ (by linarith) hs1.le, diskBall_eq_ball_of_subset hcR_lt.le]
  have ha2 : (Complex.diskWeightMeasure ω).real (pseudoDisk ξ s) *
      (Complex.diskWeightMeasure ω⁻¹).real (pseudoDisk ξ s) ≤
      diskA2Const ω * (Complex.diskAreaMeasure.real (pseudoDisk ξ s)) ^ 2 := by
    rw [hps_eq]
    exact diskWeightMeasure_real_mul_inv_le_diskA2Const ω
      (mem_ball_zero_iff.mpr (by linarith)) ⟨hR_pos, by linarith [norm_nonneg c]⟩
  have hinv_mono : (Complex.diskWeightMeasure ω⁻¹).real (pseudoDisk ξ r) ≤
      (Complex.diskWeightMeasure ω⁻¹).real (pseudoDisk ξ s) := by
    rw [Measure.real_def, Measure.real_def]
    exact ENNReal.toReal_mono (diskWeightMeasure_pseudoDisk_lt_top ω⁻¹ ξ s).ne
      (measure_mono (pseudoDisk_mono ξ hrs))
  have hcs : (Complex.diskAreaMeasure.real (pseudoDisk ξ r)) ^ 2 ≤
      (Complex.diskWeightMeasure ω).real (pseudoDisk ξ r) *
        (Complex.diskWeightMeasure ω⁻¹).real (pseudoDisk ξ r) := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top
      (diskWeightMeasure_pseudoDisk_lt_top ω ξ r).ne
      (diskWeightMeasure_pseudoDisk_lt_top ω⁻¹ ξ r).ne)
      (diskAreaMeasure_sq_le_diskWeightMeasure_mul_inv ω IsDiskA2Weight.measurable
        IsDiskA2Weight.ae_pos IsDiskA2Weight.ae_lt_top (measurableSet_pseudoDisk hξ r))
    rw [ENNReal.toReal_pow, ENNReal.toReal_mul] at h
    simpa only [Measure.real_def] using h
  have harea_r_pos : 0 < Complex.diskAreaMeasure.real (pseudoDisk ξ r) := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos (diskAreaMeasure_pseudoDisk_pos hξ hr0).ne'
      (measure_lt_top Complex.diskAreaMeasure _).ne
  have hws_nn : 0 ≤ (Complex.diskWeightMeasure ω).real (pseudoDisk ξ s) := ENNReal.toReal_nonneg
  have hwr_nn : 0 ≤ (Complex.diskWeightMeasure ω).real (pseudoDisk ξ r) := ENNReal.toReal_nonneg
  have h1 := mul_le_mul_of_nonneg_left
    (hcs.trans (mul_le_mul_of_nonneg_left hinv_mono hwr_nn)) hws_nn
  have h2 := mul_le_mul_of_nonneg_right ha2 hwr_nn
  rw [mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos harea_r_pos)]
  exact (h1.trans_eq (by ring)).trans h2

/-- Exact doubling bound for `0 < r ≤ 1 / 4`:
`|D(ξ, 2r)|_ω < (625 / 16) [ω]_{𝒜_2} |D(ξ, r)|_ω`. -/
theorem diskWeightMeasure_pseudoDisk_two_mul_lt (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {ξ : ℂ} (hξ : ξ ∈ Metric.ball (0 : ℂ) 1) {r : ℝ} (hr0 : 0 < r) (hr4 : r ≤ 1 / 4) :
    (Complex.diskWeightMeasure ω).real (pseudoDisk ξ (2 * r)) <
      (625 / 16 : ℝ) * diskA2Const ω * (Complex.diskWeightMeasure ω).real (pseudoDisk ξ r) := by
  have hle := diskWeightMeasure_pseudoDisk_le_of_subset ω hξ hr0 (s := 2 * r) (by linarith)
    (by linarith)
  have hξn : ‖ξ‖ < 1 := mem_ball_zero_iff.mp hξ
  have harea_r : Complex.diskAreaMeasure.real (pseudoDisk ξ r) =
      ((1 - ‖ξ‖ ^ 2) / (1 - r ^ 2 * ‖ξ‖ ^ 2) * r) ^ 2 := by
    rw [Measure.real_def, diskAreaMeasure_pseudoDisk_explicit hξ hr0.le (by linarith),
      ENNReal.toReal_ofReal (sq_nonneg _)]
  have harea_2r : Complex.diskAreaMeasure.real (pseudoDisk ξ (2 * r)) =
      ((1 - ‖ξ‖ ^ 2) / (1 - (2 * r) ^ 2 * ‖ξ‖ ^ 2) * (2 * r)) ^ 2 := by
    rw [Measure.real_def, diskAreaMeasure_pseudoDisk_explicit hξ (by linarith) (by linarith),
      ENNReal.toReal_ofReal (sq_nonneg _)]
  have h1ξ : 0 < 1 - ‖ξ‖ ^ 2 := by nlinarith [norm_nonneg ξ]
  have hd1 : 0 < 1 - r ^ 2 * ‖ξ‖ ^ 2 :=
    TauCeti.one_sub_sq_mul_sq_norm_pos hξn (by linarith) (by linarith)
  have hd2 : 0 < 1 - 4 * r ^ 2 * ‖ξ‖ ^ 2 := by
    simpa [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, mul_assoc] using
      TauCeti.one_sub_sq_mul_sq_norm_pos hξn (by linarith) (by linarith : 2 * r ≤ 1)
  have hratio_eq : Complex.diskAreaMeasure.real (pseudoDisk ξ (2 * r)) /
      Complex.diskAreaMeasure.real (pseudoDisk ξ r) =
      4 * ((1 - r ^ 2 * ‖ξ‖ ^ 2) / (1 - 4 * r ^ 2 * ‖ξ‖ ^ 2)) ^ 2 := by
    rw [harea_2r, harea_r]; field_simp [hr0.ne', h1ξ.ne', hd1.ne', hd2.ne']; ring
  have hu_lt : r ^ 2 * ‖ξ‖ ^ 2 < 1 / 16 := by
    have hr2 : r ^ 2 ≤ 1 / 16 := by nlinarith
    have hξ2 : ‖ξ‖ ^ 2 < 1 := by nlinarith [norm_nonneg ξ]
    nlinarith [sq_nonneg r, sq_nonneg ‖ξ‖]
  have hquot_lt : (1 - r ^ 2 * ‖ξ‖ ^ 2) / (1 - 4 * r ^ 2 * ‖ξ‖ ^ 2) < 5 / 4 := by
    rw [div_lt_iff₀ hd2]; linarith
  have hsq_lt : (Complex.diskAreaMeasure.real (pseudoDisk ξ (2 * r))) ^ 2 /
      (Complex.diskAreaMeasure.real (pseudoDisk ξ r)) ^ 2 < 625 / 16 := by
    rw [← div_pow, hratio_eq, mul_pow]
    have h2 := pow_lt_pow_left₀ hquot_lt (div_pos hd1 hd2).le (by norm_num : 2 ≠ 0)
    have h4 := pow_lt_pow_left₀ h2 (sq_nonneg _) (by norm_num : 2 ≠ 0)
    rw [← pow_mul] at h4; norm_num at h4; linarith
  have hw_pos : 0 < (Complex.diskWeightMeasure ω).real (pseudoDisk ξ r) := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos (diskWeightMeasure_pseudoDisk_pos ω hξ hr0).ne'
      (diskWeightMeasure_pseudoDisk_lt_top ω ξ r).ne
  have hmul_lt := mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left hsq_lt (diskA2Const_pos ω)) hw_pos
  exact hle.trans_lt (by linarith)

/-- **Repaired Lemma 2.3 (`\label{two disks}`, `main.tex:239–244`)**: For `0 < r ≤ 1 / 4`,
`z ∈ 𝔻`, and `ξ ∈ D(z, r)`, `|D(z, r)|_ω < (625 / 16) [ω]_{𝒜_2} |D(ξ, r)|_ω`. -/
theorem diskWeightMeasure_pseudoDisk_le_of_mem (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {r : ℝ} (hr0 : 0 < r) (hr4 : r ≤ 1 / 4) {z ξ : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hξ : ξ ∈ pseudoDisk z r) :
    (Complex.diskWeightMeasure ω).real (pseudoDisk z r) <
      (625 / 16 : ℝ) * diskA2Const ω * (Complex.diskWeightMeasure ω).real (pseudoDisk ξ r) := by
  have hξ_mem : ξ ∈ Metric.ball (0 : ℂ) 1 := ((mem_pseudoDisk_iff z ξ r).mp hξ).1
  have hmono : (Complex.diskWeightMeasure ω).real (pseudoDisk z r) ≤
      (Complex.diskWeightMeasure ω).real (pseudoDisk ξ (2 * r)) := by
    rw [Measure.real_def, Measure.real_def]
    exact ENNReal.toReal_mono (diskWeightMeasure_pseudoDisk_lt_top ω ξ (2 * r)).ne
      (measure_mono (pseudoDisk_subset_pseudoDisk_of_mem hz hξ))
  exact hmono.trans_lt (diskWeightMeasure_pseudoDisk_two_mul_lt ω hξ_mem hr0 hr4)

/-- General doubling of `|D(z, r)|_ω` for all `r ∈ (0, 1)` and `ξ ∈ D(z, r)` with constant
independent of `ω, z, ξ`. -/
theorem exists_const_diskWeightMeasure_pseudoDisk_le_of_mem {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] {z ξ : ℂ},
      z ∈ Metric.ball (0 : ℂ) 1 → ξ ∈ pseudoDisk z r →
      (Complex.diskWeightMeasure ω).real (pseudoDisk z r) ≤
        C * diskA2Const ω * (Complex.diskWeightMeasure ω).real (pseudoDisk ξ r) := by
  set s : ℝ := (2 * r) / (1 + r ^ 2)
  have h1r2 : 0 < 1 + r ^ 2 := by positivity
  have hs0 : 0 < s := div_pos (by positivity) h1r2
  have hs1 : s < 1 := by rw [div_lt_one h1r2]; nlinarith [sq_pos_of_pos (sub_pos.mpr hr1)]
  have hrs : r ≤ s := by rw [le_div_iff₀ h1r2]; nlinarith [sq_pos_of_pos hr0, sub_pos.mpr hr1]
  refine ⟨16 * ((1 + r ^ 2) / (1 - r ^ 2)) ^ 4, by
    have : 0 < 1 - r ^ 2 := by nlinarith
    positivity, fun ω _ z ξ hz hξ ↦ ?_⟩
  have hξ_mem : ξ ∈ Metric.ball (0 : ℂ) 1 := ((mem_pseudoDisk_iff z ξ r).mp hξ).1
  have hsub_zs : pseudoDisk z r ⊆ pseudoDisk ξ s := fun w hw ↦ by
    rw [mem_pseudoDisk_iff] at hw hξ ⊢; refine ⟨hw.1, ?_⟩
    have htri := TauCeti.pseudoHyperbolicExpr_le_add_div_one_add_mul (mem_ball_zero_iff.mp hw.1)
      (mem_ball_zero_iff.mp hξ.1) (mem_ball_zero_iff.mp hz)
    have ha := hw.2
    have hb : TauCeti.pseudoHyperbolicExpr z ξ < r := by
      rw [TauCeti.pseudoHyperbolicExpr_comm]; exact hξ.2
    have hb0 := TauCeti.pseudoHyperbolicExpr_nonneg z ξ
    have ha0 := TauCeti.pseudoHyperbolicExpr_nonneg w z
    have hden1 : 0 < 1 + TauCeti.pseudoHyperbolicExpr w z * TauCeti.pseudoHyperbolicExpr z ξ := by
      positivity
    have hden2 : 0 < 1 + r * TauCeti.pseudoHyperbolicExpr z ξ := by positivity
    have hstep1 : (TauCeti.pseudoHyperbolicExpr w z + TauCeti.pseudoHyperbolicExpr z ξ) /
        (1 + TauCeti.pseudoHyperbolicExpr w z * TauCeti.pseudoHyperbolicExpr z ξ) <
        (r + TauCeti.pseudoHyperbolicExpr z ξ) / (1 + r * TauCeti.pseudoHyperbolicExpr z ξ) := by
      rw [div_lt_div_iff₀ hden1 hden2]
      nlinarith [show 0 < 1 - TauCeti.pseudoHyperbolicExpr z ξ ^ 2 by
        nlinarith [hb.trans hr1]]
    have hstep2 : (r + TauCeti.pseudoHyperbolicExpr z ξ) /
        (1 + r * TauCeti.pseudoHyperbolicExpr z ξ) < s := by
      rw [div_lt_div_iff₀ hden2 h1r2]; nlinarith [show 0 < 1 - r ^ 2 by nlinarith]
    exact htri.trans_lt (hstep1.trans hstep2)
  have hmono : (Complex.diskWeightMeasure ω).real (pseudoDisk z r) ≤
      (Complex.diskWeightMeasure ω).real (pseudoDisk ξ s) := by
    rw [Measure.real_def, Measure.real_def]
    exact ENNReal.toReal_mono (diskWeightMeasure_pseudoDisk_lt_top ω ξ s).ne
      (measure_mono hsub_zs)
  have hle := diskWeightMeasure_pseudoDisk_le_of_subset ω hξ_mem hr0 hrs hs1
  have hξn : ‖ξ‖ < 1 := mem_ball_zero_iff.mp hξ_mem
  have harea_r : Complex.diskAreaMeasure.real (pseudoDisk ξ r) =
      ((1 - ‖ξ‖ ^ 2) / (1 - r ^ 2 * ‖ξ‖ ^ 2) * r) ^ 2 := by
    rw [Measure.real_def, diskAreaMeasure_pseudoDisk_explicit hξ_mem hr0.le hr1.le,
      ENNReal.toReal_ofReal (sq_nonneg _)]
  have harea_s : Complex.diskAreaMeasure.real (pseudoDisk ξ s) =
      ((1 - ‖ξ‖ ^ 2) / (1 - s ^ 2 * ‖ξ‖ ^ 2) * s) ^ 2 := by
    rw [Measure.real_def, diskAreaMeasure_pseudoDisk_explicit hξ_mem hs0.le hs1.le,
      ENNReal.toReal_ofReal (sq_nonneg _)]
  have h1ξ : 0 < 1 - ‖ξ‖ ^ 2 := by nlinarith [norm_nonneg ξ]
  have hdr : 0 < 1 - r ^ 2 * ‖ξ‖ ^ 2 :=
    TauCeti.one_sub_sq_mul_sq_norm_pos hξn (by linarith) hr1.le
  have hds : 0 < 1 - s ^ 2 * ‖ξ‖ ^ 2 :=
    TauCeti.one_sub_sq_mul_sq_norm_pos hξn (by linarith) hs1.le
  have h1r_sub : 0 < 1 - r ^ 2 := by nlinarith
  have h1s_sub : 0 < 1 - s ^ 2 := by nlinarith
  have hrad_le : (1 - r ^ 2 * ‖ξ‖ ^ 2) / (1 - s ^ 2 * ‖ξ‖ ^ 2) ≤ (1 - r ^ 2) / (1 - s ^ 2) := by
    rw [div_le_div_iff₀ hds h1s_sub]
    have : 0 ≤ s ^ 2 - r ^ 2 := by nlinarith
    nlinarith
  have hsr_id : (s / r) * ((1 - r ^ 2) / (1 - s ^ 2)) = 2 * ((1 + r ^ 2) / (1 - r ^ 2)) := by
    dsimp [s]
    have hs_eq : 1 - ((2 * r) / (1 + r ^ 2)) ^ 2 = ((1 - r ^ 2) / (1 + r ^ 2)) ^ 2 := by
      field_simp [h1r2.ne']; ring
    rw [hs_eq]; field_simp [hr0.ne', h1r2.ne', h1r_sub.ne']
  have hratio_le : (Complex.diskAreaMeasure.real (pseudoDisk ξ s)) ^ 2 /
      (Complex.diskAreaMeasure.real (pseudoDisk ξ r)) ^ 2 ≤
      16 * ((1 + r ^ 2) / (1 - r ^ 2)) ^ 4 := by
    have heq : Complex.diskAreaMeasure.real (pseudoDisk ξ s) /
        Complex.diskAreaMeasure.real (pseudoDisk ξ r) =
        ((s / r) * ((1 - r ^ 2 * ‖ξ‖ ^ 2) / (1 - s ^ 2 * ‖ξ‖ ^ 2))) ^ 2 := by
      rw [harea_s, harea_r]; field_simp [hr0.ne', h1ξ.ne', hdr.ne', hds.ne']
    have hle1 : (s / r) * ((1 - r ^ 2 * ‖ξ‖ ^ 2) / (1 - s ^ 2 * ‖ξ‖ ^ 2)) ≤
        2 * ((1 + r ^ 2) / (1 - r ^ 2)) := by
      rw [← hsr_id]; exact mul_le_mul_of_nonneg_left hrad_le (by positivity)
    rw [← div_pow, heq, ← pow_mul]
    have h4 := pow_le_pow_left₀ (by positivity) hle1 4
    simpa only [mul_pow, show (2 : ℝ) ^ 4 = 16 by norm_num] using h4
  have hw_nn : 0 ≤ (Complex.diskWeightMeasure ω).real (pseudoDisk ξ r) := ENNReal.toReal_nonneg
  have hfin := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hratio_le (diskA2Const_pos ω).le) hw_nn
  exact hmono.trans (hle.trans (hfin.trans_eq (by ring)))

private lemma diskAreaMeasure_rect_le (x₁ x₂ y₁ y₂ : ℝ) (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    Complex.diskAreaMeasure {w : ℂ | w.re ∈ Set.Icc x₁ x₂ ∧ w.im ∈ Set.Icc y₁ y₂} ≤
      ENNReal.ofReal ((x₂ - x₁) * (y₂ - y₁) / 3.1415) := by
  let R : Set ℂ := {w : ℂ | w.re ∈ Set.Icc x₁ x₂ ∧ w.im ∈ Set.Icc y₁ y₂}
  have hpre : R = Complex.measurableEquivRealProd ⁻¹' (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂) := by
    ext w; simp only [R, mem_ofPred_eq, mem_preimage, mem_prod, mem_Icc,
      Complex.measurableEquivRealProd_apply]
  have hvol : volume R = ENNReal.ofReal ((x₂ - x₁) * (y₂ - y₁)) := by
    rw [hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
        (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ENNReal.ofReal_mul (sub_nonneg.mpr hx)]
  have hle : Complex.diskAreaMeasure R ≤ ENNReal.ofReal Real.pi⁻¹ * volume R := by
    rw [Complex.diskAreaMeasure_def, smul_apply, smul_eq_mul]
    exact mul_le_mul_right (Measure.restrict_apply_le _ _) _
  refine hle.trans ?_
  rw [hvol, ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy))
    (by norm_num) Real.pi_gt_d4.le

/-- **Formalization Note 1 (`main.tex:242`)**: The claimed bound
`|D(z, r)|_ω < 8 [ω]_{𝒜_2} |D(ξ, r)|_ω` in Lemma 2.3 fails at `r = 1 / 4`. -/
theorem twoDisks_lemma_false_eight :
    ∃ (ω : ℂ → ℝ≥0∞) (_ : IsDiskA2Weight ω) (r : ℝ) (_ : 0 < r) (_ : r ≤ 1 / 4)
      (z : ℂ) (_ : z ∈ Metric.ball (0 : ℂ) 1) (ξ : ℂ) (_ : ξ ∈ pseudoDisk z r),
      8 * diskA2Const ω * (Complex.diskWeightMeasure ω).real (pseudoDisk ξ r) <
        (Complex.diskWeightMeasure ω).real (pseudoDisk z r) := by
  classical
  let z₀ : ℝ := 9999 / 10000
  let r : ℝ := 1 / 4
  let s : ℝ := 2499 / 10000
  let ξ₀ : ℝ := (z₀ + s) / (1 + s * z₀)
  let z : ℂ := (z₀ : ℂ)
  let ξ : ℂ := (ξ₀ : ℂ)
  let M : ℝ := 500
  have hz_mem : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real]; norm_num [z, z₀]
  have hξ_pos : 0 < ξ₀ := by dsimp [ξ₀, z₀, s]; norm_num
  have hξ_lt : ξ₀ < 1 := by dsimp [ξ₀, z₀, s]; norm_num
  have hξ_mem : ξ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hξ_pos.le]; exact hξ_lt
  have hξ_in : ξ ∈ pseudoDisk z r := by
    rw [mem_pseudoDisk_iff]; refine ⟨hξ_mem, ?_⟩
    rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, ← norm_div]
    have heq_r : (ξ₀ - z₀) / (1 - z₀ * ξ₀) = s := by
      have h1 : 1 + s * z₀ ≠ 0 := by dsimp [z₀, s]; norm_num
      have h2 : 1 - z₀ ^ 2 ≠ 0 := by dsimp [z₀]; norm_num
      dsimp [ξ₀]; field_simp [h1, h2]; ring
    have heq : (ξ - z) / (1 - starRingEnd ℂ z * ξ) = (s : ℂ) := by
      simpa only [z, ξ, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
        ← Complex.ofReal_one, ← Complex.ofReal_div] using congrArg (Complex.ofReal) heq_r
    rw [heq, Complex.norm_real, Real.norm_of_nonneg (by dsimp [s]; norm_num)]
    dsimp [s, r]; norm_num
  let E : Set ℂ := pseudoDisk z r \ pseudoDisk ξ r
  have hE_meas : MeasurableSet E :=
    (measurableSet_pseudoDisk hz_mem r).diff (measurableSet_pseudoDisk hξ_mem r)
  let ω : ℂ → ℝ≥0∞ := fun w ↦ if w ∈ E then ENNReal.ofReal M else 1
  have hbdd := IsDiskA2Weight.of_bdd (ω := ω)
    (Measurable.ite hE_meas measurable_const measurable_const) (c₁ := 1) (c₂ := M) zero_lt_one
    (fun w _ ↦ by
      dsimp [ω]; split_ifs
      · exact ENNReal.ofReal_le_ofReal (by norm_num [M])
      · exact ENNReal.ofReal_one.le)
    (fun w _ ↦ by
      dsimp [ω]; split_ifs
      · exact le_rfl
      · exact ENNReal.one_le_ofReal.mpr (by norm_num [M]))
  have : IsDiskA2Weight ω := hbdd.1
  have ha2_le : diskA2Const ω ≤ (M + 1) ^ 2 / (4 * M) := by
    have hchar : diskA2Char ω ≤ ENNReal.ofReal ((M + 1) ^ 2 / (4 * M)) := by
      rw [diskA2Char_def]
      refine iSup_le fun a ↦ iSup_le fun ha ↦ iSup_le fun ρ ↦ iSup_le fun hρ ↦ ?_
      rw [ENNReal.div_le_iff_le_mul
          (Or.inl (pow_ne_zero 2 (diskAreaMeasure_diskBall_pos ha hρ.1).ne'))
          (Or.inl (ENNReal.pow_ne_top (diskAreaMeasure_diskBall_lt_top a ρ).ne))]
      set B := diskBall a ρ; have hm_B := measurableSet_diskBall a ρ
      set x : ℝ := Complex.diskAreaMeasure.real (B ∩ E)
      set y : ℝ := Complex.diskAreaMeasure.real (B \ E)
      have hx_eq : Complex.diskAreaMeasure (B ∩ E) = ENNReal.ofReal x := by
        dsimp [x]; rw [Measure.real_def, ENNReal.ofReal_toReal (measure_lt_top _ _).ne]
      have hy_eq : Complex.diskAreaMeasure (B \ E) = ENNReal.ofReal y := by
        dsimp [y]; rw [Measure.real_def, ENNReal.ofReal_toReal (measure_lt_top _ _).ne]
      have hx_nn : 0 ≤ x := ENNReal.toReal_nonneg
      have hy_nn : 0 ≤ y := ENNReal.toReal_nonneg
      have hB_sum : Complex.diskAreaMeasure B = ENNReal.ofReal (x + y) := by
        rw [← measure_inter_add_sdiff B hE_meas, hx_eq, hy_eq, ← ENNReal.ofReal_add hx_nn hy_nn]
      have hpiece : ∀ (ψ : ℂ → ℝ≥0∞) (a₁ a₂ : ℝ), 0 ≤ a₁ → 0 ≤ a₂ →
          (∀ w ∈ E, ψ w = ENNReal.ofReal a₁) → (∀ w ∉ E, ψ w = ENNReal.ofReal a₂) →
          Complex.diskWeightMeasure ψ B = ENNReal.ofReal (a₁ * x + a₂ * y) := by
        intro ψ a₁ a₂ ha₁ ha₂ h1 h2
        have hI1 : ∫⁻ w in B ∩ E, ψ w ∂Complex.diskAreaMeasure =
            ENNReal.ofReal a₁ * Complex.diskAreaMeasure (B ∩ E) := by
          rw [setLIntegral_congr_fun (hm_B.inter hE_meas) (g := fun _ ↦ ENNReal.ofReal a₁)
              (fun w hw ↦ h1 w hw.2), setLIntegral_const]
        have hI2 : ∫⁻ w in B \ E, ψ w ∂Complex.diskAreaMeasure =
            ENNReal.ofReal a₂ * Complex.diskAreaMeasure (B \ E) := by
          rw [setLIntegral_congr_fun (hm_B.diff hE_meas) (g := fun _ ↦ ENNReal.ofReal a₂)
              (fun w hw ↦ h2 w hw.2), setLIntegral_const]
        rw [← measure_inter_add_sdiff B hE_meas,
          diskWeightMeasure_apply_eq_setLIntegral _ (hm_B.inter hE_meas),
          diskWeightMeasure_apply_eq_setLIntegral _ (hm_B.diff hE_meas),
          hI1, hI2, hx_eq, hy_eq, ← ENNReal.ofReal_mul ha₁, ← ENNReal.ofReal_mul ha₂,
          ← ENNReal.ofReal_add (mul_nonneg ha₁ hx_nn) (mul_nonneg ha₂ hy_nn)]
      have hω_B : Complex.diskWeightMeasure ω B = ENNReal.ofReal (M * x + y) := by
        simpa only [one_mul] using hpiece ω M 1 (by norm_num [M]) zero_le_one
          (fun w hw ↦ by dsimp [ω]; exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hw))
          (fun w hw ↦ by
            dsimp [ω]; rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hw h), ENNReal.ofReal_one])
      have hωi_B : Complex.diskWeightMeasure ω⁻¹ B = ENNReal.ofReal (M⁻¹ * x + y) := by
        simpa only [one_mul] using hpiece ω⁻¹ M⁻¹ 1 (inv_nonneg.mpr (by norm_num [M])) zero_le_one
          (fun w hw ↦ by
            dsimp [ω]
            rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hw),
              ENNReal.ofReal_inv_of_pos (by norm_num [M])])
          (fun w hw ↦ by
            dsimp [ω]
            rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hw h), inv_one, ENNReal.ofReal_one])
      rw [hω_B, hωi_B, hB_sum, ← ENNReal.ofReal_pow (add_nonneg hx_nn hy_nn),
        ← ENNReal.ofReal_mul (add_nonneg (mul_nonneg (by norm_num [M]) hx_nn) hy_nn),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hM_pos : (0 : ℝ) < M := by norm_num [M]
      have hdiff : ((M + 1) ^ 2 / (4 * M)) * (x + y) ^ 2 - (M * x + y) * (M⁻¹ * x + y) =
          (M - 1) ^ 2 / (4 * M) * (x - y) ^ 2 := by field_simp [hM_pos.ne']; ring
      nlinarith [sq_nonneg (x - y), div_nonneg (sq_nonneg (M - 1)) (by positivity : 0 ≤ 4 * M)]
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hchar
    rwa [ENNReal.toReal_ofReal (by positivity), ← diskA2Const_def] at htr
  let cz := TauCeti.pseudoHyperbolicCenter z r
  let Rz := TauCeti.pseudoHyperbolicRadius z r
  let cx := TauCeti.pseudoHyperbolicCenter ξ r
  let Rx := TauCeti.pseudoHyperbolicRadius ξ r
  have hcz_eq : cz = (((1 - r ^ 2) / (1 - r ^ 2 * z₀ ^ 2) * z₀ : ℝ) : ℂ) := by
    dsimp [cz, z]; rw [TauCeti.pseudoHyperbolicCenter_def, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Complex.real_smul, ← Complex.ofReal_mul]
  have hcz_val : cz.re = (1 - r ^ 2) / (1 - r ^ 2 * z₀ ^ 2) * z₀ := hcz_eq ▸ Complex.ofReal_re _
  have hcz_im : cz.im = 0 := hcz_eq ▸ Complex.ofReal_im _
  have hRz_val : Rz = r * (1 - z₀ ^ 2) / (1 - r ^ 2 * z₀ ^ 2) := by
    dsimp [Rz, z]; rw [TauCeti.pseudoHyperbolicRadius_def, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
  have hcx_eq : cx = (((1 - r ^ 2) / (1 - r ^ 2 * ξ₀ ^ 2) * ξ₀ : ℝ) : ℂ) := by
    dsimp [cx, ξ]; rw [TauCeti.pseudoHyperbolicCenter_def, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Complex.real_smul, ← Complex.ofReal_mul]
  have hcx_val : cx.re = (1 - r ^ 2) / (1 - r ^ 2 * ξ₀ ^ 2) * ξ₀ := hcx_eq ▸ Complex.ofReal_re _
  have hcx_im : cx.im = 0 := hcx_eq ▸ Complex.ofReal_im _
  have hRx_val : Rx = r * (1 - ξ₀ ^ 2) / (1 - r ^ 2 * ξ₀ ^ 2) := by
    dsimp [Rx, ξ]; rw [TauCeti.pseudoHyperbolicRadius_def, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
  let x₀ : ℝ := 9998999 / 10 ^ 7
  let x₁ : ℝ := 999916 / 10 ^ 6
  let x₂ : ℝ := 999940 / 10 ^ 6
  let y₀ : ℝ := 28 / 10 ^ 6
  let y₁ : ℝ := 3201 / 10 ^ 8
  have hsub_boxes : pseudoDisk z r ∩ pseudoDisk ξ r ⊆
      {w : ℂ | w.re ∈ Set.Icc x₀ x₁ ∧ w.im ∈ Set.Icc (-y₀) y₀} ∪
      {w : ℂ | w.re ∈ Set.Icc x₁ x₂ ∧ w.im ∈ Set.Icc (-y₁) y₁} := fun w ⟨hwz, hwξ⟩ ↦ by
    have hRz_nn : 0 ≤ Rz := by rw [hRz_val]; dsimp [z₀, r]; norm_num
    have hRx_nn : 0 ≤ Rx := by rw [hRx_val]; dsimp [ξ₀, z₀, s, r]; norm_num
    rw [pseudoDisk_eq_ball hz_mem (by norm_num [r]) (by norm_num [r]), mem_ball_iff_norm,
      ← sq_lt_sq₀ (norm_nonneg _) hRz_nn] at hwz
    rw [pseudoDisk_eq_ball hξ_mem (by norm_num [r]) (by norm_num [r]), mem_ball_iff_norm,
      ← sq_lt_sq₀ (norm_nonneg _) hRx_nn] at hwξ
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hcz_im, sub_zero]
      at hwz
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hcx_im, sub_zero]
      at hwξ
    have hnum_lt1 : (w.re - cz.re) ^ 2 < Rz ^ 2 := by nlinarith [sq_nonneg w.im]
    have hnum_lt2 : (w.re - cx.re) ^ 2 < Rx ^ 2 := by nlinarith [sq_nonneg w.im]
    have hw_hi : w.re ≤ x₂ := by
      have h1 : cz.re + Rz ≤ x₂ := by rw [hcz_val, hRz_val]; dsimp [z₀, r, x₂]; norm_num
      have h2 : w.re - cz.re ≤ Rz := by nlinarith [sq_nonneg (w.re - cz.re - Rz)]
      linarith
    have hw_lo : x₀ ≤ w.re := by
      have h1 : x₀ ≤ cx.re - Rx := by rw [hcx_val, hRx_val]; dsimp [ξ₀, z₀, s, r, x₀]; norm_num
      have h2 : -Rx ≤ w.re - cx.re := by nlinarith [sq_nonneg (w.re - cx.re + Rx)]
      linarith
    have hw_im1 : |w.im| ≤ y₁ := by
      have hRx_y1 : Rx ^ 2 ≤ y₁ ^ 2 := by rw [hRx_val]; dsimp [ξ₀, z₀, s, r, y₁]; norm_num
      have hsq : w.im ^ 2 ≤ y₁ ^ 2 := by nlinarith [sq_nonneg (w.re - cx.re)]
      rw [← sq_le_sq₀ (abs_nonneg w.im) (by norm_num [y₁]), sq_abs]; exact hsq
    by_cases hw_mid : w.re ≤ x₁
    · left; refine ⟨⟨hw_lo, hw_mid⟩, abs_le.mp ?_⟩
      have hcx_ge : x₁ ≤ cx.re := by rw [hcx_val]; dsimp [ξ₀, z₀, s, r, x₁]; norm_num
      have hsq_re : (cx.re - x₁) ^ 2 ≤ (w.re - cx.re) ^ 2 := by nlinarith
      have hrem : Rx ^ 2 - (cx.re - x₁) ^ 2 ≤ y₀ ^ 2 := by
        rw [hcx_val, hRx_val]; dsimp [ξ₀, z₀, s, r, x₁, y₀]; norm_num
      have hsq : w.im ^ 2 ≤ y₀ ^ 2 := by nlinarith
      rw [← sq_le_sq₀ (abs_nonneg w.im) (by norm_num [y₀]), sq_abs]; exact hsq
    · right; push Not at hw_mid; exact ⟨⟨hw_mid.le, hw_hi⟩, abs_le.mp hw_im1⟩
  have hinter_le : Complex.diskAreaMeasure.real (pseudoDisk z r ∩ pseudoDisk ξ r) ≤
      ((x₁ - x₀) * (2 * y₀) + (x₂ - x₁) * (2 * y₁)) / 3.1415 := by
    have hm1 := (measure_mono (μ := Complex.diskAreaMeasure) hsub_boxes).trans
      (measure_union_le _ _)
    have hb0 := diskAreaMeasure_rect_le x₀ x₁ (-y₀) y₀ (by dsimp [x₀, x₁]; norm_num)
      (by dsimp [y₀]; norm_num)
    have hb1 := diskAreaMeasure_rect_le x₁ x₂ (-y₁) y₁ (by dsimp [x₁, x₂]; norm_num)
      (by dsimp [y₁]; norm_num)
    have hsum := hm1.trans (add_le_add hb0 hb1)
    rw [show y₀ - -y₀ = 2 * y₀ by ring, show y₁ - -y₁ = 2 * y₁ by ring,
      ← ENNReal.ofReal_add (by positivity) (by positivity)] at hsum
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum
    rw [← Measure.real_def, ENNReal.toReal_ofReal (by positivity)] at htr
    linarith
  have hE_ge : Rz ^ 2 - Complex.diskAreaMeasure.real (pseudoDisk z r ∩ pseudoDisk ξ r) ≤
      Complex.diskAreaMeasure.real E := by
    have hsub_u : pseudoDisk z r ⊆ E ∪ (pseudoDisk z r ∩ pseudoDisk ξ r) := fun w hw ↦ by
      by_cases h : w ∈ pseudoDisk ξ r
      · exact Or.inr ⟨hw, h⟩
      · exact Or.inl ⟨hw, h⟩
    have hmu := (measure_mono (μ := Complex.diskAreaMeasure) hsub_u).trans (measure_union_le _ _)
    rw [diskAreaMeasure_pseudoDisk hz_mem (by norm_num [r]) (by norm_num [r])] at hmu
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨(measure_lt_top _ _).ne, (measure_lt_top _ _).ne⟩) hmu
    rw [ENNReal.toReal_add (measure_lt_top _ _).ne (measure_lt_top _ _).ne,
      ENNReal.toReal_ofReal (sq_nonneg _), ← Measure.real_def, ← Measure.real_def] at htr
    linarith
  have hDz_w : M * Complex.diskAreaMeasure.real E ≤
      (Complex.diskWeightMeasure ω).real (pseudoDisk z r) := by
    have h1 : Complex.diskWeightMeasure ω E ≤ Complex.diskWeightMeasure ω (pseudoDisk z r) :=
      measure_mono Set.sdiff_subset
    have h2 : Complex.diskWeightMeasure ω E =
        ENNReal.ofReal M * Complex.diskAreaMeasure E := by
      rw [diskWeightMeasure_apply_eq_setLIntegral _ hE_meas,
        setLIntegral_congr_fun hE_meas (g := fun _ ↦ ENNReal.ofReal M)
          (fun w hw ↦ by dsimp [ω]; exact ite_eq_left_iff.mpr fun hne ↦ False.elim (hne hw)),
        setLIntegral_const]
    rw [h2] at h1
    have htr := ENNReal.toReal_mono (diskWeightMeasure_pseudoDisk_lt_top ω z r).ne h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num [M]), ← Measure.real_def,
      ← Measure.real_def] at htr
    exact htr
  have hDξ_w : (Complex.diskWeightMeasure ω).real (pseudoDisk ξ r) = Rx ^ 2 := by
    have h1 : Complex.diskWeightMeasure ω (pseudoDisk ξ r) =
        Complex.diskAreaMeasure (pseudoDisk ξ r) := by
      rw [diskWeightMeasure_apply_eq_setLIntegral _ (measurableSet_pseudoDisk hξ_mem r),
        setLIntegral_congr_fun (measurableSet_pseudoDisk hξ_mem r) (g := fun _ ↦ 1) (fun w hw ↦ by
          have hne : w ∉ E := fun h ↦ h.2 hw
          dsimp [ω]; exact ite_eq_right_iff.mpr fun hmem ↦ False.elim (hne hmem)),
        setLIntegral_one]
    rw [Measure.real_def, h1,
      diskAreaMeasure_pseudoDisk hξ_mem (by norm_num [r]) (by norm_num [r]),
      ENNReal.toReal_ofReal (sq_nonneg _)]
  have hnum_gap : 8 * ((M + 1) ^ 2 / (4 * M)) * Rx ^ 2 <
      M * (Rz ^ 2 - ((x₁ - x₀) * (2 * y₀) + (x₂ - x₁) * (2 * y₁)) / 3.1415) := by
    rw [hRx_val, hRz_val]; dsimp [M, ξ₀, z₀, s, r, x₀, x₁, x₂, y₀, y₁]; norm_num
  have hlhs_le : 8 * diskA2Const ω * (Complex.diskWeightMeasure ω).real (pseudoDisk ξ r) ≤
      8 * ((M + 1) ^ 2 / (4 * M)) * Rx ^ 2 := by
    rw [hDξ_w]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha2_le (by norm_num)) (sq_nonneg _)
  have hrhs_ge : M * (Rz ^ 2 - ((x₁ - x₀) * (2 * y₀) + (x₂ - x₁) * (2 * y₁)) / 3.1415) ≤
      (Complex.diskWeightMeasure ω).real (pseudoDisk z r) :=
    (mul_le_mul_of_nonneg_left (by linarith) (by norm_num [M])).trans hDz_w
  exact ⟨ω, ‹IsDiskA2Weight ω›, r, by norm_num [r], by norm_num [r], z, hz_mem, ξ, hξ_in,
    hlhs_le.trans_lt (hnum_gap.trans_le hrhs_ge)⟩

/-! ### 4. Remark below Theorem 2.4: Unweighted Kernel Bounds & Formalization Note 2 -/

/-- **Formalization Note 2 (`main.tex:288`)**: For every `r₀ ∈ (0, 1 / 4]`, the claimed lower bound
`(1 / 2) / (1 - ‖lam‖)^2` fails on `D(lam, r)` for some `r ∈ (0, r₀]`. -/
theorem unweightedKernel_lower_half_false {r₀ : ℝ} (hr₀ : r₀ ∈ Set.Ioc (0 : ℝ) (1 / 4)) :
    ∃ r ∈ Set.Ioc (0 : ℝ) r₀, ∃ lam ∈ Metric.ball (0 : ℂ) 1, ∃ z ∈ pseudoDisk lam r,
      ‖Complex.harmonicBergmanKernel lam z‖ < (1 / 2 : ℝ) / (1 - ‖lam‖) ^ 2 := by
  have hr₀_pos : 0 < r₀ := hr₀.1
  have hr₀_le : r₀ ≤ 1 / 4 := hr₀.2
  let l₀ : ℝ := 1 - r₀ / 16
  let z₀ : ℝ := (l₀ - r₀ / 2) / (1 - (r₀ / 2) * l₀)
  let lam : ℂ := (l₀ : ℂ)
  let z : ℂ := (z₀ : ℂ)
  have hl_pos : 0 < l₀ := by dsimp [l₀]; linarith
  have hl_lt : l₀ < 1 := by dsimp [l₀]; linarith
  have hlam_norm : ‖lam‖ = l₀ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hl_pos.le]
  have hlam_mem : lam ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hlam_norm]; exact hl_lt
  have hz_den_pos : 0 < 1 - (r₀ / 2) * l₀ := by nlinarith
  have hz_mem : z ∈ Metric.ball (0 : ℂ) 1 := by
    have hm := TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (a := ((r₀ / 2 : ℝ) : ℂ))
      (by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith) hlam_mem
    have heq : (lam - ((r₀ / 2 : ℝ) : ℂ)) / (1 - starRingEnd ℂ ((r₀ / 2 : ℝ) : ℂ) * lam) = z := by
      simp only [lam, z, z₀, Complex.conj_ofReal, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
        ← Complex.ofReal_one, ← Complex.ofReal_div]
    dsimp only at hm; rwa [heq] at hm
  have h1r : 1 - l₀ * z₀ = (1 - l₀ ^ 2) / (1 - (r₀ / 2) * l₀) := by
    dsimp [z₀]; rw [mul_div_assoc', one_sub_div hz_den_pos.ne']; congr 1; ring
  have hz_in : z ∈ pseudoDisk lam r₀ := by
    rw [mem_pseudoDisk_iff]; refine ⟨hz_mem, ?_⟩
    rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, ← norm_div]
    have hnum : z₀ - l₀ = (-(r₀ / 2) * (1 - l₀ ^ 2)) / (1 - (r₀ / 2) * l₀) := by
      dsimp [z₀]; rw [eq_div_iff hz_den_pos.ne', sub_mul, div_mul_cancel₀ _ hz_den_pos.ne']; ring
    have heq_r : (z₀ - l₀) / (1 - l₀ * z₀) = -(r₀ / 2) := by
      rw [hnum, h1r, div_div_div_cancel_right₀ hz_den_pos.ne',
        mul_div_cancel_right₀ _ (by nlinarith : 1 - l₀ ^ 2 ≠ 0)]
    have heq : (z - lam) / (1 - starRingEnd ℂ lam * z) = ((-(r₀ / 2) : ℝ) : ℂ) := by
      simpa only [z, lam, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
        ← Complex.ofReal_one, ← Complex.ofReal_div] using congrArg (Complex.ofReal) heq_r
    rw [heq, Complex.norm_real, norm_neg, Real.norm_of_nonneg (by positivity)]; linarith
  refine ⟨r₀, ⟨hr₀_pos, le_rfl⟩, lam, hlam_mem, z, hz_in, ?_⟩
  let x : ℝ := (1 - (r₀ / 2) * l₀) / (1 - l₀ ^ 2)
  have h1l_sq : 0 < 1 - l₀ ^ 2 := by nlinarith
  have hx_gt_one : 1 < x := by
    dsimp [x]; rw [one_lt_div h1l_sq]
    have : l₀ ^ 2 - (r₀ / 2) * l₀ = (1 - r₀ / 16) * (1 - 9 / 16 * r₀) := by dsimp [l₀]; ring
    nlinarith [show 0 < 1 - 9 / 16 * r₀ by linarith, show r₀ / 16 < 1 by linarith]
  have hx_lt_half : x < (1 / 2) / (1 - l₀) := by
    have h1l : 0 < 1 - l₀ := sub_pos.mpr hl_lt
    dsimp [x]; rw [div_lt_div_iff₀ h1l_sq h1l]
    have hid : (1 - r₀ / 2 * l₀) * (1 - l₀) - 1 / 2 * (1 - l₀ ^ 2) =
        -(r₀ ^ 2 / 512) * (15 - r₀) := by dsimp [l₀]; ring
    have hneg : -(r₀ ^ 2 / 512) * (15 - r₀) < 0 := by nlinarith
    linarith
  have hker_eq : Complex.harmonicBergmanKernel lam z = ((2 * x ^ 2 - 1 : ℝ) : ℂ) := by
    have h1 : 1 - star lam * z = (((1 - l₀ ^ 2) / (1 - (r₀ / 2) * l₀) : ℝ) : ℂ) := by
      simpa only [lam, z, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        ← Complex.ofReal_sub, ← Complex.ofReal_one] using congrArg (Complex.ofReal) h1r
    have h2 : 1 - lam * star z = 1 - star lam * z := by
      simp only [lam, z, Complex.star_def, Complex.conj_ofReal]
    rw [Complex.harmonicBergmanKernel_eq_inv_sq, h2, h1, ← Complex.ofReal_inv, inv_div]
    dsimp [x]; push_cast; ring
  rw [hker_eq, Complex.norm_real, Real.norm_of_nonneg (by nlinarith [sq_nonneg x]), hlam_norm]
  have h2x : 2 * x ^ 2 < (1 / 2 : ℝ) / (1 - l₀) ^ 2 := by
    have hsq : x ^ 2 < ((1 / 2) / (1 - l₀)) ^ 2 :=
      pow_lt_pow_left₀ hx_lt_half (by positivity) (by norm_num)
    have hid : 2 * (((1 / 2 : ℝ) / (1 - l₀)) ^ 2) = (1 / 2 : ℝ) / (1 - l₀) ^ 2 := by ring
    linarith
  linarith

private lemma one_sub_star_mul_inv_eq_moebius (lam z : ℂ) (hlam : ‖lam‖ < 1)
    (hden : 1 - star lam * z ≠ 0) :
    (1 - star lam * z)⁻¹ =
      (1 - star lam * ((lam - z) / (1 - star lam * z))) / ((1 - ‖lam‖ ^ 2 : ℝ) : ℂ) := by
  have h1lam : ((1 - ‖lam‖ ^ 2 : ℝ) : ℂ) = 1 - star lam * lam := by
    rw [Complex.star_def, Complex.conj_mul']; push_cast; ring
  have h1lam_ne : ((1 - ‖lam‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by nlinarith [norm_nonneg lam])
  have hne : 1 - star lam * lam ≠ 0 := h1lam ▸ h1lam_ne
  rw [h1lam]; field_simp [hden, hne]; ring

/-- **Repaired Remark below Theorem 2.4 (`main.tex:287–289`)**: With `r₀ = 1 / 4`, for all
`r ∈ (0, 1 / 4]`, `lam ∈ 𝔻`, and `z ∈ D(lam, r)`,
`(1 / 4) / (1 - ‖lam‖)^2 ≤ ‖R_lam(z)‖ ≤ 3 / (1 - ‖lam‖)^2`. -/
theorem unweightedKernel_norm_bounds {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) (1 / 4))
    {lam z : ℂ} (hlam : lam ∈ Metric.ball (0 : ℂ) 1) (hz : z ∈ pseudoDisk lam r) :
    (1 / 4 : ℝ) / (1 - ‖lam‖) ^ 2 ≤ ‖Complex.harmonicBergmanKernel lam z‖ ∧
      ‖Complex.harmonicBergmanKernel lam z‖ ≤ (3 : ℝ) / (1 - ‖lam‖) ^ 2 := by
  have hlam_n : ‖lam‖ < 1 := mem_ball_zero_iff.mp hlam
  have hz_mem : z ∈ Metric.ball (0 : ℂ) 1 := ((mem_pseudoDisk_iff lam z r).mp hz).1
  have hden : 1 - star lam * z ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_ball_zero_iff.mp hz_mem).le hlam_n
  set w : ℂ := (lam - z) / (1 - star lam * z)
  set u : ℂ := star lam * w
  set s : ℝ := ‖lam‖
  have hs0 : 0 ≤ s := norm_nonneg lam
  have hs1 : s < 1 := hlam_n
  have hw_lt : ‖w‖ < 1 / 4 := by
    have hph : TauCeti.pseudoHyperbolicExpr z lam < r := ((mem_pseudoDisk_iff lam z r).mp hz).2
    have hwn : ‖w‖ = TauCeti.pseudoHyperbolicExpr z lam := by
      dsimp [w]; rw [norm_div, TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, norm_sub_rev]
    exact hwn ▸ hph.trans_le hr.2
  have hu_le : ‖u‖ ≤ s / 4 := by
    have hmul := mul_le_mul_of_nonneg_left hw_lt.le hs0
    dsimp [u]; simp only [norm_mul, Complex.norm_conj]; change s * ‖w‖ ≤ s / 4; linarith
  have hu_lt4 : ‖u‖ < 1 / 4 := by
    dsimp [u]; simp only [norm_mul, Complex.norm_conj]; nlinarith [norm_nonneg w]
  have hker_eq : Complex.harmonicBergmanKernel lam z =
      (((2 * ((1 - u) ^ 2).re - (1 - s ^ 2) ^ 2) / (1 - s ^ 2) ^ 2 : ℝ) : ℂ) := by
    have hinv : (1 - star lam * z)⁻¹ = (1 - u) / ((1 - s ^ 2 : ℝ) : ℂ) :=
      one_sub_star_mul_inv_eq_moebius lam z hlam_n hden
    have hinv2 : (1 - lam * star z)⁻¹ = starRingEnd ℂ ((1 - star lam * z)⁻¹) := by
      simp only [map_inv₀, map_sub, map_one, map_mul, RingHomCompTriple.comp_apply,
        RingHom.id_apply, Complex.star_def, mul_comm]
    rw [Complex.harmonicBergmanKernel_eq_inv_sq, hinv2, ← map_pow, hinv, div_pow,
      ← Complex.ofReal_pow, map_div₀, Complex.conj_ofReal, ← add_div, Complex.add_conj]
    have hs_ne : (1 : ℂ) - (s : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (by nlinarith : 1 - s ^ 2 ≠ 0)
    push_cast; field_simp [hs_ne]
  have hre_lb : (1 - ‖u‖) ^ 2 ≤ ((1 - u) ^ 2).re := by
    have hid : ((1 - u) ^ 2).re - (1 - ‖u‖) ^ 2 = 2 * (‖u‖ - u.re) * (1 - u.re - ‖u‖) := by
      have hsq : u.im ^ 2 = ‖u‖ ^ 2 - u.re ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [sq, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        zero_sub]
      linear_combination -hsq
    have h1 : 0 ≤ ‖u‖ - u.re := sub_nonneg.mpr (Complex.re_le_norm u)
    have h2 : 0 ≤ 1 - u.re - ‖u‖ := by linarith [Complex.re_le_norm u, hu_lt4]
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h1) h2]
  have hre_lb_s : (1 - s / 4) ^ 2 ≤ ((1 - u) ^ 2).re :=
    (pow_le_pow_left₀ (by linarith) (by linarith) 2).trans hre_lb
  have hnum_lb : (1 / 4 : ℝ) * (1 + s) ^ 2 ≤ 2 * ((1 - u) ^ 2).re - (1 - s ^ 2) ^ 2 := by
    have hpoly : 2 * (1 - s / 4) ^ 2 - (1 - s ^ 2) ^ 2 - (1 / 4) * (1 + s) ^ 2 =
        3 / 4 * (1 - s) ^ 2 + s ^ 2 * (9 / 8 - s ^ 2) := by ring
    linarith [show (0 : ℝ) < 3 / 4 * (1 - s) ^ 2 by positivity,
      mul_nonneg (sq_nonneg s) (by nlinarith : 0 ≤ 9 / 8 - s ^ 2)]
  have hnum_pos : 0 < 2 * ((1 - u) ^ 2).re - (1 - s ^ 2) ^ 2 := by
    linarith [show (0 : ℝ) < (1 / 4) * (1 + s) ^ 2 by positivity]
  have hre_ub : ((1 - u) ^ 2).re ≤ (1 + s / 4) ^ 2 := by
    have h1 : ((1 - u) ^ 2).re ≤ (1 - u.re) ^ 2 := by
      rw [sq, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        zero_sub]
      nlinarith [sq_nonneg u.im]
    have h2 : |1 - u.re| ≤ 1 + s / 4 := by
      have hure : |u.re| ≤ s / 4 := (Complex.abs_re_le_norm u).trans hu_le
      rw [abs_le]; constructor <;> linarith [abs_le.mp hure]
    exact h1.trans (by rw [← sq_abs (1 - u.re)]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2)
  have hnum_ub : 2 * ((1 - u) ^ 2).re - (1 - s ^ 2) ^ 2 ≤ 3 * (1 + s) ^ 2 := by
    have hpoly : 3 * (1 + s) ^ 2 - (2 * (1 + s / 4) ^ 2 - (1 - s ^ 2) ^ 2) =
        2 + 5 * s + 7 / 8 * s ^ 2 + s ^ 4 := by ring
    linarith [show (0 : ℝ) ≤ 2 + 5 * s + 7 / 8 * s ^ 2 + s ^ 4 by positivity]
  rw [hker_eq, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hnum_pos.le (sq_nonneg _)),
    show (1 - s ^ 2) ^ 2 = (1 - s) ^ 2 * (1 + s) ^ 2 by ring]
  have h1ms : 0 < (1 - s) ^ 2 := sq_pos_of_pos (sub_pos.mpr hs1)
  have h1ps : 0 < (1 + s) ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ h1ms (mul_pos h1ms h1ps)]; nlinarith [hnum_lb]
  · rw [div_le_div_iff₀ (mul_pos h1ms h1ps) h1ms]; nlinarith [hnum_ub]

/-! ### 5. Lemma 2.8: Gradient and Weighted Oscillation Bounds -/

private lemma integrableOn_pow_pseudoDisk {f : ℂ → ℂ}
    (hf : InnerProductSpace.HarmonicOnNhd f (Metric.ball (0 : ℂ) 1))
    {ξ : ℂ} (hξ : ξ ∈ Metric.ball (0 : ℂ) 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (n : ℕ) (μ : Measure ℂ) [IsFiniteMeasure μ] :
    IntegrableOn (fun ζ ↦ ‖f ζ‖ ^ n) (pseudoDisk ξ r) μ := by
  set c := TauCeti.pseudoHyperbolicCenter ξ r
  set R := TauCeti.pseudoHyperbolicRadius ξ r
  have hcR := closedBall_pseudoHyperbolicCenter_subset_unitDisc hξ hr0 hr1
  have hcont := (hf.continuousOn.mono hcR).norm.pow n
  obtain ⟨M, hM⟩ := (isCompact_closedBall c R).exists_bound_of_continuousOn hcont
  have hpd_sub : pseudoDisk ξ r ⊆ Metric.closedBall c R := by
    rw [pseudoDisk_eq_ball hξ hr0 hr1.le]; exact Metric.ball_subset_closedBall
  exact IntegrableOn.of_bound (measure_lt_top _ _)
    ((hcont.mono hpd_sub).aestronglyMeasurable (measurableSet_pseudoDisk hξ r)) M
    (ae_restrict_of_forall_mem (measurableSet_pseudoDisk hξ r) fun ζ hζ ↦ by
      simpa only [Pi.pow_apply, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) n)] using
        hM ζ (hpd_sub hζ))

/-- **Lemma 2.8 (Part 1, `main.tex:414`)**: For `f` harmonic on `𝔻`, `ε ∈ (0, 1 / 16)`, and
`‖z‖ < ε`, `‖f z - f 0‖ ≤ C₁ ε ∫_{D(0, 1/4)} ‖f(w)‖ dA(w)`. -/
theorem norm_sub_eval_zero_le_pseudoDisk :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {f : ℂ → ℂ},
      InnerProductSpace.HarmonicOnNhd f (Metric.ball (0 : ℂ) 1) →
      ∀ {ε : ℝ}, ε ∈ Set.Ioo (0 : ℝ) (1 / 16) →
      ∀ {z : ℂ}, ‖z‖ < ε →
      ‖f z - f 0‖ ≤ C₁ * ε * ∫ w in pseudoDisk 0 (1 / 4), ‖f w‖ ∂Complex.diskAreaMeasure := by
  obtain ⟨C, hC, hfd⟩ := Complex.exists_fderiv_submean_diskAreaMeasure_const 1 zero_lt_one
  refine ⟨512 * C, by positivity, fun {f} hf {ε} hε {z} hz ↦ ?_⟩
  have hz_lt16 : ‖z‖ < 1 / 16 := hz.trans hε.2
  have hpd_eq : pseudoDisk 0 (1 / 4) = Metric.ball (0 : ℂ) (1 / 4) := by
    rw [pseudoDisk_eq_ball (by simp) (by norm_num) (by norm_num),
      TauCeti.pseudoHyperbolicCenter_zero_left, TauCeti.pseudoHyperbolicRadius_zero_left]
  have hf_int_pd : IntegrableOn (fun w ↦ ‖f w‖) (pseudoDisk 0 (1 / 4))
      Complex.diskAreaMeasure := by
    simpa only [pow_one] using integrableOn_pow_pseudoDisk
      hf (by simp) (by norm_num) (by norm_num) 1 Complex.diskAreaMeasure
  have hdiff : ∀ ξ ∈ Metric.closedBall (0 : ℂ) ‖z‖, DifferentiableAt ℝ f ξ := fun ξ hξ ↦
    (hf ξ (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hξ).trans_lt
      (hz_lt16.trans (by norm_num))))).1.differentiableAt (by norm_num)
  have hgrad_bd : ∀ ξ ∈ Metric.closedBall (0 : ℂ) ‖z‖,
      ‖fderiv ℝ f ξ‖ ≤ 512 * C * ∫ w in pseudoDisk 0 (1 / 4), ‖f w‖ ∂Complex.diskAreaMeasure := by
    intro ξ hξ
    have hξ16 : ‖ξ‖ < 1 / 16 := (mem_closedBall_zero_iff.mp hξ).trans_lt hz_lt16
    have hsub_pd : Metric.ball ξ (1 / 8) ⊆ pseudoDisk 0 (1 / 4) := fun w hw ↦ by
      rw [hpd_eq, mem_ball_zero_iff]
      have htri := norm_add_le (w - ξ) ξ; rw [sub_add_cancel] at htri
      linarith [mem_ball_iff_norm.mp hw]
    have hsub_disc : Metric.ball ξ (1 / 8) ⊆ Metric.ball (0 : ℂ) 1 :=
      hsub_pd.trans (pseudoDisk_subset_unitDisc 0 (1 / 4))
    have harea : Complex.diskAreaMeasure.real (Metric.ball ξ (1 / 8)) = 1 / 64 := by
      rw [Measure.real_def, diskAreaMeasure_ball_of_subset (by norm_num) hsub_disc,
        ENNReal.toReal_ofReal (by norm_num)]; norm_num
    have hint1 : IntegrableOn (fun w ↦ ‖f w‖ ^ (1 : ℝ)) (Metric.ball ξ (1 / 8))
        Complex.diskAreaMeasure := by
      simpa only [Real.rpow_one] using hf_int_pd.mono_set hsub_pd
    have hsub_mean := hfd f ξ (1 / 8) (by norm_num) hsub_disc (hf.mono hsub_disc) hint1
    simp only [Real.rpow_one, Real.rpow_neg_one, harea] at hsub_mean
    have hint_mono : ∫ w in Metric.ball ξ (1 / 8), ‖f w‖ ∂Complex.diskAreaMeasure ≤
        ∫ w in pseudoDisk 0 (1 / 4), ‖f w‖ ∂Complex.diskAreaMeasure :=
      setIntegral_mono_set hf_int_pd (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall hsub_pd)
    have hstep1 : ‖fderiv ℝ f ξ‖ ≤ 512 * C *
        ∫ w in Metric.ball ξ (1 / 8), ‖f w‖ ∂Complex.diskAreaMeasure := by
      have : C * (1 / 8 : ℝ)⁻¹ * (1 / 64 : ℝ)⁻¹ = 512 * C := by ring
      linarith
    exact hstep1.trans (mul_le_mul_of_nonneg_left hint_mono (by positivity))
  have hmvt := (convex_closedBall (0 : ℂ) ‖z‖).norm_image_sub_le_of_norm_fderiv_le hdiff hgrad_bd
    (mem_closedBall_self (norm_nonneg z)) (mem_closedBall_zero_iff.mpr le_rfl)
  rw [sub_zero] at hmvt
  have hint_nonneg : 0 ≤ ∫ w in pseudoDisk 0 (1 / 4), ‖f w‖ ∂Complex.diskAreaMeasure :=
    setIntegral_nonneg (measurableSet_pseudoDisk (by simp) (1 / 4)) fun _ _ ↦ norm_nonneg _
  exact hmvt.trans (by
    have hbd := mul_le_mul_of_nonneg_left hz.le
      (mul_nonneg (by positivity : 0 ≤ 512 * C) hint_nonneg)
    linarith)

/-- **Lemma 2.8 (Part 2, `main.tex:416`)**: Weighted $L^2(\omega)$ oscillation bound on
pseudohyperbolic discs `D(w, ε)` with explicit `diskA2Const ω` dependence. -/
theorem norm_sub_sq_le_pseudoDisk_weight :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] {f : ℂ → ℂ},
      InnerProductSpace.HarmonicOnNhd f (Metric.ball (0 : ℂ) 1) →
      ∀ {ε : ℝ}, ε ∈ Set.Ioo (0 : ℝ) (1 / 16) →
      ∀ {w ξ : ℂ}, w ∈ Metric.ball (0 : ℂ) 1 → ξ ∈ pseudoDisk w ε →
      ‖f w - f ξ‖ ^ 2 ≤ C₂ * diskA2Const ω * ε ^ 2 /
        (Complex.diskWeightMeasure ω).real (pseudoDisk ξ (1 / 4)) *
        ∫ ζ in pseudoDisk ξ (1 / 4), ‖f ζ‖ ^ 2 ∂Complex.diskWeightMeasure ω := by
  obtain ⟨C₁, hC₁, hpart1⟩ := norm_sub_eval_zero_le_pseudoDisk
  refine ⟨C₁ ^ 2 * (625 / 20736), by positivity, fun ω _ {f} hf {ε} hε {w ξ} hw hξ ↦ ?_⟩
  have hξ_mem : ξ ∈ Metric.ball (0 : ℂ) 1 := ((mem_pseudoDisk_iff w ξ ε).mp hξ).1
  have hξ_n : ‖ξ‖ < 1 := mem_ball_zero_iff.mp hξ_mem
  let φ : ℂ → ℂ := fun u ↦ (u - (-ξ)) / (1 - star (-ξ) * u)
  let ψ : ℂ → ℂ := fun ζ ↦ (ζ - ξ) / (1 - star ξ * ζ)
  have hφ_maps : MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (by simpa using hξ_n)
  have hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1) :=
    TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one (by simpa using hξ_n)
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1) :=
    TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hξ_n
  have hleft_ψ : LeftInvOn φ ψ (Metric.ball (0 : ℂ) 1) := by
    simpa [φ, ψ] using TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hξ_n
  have hleft_φ : LeftInvOn ψ φ (Metric.ball (0 : ℂ) 1) := by
    simpa [φ, ψ, neg_neg] using
      TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one (a := -ξ) (by simpa using hξ_n)
  have hg_harm : InnerProductSpace.HarmonicOnNhd (f ∘ φ) (Metric.ball (0 : ℂ) 1) :=
    Complex.harmonicOnNhd_comp_holomorphic isOpen_ball hf hφ_diff hφ_maps
  have hψw_norm : ‖ψ w‖ < ε := by
    have hw_in := (mem_pseudoDisk_iff ξ w ε).mp ((mem_pseudoDisk_comm hξ_mem hw ε).mp hξ)
    rw [show ‖ψ w‖ = TauCeti.pseudoHyperbolicExpr w ξ by
      dsimp [ψ]; rw [norm_div, TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm]]
    exact hw_in.2
  have hφ0 : φ 0 = ξ := by simp [φ]
  have hφψw : φ (ψ w) = w := hleft_ψ hw
  have hstep1 := hpart1 hg_harm hε hψw_norm
  simp only [Function.comp_apply, hφψw, hφ0] at hstep1
  have himg : ψ '' pseudoDisk ξ (1 / 4) = pseudoDisk 0 (1 / 4) := by
    have hpd0 : pseudoDisk 0 (1 / 4) = Metric.ball (0 : ℂ) (1 / 4) := by
      rw [pseudoDisk_eq_ball (by simp) (by norm_num) (by norm_num),
        TauCeti.pseudoHyperbolicCenter_zero_left, TauCeti.pseudoHyperbolicRadius_zero_left]
    rw [hpd0]; ext u; simp only [mem_image, mem_pseudoDisk_iff, mem_ball_zero_iff]
    refine ⟨fun ⟨ζ, ⟨_, hζ2⟩, hζu⟩ ↦ ?_, fun hu ↦ ?_⟩
    · rw [← hζu, show ‖ψ ζ‖ = TauCeti.pseudoHyperbolicExpr ζ ξ by
        dsimp [ψ]; rw [norm_div, TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm]]
      exact hζ2
    · have hu1 : u ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
      refine ⟨φ u, ⟨mem_ball_zero_iff.mp (hφ_maps hu1), ?_⟩, hleft_φ hu1⟩
      rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm (φ u) ξ, ← norm_div]
      change ‖ψ (φ u)‖ < 1 / 4; rwa [hleft_φ hu1]
  have hm_pdξ := measurableSet_pseudoDisk hξ_mem (1 / 4)
  have hcov : ∫ u in pseudoDisk 0 (1 / 4), ‖f (φ u)‖ ∂Complex.diskAreaMeasure =
      ∫ ζ in pseudoDisk ξ (1 / 4), ‖deriv ψ ζ‖ ^ 2 * ‖f ζ‖ ∂Complex.diskAreaMeasure := by
    have hψ_inj : InjOn ψ (pseudoDisk ξ (1 / 4)) :=
      hleft_ψ.injOn.mono (pseudoDisk_subset_unitDisc ξ (1 / 4))
    have hψ_diff_at : ∀ ζ ∈ pseudoDisk ξ (1 / 4), DifferentiableAt ℂ ψ ζ := fun ζ hζ ↦
      hψ_diff.differentiableAt (isOpen_ball.mem_nhds ((pseudoDisk_subset_unitDisc ξ (1 / 4)) hζ))
    rw [Complex.setIntegral_diskAreaMeasure_eq (measurableSet_pseudoDisk (by simp) (1 / 4)),
      Complex.setIntegral_diskAreaMeasure_eq hm_pdξ,
      inter_eq_left.mpr (pseudoDisk_subset_unitDisc 0 (1 / 4)),
      inter_eq_left.mpr (pseudoDisk_subset_unitDisc ξ (1 / 4)), ← himg,
      TauCeti.integral_image_eq_integral_norm_deriv_sq_smul hψ_diff_at hm_pdξ hψ_inj]
    congr 1; refine setIntegral_congr_fun hm_pdξ fun ζ hζ ↦ ?_
    simp only [smul_eq_mul, hleft_ψ ((pseudoDisk_subset_unitDisc ξ (1 / 4)) hζ)]
  have hden_pd : ∀ ζ ∈ pseudoDisk ξ (1 / 4), 1 - star ξ * ζ ≠ 0 := fun ζ hζ ↦
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_ball_zero_iff.mp ((pseudoDisk_subset_unitDisc ξ (1 / 4)) hζ)).le hξ_n
  have hderiv_eq_pd : ∀ ζ ∈ pseudoDisk ξ (1 / 4),
      deriv ψ ζ = ((1 - ‖ξ‖ ^ 2 : ℝ) : ℂ) / (1 - star ξ * ζ) ^ 2 := fun ζ hζ ↦ by
    have hda : HasDerivAt ψ ((1 - star ξ * ξ) / (1 - star ξ * ζ) ^ 2) ζ := by
      simpa only [ψ, Complex.star_def] using
        TauCeti.hasDerivAt_unitDiscMoebiusFormula ξ ζ (hden_pd ζ hζ)
    rw [hda.deriv, Complex.star_def, Complex.conj_mul']; push_cast; ring
  set A := Complex.diskAreaMeasure.real (pseudoDisk ξ (1 / 4))
  have harea_pos : 0 < A := by
    dsimp [A]; rw [Measure.real_def]
    exact ENNReal.toReal_pos (diskAreaMeasure_pseudoDisk_pos hξ_mem (by norm_num)).ne'
      (measure_lt_top _ _).ne
  have hderiv_bd : ∀ ζ ∈ pseudoDisk ξ (1 / 4),
      ‖deriv ψ ζ‖ ^ 2 ≤ (25 / 144 : ℝ) / A := fun ζ hζ ↦ by
    have hden := hden_pd ζ hζ
    have h1ξ2 : 0 < 1 - ‖ξ‖ ^ 2 := by nlinarith [norm_nonneg ξ]
    have hmob_lt : ‖(ξ - ζ) / (1 - star ξ * ζ)‖ < 1 / 4 := by
      have h := ((mem_pseudoDisk_iff ξ ζ (1 / 4)).mp hζ).2
      rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm] at h
      rwa [norm_div, norm_sub_rev, Complex.star_def]
    have hinv_bd : ‖(1 - star ξ * ζ)⁻¹‖ ≤ (5 / 4) / (1 - ‖ξ‖ ^ 2) := by
      rw [one_sub_star_mul_inv_eq_moebius ξ ζ hξ_n hden, norm_div, Complex.norm_real,
        Real.norm_of_nonneg h1ξ2.le]
      refine div_le_div_of_nonneg_right ?_ h1ξ2.le
      calc ‖1 - star ξ * ((ξ - ζ) / (1 - star ξ * ζ))‖
        _ ≤ ‖(1 : ℂ)‖ + ‖star ξ * ((ξ - ζ) / (1 - star ξ * ζ))‖ := norm_sub_le _ _
        _ = 1 + ‖ξ‖ * ‖(ξ - ζ) / (1 - star ξ * ζ)‖ := by
            simp only [norm_one, norm_mul, norm_star]
        _ ≤ 1 + 1 * (1 / 4) := by nlinarith [norm_nonneg ξ]
        _ = 5 / 4 := by norm_num
    have hderiv_n : ‖deriv ψ ζ‖ ≤ (25 / 16) / (1 - ‖ξ‖ ^ 2) := by
      rw [hderiv_eq_pd ζ hζ, div_eq_mul_inv, ← inv_pow, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg h1ξ2.le]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hinv_bd 2
      calc (1 - ‖ξ‖ ^ 2) * ‖(1 - star ξ * ζ)⁻¹‖ ^ 2
        _ ≤ (1 - ‖ξ‖ ^ 2) * ((5 / 4) / (1 - ‖ξ‖ ^ 2)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq h1ξ2.le
        _ = (25 / 16) / (1 - ‖ξ‖ ^ 2) := by field_simp [h1ξ2.ne']; norm_num
    have harea_eq : A = ((1 - ‖ξ‖ ^ 2) / (1 - (1 / 16) * ‖ξ‖ ^ 2) * (1 / 4)) ^ 2 := by
      dsimp [A]; rw [Measure.real_def,
        diskAreaMeasure_pseudoDisk_explicit hξ_mem (by norm_num) (by norm_num),
        ENNReal.toReal_ofReal (sq_nonneg _)]; congr 2; ring
    have hrad_le : (1 - ‖ξ‖ ^ 2) / (1 - (1 / 16) * ‖ξ‖ ^ 2) * (1 / 4) ≤
        (4 / 15) * (1 - ‖ξ‖ ^ 2) := by
      have hden_ge : 15 / 16 ≤ 1 - (1 / 16 : ℝ) * ‖ξ‖ ^ 2 := by nlinarith [sq_nonneg ‖ξ‖]
      have hdiv : (1 - ‖ξ‖ ^ 2) / (1 - (1 / 16) * ‖ξ‖ ^ 2) ≤ (1 - ‖ξ‖ ^ 2) / (15 / 16) :=
        div_le_div_of_nonneg_left h1ξ2.le (by norm_num : (0 : ℝ) < 15 / 16) hden_ge
      linarith
    have harea_le : A ≤ ((4 / 15) * (1 - ‖ξ‖ ^ 2)) ^ 2 := by
      rw [harea_eq]
      exact pow_le_pow_left₀
        (mul_nonneg (div_nonneg h1ξ2.le (by nlinarith [sq_nonneg ‖ξ‖]))
          (by norm_num : (0 : ℝ) ≤ 1 / 4)) hrad_le 2
    refine (pow_le_pow_left₀ (norm_nonneg _) hderiv_n 2).trans ?_
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos h1ξ2) harea_pos]
    calc (25 / 16 : ℝ) ^ 2 * A
      _ ≤ (25 / 16 : ℝ) ^ 2 * ((4 / 15) * (1 - ‖ξ‖ ^ 2)) ^ 2 :=
          mul_le_mul_of_nonneg_left harea_le (by positivity)
      _ = (25 / 144 : ℝ) * (1 - ‖ξ‖ ^ 2) ^ 2 := by ring
  have hf_int_ξ :
      IntegrableOn (fun ζ ↦ ‖f ζ‖) (pseudoDisk ξ (1 / 4)) Complex.diskAreaMeasure := by
    simpa only [pow_one] using
      integrableOn_pow_pseudoDisk hf hξ_mem (by norm_num) (by norm_num) 1 Complex.diskAreaMeasure
  have hcov_le : ∫ u in pseudoDisk 0 (1 / 4), ‖f (φ u)‖ ∂Complex.diskAreaMeasure ≤
      (25 / 144 : ℝ) / A * ∫ ζ in pseudoDisk ξ (1 / 4), ‖f ζ‖ ∂Complex.diskAreaMeasure := by
    rw [hcov, ← integral_const_mul]
    let g : ℂ → ℂ := fun ζ ↦ ((1 - ‖ξ‖ ^ 2 : ℝ) : ℂ) / (1 - star ξ * ζ) ^ 2
    have hg_cont : ContinuousOn g (pseudoDisk ξ (1 / 4)) :=
      continuousOn_const.div
        ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).pow 2)
        fun ζ hζ ↦ pow_ne_zero 2 (hden_pd ζ hζ)
    have hg_meas : AEStronglyMeasurable (fun ζ ↦ ‖deriv ψ ζ‖ ^ 2 * ‖f ζ‖)
        (Complex.diskAreaMeasure.restrict (pseudoDisk ξ (1 / 4))) :=
      (((hg_cont.aestronglyMeasurable hm_pdξ).norm.pow 2).mul
        hf_int_ξ.aestronglyMeasurable).congr (ae_restrict_of_forall_mem hm_pdξ fun ζ hζ ↦ by
          dsimp only [g, Pi.mul_apply, Pi.pow_apply]; rw [hderiv_eq_pd ζ hζ])
    have hderiv_int : IntegrableOn (fun ζ ↦ ‖deriv ψ ζ‖ ^ 2 * ‖f ζ‖) (pseudoDisk ξ (1 / 4))
        Complex.diskAreaMeasure := by
      refine (hf_int_ξ.const_mul ((25 / 144 : ℝ) / A)).mono' hg_meas
        (ae_restrict_of_forall_mem hm_pdξ fun ζ hζ ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hderiv_bd ζ hζ) (norm_nonneg _)
    exact setIntegral_mono_on hderiv_int (hf_int_ξ.const_mul _) hm_pdξ fun ζ hζ ↦
      mul_le_mul_of_nonneg_right (hderiv_bd ζ hζ) (norm_nonneg _)
  let f_loc : ℂ → ℂ := (pseudoDisk ξ (1 / 4)).indicator f
  have hf_loc_mem : MemLp f_loc 2 (Complex.diskWeightMeasure ω) := by
    have hf2 := integrableOn_pow_pseudoDisk hf hξ_mem (r := 1 / 4) (by norm_num) (by norm_num) 2
      (Complex.diskWeightMeasure ω)
    have hm_loc : AEStronglyMeasurable f_loc (Complex.diskWeightMeasure ω) :=
      ((Complex.aestronglyMeasurable_diskWeightMeasure_of_continuousOn ω
        hf.continuousOn).indicator hm_pdξ)
    have hfin : ∫⁻ ζ, ‖f_loc ζ‖ₑ ^ (2 : ℝ) ∂Complex.diskWeightMeasure ω < ∞ := by
      have h1 : ∫⁻ ζ, ‖f_loc ζ‖ₑ ^ (2 : ℝ) ∂Complex.diskWeightMeasure ω = ENNReal.ofReal
          (∫ ζ in pseudoDisk ξ (1 / 4), ‖f ζ‖ ^ 2 ∂Complex.diskWeightMeasure ω) := by
        rw [ofReal_integral_eq_lintegral_ofReal hf2 (Eventually.of_forall fun _ ↦ sq_nonneg _),
          ← lintegral_indicator hm_pdξ]
        refine lintegral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
        by_cases hζ : ζ ∈ pseudoDisk ξ (1 / 4)
        · dsimp only [f_loc]
          rw [indicator_of_mem hζ, indicator_of_mem hζ, ENNReal.rpow_two, ← ofReal_norm,
            ENNReal.ofReal_pow (norm_nonneg _)]
        · dsimp only [f_loc]
          rw [indicator_of_notMem hζ, indicator_of_notMem hζ, eNorm_zero,
            ENNReal.zero_rpow_of_pos two_pos]
      rw [h1]; exact ENNReal.ofReal_lt_top
    rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hm_loc,
      ENNReal.toReal_ofNat]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin.ne
  have hcs_pd : (∫ ζ in pseudoDisk ξ (1 / 4), ‖f ζ‖ ∂Complex.diskAreaMeasure) ^ 2 ≤
      (∫ ζ in pseudoDisk ξ (1 / 4), ‖f ζ‖ ^ 2 ∂Complex.diskWeightMeasure ω) *
        (Complex.diskWeightMeasure ω⁻¹).real (pseudoDisk ξ (1 / 4)) := by
    have hcs := (setIntegral_norm_sq_le_weighted_mul_inv ω hm_pdξ hf_loc_mem).2
    have hlhs : ∫ ζ in pseudoDisk ξ (1 / 4), ‖f_loc ζ‖ ∂Complex.diskAreaMeasure =
        ∫ ζ in pseudoDisk ξ (1 / 4), ‖f ζ‖ ∂Complex.diskAreaMeasure :=
      setIntegral_congr_fun hm_pdξ fun ζ hζ ↦ by dsimp only [f_loc]; rw [indicator_of_mem hζ]
    have hrhs : ∫ ζ in pseudoDisk ξ (1 / 4), ‖f_loc ζ‖ ^ 2 ∂Complex.diskWeightMeasure ω =
        ∫ ζ in pseudoDisk ξ (1 / 4), ‖f ζ‖ ^ 2 ∂Complex.diskWeightMeasure ω :=
      setIntegral_congr_fun hm_pdξ fun ζ hζ ↦ by dsimp only [f_loc]; rw [indicator_of_mem hζ]
    rwa [hlhs, hrhs] at hcs
  set c := TauCeti.pseudoHyperbolicCenter ξ (1 / 4)
  set R := TauCeti.pseudoHyperbolicRadius ξ (1 / 4)
  have hcR_lt := TauCeti.norm_pseudoHyperbolicCenter_add_pseudoHyperbolicRadius_lt_one hξ_n
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
  have hR_pos : 0 < R := TauCeti.pseudoHyperbolicRadius_pos hξ_n
    (TauCeti.one_sub_sq_mul_sq_norm_pos hξ_n (by norm_num) (by norm_num)) (by norm_num)
  have ha2_pd : (Complex.diskWeightMeasure ω).real (pseudoDisk ξ (1 / 4)) *
      (Complex.diskWeightMeasure ω⁻¹).real (pseudoDisk ξ (1 / 4)) ≤ diskA2Const ω * A ^ 2 := by
    dsimp [A]
    rw [pseudoDisk_eq_ball hξ_mem (by norm_num) (by norm_num),
      ← diskBall_eq_ball_of_subset hcR_lt.le]
    exact diskWeightMeasure_real_mul_inv_le_diskA2Const ω
      (mem_ball_zero_iff.mpr (by linarith)) ⟨hR_pos, by linarith [norm_nonneg c]⟩
  have hw_pos : 0 < (Complex.diskWeightMeasure ω).real (pseudoDisk ξ (1 / 4)) := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos (diskWeightMeasure_pseudoDisk_pos ω hξ_mem (by norm_num)).ne'
      (diskWeightMeasure_pseudoDisk_lt_top ω ξ (1 / 4)).ne
  have hcomb : ‖f w - f ξ‖ ≤ C₁ * ε *
      ((25 / 144 : ℝ) / A * ∫ ζ in pseudoDisk ξ (1 / 4), ‖f ζ‖ ∂Complex.diskAreaMeasure) :=
    hstep1.trans (mul_le_mul_of_nonneg_left hcov_le (mul_nonneg hC₁.le hε.1.le))
  have hcoef2 : 0 ≤ C₁ ^ 2 * (625 / 20736 : ℝ) * ε ^ 2 := by positivity
  have ha2_div : (Complex.diskWeightMeasure ω⁻¹).real (pseudoDisk ξ (1 / 4)) / A ^ 2 ≤
      diskA2Const ω / (Complex.diskWeightMeasure ω).real (pseudoDisk ξ (1 / 4)) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos harea_pos) hw_pos,
      mul_comm ((Complex.diskWeightMeasure ω⁻¹).real _)]
    exact ha2_pd
  have hsq : ‖f w - f ξ‖ ^ 2 ≤
      (C₁ ^ 2 * (625 / 20736 : ℝ) * ε ^ 2) *
        ((Complex.diskWeightMeasure ω⁻¹).real (pseudoDisk ξ (1 / 4)) / A ^ 2) *
        ∫ ζ in pseudoDisk ξ (1 / 4), ‖f ζ‖ ^ 2 ∂Complex.diskWeightMeasure ω :=
    (((pow_le_pow_left₀ (norm_nonneg _) hcomb 2).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hcs_pd (div_nonneg hcoef2 (sq_nonneg A)))).trans_eq (by ring)
  exact (hsq.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha2_div hcoef2)
    (setIntegral_nonneg hm_pdξ fun _ _ ↦ sq_nonneg _))).trans_eq (by ring)

end Papers.arxiv_1603_06085
