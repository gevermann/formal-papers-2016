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


public import Papers.arxiv_1603_06085.AtomicDecomposition

/-!
# Kernel Norm Estimates and Positivity of Measure Toeplitz Operators (`arXiv:1603.06085v1`)

Formalizes positivity of `toeplitzMeasure`, the weighted pseudohyperbolic submean inequality, and
the reproducing-kernel norm equivalences of Section 3 of Zipeng Wang and Xianfeng Zhao,
*Toeplitz operators on the weighted harmonic Bergman spaces* (`arXiv:1603.06085v1`), under
standard Lean axioms:

* **Lemma 3.2 (`\label{norm of kernel}`, `main.tex:811–815`) + Formalization Note 3**:
  public counterexample `unweightedKernelElem_norm_sq_lower_half_false` refuting the stated lower
  constant `1 / 2` for every `r₀ ∈ (0, 1)`, paired with the sharp repaired two-sided estimate
  `unweightedKernelElem_norm_sq_bounds` with lower constant `1 / 16`.
* **Lemma 3.5 (`\label{Schatten class lemma}`, `main.tex:939–943`)**:
  `reproducingKernel_diag_mul_pseudoDisk_bounds` (`C⁻¹ ≤ K^ω_z(z) |D(z, r)|_ω ≤ C`).
-/

public section

namespace Papers.arxiv_1603_06085

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate

/-! ### 1. Positivity of `toeplitzMeasure` and Weighted Pseudohyperbolic Submean Bound -/

/-- When `IsCarlesonMeasureFor 2 ω ν` holds, `RCLike.re ⟪f, toeplitzMeasure ω ν f⟫_ℂ` equals
`∫ ζ in 𝔻, ‖f ζ‖ ^ 2 ∂ν`. -/
theorem re_inner_toeplitzMeasure_self (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] {ν : Measure ℂ}
    (h : IsCarlesonMeasureFor 2 ω ν) (f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω) :
    RCLike.re ⟪f, toeplitzMeasure ω ν f⟫_ℂ =
      ∫ ζ in Metric.ball (0 : ℂ) 1, ‖f ζ‖ ^ 2 ∂ν := by
  have hi : IntegrableOn (fun ζ ↦ star (f ζ) * f ζ) (Metric.ball (0 : ℂ) 1) ν := by
    obtain ⟨_, _, hC⟩ := (isCarlesonMeasureFor_two_iff_norm_sq ω ν).mp h
    have hm : MemLp (f : ℂ → ℂ) 2 (ν.restrict (Metric.ball (0 : ℂ) 1)) :=
      (memLp_two_iff_integrable_sq_norm
        (f.continuousOn.aestronglyMeasurable isOpen_ball.measurableSet)).mpr (hC f).1
    exact hm.star.integrable_mul hm
  have hre : RCLike.re ⟪f, toeplitzMeasure ω ν f⟫_ℂ =
      Complex.reCLM (∫ ζ in Metric.ball (0 : ℂ) 1, star (f ζ) * f ζ ∂ν) := by
    rw [inner_toeplitzMeasure ω h f f]; rfl
  rw [hre, ← Complex.reCLM.integral_comp_comm hi]
  refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
  dsimp only [Function.comp_apply, Complex.reCLM_apply]
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- `toeplitzMeasure ω ν` is a positive (hence self-adjoint) Hilbert-space operator for every
measure `ν`. -/
theorem isPositive_toeplitzMeasure (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] (ν : Measure ℂ) :
    (toeplitzMeasure ω ν).IsPositive := by
  rw [ContinuousLinearMap.isPositive_def]
  by_cases h : IsCarlesonMeasureFor 2 ω ν
  · refine ⟨fun f g ↦ ?_, fun f ↦ ?_⟩
    · change ⟪toeplitzMeasure ω ν f, g⟫_ℂ = ⟪f, toeplitzMeasure ω ν g⟫_ℂ
      rw [← inner_conj_symm (toeplitzMeasure ω ν f) g, inner_toeplitzMeasure ω h g f,
        inner_toeplitzMeasure ω h f g, Complex.star_def, ← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
      simp only [← Complex.star_def, star_mul', star_star]; ring
    · change 0 ≤ RCLike.re ⟪toeplitzMeasure ω ν f, f⟫_ℂ
      rw [inner_re_symm, re_inner_toeplitzMeasure_self ω h f]
      exact setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _
  · rw [toeplitzMeasure_of_not_carleson ω ν h]
    exact ⟨fun _ _ ↦ by simp, fun _ ↦ by simp [ContinuousLinearMap.reApplyInnerSelf]⟩

/-- Quantitative weighted $L^2(\omega)$ submean inequality on `pseudoDisk z r` (`r ∈ (0, 1)`). -/
theorem norm_sq_le_setIntegral_pseudoDisk_weight (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω) :
    ‖f z‖ ^ 2 ≤
        ((1 - r) ^ 4 * (Complex.diskAreaMeasure.real (pseudoDisk z r)) ^ 2)⁻¹ *
          (Complex.diskWeightMeasure ω⁻¹).real (pseudoDisk z r) *
          ∫ ξ in pseudoDisk z r, ‖f ξ‖ ^ 2 ∂Complex.diskWeightMeasure ω ∧
      ‖f z‖ ^ 2 ≤
        ((1 - r) ^ 4)⁻¹ * diskA2Const ω *
          ((Complex.diskWeightMeasure ω).real (pseudoDisk z r))⁻¹ *
          ∫ ξ in pseudoDisk z r, ‖f ξ‖ ^ 2 ∂Complex.diskWeightMeasure ω := by
  have : IsDiskA2Weight ω⁻¹ := IsDiskA2Weight.inv ω
  have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1mr : 0 < 1 - r := sub_pos.mpr hr.2
  set c := TauCeti.pseudoHyperbolicCenter z r
  set R := TauCeti.pseudoHyperbolicRadius z r
  set ρ := (1 - r) * R
  have hD := TauCeti.one_sub_sq_mul_sq_norm_pos hzn (by linarith [hr.1]) hr.2.le
  have hR : 0 < R := TauCeti.pseudoHyperbolicRadius_pos hzn hD hr.1
  have hρ : 0 < ρ := mul_pos h1mr hR
  have hcR : ‖c‖ + R < 1 :=
    TauCeti.norm_pseudoHyperbolicCenter_add_pseudoHyperbolicRadius_lt_one hzn hr.1.le hr.2
  have hc_mem : c ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith [norm_nonneg c])
  have hR_mem : R ∈ Set.Ioo (0 : ℝ) 1 := ⟨hR, by linarith [norm_nonneg c]⟩
  have hps_db : pseudoDisk z r = diskBall c R := by
    rw [pseudoDisk_eq_ball hz hr.1.le hr.2.le, diskBall_def,
      inter_eq_right.mpr (TauCeti.ball_pseudoHyperbolicCenter_subset_ball hzn hr.1.le hr.2.le)]
  have hball_sub : Metric.ball z ρ ⊆ pseudoDisk z r := by
    rw [pseudoDisk_eq_ball hz hr.1.le hr.2.le]
    intro w hw
    rw [mem_ball_iff_norm] at hw ⊢
    have hzc : ‖z - c‖ = r * ‖z‖ * R := by
      have hzc' : z - c = ((r ^ 2 * (1 - ‖z‖ ^ 2) / (1 - r ^ 2 * ‖z‖ ^ 2) : ℝ) : ℂ) * z := by
        calc z - c = 1 * z - (((1 - r ^ 2) / (1 - r ^ 2 * ‖z‖ ^ 2) : ℝ) : ℂ) * z := by
              dsimp [c]; rw [TauCeti.pseudoHyperbolicCenter_def, Complex.real_smul, one_mul]
          _ = (((1 - (1 - r ^ 2) / (1 - r ^ 2 * ‖z‖ ^ 2)) : ℝ) : ℂ) * z := by
              rw [Complex.ofReal_sub, Complex.ofReal_one, sub_mul]
          _ = ((r ^ 2 * (1 - ‖z‖ ^ 2) / (1 - r ^ 2 * ‖z‖ ^ 2) : ℝ) : ℂ) * z := by
              congr 2; rw [one_sub_div hD.ne']; ring
      rw [hzc', norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg r)
          (by nlinarith [norm_nonneg z])) hD.le),
        show R = r * (1 - ‖z‖ ^ 2) / (1 - r ^ 2 * ‖z‖ ^ 2) from
          TauCeti.pseudoHyperbolicRadius_def z r]; ring
    have htri : ‖w - c‖ ≤ ‖w - z‖ + ‖z - c‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (w - z) (z - c)
    have hr_le : r * ‖z‖ * R ≤ r * R :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hr.1.le hzn.le) hR.le
    dsimp [ρ] at hw; linarith
  have hdisc_sub : Metric.ball z ρ ⊆ Metric.ball (0 : ℂ) 1 :=
    hball_sub.trans (pseudoDisk_subset_unitDisc z r)
  have hint_ps : IntegrableOn (fun ξ ↦ ‖f ξ‖) (pseudoDisk z r) Complex.diskAreaMeasure :=
    (((f.continuousOn.mono
        (closedBall_pseudoHyperbolicCenter_subset_unitDisc
          hz hr.1.le hr.2)).norm).integrableOn_compact
      (isCompact_closedBall c R)).mono_set
      ((pseudoDisk_eq_ball hz hr.1.le hr.2.le).symm ▸ Metric.ball_subset_closedBall)
  have hdb_z : diskBall z ρ = Metric.ball z ρ := diskBall_def z ρ ▸ inter_eq_right.mpr hdisc_sub
  have hsub := harmonic_submean_ball_of_one_le (p := 1) le_rfl f.harmonicOnNhd hρ hdisc_sub
    (by rw [hdb_z]; simpa only [Real.rpow_one] using hint_ps.mono_set hball_sub)
  simp only [Real.rpow_one, hdb_z] at hsub
  have harea_ρ : Complex.diskAreaMeasure.real (Metric.ball z ρ) =
      (1 - r) ^ 2 * Complex.diskAreaMeasure.real (pseudoDisk z r) := by
    rw [Measure.real_def, diskAreaMeasure_ball_of_subset hρ.le hdisc_sub,
      ENNReal.toReal_ofReal (sq_nonneg ρ), Measure.real_def,
      diskAreaMeasure_pseudoDisk hz hr.1.le hr.2.le, ENNReal.toReal_ofReal (sq_nonneg R)]
    dsimp [ρ]; ring
  have hmono_area : ∫ ξ in Metric.ball z ρ, ‖f ξ‖ ∂Complex.diskAreaMeasure ≤
      ∫ ξ in pseudoDisk z r, ‖f ξ‖ ∂Complex.diskAreaMeasure :=
    setIntegral_mono_set hint_ps (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall hball_sub)
  have h1 : ‖f z‖ ≤ ((1 - r) ^ 2 * Complex.diskAreaMeasure.real (pseudoDisk z r))⁻¹ *
      ∫ ξ in pseudoDisk z r, ‖f ξ‖ ∂Complex.diskAreaMeasure := by
    rw [harea_ρ] at hsub
    exact hsub.trans (mul_le_mul_of_nonneg_left hmono_area (by positivity))
  -- Cauchy–Schwarz on `pseudoDisk z r`
  set F₁ : ℂ → ℝ≥0∞ := fun ξ ↦ ENNReal.ofReal ‖f ξ‖ * (ω ξ) ^ (1 / 2 : ℝ)
  set F₂ : ℂ → ℝ≥0∞ := fun ξ ↦ (ω ξ)⁻¹ ^ (1 / 2 : ℝ)
  have hms := measurableSet_pseudoDisk hz r
  have hae : (fun ξ ↦ ENNReal.ofReal ‖f ξ‖) =ᵐ[Complex.diskAreaMeasure.restrict (pseudoDisk z r)]
      F₁ * F₂ := by
    filter_upwards [ae_restrict_of_ae (IsDiskA2Weight.ae_pos (ω := ω)),
      ae_restrict_of_ae (IsDiskA2Weight.ae_lt_top (ω := ω))] with ξ hpξ htξ
    simp only [F₁, F₂, Pi.mul_apply, mul_assoc]
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_inv_cancel hpξ.ne' htξ.ne, ENNReal.one_rpow, mul_one]
  have hf_meas : AEMeasurable (fun ξ ↦ ENNReal.ofReal ‖f ξ‖)
      (Complex.diskAreaMeasure.restrict (pseudoDisk z r)) :=
    hint_ps.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hpow := ENNReal.rpow_le_rpow ((lintegral_congr_ae hae).trans_le
    (ENNReal.lintegral_mul_le_Lp_mul_Lq (Complex.diskAreaMeasure.restrict (pseudoDisk z r))
      Real.HolderConjugate.two_two
      (hf_meas.mul (IsDiskA2Weight.measurable.pow_const _).aemeasurable.restrict)
      (IsDiskA2Weight.measurable.inv.pow_const _).aemeasurable.restrict)) zero_le_two
  rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at hpow
  have hI1 : ∫⁻ ξ in pseudoDisk z r, F₁ ξ ^ (2 : ℝ) ∂Complex.diskAreaMeasure =
      ENNReal.ofReal (∫ ξ in pseudoDisk z r, ‖f ξ‖ ^ 2 ∂Complex.diskWeightMeasure ω) := by
    rw [ofReal_integral_eq_lintegral_ofReal f.integrable_norm_sq.integrableOn
        (Eventually.of_forall fun _ ↦ sq_nonneg _),
      Complex.diskWeightMeasure_def, MeasureTheory.restrict_withDensity hms,
      lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _
        IsDiskA2Weight.measurable.aemeasurable.restrict
        (ae_restrict_of_ae (IsDiskA2Weight.ae_lt_top (ω := ω)))]
    refine lintegral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [F₁, Pi.mul_apply]
    rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_two,
      ← ENNReal.ofReal_pow (norm_nonneg _), mul_comm]
  have hI2 : ∫⁻ ξ in pseudoDisk z r, F₂ ξ ^ (2 : ℝ) ∂Complex.diskAreaMeasure =
      Complex.diskWeightMeasure ω⁻¹ (pseudoDisk z r) := by
    rw [diskWeightMeasure_apply_eq_setLIntegral _ hms]
    refine lintegral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    simp only [F₂, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
      Pi.inv_apply]
  have hL : ENNReal.ofReal ((∫ ξ in pseudoDisk z r, ‖f ξ‖ ∂Complex.diskAreaMeasure) ^ 2) =
      (∫⁻ ξ in pseudoDisk z r, ENNReal.ofReal ‖f ξ‖ ∂Complex.diskAreaMeasure) ^ (2 : ℝ) := by
    rw [ENNReal.ofReal_pow (setIntegral_nonneg hms fun _ _ ↦ norm_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hint_ps (Eventually.of_forall fun _ ↦ norm_nonneg _),
      ENNReal.rpow_two]
  rw [← hL, hI1, hI2] at hpow
  have hcs_real : (∫ ξ in pseudoDisk z r, ‖f ξ‖ ∂Complex.diskAreaMeasure) ^ 2 ≤
      (Complex.diskWeightMeasure ω⁻¹).real (pseudoDisk z r) *
        ∫ ξ in pseudoDisk z r, ‖f ξ‖ ^ 2 ∂Complex.diskWeightMeasure ω := by
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (diskWeightMeasure_pseudoDisk_lt_top ω⁻¹ z r).ne) hpow
    rw [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (setIntegral_nonneg hms fun _ _ ↦ sq_nonneg _), ← Measure.real_def,
      mul_comm] at htr
    exact htr
  have hfirst : ‖f z‖ ^ 2 ≤
      ((1 - r) ^ 4 * (Complex.diskAreaMeasure.real (pseudoDisk z r)) ^ 2)⁻¹ *
        (Complex.diskWeightMeasure ω⁻¹).real (pseudoDisk z r) *
        ∫ ξ in pseudoDisk z r, ‖f ξ‖ ^ 2 ∂Complex.diskWeightMeasure ω := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [mul_pow, inv_pow, mul_pow, ← pow_mul] at hsq
    exact (hsq.trans (mul_le_mul_of_nonneg_left hcs_real (by positivity))).trans_eq (by ring)
  refine ⟨hfirst, ?_⟩
  have hw_pos : 0 < (Complex.diskWeightMeasure ω).real (pseudoDisk z r) :=
    ENNReal.toReal_pos (diskWeightMeasure_pseudoDisk_pos ω hz hr.1).ne'
      (diskWeightMeasure_pseudoDisk_lt_top ω z r).ne
  have ha_pos : 0 < Complex.diskAreaMeasure.real (pseudoDisk z r) := by
    rw [Measure.real_def, diskAreaMeasure_pseudoDisk hz hr.1.le hr.2.le,
      ENNReal.toReal_ofReal (sq_nonneg R)]
    exact sq_pos_of_pos hR
  have ha2 : (Complex.diskWeightMeasure ω).real (pseudoDisk z r) *
      (Complex.diskWeightMeasure ω⁻¹).real (pseudoDisk z r) ≤
      diskA2Const ω * (Complex.diskAreaMeasure.real (pseudoDisk z r)) ^ 2 := by
    rw [hps_db]; exact diskWeightMeasure_real_mul_inv_le_diskA2Const ω hc_mem hR_mem
  have hquot : ((Complex.diskAreaMeasure.real (pseudoDisk z r)) ^ 2)⁻¹ *
      (Complex.diskWeightMeasure ω⁻¹).real (pseudoDisk z r) ≤
      diskA2Const ω * ((Complex.diskWeightMeasure ω).real (pseudoDisk z r))⁻¹ := by
    rw [inv_mul_eq_div, div_le_iff₀ (sq_pos_of_pos ha_pos),
      show diskA2Const ω *
        ((Complex.diskWeightMeasure ω).real (pseudoDisk z r))⁻¹ *
        (Complex.diskAreaMeasure.real (pseudoDisk z r)) ^ 2 =
        (diskA2Const ω * (Complex.diskAreaMeasure.real (pseudoDisk z r)) ^ 2) /
          (Complex.diskWeightMeasure ω).real (pseudoDisk z r) by ring,
      le_div_iff₀ hw_pos, mul_comm]
    exact ha2
  have hint_nn : 0 ≤ ∫ ξ in pseudoDisk z r, ‖f ξ‖ ^ 2 ∂Complex.diskWeightMeasure ω :=
    setIntegral_nonneg hms fun _ _ ↦ sq_nonneg _
  calc ‖f z‖ ^ 2
      ≤ ((1 - r) ^ 4)⁻¹ * (((Complex.diskAreaMeasure.real (pseudoDisk z r)) ^ 2)⁻¹ *
          (Complex.diskWeightMeasure ω⁻¹).real (pseudoDisk z r)) *
          ∫ ξ in pseudoDisk z r, ‖f ξ‖ ^ 2 ∂Complex.diskWeightMeasure ω :=
        hfirst.trans_eq (by rw [mul_inv]; ring)
    _ ≤ ((1 - r) ^ 4)⁻¹ * (diskA2Const ω *
          ((Complex.diskWeightMeasure ω).real (pseudoDisk z r))⁻¹) *
          ∫ ξ in pseudoDisk z r, ‖f ξ‖ ^ 2 ∂Complex.diskWeightMeasure ω :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hquot (by positivity)) hint_nn
    _ = _ := by ring

/-! ### 2. Lemma 3.2 (`\label{norm of kernel}`) and Formalization Note 3 -/

/-- **Formalization Note 3 (`main.tex:811–815`, Lemma 3.2)**: The stated lower constant `1 / 2` in
`|D(λ, r)|_ω / (2 (1 - |λ|)^4) ≤ ‖R_λ‖_{L^2(ω)}^2` fails for every threshold `r₀ ∈ (0, 1)`
(witnessed at `λ = 7 / 8` and `r = min r₀ (1 / 16)` by a step $\mathcal{A}_2$ weight concentrated on
`D(λ, r)`). -/
theorem unweightedKernelElem_norm_sq_lower_half_false :
    ¬ ∃ r₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ r ∈ Set.Ioc (0 : ℝ) r₀,
      ∀ (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω], ∀ lam ∈ Metric.ball (0 : ℂ) 1,
        (Complex.diskWeightMeasure ω).real (pseudoDisk lam r) / (2 * (1 - ‖lam‖) ^ 4) ≤
          ‖unweightedKernelElem ω lam‖ ^ 2 := by
  rintro ⟨r₀, hr₀, hclaim⟩
  set r : ℝ := min r₀ (1 / 16)
  have hr_pos : 0 < r := lt_min hr₀.1 (by norm_num)
  have hr_r0 : r ∈ Set.Ioc (0 : ℝ) r₀ := ⟨hr_pos, min_le_left _ _⟩
  have hr_16 : r ≤ 1 / 16 := min_le_right _ _
  set lam : ℂ := ((7 / 8 : ℝ) : ℂ)
  have hlam_norm : ‖lam‖ = 7 / 8 := by
    dsimp [lam]; rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hlam_mem : lam ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hlam_norm]; norm_num
  have hpt_pd : ∀ z ∈ pseudoDisk lam r, ‖Complex.harmonicBergmanKernel lam z‖ ^ 2 ≤ 1600 :=
    fun z hz ↦ by
      have hz_mem : z ∈ Metric.ball (0 : ℂ) 1 := ((mem_pseudoDisk_iff lam z r).mp hz).1
      have hden : 1 - star lam * z ≠ 0 :=
        TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
          (mem_ball_zero_iff.mp hz_mem).le (by rw [hlam_norm]; norm_num)
      set w : ℂ := (lam - z) / (1 - star lam * z)
      set u : ℂ := star lam * w
      have hw_lt : ‖w‖ < 1 / 16 := by
        have hph := ((mem_pseudoDisk_iff lam z r).mp hz).2
        have hwn : ‖w‖ = TauCeti.pseudoHyperbolicExpr z lam := by
          dsimp [w]; rw [norm_div, TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, norm_sub_rev]
        exact hwn ▸ hph.trans_le hr_16
      have hu_le : ‖u‖ ≤ 7 / 128 := by
        dsimp only [u]; rw [norm_mul, norm_star, hlam_norm]; linarith
      have hinv : (1 - star lam * z)⁻¹ = (1 - u) / ((1 - ‖lam‖ ^ 2 : ℝ) : ℂ) := by
        have h1lam : ((1 - ‖lam‖ ^ 2 : ℝ) : ℂ) = 1 - star lam * lam := by
          rw [Complex.star_def, Complex.conj_mul']; push_cast; ring
        have hne : ((1 - ‖lam‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (by rw [hlam_norm]; norm_num)
        rw [eq_div_iff hne, inv_mul_eq_iff_eq_mul₀ hden, h1lam]
        dsimp only [u, w]
        calc (1 : ℂ) - star lam * lam
            = (1 - star lam * z) - star lam * (lam - z) := by ring
          _ = (1 - star lam * z) * (1 - star lam * ((lam - z) / (1 - star lam * z))) := by
              symm; rw [mul_sub, mul_one, mul_left_comm, mul_div_cancel₀ _ hden]
      have hinv2 : (1 - lam * star z)⁻¹ = star ((1 - star lam * z)⁻¹) := by
        simp [mul_comm]
      have hker_eq : Complex.harmonicBergmanKernel lam z =
          (((2 * ((1 - u) ^ 2).re - (1 - (7 / 8 : ℝ) ^ 2) ^ 2) /
            (1 - (7 / 8 : ℝ) ^ 2) ^ 2 : ℝ) : ℂ) := by
        rw [Complex.harmonicBergmanKernel_eq_inv_sq, hinv2, ← star_pow, hinv, hlam_norm,
          div_pow, ← Complex.ofReal_pow, Complex.star_def, map_div₀, Complex.conj_ofReal,
          ← add_div, Complex.add_conj]
        have hs_ne : (((1 - (7 / 8 : ℝ) ^ 2) ^ 2 : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (by norm_num)
        push_cast; field_simp [hs_ne]
      have hre_lb : (1 - 7 / 128 : ℝ) ^ 2 ≤ ((1 - u) ^ 2).re := by
        have hid : ((1 - u) ^ 2).re - (1 - ‖u‖) ^ 2 =
            2 * (‖u‖ - u.re) * (1 - u.re - ‖u‖) := by
          have hsq : u.im ^ 2 = ‖u‖ ^ 2 - u.re ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; ring
          rw [sq, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
            zero_sub]
          linear_combination -hsq
        have h1 : (1 - 7 / 128 : ℝ) ^ 2 ≤ (1 - ‖u‖) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) (by linarith) 2
        have h2 : 0 ≤ ‖u‖ - u.re := sub_nonneg.mpr (Complex.re_le_norm u)
        have h3 : 0 ≤ 1 - u.re - ‖u‖ := by linarith [Complex.re_le_norm u, hu_le]
        nlinarith
      have hre_ub : ((1 - u) ^ 2).re ≤ (1 + 7 / 128 : ℝ) ^ 2 := by
        have h1 : ((1 - u) ^ 2).re ≤ (1 - u.re) ^ 2 := by
          rw [sq, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
            zero_sub]
          nlinarith [sq_nonneg u.im]
        have h2 : |1 - u.re| ≤ 1 + 7 / 128 := by
          have hure : |u.re| ≤ 7 / 128 := (Complex.abs_re_le_norm u).trans hu_le
          rw [abs_le]; constructor <;> linarith [abs_le.mp hure]
        exact h1.trans (by rw [← sq_abs (1 - u.re)]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2)
      have hval_nn : 0 ≤ (2 * ((1 - u) ^ 2).re - (1 - (7 / 8 : ℝ) ^ 2) ^ 2) /
          (1 - (7 / 8 : ℝ) ^ 2) ^ 2 := div_nonneg (by nlinarith) (by norm_num)
      have hval_le : (2 * ((1 - u) ^ 2).re - (1 - (7 / 8 : ℝ) ^ 2) ^ 2) /
          (1 - (7 / 8 : ℝ) ^ 2) ^ 2 ≤ 40 := by
        rw [div_le_iff₀ (by norm_num)]; nlinarith
      rw [hker_eq, Complex.norm_real, Real.norm_of_nonneg hval_nn]
      exact (pow_le_pow_left₀ hval_nn hval_le 2).trans_eq (by norm_num)
  have hpt_all : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖Complex.harmonicBergmanKernel lam z‖ ^ 2 ≤ 16641 := fun z hz ↦ by
    have hb := Complex.norm_harmonicBergmanKernel_le hlam_mem hz
    rw [hlam_norm] at hb
    have hb' : ‖Complex.harmonicBergmanKernel lam z‖ ≤ 129 := by norm_num at hb; exact hb
    exact (pow_le_pow_left₀ (norm_nonneg _) hb' 2).trans_eq (by norm_num)
  set S : Set ℂ := pseudoDisk lam r
  have hSm : MeasurableSet S := measurableSet_pseudoDisk hlam_mem r
  have hA_pos : 0 < Complex.diskAreaMeasure.real S :=
    ENNReal.toReal_pos (diskAreaMeasure_pseudoDisk_pos hlam_mem hr_pos).ne'
      (measure_lt_top _ _).ne
  set M : ℝ := 65 / Complex.diskAreaMeasure.real S + 1
  have hM1 : 1 ≤ M := le_add_of_nonneg_of_le (by positivity) le_rfl
  classical
  set ω : ℂ → ℝ≥0∞ := S.piecewise (fun _ ↦ ENNReal.ofReal M) (fun _ ↦ 1)
  have hω_meas : Measurable ω := Measurable.piecewise hSm measurable_const measurable_const
  have hω_lo : ∀ z ∈ Metric.ball (0 : ℂ) 1, ENNReal.ofReal 1 ≤ ω z := fun z _ ↦ by
    dsimp [ω, Set.piecewise]; split_ifs
    · exact ENNReal.ofReal_le_ofReal hM1
    · simp
  have hω_hi : ∀ z ∈ Metric.ball (0 : ℂ) 1, ω z ≤ ENNReal.ofReal M := fun z _ ↦ by
    dsimp [ω, Set.piecewise]; split_ifs
    · exact le_rfl
    · rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hM1
  let _instA2 : IsDiskA2Weight ω := (IsDiskA2Weight.of_bdd hω_meas zero_lt_one hω_lo hω_hi).1
  have hS_meas : (Complex.diskWeightMeasure ω).real S = M * Complex.diskAreaMeasure.real S := by
    have hcongr_S : ∫⁻ z in S, ω z ∂Complex.diskAreaMeasure =
        ∫⁻ _ in S, ENNReal.ofReal M ∂Complex.diskAreaMeasure :=
      setLIntegral_congr_fun hSm fun z hz ↦ by dsimp only [ω, Set.piecewise]; split_ifs; rfl
    rw [Measure.real_def, diskWeightMeasure_apply_eq_setLIntegral ω hSm, hcongr_S,
      setLIntegral_const, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ← Measure.real_def]
  have hMA_gt : 65 < M * Complex.diskAreaMeasure.real S := by
    dsimp [M]; rw [add_mul, div_mul_cancel₀ 65 hA_pos.ne', one_mul]; linarith
  have hnorm_le : ‖unweightedKernelElem ω lam‖ ^ 2 ≤
      1600 * (M * Complex.diskAreaMeasure.real S) + 16641 := by
    rw [Complex.DiskMeasureHarmonicBergmanSpace.norm_sq_eq_integral,
      ← integral_add_compl hSm (unweightedKernelElem ω lam).integrable_norm_sq]
    have h1 : ∫ z in S, ‖unweightedKernelElem ω lam z‖ ^ 2 ∂Complex.diskWeightMeasure ω ≤
        1600 * (M * Complex.diskAreaMeasure.real S) := by
      have hbd1 : ∀ z ∈ S, ‖unweightedKernelElem ω lam z‖ ^ 2 ≤ 1600 := fun z hz ↦ by
        rw [unweightedKernelElem_apply_of_mem ω hlam_mem (pseudoDisk_subset_unitDisc lam r hz)]
        exact hpt_pd z hz
      calc ∫ z in S, ‖unweightedKernelElem ω lam z‖ ^ 2 ∂Complex.diskWeightMeasure ω
          ≤ ∫ _ in S, (1600 : ℝ) ∂Complex.diskWeightMeasure ω :=
            setIntegral_mono_on (unweightedKernelElem ω lam).integrable_norm_sq.integrableOn
              (integrableOn_const (hs := (measure_lt_top _ _).ne)) hSm hbd1
        _ = 1600 * (M * Complex.diskAreaMeasure.real S) := by
            rw [setIntegral_const, smul_eq_mul, hS_meas, mul_comm]
    have h2 : ∫ z in Sᶜ, ‖unweightedKernelElem ω lam z‖ ^ 2 ∂Complex.diskWeightMeasure ω ≤
        16641 := by
      have hrest : (Complex.diskWeightMeasure ω).restrict Sᶜ =
          Complex.diskAreaMeasure.restrict Sᶜ := by
        rw [Complex.diskWeightMeasure_def, MeasureTheory.restrict_withDensity hSm.compl]
        have hcongr : ω =ᵐ[Complex.diskAreaMeasure.restrict Sᶜ] 1 :=
          (ae_restrict_mem hSm.compl).mono fun z hz ↦ by
            dsimp only [ω, Set.piecewise, Pi.one_apply]; split_ifs with h
            · exact absurd h hz
            · rfl
        rw [withDensity_congr_ae hcongr, withDensity_one]
      rw [hrest]
      have hae_le : ∀ᵐ z ∂Complex.diskAreaMeasure.restrict Sᶜ,
          ‖unweightedKernelElem ω lam z‖ ^ 2 ≤ 16641 :=
        (ae_restrict_of_ae Complex.ae_mem_ball_diskAreaMeasure).mono fun z hz ↦ by
          rw [unweightedKernelElem_apply_of_mem ω hlam_mem hz]
          exact hpt_all z hz
      have hint_sc : IntegrableOn (fun z ↦ ‖unweightedKernelElem ω lam z‖ ^ 2) Sᶜ
          Complex.diskAreaMeasure := by
        unfold IntegrableOn; rw [← hrest]
        exact (unweightedKernelElem ω lam).integrable_norm_sq.integrableOn
      calc ∫ z in Sᶜ, ‖unweightedKernelElem ω lam z‖ ^ 2 ∂Complex.diskAreaMeasure
          ≤ ∫ _ in Sᶜ, (16641 : ℝ) ∂Complex.diskAreaMeasure :=
            integral_mono_ae hint_sc (integrableOn_const (hs := (measure_lt_top _ _).ne)) hae_le
        _ ≤ 16641 := by
            rw [setIntegral_const, smul_eq_mul]
            have hle1 : Complex.diskAreaMeasure.real Sᶜ ≤ 1 := by
              rw [Measure.real_def]
              exact ENNReal.toReal_le_of_le_ofReal zero_le_one
                ((measure_mono (subset_univ _)).trans_eq
                  (by rw [measure_univ, ENNReal.ofReal_one]))
            nlinarith [(measureReal_nonneg : 0 ≤ Complex.diskAreaMeasure.real Sᶜ)]
    linarith
  have hlo := hclaim r hr_r0 ω lam hlam_mem
  rw [hS_meas, hlam_norm, show 2 * (1 - (7 / 8 : ℝ)) ^ 4 = (2048 : ℝ)⁻¹ by norm_num,
    div_inv_eq_mul] at hlo
  linarith

/-- **Repaired Lemma 3.2 (`\label{norm of kernel}`, `main.tex:811–815`)**:
for every `ω ∈ 𝒜_2` and `r ∈ (0, 1 / 4]`, there exists `C > 0` such that for all `λ ∈ 𝔻`,
`|D(λ, r)|_ω / (16 (1 - |λ|)^4) ≤ ‖R_λ‖_{L^2(ω)}^2 ≤ C |D(λ, r)|_ω / (1 - |λ|)^4`. -/
theorem unweightedKernelElem_norm_sq_bounds (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) (1 / 4)) :
    ∃ C : ℝ, 0 < C ∧ ∀ lam ∈ Metric.ball (0 : ℂ) 1,
      (Complex.diskWeightMeasure ω).real (pseudoDisk lam r) / (16 * (1 - ‖lam‖) ^ 4) ≤
          ‖unweightedKernelElem ω lam‖ ^ 2 ∧
        ‖unweightedKernelElem ω lam‖ ^ 2 ≤
          C * ((Complex.diskWeightMeasure ω).real (pseudoDisk lam r) / (1 - ‖lam‖) ^ 4) := by
  have : IsDiskA2Weight ω⁻¹ := IsDiskA2Weight.inv ω
  have hr_oo : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans_lt (by norm_num)⟩
  set E_symm : StrongDual ℂ (Complex.DiskMeasureHarmonicBergmanSpace 2 ω⁻¹) →L[ℂ]
    Complex.DiskMeasureHarmonicBergmanSpace 2 ω⁻¹⁻¹ :=
    (diskDualEquiv ω⁻¹).symm.toContinuousLinearMap
  set M_dual : ℝ := ‖E_symm‖ + 1
  have hM_pos : 0 < M_dual := lt_add_of_le_of_pos (norm_nonneg _) zero_lt_one
  set C : ℝ := M_dual ^ 2 / (r ^ 4 * (1 - r) ^ 4)
  have hr0 : 0 < r := hr.1
  have h1mr : 0 < 1 - r := sub_pos.mpr hr_oo.2
  refine ⟨C, by dsimp [C]; positivity, fun lam hlam ↦ ?_⟩
  have hlam_n : ‖lam‖ < 1 := mem_ball_zero_iff.mp hlam
  have h1mlam : 0 < 1 - ‖lam‖ := sub_pos.mpr hlam_n
  refine ⟨?_, ?_⟩
  · -- Lower bound via repaired Remark below Theorem 2.4 (`unweightedKernel_norm_bounds`)
    have hms := measurableSet_pseudoDisk hlam r
    have hset_le : ∫ z in pseudoDisk lam r,
        ‖unweightedKernelElem ω lam z‖ ^ 2 ∂Complex.diskWeightMeasure ω ≤
        ‖unweightedKernelElem ω lam‖ ^ 2 := by
      rw [Complex.DiskMeasureHarmonicBergmanSpace.norm_sq_eq_integral]
      exact setIntegral_le_integral (unweightedKernelElem ω lam).integrable_norm_sq
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have hpt_lo : ∀ z ∈ pseudoDisk lam r,
        ((16 * (1 - ‖lam‖) ^ 4)⁻¹ : ℝ) ≤ ‖unweightedKernelElem ω lam z‖ ^ 2 := fun z hz ↦ by
      rw [unweightedKernelElem_apply_of_mem ω hlam (pseudoDisk_subset_unitDisc lam r hz)]
      have hlo := (unweightedKernel_norm_bounds hr hlam hz).1
      have hid : (16 * (1 - ‖lam‖) ^ 4)⁻¹ = ((1 / 4 : ℝ) / (1 - ‖lam‖) ^ 2) ^ 2 := by
        rw [mul_inv, ← inv_pow, div_eq_mul_inv, ← inv_pow,
          show (16 : ℝ)⁻¹ = (1 / 4 : ℝ) ^ 2 by norm_num]; ring
      exact hid ▸ pow_le_pow_left₀ (by positivity) hlo 2
    have hconst_le := setIntegral_mono_on
      (integrableOn_const (hs := (diskWeightMeasure_pseudoDisk_lt_top ω lam r).ne))
      (unweightedKernelElem ω lam).integrable_norm_sq.integrableOn hms hpt_lo
    rw [setIntegral_const, smul_eq_mul, ← div_eq_mul_inv] at hconst_le
    exact hconst_le.trans hset_le
  · -- Upper bound via Lemma 2.2 (`diskDualEquiv ω⁻¹`) + weighted submean on `L_h^2(ω⁻¹)`
    have hwinv_inv : ω⁻¹⁻¹ = ω := inv_inv ω
    have : IsDiskA2Weight ω⁻¹⁻¹ := IsDiskA2Weight.inv ω⁻¹
    set R_inv : Complex.DiskMeasureHarmonicBergmanSpace 2 ω⁻¹⁻¹ := unweightedKernelElem ω⁻¹⁻¹ lam
    have hnorm_eq : ‖R_inv‖ = ‖unweightedKernelElem ω lam‖ := by
      have hsq_eq : ‖R_inv‖ ^ 2 = ‖unweightedKernelElem ω lam‖ ^ 2 := by
        have h1 : ‖R_inv‖ ^ 2 = ∫ ζ, ‖Complex.harmonicBergmanKernel lam ζ‖ ^ 2
            ∂Complex.diskWeightMeasure ω⁻¹⁻¹ := by
          rw [Complex.DiskMeasureHarmonicBergmanSpace.norm_sq_eq_integral]
          refine integral_congr_ae
            ((Complex.ae_mem_ball_diskWeightMeasure ω⁻¹⁻¹).mono fun ζ hζ ↦ ?_)
          dsimp only [R_inv]; rw [unweightedKernelElem_apply_of_mem ω⁻¹⁻¹ hlam hζ]
        have h2 : ‖unweightedKernelElem ω lam‖ ^ 2 = ∫ ζ, ‖Complex.harmonicBergmanKernel lam ζ‖ ^ 2
            ∂Complex.diskWeightMeasure ω := by
          rw [Complex.DiskMeasureHarmonicBergmanSpace.norm_sq_eq_integral]
          refine integral_congr_ae ((Complex.ae_mem_ball_diskWeightMeasure ω).mono fun ζ hζ ↦ ?_)
          dsimp only; rw [unweightedKernelElem_apply_of_mem ω hlam hζ]
        rw [h1, h2, hwinv_inv]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_eq
    have hdual_eq : diskDualEquiv ω⁻¹ R_inv =
        Complex.DiskMeasureHarmonicBergmanSpace.evalCLM ω⁻¹ lam hlam := by
      ext g
      rw [diskDualEquiv_apply, Complex.DiskMeasureHarmonicBergmanSpace.evalCLM_apply]
      have hg_int : Integrable (g : ℂ → ℂ) Complex.diskAreaMeasure := by
        rw [diskAreaMeasure_eq_diskArea]
        exact Complex.integrable_diskArea_of_memLp_two_withDensity
          IsDiskA2Weight.measurable.inv.aemeasurable (IsDiskA2Weight.isBekolleBonamiBp ω⁻¹)
          (by simpa only [Complex.diskWeightMeasure_def, diskAreaMeasure_eq_diskArea] using
            g.memLp_two)
      have hae : (fun ζ ↦ g ζ * R_inv ζ) =ᵐ[Complex.diskAreaMeasure]
          fun ζ ↦ g ζ * Complex.harmonicBergmanKernel lam ζ :=
        Complex.ae_mem_ball_diskAreaMeasure.mono fun ζ hζ ↦ by
          dsimp only [R_inv]
          rw [unweightedKernelElem_apply_of_mem ω⁻¹⁻¹ hlam hζ]
      rw [integral_congr_ae hae,
        Complex.integral_harmonicBergmanKernel_mul g.harmonicOnNhd hg_int hlam]
    have hR_le : ‖unweightedKernelElem ω lam‖ ≤
        M_dual * ‖Complex.DiskMeasureHarmonicBergmanSpace.evalCLM ω⁻¹ lam hlam‖ := by
      have heq_R : R_inv = E_symm (diskDualEquiv ω⁻¹ R_inv) :=
        ((diskDualEquiv ω⁻¹).symm_apply_apply R_inv).symm
      rw [← hnorm_eq, heq_R, hdual_eq]
      exact (E_symm.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (by dsimp [M_dual]; linarith) (norm_nonneg _))
    have harea_ge : r ^ 2 * (1 - ‖lam‖) ^ 2 ≤
        Complex.diskAreaMeasure.real (pseudoDisk lam r) := by
      rw [Measure.real_def, diskAreaMeasure_pseudoDisk_explicit hlam hr0.le hr_oo.2.le,
        ENNReal.toReal_ofReal (sq_nonneg _)]
      have hr2_lt : r ^ 2 < 1 := by nlinarith [hr0, hr_oo.2]
      have hlam2_le : ‖lam‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg lam, hlam_n]
      have hden_pos : 0 < 1 - r ^ 2 * ‖lam‖ ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left hlam2_le (sq_nonneg r)
        linarith
      have hden_le : 1 - r ^ 2 * ‖lam‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg (r * ‖lam‖)]
      have h1 : r * (1 - ‖lam‖) ≤ (1 - ‖lam‖ ^ 2) / (1 - r ^ 2 * ‖lam‖ ^ 2) * r := by
        have h12 : 1 - ‖lam‖ ≤ 1 - ‖lam‖ ^ 2 := by
          have : 1 - ‖lam‖ ^ 2 - (1 - ‖lam‖) = ‖lam‖ * (1 - ‖lam‖) := by ring
          nlinarith [norm_nonneg lam]
        have hinv : (1 : ℝ) ≤ (1 - r ^ 2 * ‖lam‖ ^ 2)⁻¹ :=
          one_le_inv₀ hden_pos |>.mpr hden_le
        calc r * (1 - ‖lam‖) ≤ (1 - ‖lam‖ ^ 2) * 1 * r := by nlinarith [hr0, h12]
          _ ≤ (1 - ‖lam‖ ^ 2) * (1 - r ^ 2 * ‖lam‖ ^ 2)⁻¹ * r :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hinv (by linarith)) hr0.le
          _ = (1 - ‖lam‖ ^ 2) / (1 - r ^ 2 * ‖lam‖ ^ 2) * r := by rw [div_eq_mul_inv]
      exact (by ring_nf : r ^ 2 * (1 - ‖lam‖) ^ 2 = (r * (1 - ‖lam‖)) ^ 2) ▸
        pow_le_pow_left₀ (by positivity) h1 2
    have heval_sq : ‖Complex.DiskMeasureHarmonicBergmanSpace.evalCLM ω⁻¹ lam hlam‖ ^ 2 ≤
        (r ^ 4 * (1 - r) ^ 4)⁻¹ *
          ((Complex.diskWeightMeasure ω).real (pseudoDisk lam r) / (1 - ‖lam‖) ^ 4) := by
      set B : ℝ := (r ^ 4 * (1 - r) ^ 4)⁻¹ *
        ((Complex.diskWeightMeasure ω).real (pseudoDisk lam r) / (1 - ‖lam‖) ^ 4)
      have hB_nn : 0 ≤ B := by dsimp [B]; positivity
      have hop : ‖Complex.DiskMeasureHarmonicBergmanSpace.evalCLM ω⁻¹ lam hlam‖ ≤ Real.sqrt B := by
        refine (Complex.DiskMeasureHarmonicBergmanSpace.evalCLM ω⁻¹ lam hlam).opNorm_le_bound
          (Real.sqrt_nonneg B) fun g ↦ ?_
        rw [Complex.DiskMeasureHarmonicBergmanSpace.evalCLM_apply]
        have hsub := (norm_sq_le_setIntegral_pseudoDisk_weight ω⁻¹ hr_oo hlam g).1
        rw [hwinv_inv] at hsub
        have hset_g : ∫ ξ in pseudoDisk lam r, ‖g ξ‖ ^ 2 ∂Complex.diskWeightMeasure ω⁻¹ ≤
            ‖g‖ ^ 2 := by
          rw [Complex.DiskMeasureHarmonicBergmanSpace.norm_sq_eq_integral]
          exact setIntegral_le_integral g.integrable_norm_sq
            (Eventually.of_forall fun _ ↦ sq_nonneg _)
        have ha_sq : r ^ 4 * (1 - ‖lam‖) ^ 4 ≤
            (Complex.diskAreaMeasure.real (pseudoDisk lam r)) ^ 2 :=
          (by ring_nf : r ^ 4 * (1 - ‖lam‖) ^ 4 = (r ^ 2 * (1 - ‖lam‖) ^ 2) ^ 2) ▸
            pow_le_pow_left₀ (by positivity) harea_ge 2
        have hinv_a : ((1 - r) ^ 4 * (Complex.diskAreaMeasure.real (pseudoDisk lam r)) ^ 2)⁻¹ ≤
            ((1 - r) ^ 4 * (r ^ 4 * (1 - ‖lam‖) ^ 4))⁻¹ :=
          inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left ha_sq (by positivity))
        have hgsq : ‖g lam‖ ^ 2 ≤ B * ‖g‖ ^ 2 := by
          calc ‖g lam‖ ^ 2
              ≤ (((1 - r) ^ 4 * (r ^ 4 * (1 - ‖lam‖) ^ 4))⁻¹ *
                  (Complex.diskWeightMeasure ω).real (pseudoDisk lam r)) * ‖g‖ ^ 2 :=
                hsub.trans (mul_le_mul (mul_le_mul_of_nonneg_right hinv_a measureReal_nonneg)
                  hset_g (setIntegral_nonneg (measurableSet_pseudoDisk hlam r)
                    fun _ _ ↦ sq_nonneg _) (by positivity))
            _ = B * ‖g‖ ^ 2 := by dsimp [B]; simp only [div_eq_mul_inv, mul_inv]; ring
        have hrt := Real.sqrt_le_sqrt hgsq
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hB_nn, Real.sqrt_sq (norm_nonneg _)]
          at hrt
      exact (pow_le_pow_left₀ (norm_nonneg _) hop 2).trans_eq (Real.sq_sqrt hB_nn)
    calc ‖unweightedKernelElem ω lam‖ ^ 2
        ≤ (M_dual * ‖Complex.DiskMeasureHarmonicBergmanSpace.evalCLM ω⁻¹ lam hlam‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hR_le 2
      _ ≤ M_dual ^ 2 * ((r ^ 4 * (1 - r) ^ 4)⁻¹ *
            ((Complex.diskWeightMeasure ω).real (pseudoDisk lam r) / (1 - ‖lam‖) ^ 4)) := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_left heval_sq (sq_nonneg _)
      _ = C * ((Complex.diskWeightMeasure ω).real (pseudoDisk lam r) / (1 - ‖lam‖) ^ 4) := by
          dsimp [C]; ring

/-! ### 3. Lemma 3.5 (`\label{Schatten class lemma}`): Diagonal Reproducing Kernel Estimate -/

/-- **Lemma 3.5 (`\label{Schatten class lemma}`, `main.tex:939–943`)**:
for every `ω ∈ 𝒜_2` and `r ∈ (0, 1 / 4]`, there exists `C > 0` such that
`C⁻¹ ≤ K^ω_z(z) |D(z, r)|_ω ≤ C` (where `K^ω_z(z) = ‖K^ω_z‖_{L^2(ω)}^2`) for all `z ∈ 𝔻`. -/
theorem reproducingKernel_diag_mul_pseudoDisk_bounds (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) (1 / 4)) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1,
      C⁻¹ ≤ ‖Complex.DiskMeasureHarmonicBergmanSpace.reproducingKernel ω z‖ ^ 2 *
          (Complex.diskWeightMeasure ω).real (pseudoDisk z r) ∧
        ‖Complex.DiskMeasureHarmonicBergmanSpace.reproducingKernel ω z‖ ^ 2 *
          (Complex.diskWeightMeasure ω).real (pseudoDisk z r) ≤ C ∧
        (Complex.DiskMeasureHarmonicBergmanSpace.reproducingKernel ω z z).re =
          ‖Complex.DiskMeasureHarmonicBergmanSpace.reproducingKernel ω z‖ ^ 2 := by
  obtain ⟨C₂, hC₂, hR_bd⟩ := unweightedKernelElem_norm_sq_bounds ω hr
  have hr_oo : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans_lt (by norm_num)⟩
  have h1mr : 0 < 1 - r := sub_pos.mpr hr_oo.2
  have ha2_pos : 0 < diskA2Const ω := diskA2Const_pos ω
  set C : ℝ := max (16 * C₂) (((1 - r) ^ 4)⁻¹ * diskA2Const ω)
  have hC : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC, fun z hz ↦ ?_⟩
  set Kz := Complex.DiskMeasureHarmonicBergmanSpace.reproducingKernel ω z
  have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1mz : 0 < 1 - ‖z‖ := sub_pos.mpr hzn
  have hw_pos : 0 < (Complex.diskWeightMeasure ω).real (pseudoDisk z r) :=
    ENNReal.toReal_pos (diskWeightMeasure_pseudoDisk_pos ω hz hr.1).ne'
      (diskWeightMeasure_pseudoDisk_lt_top ω z r).ne
  have hdiag_re : (Kz z).re = ‖Kz‖ ^ 2 := by
    rw [Complex.DiskMeasureHarmonicBergmanSpace.reproducingKernel_diag_eq_norm_sq hz,
      Complex.ofReal_re]
  refine ⟨?_, ?_, hdiag_re⟩
  · -- Lower bound: `‖R_z(z)‖^2 = ‖⟪Kz, R_z⟫‖^2 ≤ ‖Kz‖^2 * ‖R_z‖^2` + Lemma 3.2 upper bound
    set Rz := unweightedKernelElem ω z
    have hRz_diag : (4 * (1 - ‖z‖) ^ 2)⁻¹ ≤ ‖Rz z‖ := by
      rw [unweightedKernelElem_apply_of_mem ω hz hz, Complex.harmonicBergmanKernel_eq_inv_sq,
        show 1 - star z * z = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) by
          rw [Complex.star_def, Complex.conj_mul']; simp,
        show 1 - z * star z = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) by
          rw [Complex.star_def, Complex.mul_conj']; simp,
        ← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_add, ← Complex.ofReal_one,
        ← Complex.ofReal_sub, Complex.norm_real]
      have h1z2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      have h1z2_le : 1 - ‖z‖ ^ 2 ≤ 2 * (1 - ‖z‖) := by nlinarith
      have hinv1 : (2 * (1 - ‖z‖))⁻¹ ≤ (1 - ‖z‖ ^ 2)⁻¹ := inv_anti₀ h1z2 h1z2_le
      have hinv_ge1 : (1 : ℝ) ≤ (1 - ‖z‖ ^ 2)⁻¹ ^ 2 := by
        have hge1 : (1 : ℝ) ≤ (1 - ‖z‖ ^ 2)⁻¹ :=
          one_le_inv₀ h1z2 |>.mpr (by nlinarith [sq_nonneg ‖z‖])
        simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hge1 2
      rw [Real.norm_of_nonneg (by linarith)]
      have hsq : (4 * (1 - ‖z‖) ^ 2)⁻¹ ≤ (1 - ‖z‖ ^ 2)⁻¹ ^ 2 := by
        have hid : (4 * (1 - ‖z‖) ^ 2)⁻¹ = ((2 * (1 - ‖z‖))⁻¹) ^ 2 := by
          rw [mul_inv, ← inv_pow, mul_inv, show (4 : ℝ)⁻¹ = (2 : ℝ)⁻¹ ^ 2 by norm_num]; ring
        exact hid ▸ pow_le_pow_left₀ (by positivity) hinv1 2
      linarith
    have hcs : ‖Rz z‖ ^ 2 ≤ ‖Kz‖ ^ 2 * ‖Rz‖ ^ 2 := by
      rw [← Complex.DiskMeasureHarmonicBergmanSpace.inner_reproducingKernel_left hz Rz]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm Kz Rz) 2).trans_eq
        (mul_pow ‖Kz‖ ‖Rz‖ 2)
    have hRz_lo : (16 * (1 - ‖z‖) ^ 4)⁻¹ ≤ ‖Rz z‖ ^ 2 := by
      have hid : (16 * (1 - ‖z‖) ^ 4)⁻¹ = ((4 * (1 - ‖z‖) ^ 2)⁻¹) ^ 2 := by
        rw [mul_inv, ← inv_pow, mul_inv, ← inv_pow,
          show (16 : ℝ)⁻¹ = (4 : ℝ)⁻¹ ^ 2 by norm_num]; ring
      exact hid ▸ pow_le_pow_left₀ (by positivity) hRz_diag 2
    have hRz_hi := (hR_bd z hz).2
    have hcomb : (16 * (1 - ‖z‖) ^ 4)⁻¹ ≤
        ‖Kz‖ ^ 2 * (C₂ * ((Complex.diskWeightMeasure ω).real (pseudoDisk z r) /
          (1 - ‖z‖) ^ 4)) :=
      hRz_lo.trans (hcs.trans (mul_le_mul_of_nonneg_left hRz_hi (sq_nonneg _)))
    have h16 : (16 * C₂)⁻¹ ≤
        ‖Kz‖ ^ 2 * (Complex.diskWeightMeasure ω).real (pseudoDisk z r) := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      have hm := mul_le_mul_of_nonneg_left hcomb (show (0 : ℝ) ≤ 16 * (1 - ‖z‖) ^ 4 by positivity)
      rw [mul_inv_cancel₀ (by positivity)] at hm
      exact hm.trans_eq (by field_simp [h1mz.ne'])
    exact (inv_anti₀ (by positivity) (le_max_left _ _)).trans h16
  · -- Upper bound: apply `norm_sq_le_setIntegral_pseudoDisk_weight` to `Kz` at `z`
    by_cases hKz0 : ‖Kz‖ = 0
    · rw [hKz0, sq, zero_mul, zero_mul]; exact hC.le
    · have hKz_pos : 0 < ‖Kz‖ ^ 2 := sq_pos_of_ne_zero hKz0
      have hsub := (norm_sq_le_setIntegral_pseudoDisk_weight ω hr_oo hz Kz).2
      have hset_le : ∫ ξ in pseudoDisk z r, ‖Kz ξ‖ ^ 2 ∂Complex.diskWeightMeasure ω ≤ ‖Kz‖ ^ 2 := by
        rw [Complex.DiskMeasureHarmonicBergmanSpace.norm_sq_eq_integral]
        exact setIntegral_le_integral Kz.integrable_norm_sq
          (Eventually.of_forall fun _ ↦ sq_nonneg _)
      have hKz_val : ‖Kz z‖ = ‖Kz‖ ^ 2 := by
        rw [Complex.DiskMeasureHarmonicBergmanSpace.reproducingKernel_diag_eq_norm_sq hz,
          Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      rw [hKz_val] at hsub
      have hsq_le : (‖Kz‖ ^ 2) ^ 2 ≤ (((1 - r) ^ 4)⁻¹ * diskA2Const ω *
          ((Complex.diskWeightMeasure ω).real (pseudoDisk z r))⁻¹) * ‖Kz‖ ^ 2 :=
        hsub.trans (mul_le_mul_of_nonneg_left hset_le (by positivity))
      have hdiv : ‖Kz‖ ^ 2 ≤ ((1 - r) ^ 4)⁻¹ * diskA2Const ω *
          ((Complex.diskWeightMeasure ω).real (pseudoDisk z r))⁻¹ :=
        le_of_mul_le_mul_right (by simpa only [sq] using hsq_le) hKz_pos
      have hmul : ‖Kz‖ ^ 2 * (Complex.diskWeightMeasure ω).real (pseudoDisk z r) ≤
          ((1 - r) ^ 4)⁻¹ * diskA2Const ω := by
        have hm := mul_le_mul_of_nonneg_right hdiv hw_pos.le
        rwa [mul_assoc, inv_mul_cancel₀ hw_pos.ne', mul_one] at hm
      exact hmul.trans (le_max_right _ _)

end Papers.arxiv_1603_06085
