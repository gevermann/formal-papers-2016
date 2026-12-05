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

public import Papers.arxiv_1603_06085.Weights
public import PaperLib.Analysis.Complex.DiskSpace.MeasureBergman
public import PaperLib.Analysis.Complex.DiskSpace.HarmonicStandardKernel

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Carleson Measures, Berezin Transforms, and Toeplitz Operators (`arXiv:1603.06085v1`)

Defines `IsCarlesonMeasureFor`, `IsVanishingCarlesonMeasure`, `IsReverseCarlesonMeasure`,
`IsReverseCarlesonSet`, `IsAnalyticReverseCarlesonSet`, `unweightedKernelElem`, `berezinMeasure`,
`IsToeplitzOperatorFor`, `HasBoundedToeplitzMeasure`, `toeplitzMeasure`, `harmonicToeplitz`,
`analyticToeplitz`, `harmonicBerezin`, and `analyticBerezin` for `arXiv:1603.06085v1`, formalized
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1603_06085

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

/-- A Borel measure `ν` on `ℂ` is an `L_h^p(ω)` Carleson measure. -/
def IsCarlesonMeasureFor (p : ℝ) (ω : ℂ → ℝ≥0∞) (ν : Measure ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : Complex.DiskMeasureHarmonicBergmanSpace p ω,
    ∫⁻ z in Metric.ball (0 : ℂ) 1, ‖f z‖ₑ ^ p ∂ν ≤
      ENNReal.ofReal C * ∫⁻ z, ‖f z‖ₑ ^ p ∂Complex.diskWeightMeasure ω

/-- Definitional expansion of `IsCarlesonMeasureFor`. -/
theorem isCarlesonMeasureFor_def (p : ℝ) (ω : ℂ → ℝ≥0∞) (ν : Measure ℂ) :
    IsCarlesonMeasureFor p ω ν =
      (∃ C : ℝ, 0 < C ∧ ∀ f : Complex.DiskMeasureHarmonicBergmanSpace p ω,
        ∫⁻ z in Metric.ball (0 : ℂ) 1, ‖f z‖ₑ ^ p ∂ν ≤
          ENNReal.ofReal C * ∫⁻ z, ‖f z‖ₑ ^ p ∂Complex.diskWeightMeasure ω) := by
  unfold IsCarlesonMeasureFor; rfl

/-- Equivalence characterization for `IsCarlesonMeasureFor`. -/
@[simp] theorem isCarlesonMeasureFor_iff (p : ℝ) (ω : ℂ → ℝ≥0∞) (ν : Measure ℂ) :
    IsCarlesonMeasureFor p ω ν ↔
      ∃ C : ℝ, 0 < C ∧ ∀ f : Complex.DiskMeasureHarmonicBergmanSpace p ω,
        ∫⁻ z in Metric.ball (0 : ℂ) 1, ‖f z‖ₑ ^ p ∂ν ≤
          ENNReal.ofReal C * ∫⁻ z, ‖f z‖ₑ ^ p ∂Complex.diskWeightMeasure ω :=
  (isCarlesonMeasureFor_def p ω ν).to_iff

/-- Bochner-integral equivalence for `IsCarlesonMeasureFor 2 ω ν` under `[IsDiskA2Weight ω]`. -/
theorem isCarlesonMeasureFor_two_iff_norm_sq (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    (ν : Measure ℂ) :
    IsCarlesonMeasureFor 2 ω ν ↔
      ∃ C : ℝ, 0 < C ∧ ∀ f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω,
        IntegrableOn (fun z ↦ ‖f z‖ ^ 2) (Metric.ball (0 : ℂ) 1) ν ∧
        ∫ z in Metric.ball (0 : ℂ) 1, ‖f z‖ ^ 2 ∂ν ≤ C * ‖f‖ ^ 2 := by
  rw [isCarlesonMeasureFor_iff]
  have he (x : ℂ) : ‖x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖x‖ ^ 2) := by
    rw [ENNReal.rpow_two, ← ofReal_norm x, ← ENNReal.ofReal_pow (norm_nonneg x)]
  have hrhs (f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω) :
      ∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂Complex.diskWeightMeasure ω = ENNReal.ofReal (‖f‖ ^ 2) := by
    simp_rw [he]; rw [← ofReal_integral_eq_lintegral_ofReal f.integrable_norm_sq
      (Eventually.of_forall fun _ ↦ sq_nonneg _),
      ← Complex.DiskMeasureHarmonicBergmanSpace.norm_sq_eq_integral f]
  have hboch (f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω)
      (h : IntegrableOn (fun z ↦ ‖f z‖ ^ 2) (Metric.ball (0 : ℂ) 1) ν) :
      ENNReal.ofReal (∫ z in Metric.ball (0 : ℂ) 1, ‖f z‖ ^ 2 ∂ν) =
        ∫⁻ z in Metric.ball (0 : ℂ) 1, ‖f z‖ₑ ^ (2 : ℝ) ∂ν := by
    simp_rw [he]
    exact ofReal_integral_eq_lintegral_ofReal h (Eventually.of_forall fun _ ↦ sq_nonneg _)
  refine ⟨fun ⟨C, hC, hbd⟩ ↦ ⟨C, hC, fun f ↦ ?_⟩, fun ⟨C, hC, hbd⟩ ↦ ⟨C, hC, fun f ↦ ?_⟩⟩
  · have hi : IntegrableOn (fun z ↦ ‖f z‖ ^ 2) (Metric.ball (0 : ℂ) 1) ν :=
      ⟨(f.continuousOn.norm.pow 2).aestronglyMeasurable isOpen_ball.measurableSet, by
        rw [hasFiniteIntegral_iff_eNorm]
        exact (lintegral_mono fun z ↦ by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _), he]).trans_lt <|
          ((hbd f).trans_eq (by rw [hrhs])).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            ENNReal.ofReal_lt_top)⟩
    have hle := hbd f; rw [← hboch f hi, hrhs, ← ENNReal.ofReal_mul hC.le] at hle
    exact ⟨hi, (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le (sq_nonneg _))).mp hle⟩
  · rcases hbd f with ⟨hi, hle⟩; rw [← hboch f hi, hrhs, ← ENNReal.ofReal_mul hC.le]
    exact ENNReal.ofReal_le_ofReal hle

/-- Vanishing $L_h^2(\omega)$ Carleson measure. -/
def IsVanishingCarlesonMeasure (ω : ℂ → ℝ≥0∞) (ν : Measure ℂ) : Prop :=
  ∃ r ∈ Set.Ioo (0 : ℝ) 1, Filter.Tendsto
    (fun z : ℂ ↦ (ν.real (pseudoDisk z r)) / (Complex.diskWeightMeasure ω).real (pseudoDisk z r))
    (Filter.comap (fun z : ℂ ↦ ‖z‖) (nhdsWithin 1 (Set.Iio 1))) (nhds 0)

/-- Definitional expansion of `IsVanishingCarlesonMeasure`. -/
theorem isVanishingCarlesonMeasure_def (ω : ℂ → ℝ≥0∞) (ν : Measure ℂ) :
    IsVanishingCarlesonMeasure ω ν = (∃ r ∈ Set.Ioo (0 : ℝ) 1, Filter.Tendsto
      (fun z : ℂ ↦ (ν.real (pseudoDisk z r)) / (Complex.diskWeightMeasure ω).real (pseudoDisk z r))
      (Filter.comap (fun z : ℂ ↦ ‖z‖) (nhdsWithin 1 (Set.Iio 1))) (nhds 0)) := by
  unfold IsVanishingCarlesonMeasure; rfl

/-- Equivalence characterization for `IsVanishingCarlesonMeasure`. -/
@[simp] theorem isVanishingCarlesonMeasure_iff (ω : ℂ → ℝ≥0∞) (ν : Measure ℂ) :
    IsVanishingCarlesonMeasure ω ν ↔ ∃ r ∈ Set.Ioo (0 : ℝ) 1, Filter.Tendsto
      (fun z : ℂ ↦ (ν.real (pseudoDisk z r)) / (Complex.diskWeightMeasure ω).real (pseudoDisk z r))
      (Filter.comap (fun z : ℂ ↦ ‖z‖) (nhdsWithin 1 (Set.Iio 1))) (nhds 0) :=
  (isVanishingCarlesonMeasure_def ω ν).to_iff

/-- Reverse Carleson measure for `L_h^2(ω)`. -/
def IsReverseCarlesonMeasure (ω : ℂ → ℝ≥0∞) [Complex.IsAdmissibleDiskWeight ω]
    (ν : Measure ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω,
    ‖f‖ ^ 2 ≤ C * ∫ z in Metric.ball (0 : ℂ) 1, ‖f z‖ ^ 2 ∂ν

/-- Definitional expansion of `IsReverseCarlesonMeasure`. -/
theorem isReverseCarlesonMeasure_def (ω : ℂ → ℝ≥0∞) [Complex.IsAdmissibleDiskWeight ω]
    (ν : Measure ℂ) : IsReverseCarlesonMeasure ω ν =
      (∃ C : ℝ, 0 < C ∧ ∀ f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω,
        ‖f‖ ^ 2 ≤ C * ∫ z in Metric.ball (0 : ℂ) 1, ‖f z‖ ^ 2 ∂ν) := by
  unfold IsReverseCarlesonMeasure; rfl

/-- Equivalence characterization for `IsReverseCarlesonMeasure`. -/
@[simp] theorem isReverseCarlesonMeasure_iff (ω : ℂ → ℝ≥0∞) [Complex.IsAdmissibleDiskWeight ω]
    (ν : Measure ℂ) : IsReverseCarlesonMeasure ω ν ↔
      ∃ C : ℝ, 0 < C ∧ ∀ f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω,
        ‖f‖ ^ 2 ≤ C * ∫ z in Metric.ball (0 : ℂ) 1, ‖f z‖ ^ 2 ∂ν :=
  (isReverseCarlesonMeasure_def ω ν).to_iff

/-- Reverse Carleson subset `G ⊆ 𝔻` for `L_h^2(ω)`. -/
def IsReverseCarlesonSet (ω : ℂ → ℝ≥0∞) [Complex.IsAdmissibleDiskWeight ω] (G : Set ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω,
    ‖f‖ ^ 2 ≤ C * ∫ z in G, ‖f z‖ ^ 2 ∂Complex.diskWeightMeasure ω

/-- Definitional expansion of `IsReverseCarlesonSet`. -/
theorem isReverseCarlesonSet_def (ω : ℂ → ℝ≥0∞) [Complex.IsAdmissibleDiskWeight ω] (G : Set ℂ) :
    IsReverseCarlesonSet ω G = (∃ C : ℝ, 0 < C ∧ ∀ f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω,
      ‖f‖ ^ 2 ≤ C * ∫ z in G, ‖f z‖ ^ 2 ∂Complex.diskWeightMeasure ω) := by
  unfold IsReverseCarlesonSet; rfl

/-- Equivalence characterization for `IsReverseCarlesonSet`. -/
@[simp] theorem isReverseCarlesonSet_iff (ω : ℂ → ℝ≥0∞) [Complex.IsAdmissibleDiskWeight ω]
    (G : Set ℂ) : IsReverseCarlesonSet ω G ↔
      ∃ C : ℝ, 0 < C ∧ ∀ f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω,
        ‖f‖ ^ 2 ≤ C * ∫ z in G, ‖f z‖ ^ 2 ∂Complex.diskWeightMeasure ω :=
  (isReverseCarlesonSet_def ω G).to_iff

/-- Reverse Carleson subset `G ⊆ 𝔻` for `L_a^2(ω)`. -/
def IsAnalyticReverseCarlesonSet (ω : ℂ → ℝ≥0∞) [Complex.IsAdmissibleDiskWeight ω]
    (G : Set ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : Complex.DiskMeasureBergmanSpace 2 ω,
    ‖f‖ ^ 2 ≤ C * ∫ z in G, ‖f z‖ ^ 2 ∂Complex.diskWeightMeasure ω

/-- Definitional expansion of `IsAnalyticReverseCarlesonSet`. -/
theorem isAnalyticReverseCarlesonSet_def (ω : ℂ → ℝ≥0∞) [Complex.IsAdmissibleDiskWeight ω]
    (G : Set ℂ) : IsAnalyticReverseCarlesonSet ω G =
      (∃ C : ℝ, 0 < C ∧ ∀ f : Complex.DiskMeasureBergmanSpace 2 ω,
        ‖f‖ ^ 2 ≤ C * ∫ z in G, ‖f z‖ ^ 2 ∂Complex.diskWeightMeasure ω) := by
  unfold IsAnalyticReverseCarlesonSet; rfl

/-- Equivalence characterization for `IsAnalyticReverseCarlesonSet`. -/
@[simp] theorem isAnalyticReverseCarlesonSet_iff (ω : ℂ → ℝ≥0∞) [Complex.IsAdmissibleDiskWeight ω]
    (G : Set ℂ) : IsAnalyticReverseCarlesonSet ω G ↔
      ∃ C : ℝ, 0 < C ∧ ∀ f : Complex.DiskMeasureBergmanSpace 2 ω,
        ‖f‖ ^ 2 ≤ C * ∫ z in G, ‖f z‖ ^ 2 ∂Complex.diskWeightMeasure ω :=
  (isAnalyticReverseCarlesonSet_def ω G).to_iff

/-- Membership of `ζ ↦ harmonicBergmanKernel z ζ` in `L^2(ω)` for `z ∈ 𝔻`. -/
theorem memLp_two_harmonicBergmanKernel (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    MemLp (fun ζ ↦ Complex.harmonicBergmanKernel z ζ) (ENNReal.ofReal 2)
      (Complex.diskWeightMeasure ω) :=
  MemLp.of_bound (Complex.aestronglyMeasurable_diskWeightMeasure_of_continuousOn ω
      (Complex.harmonicOnNhd_harmonicBergmanKernel hz).continuousOn)
    (2 * (1 - ‖z‖)⁻¹ ^ 2 + 1)
    ((Complex.ae_mem_ball_diskWeightMeasure ω).mono fun _ hζ ↦
      Complex.norm_harmonicBergmanKernel_le hz hζ)

/-- Unweighted harmonic Bergman kernel element `R_z ∈ L_h^2(ω)`. -/
noncomputable def unweightedKernelElem (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] (z : ℂ) :
    Complex.DiskMeasureHarmonicBergmanSpace 2 ω := by
  classical
  exact if hz : z ∈ Metric.ball (0 : ℂ) 1 then
    Complex.DiskMeasureHarmonicBergmanSpace.mkOfHarmonicOnNhd 2 ω
      (fun ζ ↦ Complex.harmonicBergmanKernel z ζ)
      (Complex.harmonicOnNhd_harmonicBergmanKernel hz) (memLp_two_harmonicBergmanKernel ω hz)
  else 0

/-- Representation of `unweightedKernelElem ω z` when `z ∈ 𝔻`. -/
theorem unweightedKernelElem_eq_mkOfHarmonicOnNhd (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    unweightedKernelElem ω z = Complex.DiskMeasureHarmonicBergmanSpace.mkOfHarmonicOnNhd 2 ω
      (fun ζ ↦ Complex.harmonicBergmanKernel z ζ)
      (Complex.harmonicOnNhd_harmonicBergmanKernel hz) (memLp_two_harmonicBergmanKernel ω hz) := by
  classical
  unfold unweightedKernelElem; exact dite_eq_left hz

/-- Evaluation of `unweightedKernelElem ω z` at `ζ ∈ 𝔻` when `z ∈ 𝔻`. -/
@[simp] theorem unweightedKernelElem_apply_of_mem (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {z ζ : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    unweightedKernelElem ω z ζ = Complex.harmonicBergmanKernel z ζ := by
  rw [unweightedKernelElem_eq_mkOfHarmonicOnNhd ω hz,
    Complex.DiskMeasureHarmonicBergmanSpace.mkOfHarmonicOnNhd_apply_of_mem _ _ _ _ _ hζ]

/-- Vanishing of `unweightedKernelElem ω z` when `z ∉ 𝔻`. -/
@[simp] theorem unweightedKernelElem_of_notMem (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    unweightedKernelElem ω z = 0 := by
  classical
  unfold unweightedKernelElem; exact dite_eq_right hz

/-- `unweightedKernelElem ω z` is nonzero for every `z ∈ 𝔻`. -/
theorem unweightedKernelElem_ne_zero (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : unweightedKernelElem ω z ≠ 0 := by
  intro h0
  have hval : unweightedKernelElem ω z z = 0 :=
    h0 ▸ Complex.DiskMeasureHarmonicBergmanSpace.zero_apply z
  rw [unweightedKernelElem_apply_of_mem ω hz hz, Complex.harmonicBergmanKernel_eq_inv_sq,
    show 1 - star z * z = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) by rw [Complex.star_def, Complex.conj_mul']; simp,
    show 1 - z * star z = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) by rw [Complex.star_def, Complex.mul_conj']; simp,
    ← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_add,
    ← Complex.ofReal_one, ← Complex.ofReal_sub] at hval
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]
  linarith [Complex.ofReal_inj.mp hval,
    (one_le_inv₀ (sq_pos_of_pos h1z)).mpr (by nlinarith : (1 - ‖z‖ ^ 2) ^ 2 ≤ 1),
    show ((1 - ‖z‖ ^ 2) ^ 2)⁻¹ = (1 - ‖z‖ ^ 2)⁻¹ ^ 2 by rw [inv_pow]]

/-- Strict positivity `0 < ‖unweightedKernelElem ω z‖` for `z ∈ 𝔻`. -/
theorem norm_unweightedKernelElem_pos (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < ‖unweightedKernelElem ω z‖ := norm_pos_iff.mpr (unweightedKernelElem_ne_zero ω hz)

/-- Measure Berezin transform `\widetilde{ν}`. -/
noncomputable def berezinMeasure (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    (ν : Measure ℂ) (z : ℂ) : ℝ :=
  (Metric.ball (0 : ℂ) 1).indicator
    (fun w ↦ (∫ ζ in Metric.ball (0 : ℂ) 1, ‖Complex.harmonicBergmanKernel w ζ‖ ^ 2 ∂ν) /
      ‖unweightedKernelElem ω w‖ ^ 2) z

/-- Definitional expansion of `berezinMeasure`. -/
theorem berezinMeasure_def (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] (ν : Measure ℂ) :
    berezinMeasure ω ν = (Metric.ball (0 : ℂ) 1).indicator
      (fun w ↦ (∫ ζ in Metric.ball (0 : ℂ) 1, ‖Complex.harmonicBergmanKernel w ζ‖ ^ 2 ∂ν) /
        ‖unweightedKernelElem ω w‖ ^ 2) := by
  unfold berezinMeasure; rfl

/-- Evaluation of `berezinMeasure` inside `𝔻`. -/
@[simp] theorem berezinMeasure_apply_of_mem (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] (ν : Measure ℂ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    berezinMeasure ω ν z =
      (∫ ζ in Metric.ball (0 : ℂ) 1, ‖Complex.harmonicBergmanKernel z ζ‖ ^ 2 ∂ν) /
        ‖unweightedKernelElem ω z‖ ^ 2 := by
  rw [berezinMeasure_def, indicator_of_mem hz]

/-- Evaluation of `berezinMeasure` outside `𝔻`. -/
@[simp] theorem berezinMeasure_apply_of_notMem (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] (ν : Measure ℂ)
    {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    berezinMeasure ω ν z = 0 := by
  rw [berezinMeasure_def, indicator_of_notMem hz]

/-- Nonnegativity of `berezinMeasure`. -/
theorem berezinMeasure_nonneg (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] (ν : Measure ℂ) (z : ℂ) :
    0 ≤ berezinMeasure ω ν z := by
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
  · rw [berezinMeasure_apply_of_mem ω ν hz]
    exact div_nonneg (setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _)
      (sq_nonneg _)
  · rw [berezinMeasure_apply_of_notMem ω ν hz]

/-- Predicate for functions uniformly bounded on `𝔻`. -/
def IsBoundedOnDisc (f : ℂ → ℂ) : Prop := ∃ M : ℝ, ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ M

/-- Definitional expansion of `IsBoundedOnDisc`. -/
theorem isBoundedOnDisc_def (f : ℂ → ℂ) :
    IsBoundedOnDisc f = (∃ M : ℝ, ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ M) := by
  unfold IsBoundedOnDisc; rfl

/-- Equivalence characterization for `IsBoundedOnDisc`. -/
@[simp] theorem isBoundedOnDisc_iff (f : ℂ → ℂ) :
    IsBoundedOnDisc f ↔ ∃ M : ℝ, ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ M :=
  (isBoundedOnDisc_def f).to_iff

/-- Characterization of a bounded measure Toeplitz operator `T_ν` on `L_h^2(ω)`. -/
def IsToeplitzOperatorFor (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] (ν : Measure ℂ)
    (T : Complex.DiskMeasureHarmonicBergmanSpace 2 ω →L[ℂ]
      Complex.DiskMeasureHarmonicBergmanSpace 2 ω) : Prop :=
  ∀ f g : Complex.DiskMeasureHarmonicBergmanSpace 2 ω, IsBoundedOnDisc f → IsBoundedOnDisc g →
    ⟪g, T f⟫_ℂ = ∫ ζ in Metric.ball (0 : ℂ) 1, star (g ζ) * f ζ ∂ν

/-- Definitional expansion of `IsToeplitzOperatorFor`. -/
theorem isToeplitzOperatorFor_def (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] (ν : Measure ℂ)
    (T : Complex.DiskMeasureHarmonicBergmanSpace 2 ω →L[ℂ]
      Complex.DiskMeasureHarmonicBergmanSpace 2 ω) :
    IsToeplitzOperatorFor ω ν T =
      (∀ f g : Complex.DiskMeasureHarmonicBergmanSpace 2 ω, IsBoundedOnDisc f → IsBoundedOnDisc g →
        ⟪g, T f⟫_ℂ = ∫ ζ in Metric.ball (0 : ℂ) 1, star (g ζ) * f ζ ∂ν) := by
  unfold IsToeplitzOperatorFor; rfl

/-- Equivalence characterization for `IsToeplitzOperatorFor`. -/
@[simp] theorem isToeplitzOperatorFor_iff (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] (ν : Measure ℂ)
    (T : Complex.DiskMeasureHarmonicBergmanSpace 2 ω →L[ℂ]
      Complex.DiskMeasureHarmonicBergmanSpace 2 ω) :
    IsToeplitzOperatorFor ω ν T ↔
      ∀ f g : Complex.DiskMeasureHarmonicBergmanSpace 2 ω, IsBoundedOnDisc f → IsBoundedOnDisc g →
        ⟪g, T f⟫_ℂ = ∫ ζ in Metric.ball (0 : ℂ) 1, star (g ζ) * f ζ ∂ν :=
  (isToeplitzOperatorFor_def ω ν T).to_iff

/-- Existence of a bounded linear operator `T_ν` on `L_h^2(ω)`. -/
def HasBoundedToeplitzMeasure (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] (ν : Measure ℂ) : Prop :=
  ∃ T, IsToeplitzOperatorFor ω ν T

/-- Definitional expansion of `HasBoundedToeplitzMeasure`. -/
theorem hasBoundedToeplitzMeasure_def (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] (ν : Measure ℂ) :
    HasBoundedToeplitzMeasure ω ν = ∃ T, IsToeplitzOperatorFor ω ν T := by
  unfold HasBoundedToeplitzMeasure; rfl

/-- Equivalence characterization for `HasBoundedToeplitzMeasure`. -/
@[simp] theorem hasBoundedToeplitzMeasure_iff (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] (ν : Measure ℂ) :
    HasBoundedToeplitzMeasure ω ν ↔ ∃ T, IsToeplitzOperatorFor ω ν T :=
  (hasBoundedToeplitzMeasure_def ω ν).to_iff

private def carlesonTwoSet (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] (ν : Measure ℂ) : Set ℝ :=
  {C : ℝ | 0 < C ∧ ∀ f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω,
    IntegrableOn (fun z ↦ ‖f z‖ ^ 2) (Metric.ball (0 : ℂ) 1) ν ∧
      ∫ z in Metric.ball (0 : ℂ) 1, ‖f z‖ ^ 2 ∂ν ≤ C * ‖f‖ ^ 2}

private lemma carlesonSesquiBound {ω : ℂ → ℝ≥0∞} [IsDiskA2Weight ω] {ν : Measure ℂ}
    (h : IsCarlesonMeasureFor 2 ω ν)
    (f g : Complex.DiskMeasureHarmonicBergmanSpace 2 ω) :
    IntegrableOn (fun ζ ↦ star (f ζ) * g ζ) (Metric.ball (0 : ℂ) 1) ν ∧
      ‖∫ ζ in Metric.ball (0 : ℂ) 1, star (f ζ) * g ζ ∂ν‖ ≤
        (sInf (carlesonTwoSet ω ν) + 1) * ‖f‖ * ‖g‖ := by
  have hne : (carlesonTwoSet ω ν).Nonempty := (isCarlesonMeasureFor_two_iff_norm_sq ω ν).mp h
  have hbdd : BddBelow (carlesonTwoSet ω ν) := ⟨0, fun _ hC ↦ hC.1.le⟩
  set C₀ : ℝ := sInf (carlesonTwoSet ω ν) + 1
  obtain ⟨C, ⟨hC0, hC⟩, hlt⟩ :=
    exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf (carlesonTwoSet ω ν)) zero_lt_one)
  have hC₀_pos : 0 < C₀ := hC0.trans hlt
  have hmem (u : Complex.DiskMeasureHarmonicBergmanSpace 2 ω) :
      MemLp (u : ℂ → ℂ) (ENNReal.ofReal 2) (ν.restrict (Metric.ball (0 : ℂ) 1)) := by
    rw [ENNReal.ofReal_ofNat]
    exact (memLp_two_iff_integrable_sq_norm
      (u.continuousOn.aestronglyMeasurable isOpen_ball.measurableSet)).mpr (hC u).1
  have hmem2 (u : Complex.DiskMeasureHarmonicBergmanSpace 2 ω) :
      MemLp (u : ℂ → ℂ) 2 (ν.restrict (Metric.ball (0 : ℂ) 1)) := by
    simpa [ENNReal.ofReal_ofNat] using hmem u
  have hint : IntegrableOn (fun ζ ↦ star (f ζ) * g ζ) (Metric.ball (0 : ℂ) 1) ν :=
    (hmem2 f).star.integrable_mul (hmem2 g)
  have hrpow (u : Complex.DiskMeasureHarmonicBergmanSpace 2 ω) :
      (∫ ζ in Metric.ball (0 : ℂ) 1, ‖u ζ‖ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) ≤
        C₀ ^ (1 / 2 : ℝ) * ‖u‖ := by
    simp_rw [Real.rpow_two]
    have h1 : 0 ≤ ∫ ζ in Metric.ball (0 : ℂ) 1, ‖u ζ‖ ^ 2 ∂ν :=
      setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _
    have h2 : ∫ ζ in Metric.ball (0 : ℂ) 1, ‖u ζ‖ ^ 2 ∂ν ≤ C₀ * ‖u‖ ^ 2 :=
      ((hC u).2).trans (mul_le_mul_of_nonneg_right hlt.le (sq_nonneg _))
    calc (∫ ζ in Metric.ball (0 : ℂ) 1, ‖u ζ‖ ^ 2 ∂ν) ^ (1 / 2 : ℝ)
        ≤ (C₀ * ‖u‖ ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow h1 h2 (by positivity)
      _ = C₀ ^ (1 / 2 : ℝ) * ‖u‖ := by
          rw [Real.mul_rpow hC₀_pos.le (sq_nonneg _), ← Real.rpow_natCast ‖u‖ 2,
            ← Real.rpow_mul (norm_nonneg _)]
          norm_num
  have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two (hmem f) (hmem g)
  refine ⟨hint, (norm_integral_le_integral_norm _).trans ?_⟩
  calc ∫ ζ in Metric.ball (0 : ℂ) 1, ‖star (f ζ) * g ζ‖ ∂ν
      = ∫ ζ in Metric.ball (0 : ℂ) 1, ‖f ζ‖ * ‖g ζ‖ ∂ν := by simp_rw [norm_mul, norm_star]
    _ ≤ (∫ ζ in Metric.ball (0 : ℂ) 1, ‖f ζ‖ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) *
          (∫ ζ in Metric.ball (0 : ℂ) 1, ‖g ζ‖ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) := hcs
    _ ≤ (C₀ ^ (1 / 2 : ℝ) * ‖f‖) * (C₀ ^ (1 / 2 : ℝ) * ‖g‖) :=
        mul_le_mul (hrpow f) (hrpow g) (by positivity) (by positivity)
    _ = C₀ * ‖f‖ * ‖g‖ := by
        have hsq : C₀ ^ (1 / 2 : ℝ) * C₀ ^ (1 / 2 : ℝ) = C₀ := by
          rw [← Real.rpow_add hC₀_pos]; norm_num
        calc (C₀ ^ (1 / 2 : ℝ) * ‖f‖) * (C₀ ^ (1 / 2 : ℝ) * ‖g‖)
            = (C₀ ^ (1 / 2 : ℝ) * C₀ ^ (1 / 2 : ℝ)) * ‖f‖ * ‖g‖ := by ring
          _ = C₀ * ‖f‖ * ‖g‖ := by rw [hsq]

/-- Canonical bounded measure Toeplitz operator `T_ν` on `L_h^2(ω)` constructed via Riesz
sesquilinear representation when `IsCarlesonMeasureFor 2 ω ν` holds, and `0` otherwise. -/
noncomputable def toeplitzMeasure (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] (ν : Measure ℂ) :
    Complex.DiskMeasureHarmonicBergmanSpace 2 ω →L[ℂ]
      Complex.DiskMeasureHarmonicBergmanSpace 2 ω := by
  classical
  exact if h : IsCarlesonMeasureFor 2 ω ν then
    InnerProductSpace.continuousLinearMapOfBilin <| LinearMap.mkContinuous₂
      { toFun := fun f ↦
          { toFun := fun g ↦ ∫ ζ in Metric.ball (0 : ℂ) 1, star (f ζ) * g ζ ∂ν
            map_add' := fun g₁ g₂ ↦ by
              simp only [Complex.DiskMeasureHarmonicBergmanSpace.add_apply, mul_add]
              exact integral_add (carlesonSesquiBound h f g₁).1 (carlesonSesquiBound h f g₂).1
            map_smul' := fun c g ↦ by
              simp only [Complex.DiskMeasureHarmonicBergmanSpace.smul_apply, RingHom.id_apply,
                smul_eq_mul]
              simp_rw [mul_left_comm (star (f _)) c, integral_const_mul] }
        map_add' := fun f₁ f₂ ↦ by
          ext g; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
            Complex.DiskMeasureHarmonicBergmanSpace.add_apply, star_add, add_mul,
            integral_add (carlesonSesquiBound h f₁ g).1 (carlesonSesquiBound h f₂ g).1]
        map_smul' := fun c f ↦ by
          ext g; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
            Complex.DiskMeasureHarmonicBergmanSpace.smul_apply, star_mul', smul_eq_mul,
            mul_assoc, integral_const_mul]; rfl }
      (sInf (carlesonTwoSet ω ν) + 1) fun f g ↦ (carlesonSesquiBound h f g).2
  else 0

/-- Inner-product representation of `toeplitzMeasure ω ν` for all `f, g ∈ L_h^2(ω)` whenever `ν`
is an `L_h^2(ω)` Carleson measure. -/
theorem inner_toeplitzMeasure (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] {ν : Measure ℂ}
    (h : IsCarlesonMeasureFor 2 ω ν)
    (g f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω) :
    ⟪g, toeplitzMeasure ω ν f⟫_ℂ = ∫ ζ in Metric.ball (0 : ℂ) 1, star (g ζ) * f ζ ∂ν := by
  classical
  unfold toeplitzMeasure
  rw [dite_eq_left h, ← inner_conj_symm, InnerProductSpace.continuousLinearMapOfBilin_apply]
  change star (∫ ζ in Metric.ball (0 : ℂ) 1, star (f ζ) * g ζ ∂ν) = _
  rw [Complex.star_def, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
  simp only [← Complex.star_def, star_mul', star_star]; ring

/-- Every `L_h^2(ω)` Carleson measure induces a bounded Toeplitz operator via `toeplitzMeasure`. -/
theorem isToeplitzOperatorFor_toeplitzMeasure (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] {ν : Measure ℂ}
    (h : IsCarlesonMeasureFor 2 ω ν) : IsToeplitzOperatorFor ω ν (toeplitzMeasure ω ν) :=
  fun f g _ _ ↦ inner_toeplitzMeasure ω h g f

/-- Vanishing of `toeplitzMeasure` when `¬ IsCarlesonMeasureFor 2 ω ν`. -/
theorem toeplitzMeasure_of_not_carleson (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] (ν : Measure ℂ)
    (h : ¬ IsCarlesonMeasureFor 2 ω ν) : toeplitzMeasure ω ν = 0 := by
  classical
  unfold toeplitzMeasure
  exact dite_eq_right h

private lemma lInfSesquiBound {H : Type*} [NormedAddCommGroup H]
    {μ : Measure ℂ} (coeF : H → ℂ → ℂ) (hmem : ∀ f : H, MemLp (coeF f) 2 μ)
    (hnorm : ∀ f : H, ‖f‖ ^ 2 = ∫ z, ‖coeF f z‖ ^ 2 ∂μ) {φ : ℂ → ℂ} (hφ : MemLp φ ∞ μ)
    (f g : H) :
    Integrable (fun z ↦ star (coeF f z) * (φ z * coeF g z)) μ ∧
      ‖∫ z, star (coeF f z) * (φ z * coeF g z) ∂μ‖ ≤
        (eLpNorm φ ∞ μ).toReal * ‖f‖ * ‖g‖ := by
  set M : ℝ := (eLpNorm φ ∞ μ).toReal
  have hae : ∀ᵐ z ∂μ, ‖φ z‖ ≤ M := (ae_le_eLpNormEssSup (f := φ) (μ := μ)).mono fun z hz ↦ by
    have ht : eLpNormEssSup φ μ ≠ ∞ :=
      (eLpNorm_exponent_top hφ.aestronglyMeasurable).symm ▸ hφ.eLpNorm_lt_top.ne
    simpa [M, eLpNorm_exponent_top hφ.aestronglyMeasurable] using ENNReal.toReal_mono ht hz
  have hint : Integrable (fun z ↦ star (coeF f z) * (φ z * coeF g z)) μ := by
    simpa [Pi.mul_def] using
      (hmem f).star.integrable_mul (hφ.smul (hmem g) : MemLp (φ • coeF g) 2 μ)
  have hcs : ∫ z, ‖coeF f z‖ * ‖coeF g z‖ ∂μ ≤ ‖f‖ * ‖g‖ := by
    have hr (u : H) : (∫ z, ‖coeF u z‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = ‖u‖ := by
      simp_rw [Real.rpow_two, ← hnorm u]; rw [← Real.rpow_natCast ‖u‖ 2,
        ← Real.rpow_mul (norm_nonneg _)]; norm_num
    have hle := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (by simpa [ENNReal.ofReal_ofNat] using hmem f)
      (by simpa [ENNReal.ofReal_ofNat] using hmem g)
    rwa [hr f, hr g] at hle
  refine ⟨hint, (norm_integral_le_integral_norm _).trans ?_⟩
  calc ∫ z, ‖star (coeF f z) * (φ z * coeF g z)‖ ∂μ
    _ ≤ ∫ z, M * (‖coeF f z‖ * ‖coeF g z‖) ∂μ :=
        integral_mono_ae hint.norm (((hmem f).norm.integrable_mul (hmem g).norm).const_mul M)
          (hae.mono fun z hz ↦ by
            dsimp only; rw [norm_mul, norm_mul, norm_star, mul_left_comm]
            exact mul_le_mul_of_nonneg_right hz (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    _ = M * ∫ z, ‖coeF f z‖ * ‖coeF g z‖ ∂μ := integral_const_mul _ _
    _ ≤ M * (‖f‖ * ‖g‖) := mul_le_mul_of_nonneg_left hcs ENNReal.toReal_nonneg
    _ = M * ‖f‖ * ‖g‖ := by ring

private noncomputable def lInfMulOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {μ : Measure ℂ} (coeF : H → ℂ → ℂ)
    (hadd : ∀ f g z, coeF (f + g) z = coeF f z + coeF g z)
    (hsmul : ∀ (c : ℂ) f z, coeF (c • f) z = c * coeF f z) (hmem : ∀ f : H, MemLp (coeF f) 2 μ)
    (hnorm : ∀ f : H, ‖f‖ ^ 2 = ∫ z, ‖coeF f z‖ ^ 2 ∂μ) (φ : ℂ → ℂ) : H →L[ℂ] H := by
  classical
  exact if h : MemLp (fun z ↦ star (φ z)) ∞ μ then
    InnerProductSpace.continuousLinearMapOfBilin <| LinearMap.mkContinuous₂
      { toFun := fun g ↦
          { toFun := fun f ↦ ∫ z, star (coeF g z) * (star (φ z) * coeF f z) ∂μ
            map_add' := fun f₁ f₂ ↦ by
              simp only [hadd, mul_add]
              exact integral_add (lInfSesquiBound coeF hmem hnorm h g f₁).1
                (lInfSesquiBound coeF hmem hnorm h g f₂).1
            map_smul' := fun c f ↦ by
              simp only [hsmul, RingHom.id_apply, smul_eq_mul]
              simp_rw [mul_left_comm (star (φ _)) c, mul_left_comm (star (coeF g _)) c,
                integral_const_mul] }
        map_add' := fun g₁ g₂ ↦ by
          ext f; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, hadd, star_add,
            add_mul, integral_add (lInfSesquiBound coeF hmem hnorm h g₁ f).1
              (lInfSesquiBound coeF hmem hnorm h g₂ f).1]
        map_smul' := fun c g ↦ by
          ext f; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, hsmul,
            star_mul', smul_eq_mul, mul_assoc, integral_const_mul]; rfl }
      (eLpNorm (fun z ↦ star (φ z)) ∞ μ).toReal
      fun g f ↦ (lInfSesquiBound coeF hmem hnorm h g f).2
  else 0

private lemma inner_lInfMulOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {μ : Measure ℂ} (coeF : H → ℂ → ℂ)
    (hadd : ∀ f g z, coeF (f + g) z = coeF f z + coeF g z)
    (hsmul : ∀ (c : ℂ) f z, coeF (c • f) z = c * coeF f z) (hmem : ∀ f : H, MemLp (coeF f) 2 μ)
    (hnorm : ∀ f : H, ‖f‖ ^ 2 = ∫ z, ‖coeF f z‖ ^ 2 ∂μ) {φ : ℂ → ℂ} (hφ : MemLp φ ∞ μ)
    (g f : H) :
    ⟪g, lInfMulOp coeF hadd hsmul hmem hnorm φ f⟫_ℂ = ∫ z, star (coeF g z) * φ z * coeF f z ∂μ := by
  classical
  have hstar : MemLp (fun z ↦ star (φ z)) ∞ μ := hφ.star; unfold lInfMulOp
  rw [dite_eq_left hstar, ← inner_conj_symm, InnerProductSpace.continuousLinearMapOfBilin_apply]
  change star (∫ z, star (coeF f z) * (star (φ z) * coeF g z) ∂μ) = _
  rw [Complex.star_def, ← integral_conj]; refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp only [← Complex.star_def, star_mul', star_star]; ring

private lemma lInfMulOp_of_not_memLp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {μ : Measure ℂ} (coeF : H → ℂ → ℂ)
    (hadd : ∀ f g z, coeF (f + g) z = coeF f z + coeF g z)
    (hsmul : ∀ (c : ℂ) f z, coeF (c • f) z = c * coeF f z) (hmem : ∀ f : H, MemLp (coeF f) 2 μ)
    (hnorm : ∀ f : H, ‖f‖ ^ 2 = ∫ z, ‖coeF f z‖ ^ 2 ∂μ) {φ : ℂ → ℂ} (hφ : ¬ MemLp φ ∞ μ) :
    lInfMulOp coeF hadd hsmul hmem hnorm φ = 0 := by
  classical
  unfold lInfMulOp; refine dite_eq_right fun hs ↦ hφ ?_
  simpa only [Pi.star_def, star_star] using MemLp.star hs

/-- Bounded-symbol Toeplitz operator `T_φ` on `L_h^2(ω_α)`. -/
noncomputable def harmonicToeplitz (α : ℝ) [Fact (-1 < α)] (φ : ℂ → ℂ) :
    Complex.DiskMeasureHarmonicBergmanSpace 2 (Complex.standardRadialWeight α) →L[ℂ]
      Complex.DiskMeasureHarmonicBergmanSpace 2 (Complex.standardRadialWeight α) :=
  lInfMulOp (fun f z ↦ f z) Complex.DiskMeasureHarmonicBergmanSpace.add_apply
    Complex.DiskMeasureHarmonicBergmanSpace.smul_apply
    (fun f ↦ f.memLp_two) Complex.DiskMeasureHarmonicBergmanSpace.norm_sq_eq_integral φ

/-- Inner product characterization of `harmonicToeplitz α φ` when `φ ∈ L^∞(ω_α)`. -/
@[simp] theorem inner_harmonicToeplitz (α : ℝ) [Fact (-1 < α)] {φ : ℂ → ℂ}
    (hφ : MemLp φ ∞ (Complex.diskWeightMeasure (Complex.standardRadialWeight α)))
    (g f : Complex.DiskMeasureHarmonicBergmanSpace 2 (Complex.standardRadialWeight α)) :
    ⟪g, harmonicToeplitz α φ f⟫_ℂ =
      ∫ z, star (g z) * φ z * f z ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α) :=
  inner_lInfMulOp _ _ _ _ _ hφ g f

/-- Pointwise reproducing formula for `harmonicToeplitz α φ`. -/
theorem harmonicToeplitz_apply_of_mem (α : ℝ) [Fact (-1 < α)] {φ : ℂ → ℂ}
    (hφ : MemLp φ ∞ (Complex.diskWeightMeasure (Complex.standardRadialWeight α)))
    (f : Complex.DiskMeasureHarmonicBergmanSpace 2 (Complex.standardRadialWeight α))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    harmonicToeplitz α φ f z =
      ∫ ζ, f ζ * star (Complex.harmonicStandardKernel α z ζ) * φ ζ
        ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α) := by
  rw [← Complex.DiskMeasureHarmonicBergmanSpace.inner_reproducingKernel_left hz
    (harmonicToeplitz α φ f), inner_harmonicToeplitz α hφ]
  refine integral_congr_ae ((Complex.ae_mem_ball_diskWeightMeasure _).mono fun ζ hζ ↦ ?_)
  dsimp only; rw [Complex.reproducingKernel_standardRadialWeight_apply α hz hζ]; ring

/-- Vanishing of `harmonicToeplitz α φ` when `φ ∉ L^∞(ω_α)`. -/
@[simp] theorem harmonicToeplitz_of_not_memLp (α : ℝ) [Fact (-1 < α)] {φ : ℂ → ℂ}
    (hφ : ¬ MemLp φ ∞ (Complex.diskWeightMeasure (Complex.standardRadialWeight α))) :
    harmonicToeplitz α φ = 0 :=
  lInfMulOp_of_not_memLp _ _ _ _ _ hφ

/-- Bounded-symbol Toeplitz operator `\mathbb{T}_φ` on `L_a^2(ω_α)`. -/
noncomputable def analyticToeplitz (α : ℝ) [Fact (-1 < α)] (φ : ℂ → ℂ) :
    Complex.DiskMeasureBergmanSpace 2 (Complex.standardRadialWeight α) →L[ℂ]
      Complex.DiskMeasureBergmanSpace 2 (Complex.standardRadialWeight α) :=
  lInfMulOp (fun f z ↦ f z) Complex.DiskMeasureBergmanSpace.add_apply
    Complex.DiskMeasureBergmanSpace.smul_apply
    (fun f ↦ by simpa [ENNReal.ofReal_ofNat] using f.memLp)
    Complex.DiskMeasureBergmanSpace.norm_sq_eq_integral φ

/-- Inner product characterization of `analyticToeplitz α φ` when `φ ∈ L^∞(ω_α)`. -/
@[simp] theorem inner_analyticToeplitz (α : ℝ) [Fact (-1 < α)] {φ : ℂ → ℂ}
    (hφ : MemLp φ ∞ (Complex.diskWeightMeasure (Complex.standardRadialWeight α)))
    (g f : Complex.DiskMeasureBergmanSpace 2 (Complex.standardRadialWeight α)) :
    ⟪g, analyticToeplitz α φ f⟫_ℂ =
      ∫ z, star (g z) * φ z * f z ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α) :=
  inner_lInfMulOp _ _ _ _ _ hφ g f

/-- Pointwise reproducing formula for `analyticToeplitz α φ`. -/
theorem analyticToeplitz_apply_of_mem (α : ℝ) [Fact (-1 < α)] {φ : ℂ → ℂ}
    (hφ : MemLp φ ∞ (Complex.diskWeightMeasure (Complex.standardRadialWeight α)))
    (f : Complex.DiskMeasureBergmanSpace 2 (Complex.standardRadialWeight α))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    analyticToeplitz α φ f z =
      ∫ ζ, f ζ * star (Complex.analyticStandardKernel α z ζ) * φ ζ
        ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α) := by
  rw [← Complex.DiskMeasureBergmanSpace.inner_analyticReproducingKernel_left hz
    (analyticToeplitz α φ f), inner_analyticToeplitz α hφ]
  refine integral_congr_ae ((Complex.ae_mem_ball_diskWeightMeasure _).mono fun ζ hζ ↦ ?_)
  dsimp only; rw [Complex.analyticReproducingKernel_standardRadialWeight_apply α hz hζ]; ring

/-- Vanishing of `analyticToeplitz α φ` when `φ ∉ L^∞(ω_α)`. -/
@[simp] theorem analyticToeplitz_of_not_memLp (α : ℝ) [Fact (-1 < α)] {φ : ℂ → ℂ}
    (hφ : ¬ MemLp φ ∞ (Complex.diskWeightMeasure (Complex.standardRadialWeight α))) :
    analyticToeplitz α φ = 0 :=
  lInfMulOp_of_not_memLp _ _ _ _ _ hφ

/-- Weighted harmonic Berezin transform `\widetilde{φ}` on `L_h^2(ω_α)`. -/
noncomputable def harmonicBerezin (α : ℝ) [Fact (-1 < α)] (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  (Metric.ball (0 : ℂ) 1).indicator (fun w ↦
    ((‖Complex.DiskMeasureHarmonicBergmanSpace.reproducingKernel
        (Complex.standardRadialWeight α) w‖ ^ 2 : ℝ) : ℂ)⁻¹ *
      ∫ ζ, φ ζ * ((‖Complex.harmonicStandardKernel α w ζ‖ ^ 2 : ℝ) : ℂ)
        ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α)) z

/-- Definitional expansion of `harmonicBerezin`. -/
theorem harmonicBerezin_def (α : ℝ) [Fact (-1 < α)] (φ : ℂ → ℂ) :
    harmonicBerezin α φ = (Metric.ball (0 : ℂ) 1).indicator (fun w ↦
      ((‖Complex.DiskMeasureHarmonicBergmanSpace.reproducingKernel
          (Complex.standardRadialWeight α) w‖ ^ 2 : ℝ) : ℂ)⁻¹ *
        ∫ ζ, φ ζ * ((‖Complex.harmonicStandardKernel α w ζ‖ ^ 2 : ℝ) : ℂ)
          ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α)) := by
  unfold harmonicBerezin; rfl

/-- Evaluation of `harmonicBerezin` inside `𝔻`. -/
@[simp] theorem harmonicBerezin_apply_of_mem (α : ℝ) [Fact (-1 < α)] (φ : ℂ → ℂ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    harmonicBerezin α φ z =
      ((‖Complex.DiskMeasureHarmonicBergmanSpace.reproducingKernel
          (Complex.standardRadialWeight α) z‖ ^ 2 : ℝ) : ℂ)⁻¹ *
        ∫ ζ, φ ζ * ((‖Complex.harmonicStandardKernel α z ζ‖ ^ 2 : ℝ) : ℂ)
          ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α) :=
  (congrFun (harmonicBerezin_def α φ) z).trans (indicator_of_mem hz _)

/-- Vanishing of `harmonicBerezin` outside `𝔻`. -/
@[simp] theorem harmonicBerezin_apply_of_notMem (α : ℝ) [Fact (-1 < α)] (φ : ℂ → ℂ)
    {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    harmonicBerezin α φ z = 0 :=
  (congrFun (harmonicBerezin_def α φ) z).trans (indicator_of_notMem hz _)

/-- Weighted analytic Berezin transform `\widehat{φ}` on `L_a^2(ω_α)`. -/
noncomputable def analyticBerezin (α : ℝ) [Fact (-1 < α)] (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  (Metric.ball (0 : ℂ) 1).indicator (fun w ↦
    ((‖Complex.DiskMeasureBergmanSpace.analyticReproducingKernel
        (Complex.standardRadialWeight α) w‖ ^ 2 : ℝ) : ℂ)⁻¹ *
      ∫ ζ, φ ζ * ((‖Complex.analyticStandardKernel α w ζ‖ ^ 2 : ℝ) : ℂ)
        ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α)) z

/-- Definitional expansion of `analyticBerezin`. -/
theorem analyticBerezin_def (α : ℝ) [Fact (-1 < α)] (φ : ℂ → ℂ) :
    analyticBerezin α φ = (Metric.ball (0 : ℂ) 1).indicator (fun w ↦
      ((‖Complex.DiskMeasureBergmanSpace.analyticReproducingKernel
          (Complex.standardRadialWeight α) w‖ ^ 2 : ℝ) : ℂ)⁻¹ *
        ∫ ζ, φ ζ * ((‖Complex.analyticStandardKernel α w ζ‖ ^ 2 : ℝ) : ℂ)
          ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α)) := by
  unfold analyticBerezin; rfl

/-- Evaluation of `analyticBerezin` inside `𝔻`. -/
@[simp] theorem analyticBerezin_apply_of_mem (α : ℝ) [Fact (-1 < α)] (φ : ℂ → ℂ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    analyticBerezin α φ z =
      ((‖Complex.DiskMeasureBergmanSpace.analyticReproducingKernel
          (Complex.standardRadialWeight α) z‖ ^ 2 : ℝ) : ℂ)⁻¹ *
        ∫ ζ, φ ζ * ((‖Complex.analyticStandardKernel α z ζ‖ ^ 2 : ℝ) : ℂ)
          ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α) :=
  (congrFun (analyticBerezin_def α φ) z).trans (indicator_of_mem hz _)

/-- Vanishing of `analyticBerezin` outside `𝔻`. -/
@[simp] theorem analyticBerezin_apply_of_notMem (α : ℝ) [Fact (-1 < α)] (φ : ℂ → ℂ)
    {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    analyticBerezin α φ z = 0 :=
  (congrFun (analyticBerezin_def α φ) z).trans (indicator_of_notMem hz _)

private lemma star_mul_self_eq_norm_sq (c : ℂ) : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def]; exact_mod_cast Complex.conj_mul' c

/-- Inner-product formula for `harmonicBerezin α φ z` when `φ ∈ L^∞(ω_α)` and `z ∈ 𝔻`. -/
theorem harmonicBerezin_eq_inner (α : ℝ) [Fact (-1 < α)] {φ : ℂ → ℂ}
    (hφ : MemLp φ ∞ (Complex.diskWeightMeasure (Complex.standardRadialWeight α)))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    harmonicBerezin α φ z =
      ((‖Complex.DiskMeasureHarmonicBergmanSpace.reproducingKernel
          (Complex.standardRadialWeight α) z‖ ^ 2 : ℝ) : ℂ)⁻¹ *
        ⟪Complex.DiskMeasureHarmonicBergmanSpace.reproducingKernel
            (Complex.standardRadialWeight α) z,
          harmonicToeplitz α φ (Complex.DiskMeasureHarmonicBergmanSpace.reproducingKernel
            (Complex.standardRadialWeight α) z)⟫_ℂ := by
  rw [harmonicBerezin_apply_of_mem α φ hz, inner_harmonicToeplitz α hφ]
  congr 1; refine integral_congr_ae ((Complex.ae_mem_ball_diskWeightMeasure _).mono fun ζ hζ ↦ ?_)
  dsimp only; rw [Complex.reproducingKernel_standardRadialWeight_apply α hz hζ,
    ← star_mul_self_eq_norm_sq]; ring

/-- Inner-product formula for `analyticBerezin α φ z` when `φ ∈ L^∞(ω_α)` and `z ∈ 𝔻`. -/
theorem analyticBerezin_eq_inner (α : ℝ) [Fact (-1 < α)] {φ : ℂ → ℂ}
    (hφ : MemLp φ ∞ (Complex.diskWeightMeasure (Complex.standardRadialWeight α)))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    analyticBerezin α φ z =
      ((‖Complex.DiskMeasureBergmanSpace.analyticReproducingKernel
          (Complex.standardRadialWeight α) z‖ ^ 2 : ℝ) : ℂ)⁻¹ *
        ⟪Complex.DiskMeasureBergmanSpace.analyticReproducingKernel
            (Complex.standardRadialWeight α) z,
          analyticToeplitz α φ (Complex.DiskMeasureBergmanSpace.analyticReproducingKernel
            (Complex.standardRadialWeight α) z)⟫_ℂ := by
  rw [analyticBerezin_apply_of_mem α φ hz, inner_analyticToeplitz α hφ]
  congr 1; refine integral_congr_ae ((Complex.ae_mem_ball_diskWeightMeasure _).mono fun ζ hζ ↦ ?_)
  dsimp only; rw [Complex.analyticReproducingKernel_standardRadialWeight_apply α hz hζ,
    ← star_mul_self_eq_norm_sq]; ring

end Papers.arxiv_1603_06085
