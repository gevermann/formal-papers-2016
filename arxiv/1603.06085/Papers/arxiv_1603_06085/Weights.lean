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

public import Papers.arxiv_1603_06085.Defs
public import PaperLib.Analysis.Complex.DiskSpace.MeasureHarmonicBergman
public import PaperLib.Analysis.Complex.BekolleBonami.BergmanProjection

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Muckenhoupt $\mathcal{A}_2$ Weights on the Unit Disc (`arXiv:1603.06085v1`)

Defines `diskA2Char`, `diskA2Const`, and `IsDiskA2Weight` for Zipeng Wang and Xianfeng Zhao,
*Toeplitz operators on the weighted harmonic Bergman spaces* (`arXiv:1603.06085v1`), proves Remark 1
(`IsAdmissibleDiskWeight`), inversion symmetry, closed-disc $\mathcal{A}_2$ extension, bounded
weight construction, and the embedding into Békollé–Bonami $B_2$ weights under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1603_06085

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Real

/-- The Muckenhoupt $\mathcal{A}_2$ characteristic `[ω]_{𝒜_2}` over `diskBall a r`. -/
noncomputable def diskA2Char (ω : ℂ → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (a : ℂ) (_ : a ∈ Metric.ball (0 : ℂ) 1) (r : ℝ) (_ : r ∈ Set.Ioo (0 : ℝ) 1),
    (Complex.diskWeightMeasure ω (diskBall a r) *
      Complex.diskWeightMeasure ω⁻¹ (diskBall a r)) / (Complex.diskAreaMeasure (diskBall a r)) ^ 2

/-- Definitional expansion of `diskA2Char`. -/
theorem diskA2Char_def (ω : ℂ → ℝ≥0∞) :
    diskA2Char ω = ⨆ (a : ℂ) (_ : a ∈ Metric.ball (0 : ℂ) 1) (r : ℝ) (_ : r ∈ Set.Ioo (0 : ℝ) 1),
      (Complex.diskWeightMeasure ω (diskBall a r) *
        Complex.diskWeightMeasure ω⁻¹ (diskBall a r)) /
        (Complex.diskAreaMeasure (diskBall a r)) ^ 2 := by unfold diskA2Char; rfl

/-- Real-valued $\mathcal{A}_2$ constant `[ω]_{𝒜_2}`. -/
noncomputable def diskA2Const (ω : ℂ → ℝ≥0∞) : ℝ := (diskA2Char ω).toReal

/-- Definitional expansion of `diskA2Const`. -/
theorem diskA2Const_def (ω : ℂ → ℝ≥0∞) : diskA2Const ω = (diskA2Char ω).toReal := by
  unfold diskA2Const; rfl

/-- Symmetry of `diskA2Char` under weight inversion `ω ↦ ω⁻¹`. -/
@[simp] theorem diskA2Char_inv (ω : ℂ → ℝ≥0∞) : diskA2Char ω⁻¹ = diskA2Char ω := by
  simp only [diskA2Char_def, inv_inv, mul_comm]

/-- Symmetry of `diskA2Const` under weight inversion `ω ↦ ω⁻¹`. -/
@[simp] theorem diskA2Const_inv (ω : ℂ → ℝ≥0∞) : diskA2Const ω⁻¹ = diskA2Const ω := by
  simp only [diskA2Const_def, diskA2Char_inv]

/-- A Muckenhoupt $\mathcal{A}_2$ weight on `(𝔻, d, dA)`. -/
class IsDiskA2Weight (ω : ℂ → ℝ≥0∞) : Prop where
  /-- `ω` is Borel measurable on `ℂ`. -/
  measurable : Measurable ω
  /-- `ω > 0` almost everywhere under `Complex.diskAreaMeasure`. -/
  ae_pos : ∀ᵐ z ∂Complex.diskAreaMeasure, 0 < ω z
  /-- `ω < ∞` almost everywhere under `Complex.diskAreaMeasure`. -/
  ae_lt_top : ∀ᵐ z ∂Complex.diskAreaMeasure, ω z < ∞
  /-- `ω ∈ L^1(𝔻, dA)`. -/
  lintegral_lt_top : ∫⁻ z, ω z ∂Complex.diskAreaMeasure < ∞
  /-- Finite Muckenhoupt $\mathcal{A}_2$ characteristic. -/
  diskA2Char_lt_top : diskA2Char ω < ∞

private lemma div_sq_le_iff {x y z : ℝ≥0∞} (hy0 : 0 < y) (hy_top : y < ∞) :
    x / y ^ 2 ≤ z ↔ x ≤ z * y ^ 2 :=
  ENNReal.div_le_iff_le_mul (Or.inl (pow_ne_zero 2 hy0.ne'))
    (Or.inl (ENNReal.pow_ne_top hy_top.ne))

/-- Pointwise quotient bound from `diskA2Char ω` on `diskBall a r` (`a ∈ 𝔻`, `r ∈ (0, 1)`). -/
theorem diskWeightMeasure_mul_inv_le_diskA2Char (ω : ℂ → ℝ≥0∞)
    {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Complex.diskWeightMeasure ω (diskBall a r) * Complex.diskWeightMeasure ω⁻¹ (diskBall a r) ≤
      diskA2Char ω * (Complex.diskAreaMeasure (diskBall a r)) ^ 2 :=
  (div_sq_le_iff (diskAreaMeasure_diskBall_pos ha hr.1) (diskAreaMeasure_diskBall_lt_top a r)).mp <|
    diskA2Char_def ω ▸ le_iSup₂_of_le a ha (le_iSup₂_of_le r hr le_rfl)

/-- Set-measure identity for `Complex.diskWeightMeasure`. -/
theorem diskWeightMeasure_apply_eq_setLIntegral (ω : ℂ → ℝ≥0∞) {E : Set ℂ}
    (hE : MeasurableSet E) :
    Complex.diskWeightMeasure ω E = ∫⁻ z in E, ω z ∂Complex.diskAreaMeasure := by
  rw [Complex.diskWeightMeasure_def, MeasureTheory.withDensity_apply _ hE]

/-- Cauchy–Schwarz lower bound `(dA(E))^2 ≤ |E|_ω * |E|_{ω⁻¹}` for measurable `E`. -/
theorem diskAreaMeasure_sq_le_diskWeightMeasure_mul_inv (ω : ℂ → ℝ≥0∞)
    (hm : Measurable ω) (hae_pos : ∀ᵐ z ∂Complex.diskAreaMeasure, 0 < ω z)
    (hae_top : ∀ᵐ z ∂Complex.diskAreaMeasure, ω z < ∞) {E : Set ℂ} (hE : MeasurableSet E) :
    (Complex.diskAreaMeasure E) ^ 2 ≤
      Complex.diskWeightMeasure ω E * Complex.diskWeightMeasure ω⁻¹ E := by
  have h1 : ∀ᵐ z ∂Complex.diskAreaMeasure.restrict E,
      (1 : ℝ≥0∞) = (ω z) ^ (1 / 2 : ℝ) * ((ω z)⁻¹) ^ (1 / 2 : ℝ) := by
    filter_upwards [ae_restrict_of_ae hae_pos, ae_restrict_of_ae hae_top] with z hp ht
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.mul_inv_cancel hp.ne' ht.ne,
      ENNReal.one_rpow]
  have hsq (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = x := by
    rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
  have hle : Complex.diskAreaMeasure E ≤ (Complex.diskWeightMeasure ω E) ^ (1 / 2 : ℝ) *
      (Complex.diskWeightMeasure ω⁻¹ E) ^ (1 / 2 : ℝ) := by
    rw [← setLIntegral_one, lintegral_congr_ae h1]
    simpa only [Pi.mul_apply, hsq, diskWeightMeasure_apply_eq_setLIntegral _ hE, Pi.inv_apply] using
      ENNReal.lintegral_mul_le_Lp_mul_Lq (Complex.diskAreaMeasure.restrict E)
        Real.HolderConjugate.two_two (hm.aemeasurable.pow_const (1 / 2 : ℝ))
        (hm.inv.aemeasurable.pow_const (1 / 2 : ℝ))
  calc (Complex.diskAreaMeasure E) ^ 2 = (Complex.diskAreaMeasure E) ^ (2 : ℝ) := by norm_cast
    _ ≤ ((Complex.diskWeightMeasure ω E) ^ (1 / 2 : ℝ) *
          (Complex.diskWeightMeasure ω⁻¹ E) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow hle (by norm_num)
    _ = Complex.diskWeightMeasure ω E * Complex.diskWeightMeasure ω⁻¹ E := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hsq, hsq]

/-- Every `IsDiskA2Weight ω` has `1 ≤ diskA2Char ω`. -/
theorem one_le_diskA2Char (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] : 1 ≤ diskA2Char ω := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by simp
  have hr : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hcs := diskAreaMeasure_sq_le_diskWeightMeasure_mul_inv ω IsDiskA2Weight.measurable
    IsDiskA2Weight.ae_pos IsDiskA2Weight.ae_lt_top (measurableSet_diskBall 0 (1 / 2))
  exact (ENNReal.mul_le_mul_iff_left (pow_ne_zero 2 (diskAreaMeasure_diskBall_pos h0 hr.1).ne')
    (ENNReal.pow_ne_top (diskAreaMeasure_diskBall_lt_top 0 (1 / 2)).ne)).mp
    (by simpa only [one_mul] using hcs.trans (diskWeightMeasure_mul_inv_le_diskA2Char ω h0 hr))

/-- Every `IsDiskA2Weight ω` has `1 ≤ diskA2Const ω`. -/
theorem one_le_diskA2Const (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] : 1 ≤ diskA2Const ω := by
  simpa [diskA2Const_def] using
    ENNReal.toReal_mono (IsDiskA2Weight.diskA2Char_lt_top (ω := ω)).ne (one_le_diskA2Char ω)

/-- Positivity of `diskA2Const ω` for `[IsDiskA2Weight ω]`. -/
theorem diskA2Const_pos (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] : 0 < diskA2Const ω :=
  lt_of_lt_of_le zero_lt_one (one_le_diskA2Const ω)

/-- Positivity of `Complex.diskWeightMeasure ω E` whenever `E` has positive area and `ω > 0` a.e. -/
theorem diskWeightMeasure_pos_of_area_pos (ω : ℂ → ℝ≥0∞) (hm : Measurable ω)
    (hae_pos : ∀ᵐ z ∂Complex.diskAreaMeasure, 0 < ω z)
    (hae_top : ∀ᵐ z ∂Complex.diskAreaMeasure, ω z < ∞)
    {E : Set ℂ} (hE : MeasurableSet E) (hpos : 0 < Complex.diskAreaMeasure E) :
    0 < Complex.diskWeightMeasure ω E := by
  by_contra h0; have hcs := diskAreaMeasure_sq_le_diskWeightMeasure_mul_inv ω hm hae_pos hae_top hE
  rw [le_antisymm (not_lt.mp h0) bot_le, zero_mul] at hcs
  exact hpos.ne' (sq_eq_zero_iff.mp (le_antisymm hcs bot_le))

/-- On any `diskBall a r` (`a ∈ 𝔻`, `r > 0`), `|diskBall a r|_ω > 0` when `[IsDiskA2Weight ω]`. -/
theorem diskWeightMeasure_diskBall_pos (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) {r : ℝ} (hr : 0 < r) :
    0 < Complex.diskWeightMeasure ω (diskBall a r) :=
  diskWeightMeasure_pos_of_area_pos ω IsDiskA2Weight.measurable IsDiskA2Weight.ae_pos
    IsDiskA2Weight.ae_lt_top (measurableSet_diskBall a r) (diskAreaMeasure_diskBall_pos ha hr)

/-- Finiteness of `|diskBall a r|_ω` for `[IsDiskA2Weight ω]`. -/
theorem diskWeightMeasure_diskBall_lt_top (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] (a : ℂ) (r : ℝ) :
    Complex.diskWeightMeasure ω (diskBall a r) < ∞ :=
  (diskWeightMeasure_apply_eq_setLIntegral ω (measurableSet_diskBall a r)).symm ▸
    (setLIntegral_le_lintegral _ _).trans_lt IsDiskA2Weight.lintegral_lt_top

/-- Finiteness of `|diskBall a r|_{ω⁻¹}` for `[IsDiskA2Weight ω]`, `a ∈ 𝔻`, `r ∈ (0, 1)`. -/
theorem diskWeightMeasure_inv_diskBall_lt_top (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Complex.diskWeightMeasure ω⁻¹ (diskBall a r) < ∞ := by
  have hle := diskWeightMeasure_mul_inv_le_diskA2Char ω ha hr
  have hrhs := ENNReal.mul_lt_top (IsDiskA2Weight.diskA2Char_lt_top (ω := ω))
    (ENNReal.pow_lt_top (n := 2) (diskAreaMeasure_diskBall_lt_top a r))
  by_contra htop; rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.mul_top (diskWeightMeasure_diskBall_pos ω ha hr.1).ne'] at hle
  exact hrhs.ne (top_le_iff.mp hle)

/-- Global integrability of `ω⁻¹` for every `IsDiskA2Weight ω`. -/
theorem IsDiskA2Weight.lintegral_inv_lt_top (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] :
    ∫⁻ z, (ω z)⁻¹ ∂Complex.diskAreaMeasure < ∞ := by
  obtain ⟨F, hF⟩ := (isCompact_closedBall (0 : ℂ) 1).elim_finite_subcover
    (fun a : {x : ℂ // x ∈ Metric.ball (0 : ℂ) 1} ↦ Metric.ball a.1 (3 / 4 : ℝ))
    (fun _ ↦ isOpen_ball) fun z hz ↦ by
      rw [mem_closedBall_zero_iff] at hz
      refine mem_iUnion.mpr ⟨⟨(1 / 2 : ℝ) • z, mem_ball_zero_iff.mpr <| by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith⟩, mem_ball_iff_norm.mpr ?_⟩
      rw [show z - (1 / 2 : ℝ) • z = (1 / 2 : ℝ) • z by rw [Complex.real_smul]; push_cast; ring,
        norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
  have hdisc : Metric.ball (0 : ℂ) 1 ⊆ ⋃ a ∈ F, diskBall a.1 (3 / 4 : ℝ) := fun z hz ↦
    let ⟨a, haF, haz⟩ := mem_iUnion₂.mp (hF (Metric.ball_subset_closedBall hz))
    mem_iUnion₂.mpr ⟨a, haF, (mem_diskBall_iff a.1 z (3 / 4 : ℝ)).mpr ⟨hz, haz⟩⟩
  rw [show ∫⁻ z, (ω z)⁻¹ ∂Complex.diskAreaMeasure =
      Complex.diskWeightMeasure ω⁻¹ (Metric.ball (0 : ℂ) 1) by
    rw [diskWeightMeasure_apply_eq_setLIntegral _ isOpen_ball.measurableSet,
      Measure.restrict_eq_self_of_ae_mem Complex.ae_mem_ball_diskAreaMeasure]; simp]
  exact ((measure_mono hdisc).trans (measure_biUnion_finset_le _ _)).trans_lt
    (ENNReal.sum_lt_top.mpr fun a _ ↦
      diskWeightMeasure_inv_diskBall_lt_top ω a.2 ⟨by norm_num, by norm_num⟩)

/-- Inversion symmetry for `IsDiskA2Weight`. Kept as a `theorem` to avoid typeclass loops. -/
theorem IsDiskA2Weight.inv (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] : IsDiskA2Weight ω⁻¹ where
  measurable := IsDiskA2Weight.measurable.inv
  ae_pos := (IsDiskA2Weight.ae_lt_top (ω := ω)).mono fun _ hz ↦
    pos_iff_ne_zero.mpr (ENNReal.inv_ne_zero.mpr hz.ne)
  ae_lt_top := (IsDiskA2Weight.ae_pos (ω := ω)).mono fun _ hz ↦ ENNReal.inv_lt_top.mpr hz
  lintegral_lt_top := IsDiskA2Weight.lintegral_inv_lt_top ω
  diskA2Char_lt_top := by rw [diskA2Char_inv]; exact IsDiskA2Weight.diskA2Char_lt_top

/-- **Remark 1**: Every $\mathcal{A}_2$ weight is an admissible disc weight. -/
instance instIsAdmissibleDiskWeightOfA2 (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] :
    Complex.IsAdmissibleDiskWeight ω :=
  Complex.IsAdmissibleDiskWeight.of_lintegral_inv_lt_top IsDiskA2Weight.measurable.aemeasurable
    IsDiskA2Weight.ae_lt_top (IsDiskA2Weight.lintegral_inv_lt_top ω)

/-- **Remark 1**: The inverse `ω⁻¹` of an $\mathcal{A}_2$ weight is admissible. -/
instance instIsAdmissibleDiskWeightInvOfA2 (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] :
    Complex.IsAdmissibleDiskWeight ω⁻¹ := @instIsAdmissibleDiskWeightOfA2 ω⁻¹ (IsDiskA2Weight.inv ω)

/-- Global finiteness of `Complex.diskWeightMeasure ω` for `[IsDiskA2Weight ω]`. -/
instance instIsFiniteMeasureDiskWeightA2 (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] :
    IsFiniteMeasure (Complex.diskWeightMeasure ω) where
  measure_univ_lt_top := by
    rw [diskWeightMeasure_apply_eq_setLIntegral _ MeasurableSet.univ, setLIntegral_univ]
    exact IsDiskA2Weight.lintegral_lt_top

/-- Global finiteness of `Complex.diskWeightMeasure ω⁻¹` for `[IsDiskA2Weight ω]`. -/
theorem isFiniteMeasure_diskWeightMeasure_inv (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] :
    IsFiniteMeasure (Complex.diskWeightMeasure ω⁻¹) :=
  @instIsFiniteMeasureDiskWeightA2 ω⁻¹ (IsDiskA2Weight.inv ω)

/-- Positivity of `Complex.diskWeightMeasure ω (pseudoDisk a r)` for `a ∈ 𝔻`, `r > 0`. -/
theorem diskWeightMeasure_pseudoDisk_pos (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) {r : ℝ} (hr : 0 < r) :
    0 < Complex.diskWeightMeasure ω (pseudoDisk a r) :=
  diskWeightMeasure_pos_of_area_pos ω IsDiskA2Weight.measurable IsDiskA2Weight.ae_pos
    IsDiskA2Weight.ae_lt_top (measurableSet_pseudoDisk ha r) (diskAreaMeasure_pseudoDisk_pos ha hr)

/-- Finiteness of `Complex.diskWeightMeasure ω (pseudoDisk a r)`. -/
theorem diskWeightMeasure_pseudoDisk_lt_top (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    (a : ℂ) (r : ℝ) : Complex.diskWeightMeasure ω (pseudoDisk a r) < ∞ := measure_lt_top _ _

/-- Positivity of `Complex.diskWeightMeasure ω (whitneyDisk a r)` for `a ∈ 𝔻`, `r > 0`. -/
theorem diskWeightMeasure_whitneyDisk_pos (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) {r : ℝ} (hr : 0 < r) :
    0 < Complex.diskWeightMeasure ω (whitneyDisk a r) :=
  diskWeightMeasure_pos_of_area_pos ω IsDiskA2Weight.measurable IsDiskA2Weight.ae_pos
    IsDiskA2Weight.ae_lt_top (measurableSet_whitneyDisk a r) (diskAreaMeasure_whitneyDisk_pos ha hr)

/-- Finiteness of `Complex.diskWeightMeasure ω (whitneyDisk a r)`. -/
theorem diskWeightMeasure_whitneyDisk_lt_top (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    (a : ℂ) (r : ℝ) : Complex.diskWeightMeasure ω (whitneyDisk a r) < ∞ := measure_lt_top _ _

/-- Real $\mathcal{A}_2$ inequality on `diskBall a r` for `a ∈ 𝔻` and `r ∈ (0, 1)`. -/
theorem diskWeightMeasure_real_mul_inv_le_diskA2Const (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (Complex.diskWeightMeasure ω).real (diskBall a r) *
        (Complex.diskWeightMeasure ω⁻¹).real (diskBall a r) ≤
      diskA2Const ω * (Complex.diskAreaMeasure.real (diskBall a r)) ^ 2 := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (IsDiskA2Weight.diskA2Char_lt_top (ω := ω)).ne
      (ENNReal.pow_ne_top (diskAreaMeasure_diskBall_lt_top a r).ne))
    (diskWeightMeasure_mul_inv_le_diskA2Char ω ha hr)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow] at h
  simpa only [Measure.real_def, diskA2Const_def] using h

/-- Global unit-disc product bound `|𝔻|_ω * |𝔻|_{ω⁻¹} ≤ diskA2Char ω`. -/
theorem diskWeightMeasure_unitDisc_mul_inv_le_diskA2Char (ω : ℂ → ℝ≥0∞) :
    Complex.diskWeightMeasure ω (Metric.ball (0 : ℂ) 1) *
        Complex.diskWeightMeasure ω⁻¹ (Metric.ball (0 : ℂ) 1) ≤ diskA2Char ω := by
  let rseq : ℕ → ℝ := fun n ↦ 1 - ((n : ℝ) + 2)⁻¹
  have hmono : ∀ m n : ℕ, m ≤ n → diskBall 0 (rseq m) ⊆ diskBall 0 (rseq n) := fun m n h z hz ↦ by
    simp only [mem_diskBall_iff, mem_ball_zero_iff] at hz ⊢
    have : ((n : ℝ) + 2)⁻¹ ≤ ((m : ℝ) + 2)⁻¹ := inv_anti₀ (by positivity) (by gcongr)
    exact ⟨hz.1, by dsimp [rseq] at *; linarith⟩
  have hunion : (⋃ n : ℕ, diskBall 0 (rseq n)) = Metric.ball (0 : ℂ) 1 := by
    ext z; simp only [mem_iUnion, mem_diskBall_iff, mem_ball_zero_iff]
    refine ⟨fun ⟨_, hz, _⟩ ↦ hz, fun hz ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (1 / (1 - ‖z‖))
    have : ((n : ℝ) + 2)⁻¹ < 1 - ‖z‖ :=
      one_div ((n : ℝ) + 2) ▸ (one_div_lt (sub_pos.mpr hz) (by positivity)).mp (by linarith)
    exact ⟨n, hz, by dsimp [rseq]; linarith⟩
  have hbd (n : ℕ) : Complex.diskWeightMeasure ω (diskBall 0 (rseq n)) *
        Complex.diskWeightMeasure ω⁻¹ (diskBall 0 (rseq n)) ≤ diskA2Char ω :=
    (diskWeightMeasure_mul_inv_le_diskA2Char ω (a := 0) (by simp)
      ⟨by change 0 < 1 - ((n : ℝ) + 2)⁻¹
          linarith [inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < n + 2)],
        sub_lt_self 1 (inv_pos.mpr (by positivity))⟩).trans <| by
      have h1 : Complex.diskAreaMeasure (diskBall 0 (rseq n)) ≤ 1 :=
        (measure_mono ((diskBall_subset_unitDisc 0 _).trans (subset_univ _))).trans_eq measure_univ
      simpa using mul_le_mul_right (pow_le_pow_left' h1 2) (diskA2Char ω)
  by_cases h1 : Complex.diskWeightMeasure ω (Metric.ball (0 : ℂ) 1) = 0; · simp [h1]
  by_cases h2 : Complex.diskWeightMeasure ω⁻¹ (Metric.ball (0 : ℂ) 1) = 0; · simp [h2]
  exact le_of_tendsto (ENNReal.Tendsto.mul (hunion ▸ tendsto_measure_iUnion_atTop hmono)
    (Or.inl h1) (hunion ▸ tendsto_measure_iUnion_atTop hmono) (Or.inl h2))
    (Eventually.of_forall hbd)

private lemma mul_inv_le_of_area_sq_bound (ω : ℂ → ℝ≥0∞) {E : Set ℂ}
    (hE : E ⊆ Metric.ball (0 : ℂ) 1) {n : ℕ} (x : ℝ) {area : ℝ≥0∞} (hx : 0 ≤ x)
    (h1 : (1 : ℝ) = (n : ℝ) * x ^ 2) (ha : ENNReal.ofReal x ≤ area) :
    Complex.diskWeightMeasure ω E * Complex.diskWeightMeasure ω⁻¹ E ≤
      (n : ℝ≥0∞) * diskA2Char ω * area ^ 2 := by
  have hsq : (1 : ℝ≥0∞) ≤ (n : ℝ≥0∞) * area ^ 2 := by
    rw [← ENNReal.ofReal_one, h1, ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
    exact mul_le_mul_right (ENNReal.ofReal_pow hx 2 ▸ pow_le_pow_left' ha 2) (n : ℝ≥0∞)
  calc Complex.diskWeightMeasure ω E * Complex.diskWeightMeasure ω⁻¹ E
    _ ≤ Complex.diskWeightMeasure ω (Metric.ball 0 1) *
          Complex.diskWeightMeasure ω⁻¹ (Metric.ball 0 1) :=
        mul_le_mul' (measure_mono hE) (measure_mono hE)
    _ ≤ diskA2Char ω := diskWeightMeasure_unitDisc_mul_inv_le_diskA2Char ω
    _ ≤ diskA2Char ω * ((n : ℝ≥0∞) * area ^ 2) := by
        simpa using mul_le_mul_right hsq (diskA2Char ω)
    _ = (n : ℝ≥0∞) * diskA2Char ω * area ^ 2 := by ring

private lemma closedBall_diskBall_ennreal_bound (ω : ℂ → ℝ≥0∞)
    {a : ℂ} (ha : ‖a‖ ≤ 1) {r : ℝ} (hr : 0 < r) :
    Complex.diskWeightMeasure ω (diskBall a r) * Complex.diskWeightMeasure ω⁻¹ (diskBall a r) ≤
      625 * diskA2Char ω * (Complex.diskAreaMeasure (diskBall a r)) ^ 2 := by
  by_cases hr_half : 1 / 2 ≤ r
  · have hsub : Metric.ball ((3 / 4 : ℝ) • a) (1 / 4) ⊆ diskBall a r := fun z hz ↦ by
      rw [mem_ball_iff_norm] at hz; rw [mem_diskBall_iff, mem_ball_zero_iff, mem_ball_iff_norm]
      have hna := norm_add_le (z - (3 / 4 : ℝ) • a) ((3 / 4 : ℝ) • a)
      have hnb := norm_add_le (z - (3 / 4 : ℝ) • a) ((-(1 / 4 : ℝ)) • a)
      rw [sub_add_cancel, norm_smul, Real.norm_of_nonneg (by norm_num)] at hna
      rw [show (z - (3 / 4 : ℝ) • a) + (-(1 / 4 : ℝ)) • a = z - a by
          rw [Complex.real_smul, Complex.real_smul]; push_cast; ring,
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num)] at hnb
      exact ⟨by linarith, by linarith⟩
    have harea_eq : ENNReal.ofReal (1 / 16 : ℝ) =
        Complex.diskAreaMeasure (Metric.ball ((3 / 4 : ℝ) • a) (1 / 4)) := by
      rw [diskAreaMeasure_ball_of_subset (by norm_num) (hsub.trans (diskBall_subset_unitDisc a r))]
      norm_num
    have harea : ENNReal.ofReal (1 / 16 : ℝ) ≤ Complex.diskAreaMeasure (diskBall a r) :=
      harea_eq.le.trans (measure_mono hsub)
    exact (mul_inv_le_of_area_sq_bound ω (diskBall_subset_unitDisc a r) (n := 256) (1 / 16)
      (by norm_num) (by norm_num) harea).trans (by gcongr; norm_num)
  · push Not at hr_half; set a' : ℂ := ((1 - r / 4 : ℝ) : ℂ) * a
    have ha' : a' ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]; dsimp [a']
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; nlinarith [norm_nonneg a]
    have haa'_norm : ‖a - a'‖ ≤ r / 4 := by
      rw [show a - a' = ((r / 4 : ℝ) : ℂ) * a by dsimp [a']; push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; nlinarith
    have hsub_big : diskBall a r ⊆ diskBall a' (5 / 4 * r) := fun z hz ↦ by
      rw [mem_diskBall_iff] at hz ⊢; refine ⟨hz.1, mem_ball_iff_norm.mpr ?_⟩
      have := norm_add_le (z - a) (a - a'); rw [sub_add_sub_cancel] at this
      linarith [mem_ball_iff_norm.mp hz.2]
    have hsub_sm : Metric.ball a' (r / 4) ⊆ diskBall a r := fun z hz ↦ by
      rw [mem_ball_iff_norm] at hz; rw [mem_diskBall_iff, mem_ball_zero_iff, mem_ball_iff_norm]
      have hn : ‖a'‖ = (1 - r / 4) * ‖a‖ := by
        dsimp [a']; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have h1 := norm_add_le (z - a') a'; have h2 := norm_add_le (z - a') (a' - a)
      rw [sub_add_cancel] at h1; rw [sub_add_sub_cancel, norm_sub_rev a' a] at h2
      exact ⟨by nlinarith, by linarith⟩
    have harea_sm : ENNReal.ofReal ((r / 4) ^ 2) ≤ Complex.diskAreaMeasure (diskBall a r) :=
      (diskAreaMeasure_ball_of_subset (by positivity)
        (hsub_sm.trans (diskBall_subset_unitDisc a r))).symm.le.trans (measure_mono hsub_sm)
    have harea_cmp : Complex.diskAreaMeasure (diskBall a' (5 / 4 * r)) ≤
        25 * Complex.diskAreaMeasure (diskBall a r) :=
      ((measure_mono (μ := Complex.diskAreaMeasure) (diskBall_def a' _ ▸ inter_subset_right)).trans
        (diskAreaMeasure_ball_le a' (by positivity))).trans <| by
        rw [show (5 / 4 * r) ^ 2 = 25 * (r / 4) ^ 2 by ring, ENNReal.ofReal_mul (by norm_num)]
        simpa using mul_le_mul_right harea_sm 25
    calc Complex.diskWeightMeasure ω (diskBall a r) * Complex.diskWeightMeasure ω⁻¹ (diskBall a r)
      _ ≤ Complex.diskWeightMeasure ω (diskBall a' (5 / 4 * r)) *
            Complex.diskWeightMeasure ω⁻¹ (diskBall a' (5 / 4 * r)) :=
          mul_le_mul' (measure_mono hsub_big) (measure_mono hsub_big)
      _ ≤ diskA2Char ω * (Complex.diskAreaMeasure (diskBall a' (5 / 4 * r))) ^ 2 :=
          diskWeightMeasure_mul_inv_le_diskA2Char ω ha' ⟨by linarith, by linarith⟩
      _ ≤ diskA2Char ω * (25 * Complex.diskAreaMeasure (diskBall a r)) ^ 2 := by gcongr
      _ = 625 * diskA2Char ω * (Complex.diskAreaMeasure (diskBall a r)) ^ 2 := by
          rw [mul_pow, show (25 : ℝ≥0∞) ^ 2 = 625 by norm_num]; ring

/-- Extended real $\mathcal{A}_2$ inequality for all `a ∈ closedBall (0 : ℂ) 1` and `0 < r`. -/
theorem diskWeightMeasure_real_mul_inv_le_of_mem_closedBall (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {a : ℂ} (ha : a ∈ Metric.closedBall (0 : ℂ) 1) {r : ℝ} (hr : 0 < r) :
    (Complex.diskWeightMeasure ω).real (diskBall a r) *
        (Complex.diskWeightMeasure ω⁻¹).real (diskBall a r) ≤
      625 * diskA2Const ω * (Complex.diskAreaMeasure.real (diskBall a r)) ^ 2 := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num)
      (IsDiskA2Weight.diskA2Char_lt_top (ω := ω)).ne)
    (ENNReal.pow_ne_top (diskAreaMeasure_diskBall_lt_top a r).ne))
    (closedBall_diskBall_ennreal_bound ω (mem_closedBall_zero_iff.mp ha) hr)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow] at h
  simpa only [Measure.real_def, diskA2Const_def, ENNReal.toReal_ofNat] using h

/-- Normalized disc area measure coincides with `Complex.diskArea`. -/
theorem diskAreaMeasure_eq_diskArea : Complex.diskAreaMeasure = Complex.diskArea := by
  rw [Complex.diskAreaMeasure_def, Complex.diskArea_def]

/-- **Bridge to Békollé–Bonami $B_2$**: every `IsDiskA2Weight ω` satisfies
`Complex.IsBekolleBonamiBp (Metric.ball (0 : ℂ) 1) 2 ω`. -/
theorem IsDiskA2Weight.isBekolleBonamiBp (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] :
    Complex.IsBekolleBonamiBp (Metric.ball (0 : ℂ) 1) 2 ω := by
  rw [Complex.isBekolleBonamiBp_iff]
  refine ⟨by norm_num, ae_restrict_of_ae (diskAreaMeasure_eq_diskArea ▸
      ((IsDiskA2Weight.ae_pos (ω := ω)).and (IsDiskA2Weight.ae_lt_top (ω := ω)))),
    diskAreaMeasure_eq_diskArea ▸
      (setLIntegral_le_lintegral _ _).trans_lt IsDiskA2Weight.lintegral_lt_top, ?_⟩
  rw [Complex.bekolleBonamiChar_def]
  refine lt_of_le_of_lt (iSup_le fun a ↦ iSup_le fun len ↦ iSup_le fun hlen0 ↦
      iSup_le fun hlen1 ↦ ?_)
    (ENNReal.mul_lt_top (a := 4096) (b := diskA2Char ω)
      (by norm_num) IsDiskA2Weight.diskA2Char_lt_top)
  rw [show (-1 : ℝ) / (2 - 1 : ℝ) = -1 by norm_num, show (2 - 1 : ℝ) = 1 by norm_num,
    ENNReal.rpow_one, inter_eq_left.mpr Complex.carlesonSquare_subset_ball]
  simp_rw [ENNReal.rpow_neg_one]
  have hms := Complex.measurableSet_carlesonSquare (a := a) (len := len)
  rw [show ((Complex.diskArea (Complex.carlesonSquare a len))⁻¹ *
        ∫⁻ z in Complex.carlesonSquare a len, ω z ∂Complex.diskArea) *
      ((Complex.diskArea (Complex.carlesonSquare a len))⁻¹ *
        ∫⁻ z in Complex.carlesonSquare a len, (ω z)⁻¹ ∂Complex.diskArea) =
      (Complex.diskWeightMeasure ω (Complex.carlesonSquare a len) *
        Complex.diskWeightMeasure ω⁻¹ (Complex.carlesonSquare a len)) /
        (Complex.diskArea (Complex.carlesonSquare a len)) ^ 2 by
    rw [diskWeightMeasure_apply_eq_setLIntegral _ hms,
      diskWeightMeasure_apply_eq_setLIntegral _ hms, diskAreaMeasure_eq_diskArea]
    simp only [Pi.inv_apply, div_eq_mul_inv, ENNReal.inv_pow]; ring,
    div_sq_le_iff (Complex.diskArea_carlesonSquare_pos hlen0 hlen1) (measure_lt_top _ _)]
  by_cases hlen_small : len < 1 / 8
  · set z_mid : ℂ := ((1 - len / 2 : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (a + len / 2))
    have hz_norm : ‖z_mid‖ = 1 - len / 2 := by
      dsimp [z_mid]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
        show (2 : ℂ) * ↑Real.pi * Complex.I * (↑a + ↑len / 2) =
          ((2 * Real.pi * (a + len / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hz_mem : z_mid ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hz_norm]; linarith
    have hsub : Complex.carlesonSquare a len ⊆ diskBall z_mid (6 * len) := fun z hz ↦ by
      rcases Complex.mem_carlesonSquare_iff.mp hz with ⟨hzb, hza, hzr⟩
      rw [mem_diskBall_iff]; refine ⟨hzb, mem_ball_iff_norm.mpr ?_⟩
      rcases Complex.mem_circleArc_iff.mp hza with ⟨t, ht, hteq⟩
      have harg_mid : Complex.argProj z_mid =
          Complex.exp (2 * Real.pi * Complex.I * (a + len / 2)) := by
        dsimp [z_mid]
        rw [Complex.argProj_mul_ofReal (Complex.exp_ne_zero _) (by linarith : 0 < 1 - len / 2),
          show 2 * Real.pi * Complex.I * ((a : ℂ) + (len : ℂ) / 2) =
            ((2 * Real.pi * (a + len / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.argProj_exp_mul_I]
      have := Complex.norm_sub_le_via_argProj
        (mem_ball_zero_iff.mp hzb) (mem_ball_zero_iff.mp hz_mem)
      have harg_diff : ‖Complex.argProj z - Complex.argProj z_mid‖ ≤ 2 * Real.pi * (len / 2) := by
        rw [hteq, harg_mid]
        have hle := Complex.norm_exp_two_pi_I_sub_le t (a + len / 2)
        rw [show ((a + len / 2 : ℝ) : ℂ) = (a : ℂ) + (len : ℂ) / 2 by push_cast; ring] at hle
        exact hle.trans (mul_le_mul_of_nonneg_left (abs_le.mpr
          ⟨by linarith [ht.1], by linarith [ht.2]⟩) (by positivity))
      nlinarith [hz_norm, Real.pi_lt_four]
    have harea_ge : ENNReal.ofReal (len ^ 2) ≤ Complex.diskArea (Complex.carlesonSquare a len) :=
      (Complex.diskArea_carlesonSquare hlen0.le hlen1).symm ▸
        ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg len])
    have harea_cmp : Complex.diskAreaMeasure (diskBall z_mid (6 * len)) ≤
        36 * Complex.diskArea (Complex.carlesonSquare a len) := by
      have hsub_ball : diskBall z_mid (6 * len) ⊆ Metric.ball z_mid (6 * len) :=
        diskBall_def z_mid _ ▸ inter_subset_right
      exact ((measure_mono (μ := Complex.diskAreaMeasure) hsub_ball).trans
        (diskAreaMeasure_ball_le z_mid (by positivity))).trans <| by
        rw [show (6 * len) ^ 2 = 36 * len ^ 2 by ring, ENNReal.ofReal_mul (by norm_num)]
        simpa using mul_le_mul_right harea_ge 36
    calc Complex.diskWeightMeasure ω (Complex.carlesonSquare a len) *
          Complex.diskWeightMeasure ω⁻¹ (Complex.carlesonSquare a len)
      _ ≤ Complex.diskWeightMeasure ω (diskBall z_mid (6 * len)) *
            Complex.diskWeightMeasure ω⁻¹ (diskBall z_mid (6 * len)) :=
          mul_le_mul' (measure_mono hsub) (measure_mono hsub)
      _ ≤ diskA2Char ω * (Complex.diskAreaMeasure (diskBall z_mid (6 * len))) ^ 2 :=
          diskWeightMeasure_mul_inv_le_diskA2Char ω hz_mem ⟨by linarith, by linarith⟩
      _ ≤ diskA2Char ω * (36 * Complex.diskArea (Complex.carlesonSquare a len)) ^ 2 := by gcongr
      _ ≤ 4096 * diskA2Char ω * (Complex.diskArea (Complex.carlesonSquare a len)) ^ 2 := by
          rw [mul_pow, show (36 : ℝ≥0∞) ^ 2 = 1296 by norm_num, ← mul_assoc,
            mul_comm (diskA2Char ω) 1296]; gcongr; norm_num
  · push Not at hlen_small
    exact mul_inv_le_of_area_sq_bound ω Complex.carlesonSquare_subset_ball (n := 4096) (1 / 64)
      (by norm_num) (by norm_num) ((Complex.diskArea_carlesonSquare hlen0.le hlen1).symm ▸
        ENNReal.ofReal_le_ofReal (by nlinarith [show (1 - len) ^ 2 ≤ (7 / 8 : ℝ) ^ 2 by nlinarith]))

private lemma diskA2Char_const_one_le : diskA2Char (fun _ ↦ 1) ≤ 1 := by
  rw [diskA2Char_def]; refine iSup_le fun a ↦ iSup_le fun ha ↦ iSup_le fun r ↦ iSup_le fun hr ↦ ?_
  rw [show (fun _ : ℂ ↦ (1 : ℝ≥0∞))⁻¹ = fun _ ↦ 1 by ext _; simp,
    Complex.diskWeightMeasure_one, ← pow_two,
    div_sq_le_iff (diskAreaMeasure_diskBall_pos ha hr.1) (diskAreaMeasure_diskBall_lt_top a r),
    one_mul]

/-- The constant weight `1` is an $\mathcal{A}_2$ weight. -/
instance instIsDiskA2WeightConstOne : IsDiskA2Weight (fun _ ↦ 1) where
  measurable := measurable_const
  ae_pos := Eventually.of_forall fun _ ↦ zero_lt_one
  ae_lt_top := Eventually.of_forall fun _ ↦ ENNReal.one_lt_top
  lintegral_lt_top := by rw [lintegral_one, measure_univ]; exact ENNReal.one_lt_top
  diskA2Char_lt_top := diskA2Char_const_one_le.trans_lt ENNReal.one_lt_top

/-- Exact $\mathcal{A}_2$ constant `diskA2Const (fun _ ↦ 1) = 1`. -/
@[simp] theorem diskA2Const_const_one : diskA2Const (fun _ ↦ 1) = 1 := by
  linarith [one_le_diskA2Const (fun _ ↦ 1),
    show diskA2Const (fun _ ↦ 1) ≤ 1 by
      simpa [diskA2Const_def] using ENNReal.toReal_mono ENNReal.one_ne_top diskA2Char_const_one_le]

/-- Constructor for `IsDiskA2Weight` from uniform positive lower and upper bounds on `𝔻`. -/
theorem IsDiskA2Weight.of_bdd {ω : ℂ → ℝ≥0∞} (hm : Measurable ω) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hlo : ∀ z ∈ Metric.ball (0 : ℂ) 1, ENNReal.ofReal c₁ ≤ ω z)
    (hhi : ∀ z ∈ Metric.ball (0 : ℂ) 1, ω z ≤ ENNReal.ofReal c₂) :
    IsDiskA2Weight ω ∧ diskA2Const ω ≤ c₂ / c₁ := by
  have hc₂ : 0 < c₂ := by
    have h0 := (hlo 0 (by simp)).trans (hhi 0 (by simp))
    by_contra hlt; push Not at hlt
    rw [ENNReal.ofReal_of_nonpos hlt, nonpos_iff_eq_zero] at h0
    linarith [ENNReal.ofReal_eq_zero.mp h0]
  have hchar_le : diskA2Char ω ≤ ENNReal.ofReal (c₂ / c₁) := by
    rw [diskA2Char_def]; refine iSup_le fun a ↦ iSup_le fun ha ↦ iSup_le fun r ↦ iSup_le fun hr ↦ ?_
    rw [div_sq_le_iff (diskAreaMeasure_diskBall_pos ha hr.1) (diskAreaMeasure_diskBall_lt_top a r)]
    have hm_db := measurableSet_diskBall a r
    have hw_le (f : ℂ → ℝ≥0∞) {M : ℝ≥0∞} (hf : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z ≤ M) :
        Complex.diskWeightMeasure f (diskBall a r) ≤
          M * Complex.diskAreaMeasure (diskBall a r) := by
      rw [diskWeightMeasure_apply_eq_setLIntegral _ hm_db, ← setLIntegral_const _ M]
      exact setLIntegral_mono' hm_db fun z hz ↦ hf z (diskBall_subset_unitDisc a r hz)
    have hlo_inv : ∀ z ∈ Metric.ball (0 : ℂ) 1, (ω z)⁻¹ ≤ (ENNReal.ofReal c₁)⁻¹ := fun z hz ↦
      ENNReal.inv_le_inv.mpr (hlo z hz)
    calc Complex.diskWeightMeasure ω (diskBall a r) * Complex.diskWeightMeasure ω⁻¹ (diskBall a r)
      _ ≤ (ENNReal.ofReal c₂ * Complex.diskAreaMeasure (diskBall a r)) *
            ((ENNReal.ofReal c₁)⁻¹ * Complex.diskAreaMeasure (diskBall a r)) :=
          mul_le_mul' (hw_le ω hhi) (hw_le ω⁻¹ hlo_inv)
      _ = ENNReal.ofReal (c₂ / c₁) * (Complex.diskAreaMeasure (diskBall a r)) ^ 2 := by
          rw [div_eq_mul_inv, ENNReal.ofReal_mul hc₂.le, ENNReal.ofReal_inv_of_pos hc₁, pow_two]
          ring
  refine ⟨⟨hm, Complex.ae_mem_ball_diskAreaMeasure.mono fun z hz ↦
      (ENNReal.ofReal_pos.mpr hc₁).trans_le (hlo z hz),
    Complex.ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ (hhi z hz).trans_lt ENNReal.ofReal_lt_top,
    (lintegral_mono_ae (Complex.ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ hhi z hz)).trans_lt
      (by rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top),
    hchar_le.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hchar_le
  rw [ENNReal.toReal_ofReal (div_nonneg hc₂.le hc₁.le)] at h; simpa [diskA2Const_def] using h

end Papers.arxiv_1603_06085
