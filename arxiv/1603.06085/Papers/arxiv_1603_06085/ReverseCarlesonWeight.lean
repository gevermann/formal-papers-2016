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

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Reverse Carleson Inequality for $\mathcal{A}_2$ Weights (`arXiv:1603.06085v1`)

Formalizes Section 5 of Zipeng Wang and Xianfeng Zhao, *Toeplitz operators on the weighted
harmonic Bergman spaces* (`arXiv:1603.06085v1`): the Whitney-averaged weight `whitneyAvgWeight`
($\omega^*$) and its admissibility, Lemma 5.2 (Whitney-disc equivalence and Schur estimate for
$\omega^*$), Lemma 5.3 ($L^2(\omega)$–$L^2(\omega^*)$ norm equivalence and canonical inclusion
`toWhitneyAvg`), Proposition 5.4 (superlevel-set density on $F$), Theorem 5.1 (sufficient reverse
Carleson criterion for $\mathcal{A}_2$ weights), and an explicit joint non-vacuity witness under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_1603_06085

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

/-! ### 1. Averaged Weight $\omega^*$ and Admissibility -/

/-- Whitney-averaged weight `ω*(z) = |S(z, r)|_ω / |S(z, r)|` on `𝔻` (extended by `0`). -/
noncomputable def whitneyAvgWeight (ω : ℂ → ℝ≥0∞) (r : ℝ) (z : ℂ) : ℝ≥0∞ :=
  (Metric.ball (0 : ℂ) 1).indicator
    (fun a ↦ Complex.diskWeightMeasure ω (whitneyDisk a r) /
      Complex.diskAreaMeasure (whitneyDisk a r)) z

/-- Definitional expansion of `whitneyAvgWeight`. -/
theorem whitneyAvgWeight_def (ω : ℂ → ℝ≥0∞) (r : ℝ) :
    whitneyAvgWeight ω r = (Metric.ball (0 : ℂ) 1).indicator
      (fun a ↦ Complex.diskWeightMeasure ω (whitneyDisk a r) /
        Complex.diskAreaMeasure (whitneyDisk a r)) := by rfl

/-- Evaluation of `whitneyAvgWeight` inside `𝔻`. -/
@[simp] theorem whitneyAvgWeight_apply_of_mem (ω : ℂ → ℝ≥0∞) (r : ℝ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    whitneyAvgWeight ω r z =
      Complex.diskWeightMeasure ω (whitneyDisk z r) /
        Complex.diskAreaMeasure (whitneyDisk z r) :=
  (congrFun (whitneyAvgWeight_def ω r) z).trans (indicator_of_mem hz _)

/-- Vanishing of `whitneyAvgWeight` outside `𝔻`. -/
@[simp] theorem whitneyAvgWeight_apply_of_notMem (ω : ℂ → ℝ≥0∞) (r : ℝ) {z : ℂ}
    (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    whitneyAvgWeight ω r z = 0 :=
  (congrFun (whitneyAvgWeight_def ω r) z).trans (indicator_of_notMem hz _)

private noncomputable def whitneyProdRegion (r : ℝ) : Set (ℂ × ℂ) :=
  {p : ℂ × ℂ | p.1 ∈ Metric.ball (0 : ℂ) 1 ∧ p.2 ∈ whitneyDisk p.1 r}

private lemma mem_whitneyProdRegion_iff {r : ℝ} {p : ℂ × ℂ} :
    p ∈ whitneyProdRegion r ↔ p.1 ∈ Metric.ball (0 : ℂ) 1 ∧ p.2 ∈ whitneyDisk p.1 r :=
  Iff.rfl

private lemma isOpen_whitneyProdRegion (r : ℝ) : IsOpen (whitneyProdRegion r) := by
  have heq : whitneyProdRegion r =
      (Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1) ∩
        (fun p : ℂ × ℂ ↦ r * (1 - ‖p.1‖) - ‖p.2 - p.1‖) ⁻¹' Ioi 0 := by
    ext p; simp only [whitneyProdRegion, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_preimage,
      mem_Ioi, sub_pos, mem_whitneyDisk_iff, mem_ball_iff_norm]; tauto
  rw [heq]
  exact (isOpen_ball.prod isOpen_ball).inter (isOpen_Ioi.preimage (by fun_prop))

/-- Borel measurability of `whitneyAvgWeight ω r` whenever `ω` is measurable. -/
theorem measurable_whitneyAvgWeight_of_measurable {ω : ℂ → ℝ≥0∞} (hm : Measurable ω) (r : ℝ) :
    Measurable (whitneyAvgWeight ω r) := by
  have hm_W : MeasurableSet (whitneyProdRegion r) := (isOpen_whitneyProdRegion r).measurableSet
  have hm_num : Measurable fun a : ℂ ↦
      ∫⁻ z, (whitneyProdRegion r).indicator (fun p ↦ ω p.2) (a, z) ∂Complex.diskAreaMeasure :=
    Measurable.lintegral_prod_right ((hm.comp measurable_snd).indicator hm_W)
  have hm_den : Measurable fun a : ℂ ↦
      ∫⁻ z, (whitneyProdRegion r).indicator (fun _ ↦ (1 : ℝ≥0∞)) (a, z)
        ∂Complex.diskAreaMeasure :=
    Measurable.lintegral_prod_right (measurable_const.indicator hm_W)
  have heq : whitneyAvgWeight ω r = (Metric.ball (0 : ℂ) 1).indicator (fun a ↦
      (∫⁻ z, (whitneyProdRegion r).indicator (fun p ↦ ω p.2) (a, z) ∂Complex.diskAreaMeasure) *
      (∫⁻ z, (whitneyProdRegion r).indicator (fun _ ↦ (1 : ℝ≥0∞)) (a, z)
        ∂Complex.diskAreaMeasure)⁻¹) := by
    ext a
    by_cases ha : a ∈ Metric.ball (0 : ℂ) 1
    · rw [whitneyAvgWeight_apply_of_mem ω r ha, indicator_of_mem ha, div_eq_mul_inv]
      have hind1 : (fun z ↦ (whitneyProdRegion r).indicator (fun p ↦ ω p.2) (a, z)) =
          (whitneyDisk a r).indicator ω := by
        ext z; by_cases hz : z ∈ whitneyDisk a r
        · rw [indicator_of_mem (mem_whitneyProdRegion_iff.mpr ⟨ha, hz⟩), indicator_of_mem hz]
        · rw [indicator_of_notMem fun h ↦ hz (mem_whitneyProdRegion_iff.mp h).2,
            indicator_of_notMem hz]
      have hind2 : (fun z ↦ (whitneyProdRegion r).indicator (fun _ ↦ (1 : ℝ≥0∞)) (a, z)) =
          (whitneyDisk a r).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext z; by_cases hz : z ∈ whitneyDisk a r
        · rw [indicator_of_mem (mem_whitneyProdRegion_iff.mpr ⟨ha, hz⟩), indicator_of_mem hz]
        · rw [indicator_of_notMem fun h ↦ hz (mem_whitneyProdRegion_iff.mp h).2,
            indicator_of_notMem hz]
      rw [hind1, hind2, lintegral_indicator (measurableSet_whitneyDisk a r),
        lintegral_indicator (measurableSet_whitneyDisk a r), setLIntegral_one,
        ← diskWeightMeasure_apply_eq_setLIntegral ω (measurableSet_whitneyDisk a r)]
    · rw [whitneyAvgWeight_apply_of_notMem ω r ha, indicator_of_notMem ha]
  rw [heq]
  exact (hm_num.mul hm_den.inv).indicator isOpen_ball.measurableSet

/-- Borel measurability of `whitneyAvgWeight ω r` for `[IsDiskA2Weight ω]`. -/
theorem measurable_whitneyAvgWeight (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] (r : ℝ) :
    Measurable (whitneyAvgWeight ω r) :=
  measurable_whitneyAvgWeight_of_measurable IsDiskA2Weight.measurable r

/-- Strict positivity of `whitneyAvgWeight ω r z` for `z ∈ 𝔻` and `r ∈ (0, 1)`. -/
theorem whitneyAvgWeight_pos (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < whitneyAvgWeight ω r z := by
  rw [whitneyAvgWeight_apply_of_mem ω r hz]
  exact ENNReal.div_pos (diskWeightMeasure_whitneyDisk_pos ω hz hr.1).ne'
    (measure_lt_top Complex.diskAreaMeasure _).ne

/-- Everywhere finiteness of `whitneyAvgWeight ω r` when `[IsDiskA2Weight ω]` and `r ∈ (0, 1)`. -/
theorem whitneyAvgWeight_lt_top (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω] {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (z : ℂ) :
    whitneyAvgWeight ω r z < ∞ := by
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
  · rw [whitneyAvgWeight_apply_of_mem ω r hz]
    exact ENNReal.div_lt_top (diskWeightMeasure_whitneyDisk_lt_top ω z r).ne
      (diskAreaMeasure_whitneyDisk_pos hz hr.1).ne'
  · rw [whitneyAvgWeight_apply_of_notMem ω r hz]; exact ENNReal.zero_lt_top

/-- Quantitative $L^1(\mathbb{D}, dA)$ bound for `whitneyAvgWeight ω r`. -/
theorem lintegral_whitneyAvgWeight_le (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∫⁻ z, whitneyAvgWeight ω r z ∂Complex.diskAreaMeasure ≤
      ENNReal.ofReal (4 / (1 - r) ^ 4) * ∫⁻ a, ω a ∂Complex.diskAreaMeasure := by
  have hm_W : MeasurableSet (whitneyProdRegion r) := (isOpen_whitneyProdRegion r).measurableSet
  have hm_inv : Measurable fun p : ℂ × ℂ ↦
      (ENNReal.ofReal (r ^ 2 * (1 - ‖p.1‖) ^ 2))⁻¹ :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).inv
  let K₀ : ℂ → ℂ → ℝ≥0∞ := fun z a ↦
    (whitneyProdRegion r).indicator
      (fun p ↦ (ENNReal.ofReal (r ^ 2 * (1 - ‖p.1‖) ^ 2))⁻¹) (z, a)
  let K : ℂ → ℂ → ℝ≥0∞ := fun z a ↦ ω a * K₀ z a
  have hK₀_meas : Measurable (Function.uncurry K₀) := hm_inv.indicator hm_W
  have hK_meas : Measurable (Function.uncurry K) :=
    (IsDiskA2Weight.measurable.comp measurable_snd).mul hK₀_meas
  have hrow : ∀ z : ℂ, whitneyAvgWeight ω r z = ∫⁻ a, K z a ∂Complex.diskAreaMeasure := fun z ↦ by
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
    · rw [whitneyAvgWeight_apply_of_mem ω r hz, div_eq_mul_inv,
        diskAreaMeasure_whitneyDisk hz hr.1.le hr.2.le,
        diskWeightMeasure_apply_eq_setLIntegral ω (measurableSet_whitneyDisk z r),
        ← lintegral_indicator (measurableSet_whitneyDisk z r)]
      have hind : (fun a ↦ K z a) = fun a ↦
          (whitneyDisk z r).indicator ω a * (ENNReal.ofReal (r ^ 2 * (1 - ‖z‖) ^ 2))⁻¹ := by
        ext a; dsimp [K, K₀]; by_cases ha : a ∈ whitneyDisk z r
        · rw [indicator_of_mem (mem_whitneyProdRegion_iff.mpr ⟨hz, ha⟩), indicator_of_mem ha]
        · rw [indicator_of_notMem fun h ↦ ha (mem_whitneyProdRegion_iff.mp h).2,
            indicator_of_notMem ha, mul_zero, zero_mul]
      rw [hind, lintegral_mul_const _ (IsDiskA2Weight.measurable.indicator
        (measurableSet_whitneyDisk z r))]
    · rw [whitneyAvgWeight_apply_of_notMem ω r hz]
      have h0 : ∀ a, K z a = 0 := fun a ↦ by
        dsimp [K, K₀]
        rw [indicator_of_notMem fun h ↦ hz (mem_whitneyProdRegion_iff.mp h).1, mul_zero]
      simp_rw [h0, lintegral_zero]
  have hcol : ∀ a ∈ Metric.ball (0 : ℂ) 1,
      ∫⁻ z, K z a ∂Complex.diskAreaMeasure ≤
        ENNReal.ofReal (4 / (1 - r) ^ 4) * ω a := fun a ha ↦ by
    have hK₀_col : Measurable fun z : ℂ ↦ K₀ z a :=
      hK₀_meas.comp (measurable_id.prodMk measurable_const)
    have hind : (fun z ↦ K₀ z a) = (Metric.ball (0 : ℂ) 1).indicator (fun z ↦
        (whitneyDisk z r).indicator
          (fun _ ↦ (Complex.diskAreaMeasure (whitneyDisk z r))⁻¹) a) := by
      ext z; dsimp [K₀]; by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
      · by_cases hza : a ∈ whitneyDisk z r
        · rw [indicator_of_mem (mem_whitneyProdRegion_iff.mpr ⟨hz, hza⟩),
            indicator_of_mem hz, indicator_of_mem hza,
            diskAreaMeasure_whitneyDisk hz hr.1.le hr.2.le]
        · rw [indicator_of_notMem fun h ↦ hza (mem_whitneyProdRegion_iff.mp h).2,
            indicator_of_mem hz, indicator_of_notMem hza]
      · rw [indicator_of_notMem fun h ↦ hz (mem_whitneyProdRegion_iff.mp h).1,
          indicator_of_notMem hz]
    change ∫⁻ z, ω a * K₀ z a ∂Complex.diskAreaMeasure ≤ _
    rw [lintegral_const_mul _ hK₀_col, hind, lintegral_indicator isOpen_ball.measurableSet,
      mul_comm]
    exact mul_le_mul_left (lintegral_inv_diskAreaMeasure_whitneyDisk_le hr ha) _
  calc ∫⁻ z, whitneyAvgWeight ω r z ∂Complex.diskAreaMeasure
    _ = ∫⁻ z, ∫⁻ a, K z a ∂Complex.diskAreaMeasure ∂Complex.diskAreaMeasure :=
        lintegral_congr hrow
    _ = ∫⁻ a, ∫⁻ z, K z a ∂Complex.diskAreaMeasure ∂Complex.diskAreaMeasure :=
        lintegral_lintegral_swap hK_meas.aemeasurable
    _ ≤ ∫⁻ a, ENNReal.ofReal (4 / (1 - r) ^ 4) * ω a ∂Complex.diskAreaMeasure :=
        lintegral_mono_ae (Complex.ae_mem_ball_diskAreaMeasure.mono hcol)
    _ = ENNReal.ofReal (4 / (1 - r) ^ 4) * ∫⁻ a, ω a ∂Complex.diskAreaMeasure :=
        lintegral_const_mul _ IsDiskA2Weight.measurable

/-- Global $L^1(\mathbb{D}, dA)$ finiteness of `whitneyAvgWeight ω r`. -/
theorem lintegral_whitneyAvgWeight_lt_top (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∫⁻ z, whitneyAvgWeight ω r z ∂Complex.diskAreaMeasure < ∞ :=
  (lintegral_whitneyAvgWeight_le ω hr).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top IsDiskA2Weight.lintegral_lt_top)

/-- Pointwise reciprocal bound `(ω*(z))⁻¹ ≤ (ω⁻¹)*(z)` on `𝔻` via Cauchy–Schwarz. -/
theorem inv_whitneyAvgWeight_le_whitneyAvgWeight_inv (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (whitneyAvgWeight ω r z)⁻¹ ≤ whitneyAvgWeight ω⁻¹ r z := by
  have hA_pos : 0 < Complex.diskAreaMeasure (whitneyDisk z r) :=
    diskAreaMeasure_whitneyDisk_pos hz hr.1
  have hA_top : Complex.diskAreaMeasure (whitneyDisk z r) < ∞ :=
    measure_lt_top Complex.diskAreaMeasure _
  have hW_pos : 0 < Complex.diskWeightMeasure ω (whitneyDisk z r) :=
    diskWeightMeasure_whitneyDisk_pos ω hz hr.1
  have hW_top : Complex.diskWeightMeasure ω (whitneyDisk z r) < ∞ :=
    diskWeightMeasure_whitneyDisk_lt_top ω z r
  have hcs := diskAreaMeasure_sq_le_diskWeightMeasure_mul_inv ω IsDiskA2Weight.measurable
    IsDiskA2Weight.ae_pos IsDiskA2Weight.ae_lt_top (measurableSet_whitneyDisk z r)
  rw [whitneyAvgWeight_apply_of_mem ω r hz, whitneyAvgWeight_apply_of_mem ω⁻¹ r hz,
    div_eq_mul_inv, ENNReal.mul_inv (Or.inl hW_pos.ne') (Or.inl hW_top.ne), inv_inv, mul_comm,
    ENNReal.mul_inv_le_iff hW_pos.ne' hW_top.ne, div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (Or.inl hA_pos.ne') (Or.inl hA_top.ne), ← pow_two]
  exact hcs.trans_eq (mul_comm _ _)

/-- Global $L^1(\mathbb{D}, dA)$ integrability of `(whitneyAvgWeight ω r)⁻¹`. -/
theorem lintegral_inv_whitneyAvgWeight_lt_top (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∫⁻ z, (whitneyAvgWeight ω r z)⁻¹ ∂Complex.diskAreaMeasure < ∞ := by
  have : IsDiskA2Weight ω⁻¹ := IsDiskA2Weight.inv ω
  exact (lintegral_mono_ae (Complex.ae_mem_ball_diskAreaMeasure.mono fun z hz ↦
    inv_whitneyAvgWeight_le_whitneyAvgWeight_inv ω hr hz)).trans_lt
    (lintegral_whitneyAvgWeight_lt_top ω⁻¹ hr)

/-- Admissibility of `whitneyAvgWeight ω r` for `[IsDiskA2Weight ω]` and `r ∈ (0, 1)`. -/
theorem isAdmissibleDiskWeight_whitneyAvgWeight (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Complex.IsAdmissibleDiskWeight (whitneyAvgWeight ω r) :=
  Complex.IsAdmissibleDiskWeight.of_lintegral_inv_lt_top
    (measurable_whitneyAvgWeight ω r).aemeasurable
    (Eventually.of_forall fun z ↦ whitneyAvgWeight_lt_top ω hr z)
    (lintegral_inv_whitneyAvgWeight_lt_top ω hr)

/-- Typeclass instance for `Complex.IsAdmissibleDiskWeight (whitneyAvgWeight ω r)`. -/
instance instIsAdmissibleDiskWeightWhitneyAvg (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    (r : ℝ) [Fact (r ∈ Set.Ioo (0 : ℝ) 1)] :
    Complex.IsAdmissibleDiskWeight (whitneyAvgWeight ω r) :=
  isAdmissibleDiskWeight_whitneyAvgWeight ω Fact.out

/-- Global finiteness of `Complex.diskWeightMeasure (whitneyAvgWeight ω r)`. -/
theorem isFiniteMeasure_diskWeightMeasure_whitneyAvg (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    IsFiniteMeasure (Complex.diskWeightMeasure (whitneyAvgWeight ω r)) where
  measure_univ_lt_top := by
    rw [diskWeightMeasure_apply_eq_setLIntegral _ MeasurableSet.univ, setLIntegral_univ]
    exact lintegral_whitneyAvgWeight_lt_top ω hr

/-! ### 2. Lemma 5.2: Whitney-Disc Equivalence and Schur Bound for $\omega^*$ -/

private lemma whitneyAvgWeight_eq_ofReal (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    whitneyAvgWeight ω r z =
      ENNReal.ofReal ((Complex.diskWeightMeasure ω).real (whitneyDisk z r) /
        Complex.diskAreaMeasure.real (whitneyDisk z r)) := by
  have hS_pos : 0 < Complex.diskAreaMeasure.real (whitneyDisk z r) := by
    rw [Measure.real_def, diskAreaMeasure_whitneyDisk hz hr.1.le hr.2.le,
      ENNReal.toReal_ofReal (by positivity)]
    exact mul_pos (sq_pos_of_pos hr.1) (sq_pos_of_pos (sub_pos.mpr (mem_ball_zero_iff.mp hz)))
  rw [whitneyAvgWeight_apply_of_mem ω r hz, ENNReal.ofReal_div_of_pos hS_pos,
    Measure.real_def, Measure.real_def,
    ENNReal.ofReal_toReal (diskWeightMeasure_whitneyDisk_lt_top ω z r).ne,
    ENNReal.ofReal_toReal (measure_lt_top Complex.diskAreaMeasure _).ne]

private lemma diskBall_three_comparison (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) {E : Set ℂ} (hEm : MeasurableSet E)
    (hE : E ⊆ diskBall z (3 * (1 - ‖z‖))) :
    (Complex.diskWeightMeasure ω).real E ≤
        (Complex.diskWeightMeasure ω).real (diskBall z (3 * (1 - ‖z‖))) ∧
      (Complex.diskAreaMeasure.real E) ^ 2 *
          (Complex.diskWeightMeasure ω).real (diskBall z (3 * (1 - ‖z‖))) ≤
        625 * diskA2Const ω * (Complex.diskAreaMeasure.real (diskBall z (3 * (1 - ‖z‖)))) ^ 2 *
          (Complex.diskWeightMeasure ω).real E := by
  have : IsFiniteMeasure (Complex.diskWeightMeasure ω⁻¹) :=
    isFiniteMeasure_diskWeightMeasure_inv ω
  set R := 3 * (1 - ‖z‖)
  set B := diskBall z R
  have hR : 0 < R := mul_pos (by norm_num) (sub_pos.mpr (mem_ball_zero_iff.mp hz))
  have hw_le : (Complex.diskWeightMeasure ω).real E ≤ (Complex.diskWeightMeasure ω).real B :=
    ENNReal.toReal_mono (measure_lt_top _ B).ne (measure_mono hE)
  have hwi_le : (Complex.diskWeightMeasure ω⁻¹).real E ≤
      (Complex.diskWeightMeasure ω⁻¹).real B :=
    ENNReal.toReal_mono (measure_lt_top _ B).ne (measure_mono hE)
  have hcs_enn := diskAreaMeasure_sq_le_diskWeightMeasure_mul_inv ω IsDiskA2Weight.measurable
    IsDiskA2Weight.ae_pos IsDiskA2Weight.ae_lt_top hEm
  have hcs : (Complex.diskAreaMeasure.real E) ^ 2 ≤
      (Complex.diskWeightMeasure ω).real E * (Complex.diskWeightMeasure ω⁻¹).real E := by
    have ht := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (measure_lt_top _ E).ne (measure_lt_top _ E).ne) hcs_enn
    rwa [ENNReal.toReal_pow, ENNReal.toReal_mul] at ht
  have hcsB : (Complex.diskAreaMeasure.real E) ^ 2 ≤
      (Complex.diskWeightMeasure ω).real E * (Complex.diskWeightMeasure ω⁻¹).real B :=
    hcs.trans (mul_le_mul_of_nonneg_left hwi_le ENNReal.toReal_nonneg)
  have ha2 := diskWeightMeasure_real_mul_inv_le_of_mem_closedBall ω
    (Metric.ball_subset_closedBall hz) hR
  refine ⟨hw_le, ?_⟩
  calc (Complex.diskAreaMeasure.real E) ^ 2 * (Complex.diskWeightMeasure ω).real B
    _ ≤ ((Complex.diskWeightMeasure ω).real E * (Complex.diskWeightMeasure ω⁻¹).real B) *
          (Complex.diskWeightMeasure ω).real B :=
        mul_le_mul_of_nonneg_right hcsB ENNReal.toReal_nonneg
    _ = ((Complex.diskWeightMeasure ω).real B * (Complex.diskWeightMeasure ω⁻¹).real B) *
          (Complex.diskWeightMeasure ω).real E := by ring
    _ ≤ (625 * diskA2Const ω * (Complex.diskAreaMeasure.real B) ^ 2) *
          (Complex.diskWeightMeasure ω).real E :=
        mul_le_mul_of_nonneg_right ha2 ENNReal.toReal_nonneg

/-- **Lemma 5.2** (`\label{measure estimate0}`, equivalence part): `ω*` satisfies two-sided
equivalence on every Whitney disc `S(z, r)` for `[IsDiskA2Weight ω]` and `r ∈ (0, 1)`. -/
theorem whitneyAvgWeight_equiv_of_mem_whitneyDisk (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ a ∈ whitneyDisk z r,
        ENNReal.ofReal C₁ * whitneyAvgWeight ω r a ≤ whitneyAvgWeight ω r z ∧
          whitneyAvgWeight ω r z ≤ ENNReal.ofReal C₂ * whitneyAvgWeight ω r a := by
  have hA2_pos : 0 < diskA2Const ω := diskA2Const_pos ω
  have hr0 : 0 < r := hr.1
  have h1mr : 0 < 1 - r := sub_pos.mpr hr.2
  set C₁ : ℝ := r ^ 4 * (1 - r) ^ 2 / (625 * 81 * diskA2Const ω)
  set C₂ : ℝ := 4 * 625 * 81 * diskA2Const ω / (r ^ 4 * (1 - r) ^ 4)
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  have hC₂_pos : 0 < C₂ := by dsimp [C₂]; positivity
  refine ⟨C₁, C₂, hC₁_pos, hC₂_pos, fun z hz a haz ↦ ?_⟩
  have ha : a ∈ Metric.ball (0 : ℂ) 1 := whitneyDisk_subset_unitDisc z r haz
  have hz1 : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz)
  have ha1 : 0 < 1 - ‖a‖ := sub_pos.mpr (mem_ball_zero_iff.mp ha)
  set R := 3 * (1 - ‖z‖)
  set B := diskBall z R
  have hza_norm : ‖a - z‖ < r * (1 - ‖z‖) :=
    mem_ball_iff_norm.mp ((mem_whitneyDisk_iff z a r).mp haz).2
  have h_one_sub_a_lo : (1 - r) * (1 - ‖z‖) < 1 - ‖a‖ := by
    have htri : ‖a‖ ≤ ‖a - z‖ + ‖z‖ := by simpa only [sub_add_cancel] using norm_add_le (a - z) z
    nlinarith
  have h_one_sub_a_hi : 1 - ‖a‖ < (1 + r) * (1 - ‖z‖) := by
    have htri : ‖z‖ ≤ ‖a - z‖ + ‖a‖ := by
      have := norm_add_le (z - a) a; rw [sub_add_cancel, norm_sub_rev] at this; exact this
    nlinarith
  have hSz_sub : whitneyDisk z r ⊆ B := fun w hw ↦ by
    rw [mem_whitneyDisk_iff] at hw; rw [mem_diskBall_iff]; refine ⟨hw.1, mem_ball_iff_norm.mpr ?_⟩
    have := mem_ball_iff_norm.mp hw.2
    nlinarith [hr.1, hr.2, hz1]
  have hSa_sub : whitneyDisk a r ⊆ B := fun w hw ↦ by
    rw [mem_whitneyDisk_iff] at hw; rw [mem_diskBall_iff]; refine ⟨hw.1, mem_ball_iff_norm.mpr ?_⟩
    have hwa := mem_ball_iff_norm.mp hw.2
    have htri : ‖w - z‖ ≤ ‖w - a‖ + ‖a - z‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (w - a) (a - z)
    nlinarith [hr.1, hr.2, hz1]
  have haSz : Complex.diskAreaMeasure.real (whitneyDisk z r) = r ^ 2 * (1 - ‖z‖) ^ 2 := by
    rw [Measure.real_def, diskAreaMeasure_whitneyDisk hz hr.1.le hr.2.le,
      ENNReal.toReal_ofReal (by positivity)]
  have haSa : Complex.diskAreaMeasure.real (whitneyDisk a r) = r ^ 2 * (1 - ‖a‖) ^ 2 := by
    rw [Measure.real_def, diskAreaMeasure_whitneyDisk ha hr.1.le hr.2.le,
      ENNReal.toReal_ofReal (by positivity)]
  have haSz_pos : 0 < Complex.diskAreaMeasure.real (whitneyDisk z r) := by
    rw [haSz]; exact mul_pos (sq_pos_of_pos hr.1) (sq_pos_of_pos hz1)
  have haSa_pos : 0 < Complex.diskAreaMeasure.real (whitneyDisk a r) := by
    rw [haSa]; exact mul_pos (sq_pos_of_pos hr.1) (sq_pos_of_pos ha1)
  have haB_le : Complex.diskAreaMeasure.real B ≤ 9 * (1 - ‖z‖) ^ 2 := by
    have hsub : B ⊆ Metric.ball z R := fun _ h ↦ ((mem_diskBall_iff z _ R).mp h).2
    have hm := (measure_mono hsub).trans (diskAreaMeasure_ball_le z (by positivity))
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
    rw [← Measure.real_def, ENNReal.toReal_ofReal (sq_nonneg R)] at htr
    exact htr.trans_eq (by dsimp [R]; ring)
  have haB_sq : (Complex.diskAreaMeasure.real B) ^ 2 ≤ 81 * (1 - ‖z‖) ^ 4 := by
    calc (Complex.diskAreaMeasure.real B) ^ 2
      _ ≤ (9 * (1 - ‖z‖) ^ 2) ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg haB_le 2
      _ = 81 * (1 - ‖z‖) ^ 4 := by ring
  have haSa_lo : (1 - r) ^ 2 * Complex.diskAreaMeasure.real (whitneyDisk z r) ≤
      Complex.diskAreaMeasure.real (whitneyDisk a r) := by
    rw [haSz, haSa]
    have hsq : ((1 - r) * (1 - ‖z‖)) ^ 2 ≤ (1 - ‖a‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h_one_sub_a_lo.le 2
    nlinarith [sq_nonneg r,
      show ((1 - r) * (1 - ‖z‖)) ^ 2 = (1 - r) ^ 2 * (1 - ‖z‖) ^ 2 by ring]
  have haSa_hi : Complex.diskAreaMeasure.real (whitneyDisk a r) ≤
      4 * Complex.diskAreaMeasure.real (whitneyDisk z r) := by
    rw [haSz, haSa]
    have h2 : 1 - ‖a‖ ≤ 2 * (1 - ‖z‖) := by nlinarith [h_one_sub_a_hi, hr.2, hz1]
    have hsq : (1 - ‖a‖) ^ 2 ≤ (2 * (1 - ‖z‖)) ^ 2 := pow_le_pow_left₀ ha1.le h2 2
    nlinarith [sq_nonneg r, show (2 * (1 - ‖z‖)) ^ 2 = 4 * (1 - ‖z‖) ^ 2 by ring]
  obtain ⟨hwSz_B, hBz_cmp⟩ :=
    diskBall_three_comparison ω hz (measurableSet_whitneyDisk z r) hSz_sub
  obtain ⟨hwSa_B, hBa_cmp⟩ :=
    diskBall_three_comparison ω hz (measurableSet_whitneyDisk a r) hSa_sub
  set wSz := (Complex.diskWeightMeasure ω).real (whitneyDisk z r)
  set wSa := (Complex.diskWeightMeasure ω).real (whitneyDisk a r)
  set aSz := Complex.diskAreaMeasure.real (whitneyDisk z r)
  set aSa := Complex.diskAreaMeasure.real (whitneyDisk a r)
  have hwSz_nn : 0 ≤ wSz := ENNReal.toReal_nonneg
  have hwSa_nn : 0 ≤ wSa := ENNReal.toReal_nonneg
  have h1mz4 : 0 < (1 - ‖z‖) ^ 4 := pow_pos hz1 4
  have h_wSz_le : r ^ 4 * (1 - r) ^ 4 * wSz ≤ 625 * 81 * diskA2Const ω * wSa := by
    have h1 : (r ^ 4 * (1 - r) ^ 4 * (1 - ‖z‖) ^ 4) * wSz ≤ aSa ^ 2 * wSz := by
      have hsq : (1 - r) ^ 4 * aSz ^ 2 ≤ aSa ^ 2 := by
        have h := pow_le_pow_left₀ (by positivity) haSa_lo 2
        rwa [mul_pow, ← pow_mul] at h
      have hsq_eq : (1 - r) ^ 4 * aSz ^ 2 = r ^ 4 * (1 - r) ^ 4 * (1 - ‖z‖) ^ 4 := by
        rw [haSz]; ring
      rw [← hsq_eq]; exact mul_le_mul_of_nonneg_right hsq hwSz_nn
    have h2 : aSa ^ 2 * wSz ≤ aSa ^ 2 * (Complex.diskWeightMeasure ω).real B :=
      mul_le_mul_of_nonneg_left hwSz_B (sq_nonneg aSa)
    have h3 : 625 * diskA2Const ω * (Complex.diskAreaMeasure.real B) ^ 2 * wSa ≤
        625 * 81 * diskA2Const ω * (1 - ‖z‖) ^ 4 * wSa := by
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left haB_sq (by positivity)) hwSa_nn
      linarith [show 625 * diskA2Const ω * (81 * (1 - ‖z‖) ^ 4) * wSa =
        625 * 81 * diskA2Const ω * (1 - ‖z‖) ^ 4 * wSa by ring]
    have h4 := (h1.trans (h2.trans hBa_cmp)).trans h3
    rw [show r ^ 4 * (1 - r) ^ 4 * (1 - ‖z‖) ^ 4 * wSz =
        (r ^ 4 * (1 - r) ^ 4 * wSz) * (1 - ‖z‖) ^ 4 by ring,
      show 625 * 81 * diskA2Const ω * (1 - ‖z‖) ^ 4 * wSa =
        (625 * 81 * diskA2Const ω * wSa) * (1 - ‖z‖) ^ 4 by ring] at h4
    exact le_of_mul_le_mul_right h4 h1mz4
  have h_wSa_le : r ^ 4 * wSa ≤ 625 * 81 * diskA2Const ω * wSz := by
    have h1 : aSz ^ 2 * wSa ≤ aSz ^ 2 * (Complex.diskWeightMeasure ω).real B :=
      mul_le_mul_of_nonneg_left hwSa_B (sq_nonneg aSz)
    have h2 : 625 * diskA2Const ω * (Complex.diskAreaMeasure.real B) ^ 2 * wSz ≤
        625 * 81 * diskA2Const ω * (1 - ‖z‖) ^ 4 * wSz := by
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left haB_sq (by positivity)) hwSz_nn
      linarith [show 625 * diskA2Const ω * (81 * (1 - ‖z‖) ^ 4) * wSz =
        625 * 81 * diskA2Const ω * (1 - ‖z‖) ^ 4 * wSz by ring]
    have h3 := (h1.trans hBz_cmp).trans h2
    rw [haSz, show (r ^ 2 * (1 - ‖z‖) ^ 2) ^ 2 * wSa = (r ^ 4 * wSa) * (1 - ‖z‖) ^ 4 by ring,
      show 625 * 81 * diskA2Const ω * (1 - ‖z‖) ^ 4 * wSz =
        (625 * 81 * diskA2Const ω * wSz) * (1 - ‖z‖) ^ 4 by ring] at h3
    exact le_of_mul_le_mul_right h3 h1mz4
  have h_real_lo : C₁ * (wSa / aSa) ≤ wSz / aSz := by
    have h1 : r ^ 4 * (1 - r) ^ 2 * (wSa / aSa) ≤ r ^ 4 * (wSa / aSz) := by
      have hdiv : (1 - r) ^ 2 * (wSa / aSa) ≤ wSa / aSz := by
        rw [mul_div_assoc', div_le_div_iff₀ haSa_pos haSz_pos]
        have h := mul_le_mul_of_nonneg_left haSa_lo hwSa_nn
        linarith
      calc r ^ 4 * (1 - r) ^ 2 * (wSa / aSa) = r ^ 4 * ((1 - r) ^ 2 * (wSa / aSa)) := by ring
        _ ≤ r ^ 4 * (wSa / aSz) := mul_le_mul_of_nonneg_left hdiv (by positivity)
    have h2 : r ^ 4 * (wSa / aSz) ≤ 625 * 81 * diskA2Const ω * (wSz / aSz) := by
      rw [mul_div_assoc', mul_div_assoc']
      exact div_le_div_of_nonneg_right h_wSa_le haSz_pos.le
    have h3 := h1.trans h2
    have hden_pos : 0 < 625 * 81 * diskA2Const ω := by positivity
    calc C₁ * (wSa / aSa)
      _ = (r ^ 4 * (1 - r) ^ 2 * (wSa / aSa)) / (625 * 81 * diskA2Const ω) := by
          dsimp [C₁]; ring
      _ ≤ (625 * 81 * diskA2Const ω * (wSz / aSz)) / (625 * 81 * diskA2Const ω) :=
          div_le_div_of_nonneg_right h3 hden_pos.le
      _ = wSz / aSz := by field_simp [hden_pos.ne']
  have h_real_hi : wSz / aSz ≤ C₂ * (wSa / aSa) := by
    have h1 : r ^ 4 * (1 - r) ^ 4 * (wSz / aSz) ≤ 625 * 81 * diskA2Const ω * (wSa / aSz) := by
      rw [mul_div_assoc', mul_div_assoc']
      exact div_le_div_of_nonneg_right h_wSz_le haSz_pos.le
    have h2 : wSa / aSz ≤ 4 * (wSa / aSa) := by
      rw [mul_div_assoc', div_le_div_iff₀ haSz_pos haSa_pos]
      have h := mul_le_mul_of_nonneg_left haSa_hi hwSa_nn
      linarith
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hden_pos : 0 < r ^ 4 * (1 - r) ^ 4 := by positivity
    rw [← le_div_iff₀' hden_pos] at h3
    refine h3.trans_eq ?_; dsimp [C₂]; ring
  rw [whitneyAvgWeight_eq_ofReal ω hr hz, whitneyAvgWeight_eq_ofReal ω hr ha,
    ← ENNReal.ofReal_mul hC₁_pos.le, ← ENNReal.ofReal_mul hC₂_pos.le]
  exact ⟨ENNReal.ofReal_le_ofReal h_real_lo, ENNReal.ofReal_le_ofReal h_real_hi⟩

/-- **Lemma 5.2** (`\label{measure estimate0}`, Schur consequence): `ω*` satisfies the Whitney
Schur bound for `[IsDiskA2Weight ω]` and `r ∈ (0, 1)`. -/
theorem whitneyAvgWeight_schur (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ∫⁻ a in Metric.ball (0 : ℂ) 1,
          (whitneyDisk a r).indicator
            (fun _ ↦ whitneyAvgWeight ω r a / Complex.diskAreaMeasure (whitneyDisk a r)) z
          ∂Complex.diskAreaMeasure ≤
        ENNReal.ofReal C₃ * whitneyAvgWeight ω r z := by
  obtain ⟨C₁, _, hC₁, _, heq⟩ := whitneyAvgWeight_equiv_of_mem_whitneyDisk ω hr
  exact schur_of_whitney_lower hr hC₁ fun z hz a ha ↦ (heq z hz a ha).1

/-! ### 3. Lemma 5.3: Norm Equivalence between $L_h^2(\omega)$ and $L_h^2(\omega^*)$ -/

private lemma measurable_diskHarmonicBergman {p : ℝ} {w : ℂ → ℝ≥0∞}
    (f : Complex.DiskMeasureHarmonicBergmanSpace p w) : Measurable (f : ℂ → ℂ) := by
  classical
  have hpw : (Metric.ball (0 : ℂ) 1).piecewise (f : ℂ → ℂ) 0 = (f : ℂ → ℂ) := by
    ext z; by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
    · rw [Set.piecewise_eq_of_mem _ _ _ hz]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hz, Pi.zero_apply, f.eq_zero_of_notMem hz]
  rw [← hpw]
  exact f.continuousOn.measurable_piecewise continuousOn_const isOpen_ball.measurableSet

private lemma closedBall_whitney_subset_unitDisc' {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Metric.closedBall a (r * (1 - ‖a‖)) ⊆ Metric.ball (0 : ℂ) 1 := fun z hz ↦ by
  rw [mem_closedBall_iff_norm] at hz; rw [mem_ball_zero_iff]
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have htri : ‖z‖ ≤ ‖z - a‖ + ‖a‖ := by simpa only [sub_add_cancel] using norm_add_le (z - a) a
  nlinarith [hr.1, hr.2]

private lemma setLIntegral_norm_sq_eq_ofReal {w : ℂ → ℝ≥0∞} (hm : Measurable w)
    {g : ℂ → ℂ} (hgm : Measurable g) {T : Set ℂ} (hTm : MeasurableSet T)
    (hint : IntegrableOn (fun z ↦ ‖g z‖ ^ 2) T (Complex.diskWeightMeasure w)) :
    ENNReal.ofReal (∫ z in T, ‖g z‖ ^ 2 ∂Complex.diskWeightMeasure w) =
      ∫⁻ z in T, w z * ‖g z‖ₑ ^ 2 ∂Complex.diskAreaMeasure := by
  have he : ∀ z, ENNReal.ofReal (‖g z‖ ^ 2) = ‖g z‖ₑ ^ 2 := fun z ↦ by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  simp_rw [he]
  rw [← lintegral_indicator hTm, Complex.diskWeightMeasure_def,
    lintegral_withDensity_eq_lintegral_mul₀ hm.aemeasurable
      ((hgm.eNorm.pow_const 2).indicator hTm).aemeasurable,
    ← lintegral_indicator hTm]
  refine lintegral_congr fun z ↦ ?_
  by_cases hz : z ∈ T <;> simp [hz]

/-- Reverse $L^2$ upper bound in `ℝ≥0∞`: `‖f‖_{ω*}^2 ≤ C' * ‖f‖_ω^2`. -/
theorem lintegral_whitneyAvgWeight_norm_sq_le (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω,
      ∫⁻ z, ‖f z‖ₑ ^ 2 ∂Complex.diskWeightMeasure (whitneyAvgWeight ω r) ≤
        ENNReal.ofReal (C' * ‖f‖ ^ 2) := by
  refine ⟨diskA2Const ω * (4 / (1 - r) ^ 4),
    mul_pos (diskA2Const_pos ω) (div_pos (by norm_num) (pow_pos (sub_pos.mpr hr.2) 4)),
    fun f ↦ ?_⟩
  have hm_f : Measurable (f : ℂ → ℂ) := measurable_diskHarmonicBergman f
  have hm_W : MeasurableSet (whitneyProdRegion r) := (isOpen_whitneyProdRegion r).measurableSet
  have hm_inv : Measurable fun p : ℂ × ℂ ↦
      (ENNReal.ofReal (r ^ 2 * (1 - ‖p.1‖) ^ 2))⁻¹ :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).inv
  let K : ℂ → ℂ → ℝ≥0∞ := fun z ζ ↦ (whitneyProdRegion r).indicator
    (fun p ↦ (ENNReal.ofReal (r ^ 2 * (1 - ‖p.1‖) ^ 2))⁻¹ * (‖f p.2‖ₑ ^ 2 * ω p.2)) (z, ζ)
  have hK_meas : Measurable (Function.uncurry K) :=
    (hm_inv.mul (((hm_f.comp measurable_snd).eNorm.pow_const 2).mul
      (IsDiskA2Weight.measurable.comp measurable_snd))).indicator hm_W
  have hpt : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      whitneyAvgWeight ω r z * ‖f z‖ₑ ^ 2 ≤
        diskA2Char ω * ∫⁻ ζ, K z ζ ∂Complex.diskAreaMeasure := fun z hz ↦ by
    set s := r * (1 - ‖z‖)
    have hs_pos : 0 < s := mul_pos hr.1 (sub_pos.mpr (mem_ball_zero_iff.mp hz))
    have hs_lt : s < 1 := by
      have := mem_ball_zero_iff.mp hz
      nlinarith [hr.1, hr.2, norm_nonneg z]
    have hdb : diskBall z s = whitneyDisk z r := by rw [diskBall_def, whitneyDisk_def]
    have hsub_disc : Metric.ball z s ⊆ Metric.ball (0 : ℂ) 1 :=
      (whitneyDisk_eq_ball hz hr.2.le).symm ▸ whitneyDisk_subset_unitDisc z r
    have hint1 : IntegrableOn (fun ζ ↦ ‖f ζ‖ ^ (1 : ℝ)) (diskBall z s)
        Complex.diskAreaMeasure := by
      have hcont : ContinuousOn (fun ζ ↦ ‖f ζ‖ ^ (1 : ℝ)) (Metric.closedBall z s) := by
        simpa only [Real.rpow_one] using
          (f.continuousOn.mono (closedBall_whitney_subset_unitDisc' hz hr)).norm
      exact (hcont.integrableOn_compact (isCompact_closedBall z s)).mono_set
        (hdb ▸ (whitneyDisk_eq_ball hz hr.2.le).symm ▸ Metric.ball_subset_closedBall)
    have hsub := harmonic_submean_ball_of_one_le (p := 1) le_rfl f.harmonicOnNhd hs_pos
      hsub_disc hint1
    simp only [Real.rpow_one, hdb] at hsub
    have hS_pos := diskAreaMeasure_whitneyDisk_pos hz hr.1
    have hS_top : Complex.diskAreaMeasure (whitneyDisk z r) < ∞ := measure_lt_top _ _
    have hS_real_pos : 0 < Complex.diskAreaMeasure.real (whitneyDisk z r) := by
      rw [Measure.real_def, diskAreaMeasure_whitneyDisk hz hr.1.le hr.2.le,
        ENNReal.toReal_ofReal (by positivity)]
      exact mul_pos (sq_pos_of_pos hr.1)
        (sq_pos_of_pos (sub_pos.mpr (mem_ball_zero_iff.mp hz)))
    have hsub_enn : ‖f z‖ₑ ≤ (Complex.diskAreaMeasure (whitneyDisk z r))⁻¹ *
        ∫⁻ ζ in whitneyDisk z r, ‖f ζ‖ₑ ∂Complex.diskAreaMeasure := by
      have h1 := ENNReal.ofReal_le_ofReal hsub
      rw [ofReal_norm, ENNReal.ofReal_mul (inv_nonneg.mpr hS_real_pos.le),
        ENNReal.ofReal_inv_of_pos hS_real_pos, Measure.real_def,
        ENNReal.ofReal_toReal hS_top.ne] at h1
      refine h1.trans_eq ?_; congr 1
      have hint1' : IntegrableOn (fun ζ ↦ ‖f ζ‖) (whitneyDisk z r) Complex.diskAreaMeasure := by
        simpa only [Real.rpow_one, hdb] using hint1
      rw [ofReal_integral_eq_lintegral_ofReal hint1' (Eventually.of_forall fun _ ↦ norm_nonneg _)]
      exact setLIntegral_congr_fun (measurableSet_whitneyDisk z r) fun ζ _ ↦ ofReal_norm (f ζ)
    have hcs : ∫⁻ ζ in whitneyDisk z r, ‖f ζ‖ₑ ∂Complex.diskAreaMeasure ≤
        (∫⁻ ζ in whitneyDisk z r, ‖f ζ‖ₑ ^ 2 * ω ζ ∂Complex.diskAreaMeasure) ^ (1 / 2 : ℝ) *
          (Complex.diskWeightMeasure ω⁻¹ (whitneyDisk z r)) ^ (1 / 2 : ℝ) := by
      set μ := Complex.diskAreaMeasure.restrict (whitneyDisk z r)
      set F₁ : ℂ → ℝ≥0∞ := fun ζ ↦ ‖f ζ‖ₑ * (ω ζ) ^ (1 / 2 : ℝ)
      set F₂ : ℂ → ℝ≥0∞ := fun ζ ↦ ((ω ζ)⁻¹) ^ (1 / 2 : ℝ)
      have hae : (fun ζ ↦ ‖f ζ‖ₑ) =ᵐ[μ] (F₁ * F₂) := by
        filter_upwards [ae_restrict_of_ae (IsDiskA2Weight.ae_pos (ω := ω)),
          ae_restrict_of_ae (IsDiskA2Weight.ae_lt_top (ω := ω))] with ζ hw0 hwt
        simp only [F₁, F₂, Pi.mul_apply, mul_assoc]
        rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_inv_cancel hw0.ne' hwt.ne, ENNReal.one_rpow, mul_one]
      have hF₁ : AEMeasurable F₁ μ :=
        (hm_f.eNorm.mul (IsDiskA2Weight.measurable.pow_const _)).aemeasurable
      have hF₂ : AEMeasurable F₂ μ :=
        (IsDiskA2Weight.measurable.inv.pow_const _).aemeasurable
      have hh := (lintegral_congr_ae hae).trans_le
        (ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hF₁ hF₂)
      have ht1 : ∫⁻ ζ, F₁ ζ ^ (2 : ℝ) ∂μ =
          ∫⁻ ζ in whitneyDisk z r, ‖f ζ‖ₑ ^ 2 * ω ζ ∂Complex.diskAreaMeasure := by
        refine lintegral_congr fun ζ ↦ ?_
        dsimp only [F₁]
        rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ENNReal.rpow_two,
          ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
      have ht2 : ∫⁻ ζ, F₂ ζ ^ (2 : ℝ) ∂μ =
          Complex.diskWeightMeasure ω⁻¹ (whitneyDisk z r) := by
        rw [diskWeightMeasure_apply_eq_setLIntegral _ (measurableSet_whitneyDisk z r)]
        refine lintegral_congr fun ζ ↦ ?_
        dsimp only [F₂, Pi.inv_apply]
        rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
      simpa only [ht1, ht2] using hh
    have hsq : ‖f z‖ₑ ^ 2 ≤
        ((Complex.diskAreaMeasure (whitneyDisk z r)) ^ 2)⁻¹ *
          Complex.diskWeightMeasure ω⁻¹ (whitneyDisk z r) *
          ∫⁻ ζ in whitneyDisk z r, ‖f ζ‖ₑ ^ 2 * ω ζ ∂Complex.diskAreaMeasure := by
      have h2 := pow_le_pow_left' (hsub_enn.trans (mul_le_mul_right hcs _)) 2
      have hsq_half (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
        rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
          ENNReal.rpow_one]
      rw [mul_pow, mul_pow, hsq_half, hsq_half, ← ENNReal.inv_pow] at h2
      refine h2.trans_eq ?_; ring
    have ha2 := diskWeightMeasure_mul_inv_le_diskA2Char ω hz ⟨hs_pos, hs_lt⟩
    rw [hdb] at ha2
    have hprod_le : Complex.diskWeightMeasure ω (whitneyDisk z r) *
        Complex.diskWeightMeasure ω⁻¹ (whitneyDisk z r) *
        ((Complex.diskAreaMeasure (whitneyDisk z r)) ^ 2)⁻¹ ≤ diskA2Char ω := by
      rw [← div_eq_mul_inv,
        ENNReal.div_le_iff_le_mul (Or.inl (pow_ne_zero 2 hS_pos.ne'))
          (Or.inl (ENNReal.pow_ne_top hS_top.ne))]
      exact ha2
    have hm_fw : Measurable fun ζ ↦ ‖f ζ‖ₑ ^ 2 * ω ζ :=
      (hm_f.eNorm.pow_const 2).mul IsDiskA2Weight.measurable
    have hrow_eq : ∫⁻ ζ, K z ζ ∂Complex.diskAreaMeasure =
        (Complex.diskAreaMeasure (whitneyDisk z r))⁻¹ *
          ∫⁻ ζ in whitneyDisk z r, ‖f ζ‖ₑ ^ 2 * ω ζ ∂Complex.diskAreaMeasure := by
      rw [← lintegral_indicator (measurableSet_whitneyDisk z r),
        ← lintegral_const_mul _ (hm_fw.indicator (measurableSet_whitneyDisk z r)),
        diskAreaMeasure_whitneyDisk hz hr.1.le hr.2.le]
      refine lintegral_congr fun ζ ↦ ?_
      dsimp [K]; by_cases hζ : ζ ∈ whitneyDisk z r
      · rw [indicator_of_mem (mem_whitneyProdRegion_iff.mpr ⟨hz, hζ⟩), indicator_of_mem hζ]
      · rw [indicator_of_notMem fun h ↦ hζ (mem_whitneyProdRegion_iff.mp h).2,
          indicator_of_notMem hζ, mul_zero]
    calc whitneyAvgWeight ω r z * ‖f z‖ₑ ^ 2
      _ ≤ (Complex.diskWeightMeasure ω (whitneyDisk z r) /
            Complex.diskAreaMeasure (whitneyDisk z r)) *
          (((Complex.diskAreaMeasure (whitneyDisk z r)) ^ 2)⁻¹ *
            Complex.diskWeightMeasure ω⁻¹ (whitneyDisk z r) *
            ∫⁻ ζ in whitneyDisk z r, ‖f ζ‖ₑ ^ 2 * ω ζ ∂Complex.diskAreaMeasure) := by
          rw [whitneyAvgWeight_apply_of_mem ω r hz]; exact mul_le_mul_right hsq _
      _ = (Complex.diskWeightMeasure ω (whitneyDisk z r) *
            Complex.diskWeightMeasure ω⁻¹ (whitneyDisk z r) *
            ((Complex.diskAreaMeasure (whitneyDisk z r)) ^ 2)⁻¹) *
          ((Complex.diskAreaMeasure (whitneyDisk z r))⁻¹ *
            ∫⁻ ζ in whitneyDisk z r, ‖f ζ‖ₑ ^ 2 * ω ζ ∂Complex.diskAreaMeasure) := by
          rw [div_eq_mul_inv]; ring
      _ ≤ diskA2Char ω * ∫⁻ ζ, K z ζ ∂Complex.diskAreaMeasure := by
          rw [hrow_eq]; exact mul_le_mul_left hprod_le _
  have hcol : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      ∫⁻ z, K z ζ ∂Complex.diskAreaMeasure ≤
        ENNReal.ofReal (4 / (1 - r) ^ 4) * (‖f ζ‖ₑ ^ 2 * ω ζ) := fun ζ hζ ↦ by
    have hK_col : Measurable fun z : ℂ ↦
        (whitneyProdRegion r).indicator
          (fun p ↦ (ENNReal.ofReal (r ^ 2 * (1 - ‖p.1‖) ^ 2))⁻¹) (z, ζ) :=
      (hm_inv.indicator hm_W).comp (measurable_id.prodMk measurable_const)
    have hK_eq : (fun z ↦ K z ζ) = fun z ↦ (‖f ζ‖ₑ ^ 2 * ω ζ) *
        (whitneyProdRegion r).indicator
          (fun p ↦ (ENNReal.ofReal (r ^ 2 * (1 - ‖p.1‖) ^ 2))⁻¹) (z, ζ) := by
      ext z; dsimp [K]; by_cases hmem : (z, ζ) ∈ whitneyProdRegion r
      · rw [indicator_of_mem hmem, indicator_of_mem hmem, mul_comm]
      · rw [indicator_of_notMem hmem, indicator_of_notMem hmem, mul_zero]
    have hK₀_ind : (fun z ↦ (whitneyProdRegion r).indicator
        (fun p ↦ (ENNReal.ofReal (r ^ 2 * (1 - ‖p.1‖) ^ 2))⁻¹) (z, ζ)) =
        (Metric.ball (0 : ℂ) 1).indicator (fun z ↦ (whitneyDisk z r).indicator
          (fun _ ↦ (Complex.diskAreaMeasure (whitneyDisk z r))⁻¹) ζ) := by
      ext z; by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
      · by_cases hζz : ζ ∈ whitneyDisk z r
        · rw [indicator_of_mem (mem_whitneyProdRegion_iff.mpr ⟨hz, hζz⟩),
            indicator_of_mem hz, indicator_of_mem hζz,
            diskAreaMeasure_whitneyDisk hz hr.1.le hr.2.le]
        · rw [indicator_of_notMem fun h ↦ hζz (mem_whitneyProdRegion_iff.mp h).2,
            indicator_of_mem hz, indicator_of_notMem hζz]
      · rw [indicator_of_notMem fun h ↦ hz (mem_whitneyProdRegion_iff.mp h).1,
          indicator_of_notMem hz]
    rw [hK_eq, lintegral_const_mul _ hK_col, hK₀_ind,
      lintegral_indicator isOpen_ball.measurableSet, mul_comm]
    exact mul_le_mul_left (lintegral_inv_diskAreaMeasure_whitneyDisk_le hr hζ) _
  have hrhs_eq : ∫⁻ ζ, ‖f ζ‖ₑ ^ 2 * ω ζ ∂Complex.diskAreaMeasure =
      ENNReal.ofReal (‖f‖ ^ 2) := by
    rw [Complex.DiskMeasureHarmonicBergmanSpace.norm_sq_eq_integral f]
    have hboch : ∫⁻ ζ, ‖f ζ‖ₑ ^ 2 ∂Complex.diskWeightMeasure ω =
        ENNReal.ofReal (∫ ζ, ‖f ζ‖ ^ 2 ∂Complex.diskWeightMeasure ω) := by
      simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact (ofReal_integral_eq_lintegral_ofReal f.integrable_norm_sq
        (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
    rw [← hboch, Complex.diskWeightMeasure_def,
      lintegral_withDensity_eq_lintegral_mul₀ IsDiskA2Weight.measurable.aemeasurable
        (hm_f.eNorm.pow_const 2).aemeasurable]
    refine lintegral_congr fun ζ ↦ mul_comm _ _
  have hm_fw : Measurable fun ζ ↦ ‖f ζ‖ₑ ^ 2 * ω ζ :=
    (hm_f.eNorm.pow_const 2).mul IsDiskA2Weight.measurable
  calc ∫⁻ z, ‖f z‖ₑ ^ 2 ∂Complex.diskWeightMeasure (whitneyAvgWeight ω r)
    _ = ∫⁻ z, whitneyAvgWeight ω r z * ‖f z‖ₑ ^ 2 ∂Complex.diskAreaMeasure := by
        rw [Complex.diskWeightMeasure_def,
          lintegral_withDensity_eq_lintegral_mul₀
            (measurable_whitneyAvgWeight ω r).aemeasurable
            (hm_f.eNorm.pow_const 2).aemeasurable]
        rfl
    _ ≤ ∫⁻ z, diskA2Char ω * ∫⁻ ζ, K z ζ ∂Complex.diskAreaMeasure ∂Complex.diskAreaMeasure :=
        lintegral_mono_ae (Complex.ae_mem_ball_diskAreaMeasure.mono hpt)
    _ = diskA2Char ω * ∫⁻ z, ∫⁻ ζ, K z ζ ∂Complex.diskAreaMeasure ∂Complex.diskAreaMeasure :=
        lintegral_const_mul' _ _ (IsDiskA2Weight.diskA2Char_lt_top (ω := ω)).ne
    _ = diskA2Char ω * ∫⁻ ζ, ∫⁻ z, K z ζ ∂Complex.diskAreaMeasure ∂Complex.diskAreaMeasure := by
        rw [lintegral_lintegral_swap hK_meas.aemeasurable]
    _ ≤ diskA2Char ω * ∫⁻ ζ, ENNReal.ofReal (4 / (1 - r) ^ 4) * (‖f ζ‖ₑ ^ 2 * ω ζ)
          ∂Complex.diskAreaMeasure :=
        mul_le_mul_right (lintegral_mono_ae (Complex.ae_mem_ball_diskAreaMeasure.mono hcol)) _
    _ = diskA2Char ω * (ENNReal.ofReal (4 / (1 - r) ^ 4) *
          ∫⁻ ζ, ‖f ζ‖ₑ ^ 2 * ω ζ ∂Complex.diskAreaMeasure) := by
        rw [lintegral_const_mul _ hm_fw]
    _ = ENNReal.ofReal (diskA2Const ω * (4 / (1 - r) ^ 4) * ‖f‖ ^ 2) := by
        rw [hrhs_eq, ← ENNReal.ofReal_toReal (IsDiskA2Weight.diskA2Char_lt_top (ω := ω)).ne,
          ← diskA2Const_def,
          ← ENNReal.ofReal_mul (div_nonneg (by norm_num) (pow_nonneg (sub_pos.mpr hr.2).le 4)),
          ← ENNReal.ofReal_mul (diskA2Const_pos ω).le, mul_assoc]

/-- Every `f : L_h^2(ω)` has `‖f ·‖^2` integrable against
`diskWeightMeasure (whitneyAvgWeight ω r)`. -/
theorem integrable_norm_sq_whitneyAvgWeight (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω) :
    Integrable (fun z ↦ ‖f z‖ ^ 2) (Complex.diskWeightMeasure (whitneyAvgWeight ω r)) := by
  obtain ⟨C', _, hC'⟩ := lintegral_whitneyAvgWeight_norm_sq_le ω hr
  refine ⟨((measurable_diskHarmonicBergman f).norm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have heq : (fun z ↦ ‖‖f z‖ ^ 2‖ₑ) = fun z ↦ ‖f z‖ₑ ^ 2 := by
    ext z; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _),
      ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [heq]; exact (hC' f).trans_lt ENNReal.ofReal_lt_top

/-- Every `f : L_h^2(ω)` lies in `MemLp` of exponent `2` for `whitneyAvgWeight ω r`. -/
theorem memLp_two_whitneyAvgWeight (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω) :
    MemLp (f : ℂ → ℂ) (ENNReal.ofReal 2) (Complex.diskWeightMeasure (whitneyAvgWeight ω r)) := by
  rw [show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by norm_num,
    ← memLp_norm_iff (measurable_diskHarmonicBergman f).aestronglyMeasurable]
  exact (memLp_two_iff_integrable_sq
    (measurable_diskHarmonicBergman f).norm.aestronglyMeasurable).mpr
    (integrable_norm_sq_whitneyAvgWeight ω hr f)

/-- Canonical inclusion of `f : L_h^2(ω)` into `L_h^2(ω*)`. -/
noncomputable def toWhitneyAvg (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω) :
    Complex.DiskMeasureHarmonicBergmanSpace 2 (whitneyAvgWeight ω r) where
  toFun := f
  harmonicOnNhd' := f.harmonicOnNhd
  memLp' := memLp_two_whitneyAvgWeight ω hr f
  eq_zero_of_notMem' := f.eq_zero_of_notMem'

/-- Definitional pointwise identity for `toWhitneyAvg`. -/
theorem toWhitneyAvg_def (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω) (z : ℂ) :
    toWhitneyAvg ω hr f z = f z := by rfl

/-- Pointwise evaluation of `toWhitneyAvg`. -/
@[simp] theorem toWhitneyAvg_apply (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω) (z : ℂ) :
    toWhitneyAvg ω hr f z = f z := by rfl

/-- Reverse $L^2$ norm bound:
`∫ z, ‖f z‖^2 ∂diskWeightMeasure (whitneyAvgWeight ω r) ≤ C' * ‖f‖^2`. -/
theorem integral_whitneyAvgWeight_norm_sq_le (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω,
      ∫ z, ‖f z‖ ^ 2 ∂Complex.diskWeightMeasure (whitneyAvgWeight ω r) ≤ C' * ‖f‖ ^ 2 := by
  obtain ⟨C', hC', hbd⟩ := lintegral_whitneyAvgWeight_norm_sq_le ω hr
  refine ⟨C', hC', fun f ↦ ?_⟩
  have hboch : ENNReal.ofReal
      (∫ z, ‖f z‖ ^ 2 ∂Complex.diskWeightMeasure (whitneyAvgWeight ω r)) =
      ∫⁻ z, ‖f z‖ₑ ^ 2 ∂Complex.diskWeightMeasure (whitneyAvgWeight ω r) := by
    simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq_whitneyAvgWeight ω hr f)
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hle := hbd f
  rw [← hboch, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC'.le (sq_nonneg _))] at hle
  exact hle

/-- **Lemma 5.3** (`\label{norm of w less then norm of w*}`): `‖f‖^2 ≤ C * ‖f‖_{ω*}^2` for
every `f ∈ L_h^2(ω)`. -/
theorem norm_sq_le_integral_whitneyAvgWeight (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω,
      ‖f‖ ^ 2 ≤ C * ∫ z, ‖f z‖ ^ 2 ∂Complex.diskWeightMeasure (whitneyAvgWeight ω r) := by
  refine ⟨64, by norm_num, fun f ↦ ?_⟩
  have hr0 : 0 < r := hr.1
  set r' : ℝ := r / (2 * (1 + r))
  have hr'_pos : 0 < r' := by dsimp [r']; positivity
  have hr'_lt : r' < 1 / 2 := by
    dsimp [r']; rw [div_lt_iff₀ (by positivity)]; nlinarith [hr.1, hr.2]
  have hr'_le1 : r' ≤ 1 := hr'_lt.le.trans (by norm_num)
  have hr'_lt1 : r' < 1 := hr'_lt.trans (by norm_num)
  have h_sub : ∀ {ξ z : ℂ}, ξ ∈ Metric.ball (0 : ℂ) 1 → z ∈ whitneyDisk ξ r' →
      ξ ∈ whitneyDisk z r ∧
        Complex.diskAreaMeasure (whitneyDisk z r) ≤
          64 * Complex.diskAreaMeasure (whitneyDisk ξ r') := by
    intro ξ z hξ hz
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := whitneyDisk_subset_unitDisc ξ r' hz
    have hzx : ‖z - ξ‖ < r' * (1 - ‖ξ‖) :=
      mem_ball_iff_norm.mp ((mem_whitneyDisk_iff ξ z r').mp hz).2
    have htri1 : ‖z‖ ≤ ‖z - ξ‖ + ‖ξ‖ := by simpa only [sub_add_cancel] using norm_add_le (z - ξ) ξ
    have h1mz_lo : (1 - r') * (1 - ‖ξ‖) < 1 - ‖z‖ := by nlinarith
    have htri2 : ‖ξ‖ ≤ ‖z - ξ‖ + ‖z‖ := by
      have := norm_add_le (ξ - z) z; rw [sub_add_cancel, norm_sub_rev] at this; exact this
    have h1mz_hi : 1 - ‖z‖ < (1 + r') * (1 - ‖ξ‖) := by nlinarith
    have hξz_mem : ξ ∈ whitneyDisk z r := by
      rw [mem_whitneyDisk_iff]; refine ⟨hξ, mem_ball_iff_norm.mpr ?_⟩
      rw [norm_sub_rev]
      have h1 : r' ≤ r / 2 := by
        dsimp [r']; exact div_le_div_of_nonneg_left hr.1.le (by positivity) (by linarith [hr.1])
      have h2 : r / 2 < r * (1 - r') := by nlinarith [hr.1]
      have h3 : r' * (1 - ‖ξ‖) ≤ r * (1 - r') * (1 - ‖ξ‖) :=
        mul_le_mul_of_nonneg_right (h1.trans h2.le) (sub_nonneg.mpr (mem_ball_zero_iff.mp hξ).le)
      have h4 : r * (1 - r') * (1 - ‖ξ‖) < r * (1 - ‖z‖) := by
        rw [mul_assoc]; exact mul_lt_mul_of_pos_left h1mz_lo hr.1
      linarith
    have harea_le : Complex.diskAreaMeasure (whitneyDisk z r) ≤
        64 * Complex.diskAreaMeasure (whitneyDisk ξ r') := by
      rw [diskAreaMeasure_whitneyDisk hz_ball hr.1.le hr.2.le,
        diskAreaMeasure_whitneyDisk hξ hr'_pos.le hr'_le1,
        show (64 : ℝ≥0∞) = ENNReal.ofReal 64 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq : (1 - ‖z‖) ^ 2 ≤ ((1 + r') * (1 - ‖ξ‖)) ^ 2 :=
        pow_le_pow_left₀ (sub_nonneg.mpr (mem_ball_zero_iff.mp hz_ball).le) h1mz_hi.le 2
      have hcoef : r ^ 2 * (1 + r') ^ 2 ≤ 64 * r' ^ 2 := by
        have h1r : 1 + r ≠ 0 := by linarith [hr.1]
        have hrr' : r = 2 * (1 + r) * r' := by dsimp [r']; field_simp [h1r]
        have h_bnd : (2 * (1 + r)) ^ 2 * (1 + r') ^ 2 ≤ 64 := by
          nlinarith [hr.1, hr.2, hr'_pos, hr'_lt]
        calc r ^ 2 * (1 + r') ^ 2
          _ = (2 * (1 + r) * r') ^ 2 * (1 + r') ^ 2 := by rw [← hrr']
          _ = (2 * (1 + r)) ^ 2 * (1 + r') ^ 2 * r' ^ 2 := by ring
          _ ≤ 64 * r' ^ 2 := mul_le_mul_of_nonneg_right h_bnd (sq_nonneg r')
      calc r ^ 2 * (1 - ‖z‖) ^ 2
        _ ≤ r ^ 2 * ((1 + r') * (1 - ‖ξ‖)) ^ 2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg r)
        _ = (r ^ 2 * (1 + r') ^ 2) * (1 - ‖ξ‖) ^ 2 := by ring
        _ ≤ (64 * r' ^ 2) * (1 - ‖ξ‖) ^ 2 :=
            mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
        _ = 64 * (r' ^ 2 * (1 - ‖ξ‖) ^ 2) := by ring
    exact ⟨hξz_mem, harea_le⟩
  have hm_f : Measurable (f : ℂ → ℂ) := measurable_diskHarmonicBergman f
  have hm_W : MeasurableSet (whitneyProdRegion r) := (isOpen_whitneyProdRegion r).measurableSet
  have hm_inv : Measurable fun p : ℂ × ℂ ↦
      (ENNReal.ofReal (r ^ 2 * (1 - ‖p.1‖) ^ 2))⁻¹ :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).inv
  let K : ℂ → ℂ → ℝ≥0∞ := fun ξ z ↦ ω ξ * (whitneyProdRegion r).indicator
    (fun p ↦ ‖f p.1‖ₑ ^ 2 * (ENNReal.ofReal (r ^ 2 * (1 - ‖p.1‖) ^ 2))⁻¹) (z, ξ)
  have hK_meas : Measurable (Function.uncurry K) :=
    (IsDiskA2Weight.measurable.comp measurable_fst).mul
      (((((hm_f.comp measurable_fst).eNorm.pow_const 2).mul hm_inv).indicator hm_W).comp
        measurable_swap)
  have h_pt_ξ : ∀ ξ ∈ Metric.ball (0 : ℂ) 1,
      ‖f ξ‖ₑ ^ 2 ≤ 64 * ∫⁻ z, (whitneyProdRegion r).indicator
        (fun p ↦ ‖f p.1‖ₑ ^ 2 * (ENNReal.ofReal (r ^ 2 * (1 - ‖p.1‖) ^ 2))⁻¹) (z, ξ)
        ∂Complex.diskAreaMeasure := fun ξ hξ ↦ by
    set s' := r' * (1 - ‖ξ‖)
    have hs'_pos : 0 < s' := mul_pos hr'_pos (sub_pos.mpr (mem_ball_zero_iff.mp hξ))
    have hdb : diskBall ξ s' = whitneyDisk ξ r' := by rw [diskBall_def, whitneyDisk_def]
    have hsub_disc : Metric.ball ξ s' ⊆ Metric.ball (0 : ℂ) 1 :=
      (whitneyDisk_eq_ball hξ hr'_le1).symm ▸ whitneyDisk_subset_unitDisc ξ r'
    have hint2 : IntegrableOn (fun z ↦ ‖f z‖ ^ (2 : ℝ)) (diskBall ξ s')
        Complex.diskAreaMeasure := by
      have hcont : ContinuousOn (fun z ↦ ‖f z‖ ^ (2 : ℝ)) (Metric.closedBall ξ s') :=
        ((f.continuousOn.mono
          (closedBall_whitney_subset_unitDisc' hξ ⟨hr'_pos, hr'_lt1⟩)).norm).rpow_const
          fun _ _ ↦ Or.inr (by norm_num)
      exact (hcont.integrableOn_compact (isCompact_closedBall ξ s')).mono_set
        (hdb ▸ (whitneyDisk_eq_ball hξ hr'_le1).symm ▸ Metric.ball_subset_closedBall)
    have hsub := harmonic_submean_ball_of_one_le (p := 2) (by norm_num) f.harmonicOnNhd hs'_pos
      hsub_disc hint2
    simp only [Real.rpow_two, hdb] at hsub
    have hS'_top : Complex.diskAreaMeasure (whitneyDisk ξ r') < ∞ := measure_lt_top _ _
    have hS'_real_pos : 0 < Complex.diskAreaMeasure.real (whitneyDisk ξ r') := by
      rw [Measure.real_def, diskAreaMeasure_whitneyDisk hξ hr'_pos.le hr'_le1,
        ENNReal.toReal_ofReal (by positivity)]
      exact mul_pos (sq_pos_of_pos hr'_pos)
        (sq_pos_of_pos (sub_pos.mpr (mem_ball_zero_iff.mp hξ)))
    have hsub_enn : ‖f ξ‖ₑ ^ 2 ≤ (Complex.diskAreaMeasure (whitneyDisk ξ r'))⁻¹ *
        ∫⁻ z in whitneyDisk ξ r', ‖f z‖ₑ ^ 2 ∂Complex.diskAreaMeasure := by
      have h1 := ENNReal.ofReal_le_ofReal hsub
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
        ENNReal.ofReal_mul (inv_nonneg.mpr hS'_real_pos.le),
        ENNReal.ofReal_inv_of_pos hS'_real_pos, Measure.real_def,
        ENNReal.ofReal_toReal hS'_top.ne] at h1
      refine h1.trans_eq ?_; congr 1
      have hint2' : IntegrableOn (fun z ↦ ‖f z‖ ^ 2) (whitneyDisk ξ r')
          Complex.diskAreaMeasure := by simpa only [Real.rpow_two, hdb] using hint2
      rw [ofReal_integral_eq_lintegral_ofReal hint2' (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact setLIntegral_congr_fun (measurableSet_whitneyDisk ξ r') fun z _ ↦ by
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    have h_inv_le : ∀ z ∈ whitneyDisk ξ r',
        (Complex.diskAreaMeasure (whitneyDisk ξ r'))⁻¹ ≤
          64 * (Complex.diskAreaMeasure (whitneyDisk z r))⁻¹ := fun z hz ↦ by
      have harea := (h_sub hξ hz).2
      calc (Complex.diskAreaMeasure (whitneyDisk ξ r'))⁻¹
        _ = 64 * (64 * Complex.diskAreaMeasure (whitneyDisk ξ r'))⁻¹ := by
            rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
              ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
        _ ≤ 64 * (Complex.diskAreaMeasure (whitneyDisk z r))⁻¹ :=
            mul_le_mul_right (ENNReal.inv_le_inv.mpr harea) _
    calc ‖f ξ‖ₑ ^ 2
      _ ≤ (Complex.diskAreaMeasure (whitneyDisk ξ r'))⁻¹ *
            ∫⁻ z in whitneyDisk ξ r', ‖f z‖ₑ ^ 2 ∂Complex.diskAreaMeasure := hsub_enn
      _ = ∫⁻ z in whitneyDisk ξ r',
            ‖f z‖ₑ ^ 2 * (Complex.diskAreaMeasure (whitneyDisk ξ r'))⁻¹
            ∂Complex.diskAreaMeasure := by
          rw [← lintegral_indicator (measurableSet_whitneyDisk ξ r'),
            ← lintegral_indicator (measurableSet_whitneyDisk ξ r'),
            ← lintegral_const_mul _ ((hm_f.eNorm.pow_const 2).indicator
              (measurableSet_whitneyDisk ξ r'))]
          refine lintegral_congr fun z ↦ ?_
          by_cases hz : z ∈ whitneyDisk ξ r' <;> simp [hz, mul_comm]
      _ ≤ ∫⁻ z in whitneyDisk ξ r',
            64 * (‖f z‖ₑ ^ 2 * (Complex.diskAreaMeasure (whitneyDisk z r))⁻¹)
            ∂Complex.diskAreaMeasure := by
          refine setLIntegral_mono' (measurableSet_whitneyDisk ξ r') fun z hz ↦ ?_
          calc ‖f z‖ₑ ^ 2 * (Complex.diskAreaMeasure (whitneyDisk ξ r'))⁻¹
            _ ≤ ‖f z‖ₑ ^ 2 * (64 * (Complex.diskAreaMeasure (whitneyDisk z r))⁻¹) :=
                mul_le_mul_right (h_inv_le z hz) _
            _ = 64 * (‖f z‖ₑ ^ 2 * (Complex.diskAreaMeasure (whitneyDisk z r))⁻¹) := by ring
      _ = 64 * ∫⁻ z in whitneyDisk ξ r',
            ‖f z‖ₑ ^ 2 * (Complex.diskAreaMeasure (whitneyDisk z r))⁻¹
            ∂Complex.diskAreaMeasure := by
          rw [← lintegral_indicator (measurableSet_whitneyDisk ξ r'),
            ← lintegral_indicator (measurableSet_whitneyDisk ξ r'),
            ← lintegral_const_mul' _ _ (by norm_num : (64 : ℝ≥0∞) ≠ ∞)]
          refine lintegral_congr fun z ↦ ?_
          by_cases hz : z ∈ whitneyDisk ξ r' <;> simp [hz]
      _ ≤ 64 * ∫⁻ z, (whitneyProdRegion r).indicator
            (fun p ↦ ‖f p.1‖ₑ ^ 2 * (ENNReal.ofReal (r ^ 2 * (1 - ‖p.1‖) ^ 2))⁻¹) (z, ξ)
            ∂Complex.diskAreaMeasure := by
          refine mul_le_mul_right ?_ _
          rw [← lintegral_indicator (measurableSet_whitneyDisk ξ r')]
          refine lintegral_mono fun z ↦ ?_
          by_cases hz : z ∈ whitneyDisk ξ r'
          · have hz_ball := whitneyDisk_subset_unitDisc ξ r' hz
            have hξz := (h_sub hξ hz).1
            rw [indicator_of_mem hz, indicator_of_mem (mem_whitneyProdRegion_iff.mpr
              ⟨hz_ball, hξz⟩), diskAreaMeasure_whitneyDisk hz_ball hr.1.le hr.2.le]
          · rw [indicator_of_notMem hz]; exact bot_le
  have hcol_z : ∀ z : ℂ, ∫⁻ ξ, K ξ z ∂Complex.diskAreaMeasure =
      whitneyAvgWeight ω r z * ‖f z‖ₑ ^ 2 := fun z ↦ by
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
    · rw [whitneyAvgWeight_apply_of_mem ω r hz, div_eq_mul_inv,
        diskWeightMeasure_apply_eq_setLIntegral ω (measurableSet_whitneyDisk z r),
        ← lintegral_indicator (measurableSet_whitneyDisk z r),
        diskAreaMeasure_whitneyDisk hz hr.1.le hr.2.le]
      have h_eq : (fun ξ ↦ K ξ z) = fun ξ ↦
          (‖f z‖ₑ ^ 2 * (ENNReal.ofReal (r ^ 2 * (1 - ‖z‖) ^ 2))⁻¹) *
            (whitneyDisk z r).indicator ω ξ := by
        ext ξ; dsimp [K]; by_cases hξ : ξ ∈ whitneyDisk z r
        · rw [indicator_of_mem (mem_whitneyProdRegion_iff.mpr ⟨hz, hξ⟩),
            indicator_of_mem hξ]; ring
        · rw [indicator_of_notMem fun h ↦ hξ (mem_whitneyProdRegion_iff.mp h).2,
            indicator_of_notMem hξ, mul_zero, mul_zero]
      rw [h_eq, lintegral_const_mul _ (IsDiskA2Weight.measurable.indicator
        (measurableSet_whitneyDisk z r))]; ring
    · rw [whitneyAvgWeight_apply_of_notMem ω r hz, zero_mul]
      have h0 : ∀ ξ, K ξ z = 0 := fun ξ ↦ by
        dsimp [K]
        rw [indicator_of_notMem fun h ↦ hz (mem_whitneyProdRegion_iff.mp h).1, mul_zero]
      simp_rw [h0, lintegral_zero]
  have hL_eq : ∫⁻ ξ, ω ξ * ‖f ξ‖ₑ ^ 2 ∂Complex.diskAreaMeasure = ENNReal.ofReal (‖f‖ ^ 2) := by
    rw [Complex.DiskMeasureHarmonicBergmanSpace.norm_sq_eq_integral f,
      ← setIntegral_univ (f := fun ξ ↦ ‖f ξ‖ ^ 2),
      setLIntegral_norm_sq_eq_ofReal IsDiskA2Weight.measurable hm_f MeasurableSet.univ
        f.integrable_norm_sq.integrableOn,
      setLIntegral_univ]
  have hR_eq : ∫⁻ z, whitneyAvgWeight ω r z * ‖f z‖ₑ ^ 2 ∂Complex.diskAreaMeasure =
      ENNReal.ofReal (∫ z, ‖f z‖ ^ 2 ∂Complex.diskWeightMeasure (whitneyAvgWeight ω r)) := by
    rw [← setIntegral_univ (f := fun z ↦ ‖f z‖ ^ 2),
      setLIntegral_norm_sq_eq_ofReal (measurable_whitneyAvgWeight ω r) hm_f MeasurableSet.univ
        (integrable_norm_sq_whitneyAvgWeight ω hr f).integrableOn,
      setLIntegral_univ]
  have hmain : ENNReal.ofReal (‖f‖ ^ 2) ≤
      ENNReal.ofReal (64 * ∫ z, ‖f z‖ ^ 2 ∂Complex.diskWeightMeasure (whitneyAvgWeight ω r)) := by
    calc ENNReal.ofReal (‖f‖ ^ 2)
      _ = ∫⁻ ξ, ω ξ * ‖f ξ‖ₑ ^ 2 ∂Complex.diskAreaMeasure := hL_eq.symm
      _ ≤ ∫⁻ ξ, ω ξ * (64 * ∫⁻ z, (whitneyProdRegion r).indicator
            (fun p ↦ ‖f p.1‖ₑ ^ 2 * (ENNReal.ofReal (r ^ 2 * (1 - ‖p.1‖) ^ 2))⁻¹) (z, ξ)
            ∂Complex.diskAreaMeasure) ∂Complex.diskAreaMeasure :=
          lintegral_mono_ae (Complex.ae_mem_ball_diskAreaMeasure.mono fun ξ hξ ↦
            mul_le_mul_right (h_pt_ξ ξ hξ) _)
      _ = ∫⁻ ξ, 64 * ∫⁻ z, K ξ z ∂Complex.diskAreaMeasure ∂Complex.diskAreaMeasure := by
          refine lintegral_congr_ae ((IsDiskA2Weight.ae_lt_top (ω := ω)).mono fun ξ hωξ ↦ ?_)
          dsimp only
          rw [mul_left_comm, ← lintegral_const_mul' _ _ hωξ.ne,
            ← lintegral_const_mul' _ _ (by norm_num : (64 : ℝ≥0∞) ≠ ∞)]
      _ = 64 * ∫⁻ ξ, ∫⁻ z, K ξ z ∂Complex.diskAreaMeasure ∂Complex.diskAreaMeasure :=
          lintegral_const_mul' _ _ (by norm_num)
      _ = 64 * ∫⁻ z, ∫⁻ ξ, K ξ z ∂Complex.diskAreaMeasure ∂Complex.diskAreaMeasure := by
          rw [lintegral_lintegral_swap hK_meas.aemeasurable]
      _ = 64 * ∫⁻ z, whitneyAvgWeight ω r z * ‖f z‖ₑ ^ 2 ∂Complex.diskAreaMeasure := by
          congr 1; exact lintegral_congr hcol_z
      _ = ENNReal.ofReal
            (64 * ∫ z, ‖f z‖ ^ 2 ∂Complex.diskWeightMeasure (whitneyAvgWeight ω r)) := by
          rw [hR_eq, show (64 : ℝ≥0∞) = ENNReal.ofReal 64 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num)
    (integral_nonneg fun _ ↦ sq_nonneg _))).mp hmain

/-- `toWhitneyAvg` upper norm bound on
`DiskMeasureHarmonicBergmanSpace 2 (whitneyAvgWeight ω r)`. -/
theorem norm_sq_toWhitneyAvg_le (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    (r : ℝ) [Fact (r ∈ Set.Ioo (0 : ℝ) 1)] :
    ∃ C' : ℝ, 0 < C' ∧ ∀ f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω,
      ‖toWhitneyAvg ω (Fact.out : r ∈ Set.Ioo 0 1) f‖ ^ 2 ≤ C' * ‖f‖ ^ 2 := by
  obtain ⟨C', hC', hbd⟩ := integral_whitneyAvgWeight_norm_sq_le ω (Fact.out : r ∈ Set.Ioo 0 1)
  refine ⟨C', hC', fun f ↦ ?_⟩
  rw [Complex.DiskMeasureHarmonicBergmanSpace.norm_sq_eq_integral]
  simpa only [toWhitneyAvg_apply] using hbd f

/-- **Lemma 5.3** (norm form on `toWhitneyAvg`): `‖f‖^2 ≤ C * ‖toWhitneyAvg ω Fact.out f‖^2`. -/
theorem norm_sq_le_norm_sq_toWhitneyAvg (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    (r : ℝ) [Fact (r ∈ Set.Ioo (0 : ℝ) 1)] :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Complex.DiskMeasureHarmonicBergmanSpace 2 ω,
      ‖f‖ ^ 2 ≤ C * ‖toWhitneyAvg ω (Fact.out : r ∈ Set.Ioo 0 1) f‖ ^ 2 := by
  obtain ⟨C, hC, hbd⟩ := norm_sq_le_integral_whitneyAvgWeight ω (Fact.out : r ∈ Set.Ioo 0 1)
  refine ⟨C, hC, fun f ↦ ?_⟩
  rw [Complex.DiskMeasureHarmonicBergmanSpace.norm_sq_eq_integral (toWhitneyAvg ω Fact.out f)]
  simpa only [toWhitneyAvg_apply] using hbd f

/-! ### 4. Proposition 5.4: Density of the Weight Superlevel Set $F$ -/

private lemma diskAreaMeasure_real_whitneyDisk_lt_le (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {r κ : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hκ : 0 < κ) {a : ℂ}
    (ha : a ∈ Metric.ball (0 : ℂ) 1) :
    Complex.diskAreaMeasure.real
        {z ∈ whitneyDisk a r | ω z < ENNReal.ofReal κ * whitneyAvgWeight ω r a} ≤
      (κ * diskA2Const ω) * Complex.diskAreaMeasure.real (whitneyDisk a r) := by
  set E := {z ∈ whitneyDisk a r | ω z < ENNReal.ofReal κ * whitneyAvgWeight ω r a}
  have hm_E : MeasurableSet E :=
    (measurableSet_whitneyDisk a r).inter (IsDiskA2Weight.measurable measurableSet_Iio)
  have hE_sub : E ⊆ whitneyDisk a r := fun _ hz ↦ hz.1
  have hT_pos : 0 < ENNReal.ofReal κ * whitneyAvgWeight ω r a :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hκ).ne' (whitneyAvgWeight_pos ω hr ha).ne'
  have hT_top : ENNReal.ofReal κ * whitneyAvgWeight ω r a < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (whitneyAvgWeight_lt_top ω hr a)
  have hinv_le : ∀ z ∈ E, (ENNReal.ofReal κ * whitneyAvgWeight ω r a)⁻¹ ≤ (ω z)⁻¹ := fun _ hz ↦
    ENNReal.inv_le_inv.mpr hz.2.le
  have hint_le : Complex.diskAreaMeasure E * (ENNReal.ofReal κ * whitneyAvgWeight ω r a)⁻¹ ≤
      Complex.diskWeightMeasure ω⁻¹ (whitneyDisk a r) := by
    calc Complex.diskAreaMeasure E * (ENNReal.ofReal κ * whitneyAvgWeight ω r a)⁻¹
      _ = ∫⁻ _ in E, (ENNReal.ofReal κ * whitneyAvgWeight ω r a)⁻¹ ∂Complex.diskAreaMeasure := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ z in E, (ω z)⁻¹ ∂Complex.diskAreaMeasure := setLIntegral_mono' hm_E hinv_le
      _ ≤ ∫⁻ z in whitneyDisk a r, (ω z)⁻¹ ∂Complex.diskAreaMeasure :=
          lintegral_mono_set hE_sub
      _ = Complex.diskWeightMeasure ω⁻¹ (whitneyDisk a r) :=
          (diskWeightMeasure_apply_eq_setLIntegral ω⁻¹ (measurableSet_whitneyDisk a r)).symm
  have hE_enn : Complex.diskAreaMeasure E ≤
      ENNReal.ofReal κ * whitneyAvgWeight ω r a *
        Complex.diskWeightMeasure ω⁻¹ (whitneyDisk a r) :=
    ((ENNReal.mul_inv_le_iff hT_pos.ne' hT_top.ne).mp hint_le).trans_eq (mul_comm _ _)
  set s := r * (1 - ‖a‖)
  have hs : s ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨mul_pos hr.1 (sub_pos.mpr (mem_ball_zero_iff.mp ha)),
      by nlinarith [hr.1, hr.2, norm_nonneg a, mem_ball_zero_iff.mp ha]⟩
  have hdb : diskBall a s = whitneyDisk a r := by rw [diskBall_def, whitneyDisk_def]
  have ha2 := diskWeightMeasure_mul_inv_le_diskA2Char ω ha hs
  rw [hdb] at ha2
  have hS_pos := diskAreaMeasure_whitneyDisk_pos ha hr.1
  have hS_top : Complex.diskAreaMeasure (whitneyDisk a r) < ∞ := measure_lt_top _ _
  have hprod : whitneyAvgWeight ω r a * Complex.diskWeightMeasure ω⁻¹ (whitneyDisk a r) ≤
      diskA2Char ω * Complex.diskAreaMeasure (whitneyDisk a r) := by
    rw [whitneyAvgWeight_apply_of_mem ω r ha, div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
      ENNReal.div_le_iff_le_mul (Or.inl hS_pos.ne') (Or.inl hS_top.ne), mul_assoc, ← pow_two]
    exact ha2
  have h_enn : Complex.diskAreaMeasure E ≤
      ENNReal.ofReal κ * diskA2Char ω * Complex.diskAreaMeasure (whitneyDisk a r) :=
    hE_enn.trans (by rw [mul_assoc]; exact (mul_le_mul_right hprod _).trans_eq (by ring))
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (IsDiskA2Weight.diskA2Char_lt_top (ω := ω)).ne) hS_top.ne) h_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hκ.le] at htr
  simpa only [Measure.real_def, diskA2Const_def] using htr

/-- **Proposition 5.4** (`\label{the measure of F}`): for sufficiently small `η ∈ (0, 1)`, the
superlevel set `F = {z ∈ 𝔻 | η ω*(z) ≤ ω(z)}` retains at least `(1 - δ / 2)` density on every
Whitney disc `S(a, r)`, and `G ∩ F` retains at least `δ / 2` density on every `S(a, r)`. -/
theorem exists_whitneySuperlevelWeight_dense (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {r δ : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {G : Set ℂ} (hG_sub : G ⊆ Metric.ball (0 : ℂ) 1) (hG_meas : MeasurableSet G)
    (hG_dense : ∀ a ∈ Metric.ball (0 : ℂ) 1,
      δ * Complex.diskAreaMeasure.real (whitneyDisk a r) ≤
        Complex.diskAreaMeasure.real (G ∩ whitneyDisk a r)) :
    ∃ η ∈ Set.Ioo (0 : ℝ) 1,
      let F := {z ∈ Metric.ball (0 : ℂ) 1 | ENNReal.ofReal η * whitneyAvgWeight ω r z ≤ ω z}
      MeasurableSet F ∧
        (∀ a ∈ Metric.ball (0 : ℂ) 1,
          (1 - δ / 2) * Complex.diskAreaMeasure.real (whitneyDisk a r) ≤
            Complex.diskAreaMeasure.real (F ∩ whitneyDisk a r)) ∧
        (∀ a ∈ Metric.ball (0 : ℂ) 1,
          (δ / 2) * Complex.diskAreaMeasure.real (whitneyDisk a r) ≤
            Complex.diskAreaMeasure.real ((G ∩ F) ∩ whitneyDisk a r)) := by
  obtain ⟨C₁, _, hC₁, _, heq⟩ := whitneyAvgWeight_equiv_of_mem_whitneyDisk ω hr
  have hA2_pos : 0 < diskA2Const ω := diskA2Const_pos ω
  set τ : ℝ := (δ / 4) / diskA2Const ω
  have hτ_pos : 0 < τ := div_pos (by linarith [hδ.1]) hA2_pos
  set η : ℝ := min (1 / 2) (τ * C₁)
  have hη : η ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by norm_num) (mul_pos hτ_pos hC₁), (min_le_left _ _).trans_lt (by norm_num)⟩
  set F : Set ℂ := {z ∈ Metric.ball (0 : ℂ) 1 | ENNReal.ofReal η * whitneyAvgWeight ω r z ≤ ω z}
  have hm_F : MeasurableSet F := by
    have heqF : F = Metric.ball (0 : ℂ) 1 ∩
        {z : ℂ | ENNReal.ofReal η * whitneyAvgWeight ω r z ≤ ω z} := rfl
    rw [heqF]
    exact isOpen_ball.measurableSet.inter (measurableSet_le
      ((measurable_whitneyAvgWeight ω r).const_mul _) IsDiskA2Weight.measurable)
  have hF_dense : ∀ a ∈ Metric.ball (0 : ℂ) 1,
      (1 - δ / 2) * Complex.diskAreaMeasure.real (whitneyDisk a r) ≤
        Complex.diskAreaMeasure.real (F ∩ whitneyDisk a r) := fun a ha ↦ by
    have hsub_bad : whitneyDisk a r \ F ⊆
        {z ∈ whitneyDisk a r | ω z < ENNReal.ofReal τ * whitneyAvgWeight ω r a} := by
      intro z ⟨hzS, hzF⟩
      refine ⟨hzS, ?_⟩
      have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := whitneyDisk_subset_unitDisc a r hzS
      have hlt : ω z < ENNReal.ofReal η * whitneyAvgWeight ω r z := by
        by_contra hle; push Not at hle; exact hzF ⟨hz_ball, hle⟩
      have hη_le : ENNReal.ofReal η * whitneyAvgWeight ω r z ≤
          ENNReal.ofReal τ * whitneyAvgWeight ω r a :=
        calc ENNReal.ofReal η * whitneyAvgWeight ω r z
          _ ≤ ENNReal.ofReal (τ * C₁) * whitneyAvgWeight ω r z :=
              mul_le_mul_left (ENNReal.ofReal_le_ofReal (min_le_right _ _)) _
          _ = ENNReal.ofReal τ * (ENNReal.ofReal C₁ * whitneyAvgWeight ω r z) := by
              rw [ENNReal.ofReal_mul hτ_pos.le, mul_assoc]
          _ ≤ ENNReal.ofReal τ * whitneyAvgWeight ω r a :=
              mul_le_mul_right (heq a ha z hzS).1 _
      exact hlt.trans_le hη_le
    have hbad_le : Complex.diskAreaMeasure.real (whitneyDisk a r \ F) ≤
        (τ * diskA2Const ω) * Complex.diskAreaMeasure.real (whitneyDisk a r) :=
      (ENNReal.toReal_mono (measure_lt_top _ _).ne (measure_mono hsub_bad)).trans
        (diskAreaMeasure_real_whitneyDisk_lt_le ω hr hτ_pos ha)
    have hτ_eq : τ * diskA2Const ω = δ / 4 := by dsimp [τ]; field_simp [hA2_pos.ne']
    have hun : (F ∩ whitneyDisk a r) ∪ (whitneyDisk a r \ F) = whitneyDisk a r := by
      ext z; by_cases hz : z ∈ F <;> simp [hz]
    have hsplit : Complex.diskAreaMeasure.real (whitneyDisk a r) =
        Complex.diskAreaMeasure.real (F ∩ whitneyDisk a r) +
          Complex.diskAreaMeasure.real (whitneyDisk a r \ F) := by
      nth_rw 1 [← hun]
      exact measureReal_union (μ := Complex.diskAreaMeasure)
        (s₁ := F ∩ whitneyDisk a r) (s₂ := whitneyDisk a r \ F)
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.1)
        ((measurableSet_whitneyDisk a r).diff hm_F)
        (measure_lt_top _ _).ne (measure_lt_top _ _).ne
    have hbad_delta : Complex.diskAreaMeasure.real (whitneyDisk a r \ F) ≤
        (δ / 2) * Complex.diskAreaMeasure.real (whitneyDisk a r) :=
      (hbad_le.trans_eq (by rw [hτ_eq])).trans
        (mul_le_mul_of_nonneg_right (by linarith [hδ.1]) ENNReal.toReal_nonneg)
    linarith
  have hGF_dense : ∀ a ∈ Metric.ball (0 : ℂ) 1,
      (δ / 2) * Complex.diskAreaMeasure.real (whitneyDisk a r) ≤
        Complex.diskAreaMeasure.real ((G ∩ F) ∩ whitneyDisk a r) := fun a ha ↦ by
    set U := F ∩ whitneyDisk a r
    set V := G ∩ whitneyDisk a r
    have hm_V : MeasurableSet V := hG_meas.inter (measurableSet_whitneyDisk a r)
    have hUV_le : Complex.diskAreaMeasure.real (U ∪ V) ≤
        Complex.diskAreaMeasure.real (whitneyDisk a r) :=
      ENNReal.toReal_mono (measure_lt_top Complex.diskAreaMeasure _).ne
        (measure_mono (union_subset inter_subset_right inter_subset_right))
    have hadd := measureReal_union_add_inter (μ := Complex.diskAreaMeasure) (s := U) hm_V
    have hU_ge := hF_dense a ha
    have hV_ge := hG_dense a ha
    have hUV_eq : U ∩ V = (G ∩ F) ∩ whitneyDisk a r := by
      ext z; exact ⟨fun ⟨⟨hzF, hzS⟩, ⟨hzG, _⟩⟩ ↦ ⟨⟨hzG, hzF⟩, hzS⟩,
        fun ⟨⟨hzG, hzF⟩, hzS⟩ ↦ ⟨⟨hzF, hzS⟩, ⟨hzG, hzS⟩⟩⟩
    have _ : G ∩ whitneyDisk a r ⊆ Metric.ball (0 : ℂ) 1 := inter_subset_left.trans hG_sub
    rw [← hUV_eq]; linarith
  exact ⟨η, hη, hm_F, hF_dense, hGF_dense⟩

/-! ### 5. Theorem 5.1: Reverse Carleson Inequality for $\mathcal{A}_2$ Weights & Non-Vacuity -/

/-- **Theorem 5.1** (`\label{the weight w}`): every measurable subset `G ⊆ 𝔻` with uniform
Whitney density for some `r, δ ∈ (0, 1)` is a reverse Carleson set for `L_h^2(ω)` whenever
`[IsDiskA2Weight ω]`. -/
theorem isReverseCarlesonSet_of_whitney_density (ω : ℂ → ℝ≥0∞) [IsDiskA2Weight ω]
    {r δ : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {G : Set ℂ} (hG_sub : G ⊆ Metric.ball (0 : ℂ) 1) (hG_meas : MeasurableSet G)
    (hG_dense : ∀ a ∈ Metric.ball (0 : ℂ) 1,
      δ * Complex.diskAreaMeasure.real (whitneyDisk a r) ≤
        Complex.diskAreaMeasure.real (G ∩ whitneyDisk a r)) :
    IsReverseCarlesonSet ω G := by
  have : Complex.IsAdmissibleDiskWeight (whitneyAvgWeight ω r) :=
    isAdmissibleDiskWeight_whitneyAvgWeight ω hr
  obtain ⟨C₁, _, hC₁, _, heq⟩ := whitneyAvgWeight_equiv_of_mem_whitneyDisk ω hr
  obtain ⟨η, hη, hm_F, _, hGF_dense⟩ :=
    exists_whitneySuperlevelWeight_dense ω hr hδ hG_sub hG_meas hG_dense
  set F : Set ℂ := {z ∈ Metric.ball (0 : ℂ) 1 | ENNReal.ofReal η * whitneyAvgWeight ω r z ≤ ω z}
  have hrc_star : IsReverseCarlesonSet (whitneyAvgWeight ω r) (G ∩ F) :=
    reverseCarleson_of_whitney_equiv hr hC₁ (half_pos hδ.1) (fun z hz a ha ↦ (heq z hz a ha).1)
      (hG_meas.inter hm_F) hGF_dense
  rw [isReverseCarlesonSet_iff] at hrc_star ⊢
  obtain ⟨C_rc, hC_rc, h_rc⟩ := hrc_star
  obtain ⟨C_norm, hC_norm, h_norm⟩ := norm_sq_le_integral_whitneyAvgWeight ω hr
  refine ⟨C_norm * C_rc * η⁻¹, mul_pos (mul_pos hC_norm hC_rc) (inv_pos.mpr hη.1), fun f ↦ ?_⟩
  have h1 := h_norm f
  have h2 := h_rc (toWhitneyAvg ω hr f)
  rw [Complex.DiskMeasureHarmonicBergmanSpace.norm_sq_eq_integral] at h2
  simp only [toWhitneyAvg_apply] at h2
  have hint_cmp : ∫ z in G ∩ F, ‖f z‖ ^ 2 ∂Complex.diskWeightMeasure (whitneyAvgWeight ω r) ≤
      η⁻¹ * ∫ z in G, ‖f z‖ ^ 2 ∂Complex.diskWeightMeasure ω := by
    have hm_f : Measurable (f : ℂ → ℂ) := measurable_diskHarmonicBergman f
    have hL := setLIntegral_norm_sq_eq_ofReal (measurable_whitneyAvgWeight ω r) hm_f
      (hG_meas.inter hm_F) (integrable_norm_sq_whitneyAvgWeight ω hr f).integrableOn
    have hR : ENNReal.ofReal (η⁻¹ * ∫ z in G, ‖f z‖ ^ 2 ∂Complex.diskWeightMeasure ω) =
        ENNReal.ofReal η⁻¹ * ∫⁻ z in G, ω z * ‖f z‖ₑ ^ 2 ∂Complex.diskAreaMeasure := by
      rw [ENNReal.ofReal_mul (inv_pos.mpr hη.1).le,
        setLIntegral_norm_sq_eq_ofReal IsDiskA2Weight.measurable hm_f hG_meas
          f.integrable_norm_sq.integrableOn]
    have hpt : ∀ z ∈ G ∩ F, whitneyAvgWeight ω r z * ‖f z‖ₑ ^ 2 ≤
        ENNReal.ofReal η⁻¹ * (ω z * ‖f z‖ₑ ^ 2) := fun z ⟨_, hzF⟩ ↦ by
      have hw : whitneyAvgWeight ω r z ≤ ENNReal.ofReal η⁻¹ * ω z := by
        calc whitneyAvgWeight ω r z
          _ = ENNReal.ofReal η⁻¹ * (ENNReal.ofReal η * whitneyAvgWeight ω r z) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr hη.1).le,
                inv_mul_cancel₀ hη.1.ne', ENNReal.ofReal_one, one_mul]
          _ ≤ ENNReal.ofReal η⁻¹ * ω z := mul_le_mul_right hzF.2 _
      calc whitneyAvgWeight ω r z * ‖f z‖ₑ ^ 2
        _ ≤ (ENNReal.ofReal η⁻¹ * ω z) * ‖f z‖ₑ ^ 2 := mul_le_mul_left hw _
        _ = ENNReal.ofReal η⁻¹ * (ω z * ‖f z‖ₑ ^ 2) := by ring
    have hmain : ENNReal.ofReal
        (∫ z in G ∩ F, ‖f z‖ ^ 2 ∂Complex.diskWeightMeasure (whitneyAvgWeight ω r)) ≤
        ENNReal.ofReal (η⁻¹ * ∫ z in G, ‖f z‖ ^ 2 ∂Complex.diskWeightMeasure ω) := by
      rw [hL, hR]
      calc ∫⁻ z in G ∩ F, whitneyAvgWeight ω r z * ‖f z‖ₑ ^ 2 ∂Complex.diskAreaMeasure
        _ ≤ ∫⁻ z in G ∩ F, ENNReal.ofReal η⁻¹ * (ω z * ‖f z‖ₑ ^ 2) ∂Complex.diskAreaMeasure :=
            setLIntegral_mono' (hG_meas.inter hm_F) hpt
        _ ≤ ∫⁻ z in G, ENNReal.ofReal η⁻¹ * (ω z * ‖f z‖ₑ ^ 2) ∂Complex.diskAreaMeasure :=
            lintegral_mono_set inter_subset_left
        _ = ENNReal.ofReal η⁻¹ * ∫⁻ z in G, ω z * ‖f z‖ₑ ^ 2 ∂Complex.diskAreaMeasure := by
            rw [← lintegral_indicator hG_meas, ← lintegral_indicator hG_meas,
              ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine lintegral_congr fun z ↦ ?_
            by_cases hz : z ∈ G <;> simp [hz]
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (inv_pos.mpr hη.1).le
      (setIntegral_nonneg hG_meas fun _ _ ↦ sq_nonneg _))).mp hmain
  calc ‖f‖ ^ 2
    _ ≤ C_norm * ∫ z, ‖f z‖ ^ 2 ∂Complex.diskWeightMeasure (whitneyAvgWeight ω r) := h1
    _ ≤ C_norm * (C_rc * ∫ z in G ∩ F, ‖f z‖ ^ 2
          ∂Complex.diskWeightMeasure (whitneyAvgWeight ω r)) :=
        mul_le_mul_of_nonneg_left h2 hC_norm.le
    _ ≤ C_norm * (C_rc * (η⁻¹ * ∫ z in G, ‖f z‖ ^ 2 ∂Complex.diskWeightMeasure ω)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_cmp hC_rc.le) hC_norm.le
    _ = C_norm * C_rc * η⁻¹ * ∫ z in G, ‖f z‖ ^ 2 ∂Complex.diskWeightMeasure ω := by ring

/-- Joint non-vacuity witness for `isReverseCarlesonSet_of_whitney_density`: the constant weight
`ω = 1` and the proper annulus `G = 𝔻 \ closedBall 0 (1 / 8)` satisfy all hypotheses with
`r = 1 / 2` and `δ = 1 / 2`. -/
theorem exists_joint_reverseCarleson_witness :
    ∃ (ω : ℂ → ℝ≥0∞) (_ : IsDiskA2Weight ω) (G : Set ℂ) (r δ : ℝ),
      r ∈ Set.Ioo (0 : ℝ) 1 ∧ δ ∈ Set.Ioo (0 : ℝ) 1 ∧
      G ⊆ Metric.ball (0 : ℂ) 1 ∧ MeasurableSet G ∧
      G.Nonempty ∧ G ≠ Metric.ball (0 : ℂ) 1 ∧
      (∀ a ∈ Metric.ball (0 : ℂ) 1,
        δ * Complex.diskAreaMeasure.real (whitneyDisk a r) ≤
          Complex.diskAreaMeasure.real (G ∩ whitneyDisk a r)) ∧
      IsReverseCarlesonSet ω G := by
  let ω : ℂ → ℝ≥0∞ := fun _ ↦ 1
  let G : Set ℂ := Metric.ball (0 : ℂ) 1 \ Metric.closedBall (0 : ℂ) (1 / 8)
  have hr : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hδ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hG_sub : G ⊆ Metric.ball (0 : ℂ) 1 := sdiff_subset
  have hG_meas : MeasurableSet G :=
    isOpen_ball.measurableSet.diff isClosed_closedBall.measurableSet
  have hG_ne_empty : G.Nonempty := ⟨(1 / 2 : ℂ), by simp [G]; norm_num⟩
  have hG_ne_ball : G ≠ Metric.ball (0 : ℂ) 1 := fun h ↦ by
    have h0 : (0 : ℂ) ∈ G := h ▸ by simp
    exact h0.2 (by simp)
  have hG_dense : ∀ a ∈ Metric.ball (0 : ℂ) 1,
      (1 / 2 : ℝ) * Complex.diskAreaMeasure.real (whitneyDisk a (1 / 2)) ≤
        Complex.diskAreaMeasure.real (G ∩ whitneyDisk a (1 / 2)) := fun a ha ↦ by
    by_cases hnorm : (5 / 8 : ℝ) ≤ ‖a‖
    · have hsub : whitneyDisk a (1 / 2) ⊆ G := fun z hz ↦ by
        refine ⟨whitneyDisk_subset_unitDisc a (1 / 2) hz, ?_⟩
        rw [mem_closedBall_zero_iff, not_le]
        have hza := mem_ball_iff_norm.mp ((mem_whitneyDisk_iff a z (1 / 2)).mp hz).2
        have htri := norm_add_le (a - z) z
        rw [sub_add_cancel, norm_sub_rev] at htri
        linarith
      rw [inter_eq_right.mpr hsub]
      have hnn : 0 ≤ Complex.diskAreaMeasure.real (whitneyDisk a (1 / 2)) := ENNReal.toReal_nonneg
      linarith
    · push Not at hnorm
      set K : Set ℂ := Metric.closedBall (0 : ℂ) (1 / 8)
      have hK_sub : K ⊆ Metric.ball (0 : ℂ) (33 / 256) := fun z hz ↦ by
        rw [mem_closedBall_zero_iff] at hz; rw [mem_ball_zero_iff]; linarith
      have hK_area : Complex.diskAreaMeasure.real K ≤ (33 / 256 : ℝ) ^ 2 := by
        have hm := (measure_mono hK_sub).trans_eq (diskAreaMeasure_ball_of_subset (by norm_num)
          (Metric.ball_subset_ball (by norm_num)))
        have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
        rw [← Measure.real_def, ENNReal.toReal_ofReal (by norm_num)] at htr
        exact htr
      have ha_area : Complex.diskAreaMeasure.real (whitneyDisk a (1 / 2)) =
          (1 / 4 : ℝ) * (1 - ‖a‖) ^ 2 := by
        rw [Measure.real_def, diskAreaMeasure_whitneyDisk ha (by norm_num) (by norm_num),
          ENNReal.toReal_ofReal (by positivity)]
        ring
      have ha_ge : (9 / 256 : ℝ) ≤ Complex.diskAreaMeasure.real (whitneyDisk a (1 / 2)) := by
        rw [ha_area]
        have hsq : (3 / 8 : ℝ) ^ 2 ≤ (1 - ‖a‖) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) (by linarith) 2
        linarith [show (1 / 4 : ℝ) * (3 / 8) ^ 2 = 9 / 256 by norm_num]
      have h_eq : G ∩ whitneyDisk a (1 / 2) = whitneyDisk a (1 / 2) \ K := by
        ext z; exact ⟨fun ⟨⟨_, hzK⟩, hzS⟩ ↦ ⟨hzS, hzK⟩,
          fun ⟨hzS, hzK⟩ ↦ ⟨⟨whitneyDisk_subset_unitDisc _ _ hzS, hzK⟩, hzS⟩⟩
      have hsplit : Complex.diskAreaMeasure.real (whitneyDisk a (1 / 2)) ≤
          Complex.diskAreaMeasure.real (G ∩ whitneyDisk a (1 / 2)) +
            Complex.diskAreaMeasure.real K := by
        rw [h_eq]
        have hun : whitneyDisk a (1 / 2) ⊆ (whitneyDisk a (1 / 2) \ K) ∪ K := fun z hz ↦ by
          by_cases hzK : z ∈ K <;> [exact Or.inr hzK; exact Or.inl ⟨hz, hzK⟩]
        exact (ENNReal.toReal_mono (measure_lt_top _ _).ne (measure_mono hun)).trans
          (measureReal_union_le _ _)
      linarith [show (33 / 256 : ℝ) ^ 2 ≤ (1 / 2 : ℝ) * (9 / 256) by norm_num]
  exact ⟨ω, instIsDiskA2WeightConstOne, G, 1 / 2, 1 / 2, hr, hδ, hG_sub, hG_meas,
    hG_ne_empty, hG_ne_ball, hG_dense,
    isReverseCarlesonSet_of_whitney_density ω hr hδ hG_sub hG_meas hG_dense⟩

end Papers.arxiv_1603_06085
