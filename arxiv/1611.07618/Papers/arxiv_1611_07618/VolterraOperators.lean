module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guang-an Zou, Bo Wang, "On the study of
   stochastic fractional-order differential equation systems", arXiv:1611.07618 (v1),
   https://arxiv.org/abs/1611.07618. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1611_07618.Preliminaries
public import Papers.arxiv_1611_07618.ComparisonLemmas

import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Fractional Volterra Operators and $L^2$-Progressive Processes

Builds the $L^2$-continuous strongly progressive process infrastructure, progressive limit
modifications, fractional Volterra kernel regularity estimates, and Volterra drift/diffusion
operators used in Section 3 of Guang-an Zou and Bo Wang, *On the study of stochastic
fractional-order differential equation systems* (`arXiv:1611.07618v1`), in Lean with standard
axioms:

1. **$L^2(\Omega, H)$ convergence and progressive limits**: `limProcess`,
   `limProcess_isStronglyProgressiveOn`, `limProcess_tendsto_L2`, and
   `exists_isStronglyProgressiveOn_ae_eq_of_l2Continuous`.
2. **$L^2$-continuous strongly progressive processes**: `IsL2ProgressiveOn`,
   `isL2ProgressiveOn_const`, `IsL2ProgressiveOn.add`,
   `IsL2ProgressiveOn.continuousOn_integral_norm_sq`,
   `IsL2ProgressiveOn.exists_bounded_integral_norm_sq`, and
   `HasContinuousSupMoment.isL2ProgressiveOn`.
3. **Fractional Volterra kernels and operators**: `volterraKernelConst`, `volterraKernel`,
   `tendsto_kernel_diff_sq_integral`, `norm_riemannLiouvilleIntegral_sq_le`, `driftVolterra`, and
   `volterraDiffusionIntegrand`.

## Main declarations

* `Papers.arxiv_1611_07618.IsL2ProgressiveOn`, `Papers.arxiv_1611_07618.limProcess`,
  `Papers.arxiv_1611_07618.limProcess_isStronglyProgressiveOn`,
  `Papers.arxiv_1611_07618.limProcess_tendsto_L2`,
  `Papers.arxiv_1611_07618.exists_isStronglyProgressiveOn_ae_eq_of_l2Continuous`
* `Papers.arxiv_1611_07618.volterraKernelConst`, `Papers.arxiv_1611_07618.volterraKernel`,
  `Papers.arxiv_1611_07618.norm_riemannLiouvilleIntegral_sq_le`,
  `Papers.arxiv_1611_07618.tendsto_kernel_diff_sq_integral`
* `Papers.arxiv_1611_07618.driftVolterra`,
  `Papers.arxiv_1611_07618.volterraDiffusionIntegrand`

## Source correspondence

* Section 3, Eqs. (3.6)–(3.7) and (3.10)–(3.12) (`SFOCS.tex`, lines 224–237, 253–271):
  `volterraKernelConst`, `driftVolterra`, `volterraDiffusionIntegrand`.
-/
@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_1611_07618

/-! ### Private $L^2$, Tonelli, and Progressive-Limit Helpers -/

section Helpers

private lemma eLpNorm_two_toReal_sq {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {P : Measure Ω} {f : Ω → E} (hf : MemLp f 2 P) :
    (eLpNorm f 2 P).toReal ^ 2 = ∫ ω, ‖f ω‖ ^ 2 ∂P := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.toReal_rpow, ← Real.rpow_two, ← Real.rpow_mul ENNReal.toReal_nonneg]
  norm_num
  have hlin : (∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℝ) ∂P) = ENNReal.ofReal (∫ ω, ‖f ω‖ ^ 2 ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf.norm.integrable_sq
      (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    congr 1; ext ω
    rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [show (∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℕ) ∂P) = ∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℝ) ∂P by
      congr 1; ext ω; exact (ENNReal.rpow_two _).symm,
    hlin, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]

private lemma norm_toLp_sq_eq_integral {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {P : Measure Ω} {f : Ω → E} (hf : MemLp f 2 P) :
    ‖hf.toLp f‖ ^ 2 = ∫ ω, ‖f ω‖ ^ 2 ∂P := by
  rw [Lp.norm_toLp]; exact eLpNorm_two_toReal_sq hf

/-- Triangle squared-norm bound in $L^2(\Omega, E)$. -/
theorem integral_norm_sub_sq_tri_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {P : Measure Ω} {f g h : Ω → E}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) (hh : MemLp h 2 P) :
    ∫ ω, ‖f ω - h ω‖ ^ 2 ∂P ≤
      2 * (∫ ω, ‖f ω - g ω‖ ^ 2 ∂P) + 2 * (∫ ω, ‖g ω - h ω‖ ^ 2 ∂P) := by
  have h1 : Integrable (fun ω ↦ ‖f ω - g ω‖ ^ 2) P := (hf.sub hg).norm.integrable_sq
  have h2 : Integrable (fun ω ↦ ‖g ω - h ω‖ ^ 2) P := (hg.sub hh).norm.integrable_sq
  have h0 : Integrable (fun ω ↦ ‖f ω - h ω‖ ^ 2) P := (hf.sub hh).norm.integrable_sq
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h1.const_mul 2) (h2.const_mul 2)]
  refine integral_mono h0 ((h1.const_mul 2).fun_add (h2.const_mul 2)) fun ω ↦ ?_
  have htri : ‖f ω - h ω‖ ≤ ‖f ω - g ω‖ + ‖g ω - h ω‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (f ω - g ω) (g ω - h ω)
  nlinarith [sq_nonneg (‖f ω - g ω‖ - ‖g ω - h ω‖), norm_nonneg (f ω - h ω)]

/-- Difference of squared $L^2(\Omega, E)$ norms bound. -/
theorem integral_sq_sub_integral_sq_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {P : Measure Ω} {f g : Ω → E}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    |∫ ω, ‖f ω‖ ^ 2 ∂P - ∫ ω, ‖g ω‖ ^ 2 ∂P| ≤
      Real.sqrt (∫ ω, ‖f ω - g ω‖ ^ 2 ∂P) *
        (Real.sqrt (∫ ω, ‖f ω - g ω‖ ^ 2 ∂P) + 2 * Real.sqrt (∫ ω, ‖g ω‖ ^ 2 ∂P)) := by
  let X : Lp E 2 P := hf.toLp f
  let Y : Lp E 2 P := hg.toLp g
  have hX2 : ‖X‖ ^ 2 = ∫ ω, ‖f ω‖ ^ 2 ∂P := norm_toLp_sq_eq_integral hf
  have hY2 : ‖Y‖ ^ 2 = ∫ ω, ‖g ω‖ ^ 2 ∂P := norm_toLp_sq_eq_integral hg
  have hXY2 : ‖X - Y‖ ^ 2 = ∫ ω, ‖f ω - g ω‖ ^ 2 ∂P := by
    dsimp only [X, Y]; rw [← MemLp.toLp_sub, norm_toLp_sq_eq_integral]; rfl
  have hX : ‖X‖ = Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂P) := by
    rw [← hX2, Real.sqrt_sq (norm_nonneg X)]
  have hY : ‖Y‖ = Real.sqrt (∫ ω, ‖g ω‖ ^ 2 ∂P) := by
    rw [← hY2, Real.sqrt_sq (norm_nonneg Y)]
  have hXY : ‖X - Y‖ = Real.sqrt (∫ ω, ‖f ω - g ω‖ ^ 2 ∂P) := by
    rw [← hXY2, Real.sqrt_sq (norm_nonneg (X - Y))]
  rw [← hXY, ← hY, ← hX2, ← hY2,
    show ‖X‖ ^ 2 - ‖Y‖ ^ 2 = (‖X‖ - ‖Y‖) * (‖X‖ + ‖Y‖) by ring, abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg X) (norm_nonneg Y))]
  exact mul_le_mul (abs_norm_sub_norm_le X Y)
    (by linarith [norm_le_insert' X Y]) (add_nonneg (norm_nonneg X) (norm_nonneg Y))
    (norm_nonneg (X - Y))

/-- Tonelli measurability and integral swap for nonnegative Carathéodory integrands. -/
theorem integral_setIntegral_nonneg_swap
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Set ℝ} (hS_meas : MeasurableSet S) (hS_fin : volume S ≠ ∞)
    {g : ℝ → Ω → ℝ} (hg_sm : StronglyMeasurable (Function.uncurry g))
    (hg_nn : ∀ s ω, 0 ≤ g s ω)
    (hg_int_s : ∀ s ∈ S, Integrable (g s) P)
    (hg_int_iter : IntegrableOn (fun s ↦ ∫ ω, g s ω ∂P) S) :
    (∀ᵐ ω ∂P, IntegrableOn (fun s ↦ g s ω) S) ∧
      Integrable (fun ω ↦ ∫ s in S, g s ω) P ∧
      ∫ ω, (∫ s in S, g s ω) ∂P = ∫ s in S, (∫ ω, g s ω ∂P) := by
  let μ : Measure ℝ := volume.restrict S
  have _ : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hS_fin.lt_top⟩
  have hg_prod : Integrable (Function.uncurry g) (μ.prod P) := by
    rw [integrable_prod_iff hg_sm.aestronglyMeasurable]
    refine ⟨ae_restrict_of_forall_mem (μ := volume) hS_meas hg_int_s, ?_⟩
    refine hg_int_iter.congr_fun (fun s _ ↦ ?_) hS_meas
    dsimp only [Function.uncurry_apply_pair]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ (Real.norm_of_nonneg (hg_nn s ω)).symm)
  obtain ⟨h1, h2⟩ := (integrable_prod_iff' hg_sm.aestronglyMeasurable).mp hg_prod
  have h2' : Integrable (fun ω ↦ ∫ s in S, g s ω) P := by
    refine h2.congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [μ, Function.uncurry_apply_pair]
    exact setIntegral_congr_fun hS_meas fun s _ ↦ Real.norm_of_nonneg (hg_nn s ω)
  refine ⟨h1, h2', (integral_integral_swap hg_prod).symm⟩

/-- Pointwise limit of a sequence of processes on the convergence set, extended by `0`. -/
noncomputable def limProcess {Ω H : Type*} [NormedAddCommGroup H]
    (Y : ℕ → ℝ≥0 → Ω → H) (t : ℝ≥0) (ω : Ω) : H := by
  classical
  exact if CauchySeq (fun j ↦ Y j t ω) then limUnder atTop (fun j ↦ Y j t ω) else 0

/-- Strong progressivity of `limProcess` for strongly progressive approximants. -/
theorem limProcess_isStronglyProgressiveOn
    {Ω H : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {Y : ℕ → ℝ≥0 → Ω → H}
    (hY_prog : ∀ j, IsStronglyProgressiveOn ℱ T (Y j)) :
    IsStronglyProgressiveOn ℱ T (limProcess Y) := by
  intro t ht
  let mP : MeasurableSpace (Iic t × Ω) := Subtype.instMeasurableSpace.prod (ℱ t)
  let C : Set (Iic t × Ω) :=
    ⋂ k : ℕ, ⋃ M : ℕ, ⋂ m ≥ M, ⋂ n ≥ M,
      {p : Iic t × Ω | dist (Y m p.1 p.2) (Y n p.1 p.2) < (1 : ℝ) / ((k : ℝ) + 1)}
  have hC_meas : @MeasurableSet (Iic t × Ω) mP C := by
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun M ↦
      MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact ((hY_prog m t ht).dist (hY_prog n t ht)).measurable measurableSet_Iio
  have hC_iff (p : Iic t × Ω) : p ∈ C ↔ CauchySeq (fun j ↦ Y j p.1 p.2) := by
    simp only [C, mem_iInter, mem_iUnion, mem_ofPred_eq, Metric.cauchySeq_iff]
    refine ⟨fun h ε hε ↦ ?_, fun h k ↦ h _ (by positivity)⟩
    obtain ⟨k, hk⟩ := exists_nat_gt ε⁻¹
    obtain ⟨M, hM⟩ := h k
    refine ⟨M, fun m hm n hn ↦ (hM m hm n hn).trans ?_⟩
    rw [one_div]; exact inv_lt_of_inv_lt₀ hε (by linarith)
  have hlim_eq : (fun p : Iic t × Ω ↦ limProcess Y p.1 p.2) =
      C.indicator (fun p ↦ limUnder atTop (fun j ↦ Y j p.1 p.2)) := by
    ext p
    by_cases hp : p ∈ C
    · have hc := (hC_iff p).mp hp
      simp only [limProcess, hc, ↓reduceIte, indicator_of_mem hp]
    · have hc : ¬CauchySeq (fun j ↦ Y j p.1 p.2) := fun h ↦ hp ((hC_iff p).mpr h)
      simp only [limProcess, hc, ↓reduceIte, indicator_of_notMem hp]
  rw [hlim_eq]
  refine @stronglyMeasurable_of_tendsto (Iic t × Ω) H ℕ mP _ _ atTop _ _
    (fun j p ↦ C.indicator (fun q ↦ Y j q.1 q.2) p) _
    (fun j ↦ (hY_prog j t ht).indicator hC_meas) ?_
  rw [tendsto_pi_nhds]; intro p
  by_cases hp : p ∈ C
  · simp only [indicator_of_mem hp]
    exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete ((hC_iff p).mp hp))
  · simp only [indicator_of_notMem hp]
    exact tendsto_const_nhds

/-- Quantitative $L^2$ convergence and almost-sure convergence of `limProcess` under geometric
$L^2$ steps. -/
theorem limProcess_tendsto_L2
    {Ω H : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H] [CompleteSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0} {Y : ℕ → ℝ≥0 → Ω → H}
    (hY_mem : ∀ j, ∀ t ≤ T, MemLp (Y j t) 2 P)
    (hY_step : ∀ j, ∀ t ≤ T, ∫ ω, ‖Y (j + 1) t ω - Y j t ω‖ ^ 2 ∂P ≤ (1 / 4 : ℝ) ^ j) :
    (∀ t ≤ T, MemLp (limProcess Y t) 2 P) ∧
      (∀ t ≤ T, ∀ j : ℕ, ∫ ω, ‖Y j t ω - limProcess Y t ω‖ ^ 2 ∂P ≤ 4 * (1 / 4 : ℝ) ^ j) ∧
      (∀ t ≤ T, ∀ᵐ ω ∂P, Tendsto (fun j ↦ Y j t ω) atTop (𝓝 (limProcess Y t ω))) := by
  have h14 (j : ℕ) : (1 / 4 : ℝ) ^ j = ((1 / 2 : ℝ) ^ j) ^ 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 j, pow_mul]
  have hL1_step (j : ℕ) (t : ℝ≥0) (ht : t ≤ T) :
      ∫ ω, ‖Y (j + 1) t ω - Y j t ω‖ ∂P ≤ (1 / 2 : ℝ) ^ j := by
    have hdiff := (hY_mem (j + 1) t ht).sub (hY_mem j t ht)
    have h1 : Integrable (fun ω ↦ ‖Y (j + 1) t ω - Y j t ω‖) P := hdiff.norm.integrable one_le_two
    have h2 : Integrable (fun ω ↦ ‖Y (j + 1) t ω - Y j t ω‖ ^ 2) P := hdiff.norm.integrable_sq
    let c : ℝ := (1 / 2 : ℝ) ^ j
    have hpt : ∀ ω, ‖Y (j + 1) t ω - Y j t ω‖ ≤
        c / 2 + (2 * c)⁻¹ * ‖Y (j + 1) t ω - Y j t ω‖ ^ 2 := fun ω ↦ by
      have hsq := sq_nonneg (‖Y (j + 1) t ω - Y j t ω‖ - c)
      have hmul := mul_le_mul_of_nonneg_left
        (by nlinarith : 2 * c * ‖Y (j + 1) t ω - Y j t ω‖ ≤
          c ^ 2 + ‖Y (j + 1) t ω - Y j t ω‖ ^ 2) (inv_nonneg.mpr (by positivity : 0 ≤ 2 * c))
      have hc_ne : c ≠ 0 := by positivity
      have hL : (2 * c)⁻¹ * (2 * c * ‖Y (j + 1) t ω - Y j t ω‖) =
          ‖Y (j + 1) t ω - Y j t ω‖ := by field_simp [hc_ne]
      have hR : (2 * c)⁻¹ * (c ^ 2 + ‖Y (j + 1) t ω - Y j t ω‖ ^ 2) =
          c / 2 + (2 * c)⁻¹ * ‖Y (j + 1) t ω - Y j t ω‖ ^ 2 := by field_simp [hc_ne]
      linarith
    have hint_le := integral_mono h1 ((integrable_const (c / 2)).fun_add (h2.const_mul _)) hpt
    rw [integral_add (integrable_const _) (h2.const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul] at hint_le
    have hstep : ∫ ω, ‖Y (j + 1) t ω - Y j t ω‖ ^ 2 ∂P ≤ c ^ 2 := (hY_step j t ht).trans_eq (h14 j)
    have hmul2 := mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr (by positivity : 0 ≤ 2 * c))
    have hc_ne : c ≠ 0 := by positivity
    have hR2 : (2 * c)⁻¹ * c ^ 2 = c / 2 := by field_simp [hc_ne]
    linarith
  have hae_conv (t : ℝ≥0) (ht : t ≤ T) :
      ∀ᵐ ω ∂P, Tendsto (fun j ↦ Y j t ω) atTop (𝓝 (limProcess Y t ω)) := by
    have hlin_sum : (∑' j : ℕ, ∫⁻ ω, ENNReal.ofReal ‖Y (j + 1) t ω - Y j t ω‖ ∂P) ≠ ∞ := by
      have hterm (j : ℕ) : (∫⁻ ω, ENNReal.ofReal ‖Y (j + 1) t ω - Y j t ω‖ ∂P) ≤
          ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by
        have hint_j : Integrable (fun ω ↦ ‖Y (j + 1) t ω - Y j t ω‖) P :=
          ((hY_mem (j + 1) t ht).sub (hY_mem j t ht)).norm.integrable one_le_two
        rw [← ofReal_integral_eq_lintegral_ofReal hint_j
          (Eventually.of_forall fun _ ↦ norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hL1_step j t ht)
      have htsum_le : (∑' j : ℕ, ∫⁻ ω, ENNReal.ofReal ‖Y (j + 1) t ω - Y j t ω‖ ∂P) ≤
          ENNReal.ofReal (∑' j : ℕ, (1 / 2 : ℝ) ^ j) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
          (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
        exact tsum_le_tsum hterm
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top htsum_le
    have hae_fin := ae_lt_top' (AEMeasurable.tsum fun j ↦
      (((hY_mem (j + 1) t ht).sub (hY_mem j t ht)).norm.aemeasurable).ennreal_ofReal)
      (by rwa [lintegral_tsum fun j ↦
        (((hY_mem (j + 1) t ht).sub (hY_mem j t ht)).norm.aemeasurable).ennreal_ofReal])
    filter_upwards [hae_fin] with ω hω
    have hsum_ω : Summable fun j : ℕ ↦ dist (Y j t ω) (Y (j + 1) t ω) := by
      have hnn : Summable fun j : ℕ ↦
          NNReal.mk (dist (Y j t ω) (Y (j + 1) t ω)) dist_nonneg :=
        ENNReal.tsum_coe_ne_top_iff_summable.mp (by
          have hcongr : (∑' j : ℕ, ENNReal.ofReal (dist (Y j t ω) (Y (j + 1) t ω))) =
              ∑' j : ℕ, ENNReal.ofReal ‖(Y (j + 1) t - Y j t) ω‖ :=
            tsum_congr fun j ↦ by simp [dist_eq_norm, ofReal_norm, eNorm_sub_rev]
          rw [← hcongr] at hω
          simpa only [ENNReal.ofReal_eq_coe_nnreal dist_nonneg] using hω.ne)
      exact NNReal.summable_coe.mpr hnn
    have hc : CauchySeq (fun j ↦ Y j t ω) := cauchySeq_of_summable_dist hsum_ω
    simpa [limProcess, hc] using tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hc)
  have hstep_Lp (j : ℕ) (t : ℝ≥0) (ht : t ≤ T) :
      dist ((hY_mem j t ht).toLp (Y j t)) ((hY_mem (j + 1) t ht).toLp (Y (j + 1) t)) ≤
        (1 / 2 : ℝ) ^ j := by
    rw [dist_eq_norm, ← MemLp.toLp_sub]
    have hsq : ‖((hY_mem j t ht).sub (hY_mem (j + 1) t ht)).toLp (Y j t - Y (j + 1) t)‖ ^ 2 ≤
        ((1 / 2 : ℝ) ^ j) ^ 2 := by
      rw [norm_toLp_sq_eq_integral]
      have hrev : ∫ ω, ‖(Y j t - Y (j + 1) t) ω‖ ^ 2 ∂P =
          ∫ ω, ‖Y (j + 1) t ω - Y j t ω‖ ^ 2 ∂P :=
        integral_congr_ae (Eventually.of_forall fun ω ↦ by simp [norm_sub_rev])
      rw [hrev]
      exact (hY_step j t ht).trans_eq (h14 j)
    nlinarith [norm_nonneg (((hY_mem j t ht).sub (hY_mem (j + 1) t ht)).toLp
      (Y j t - Y (j + 1) t)), pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) j]
  have hLp_conv (t : ℝ≥0) (ht : t ≤ T) :
      ∃ L : Lp H 2 P, Tendsto (fun j ↦ (hY_mem j t ht).toLp (Y j t)) atTop (𝓝 L) :=
    cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num) fun j ↦ by
        simpa using hstep_Lp j t ht)
  have hLp_ae (t : ℝ≥0) (ht : t ≤ T) (L : Lp H 2 P)
      (hL : Tendsto (fun j ↦ (hY_mem j t ht).toLp (Y j t)) atTop (𝓝 L)) :
      L =ᵐ[P] limProcess Y t := by
    have heLp : Tendsto (fun j ↦ eLpNorm (Y j t - (L : Ω → H)) 2 P) atTop (𝓝 0) := by
      have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'
        (fun j ↦ (hY_mem j t ht).toLp (Y j t)) L).mp hL
      refine h1.congr fun j ↦ eLpNorm_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (hY_mem j t ht)] with ω hω
      simp [hω]
    obtain ⟨φ, hφ_mono, hφ_ae⟩ :=
      (MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm
        (by norm_num : (2 : ℝ≥0∞) ≠ 0) heLp).exists_seq_tendsto_ae
    filter_upwards [hφ_ae, hae_conv t ht] with ω hω1 hω2
    exact tendsto_nhds_unique hω1 (hω2.comp hφ_mono.tendsto_atTop)
  have hmem_lim (t : ℝ≥0) (ht : t ≤ T) : MemLp (limProcess Y t) 2 P := by
    obtain ⟨L, hL⟩ := hLp_conv t ht
    exact (Lp.memLp L).ae_eq (hLp_ae t ht L hL)
  have hbound (t : ℝ≥0) (ht : t ≤ T) (j : ℕ) :
      ∫ ω, ‖Y j t ω - limProcess Y t ω‖ ^ 2 ∂P ≤ 4 * (1 / 4 : ℝ) ^ j := by
    obtain ⟨L, hL⟩ := hLp_conv t ht
    have hdist_lim : Tendsto (fun k ↦ ∫ ω, ‖Y j t ω - Y k t ω‖ ^ 2 ∂P) atTop
        (𝓝 (∫ ω, ‖Y j t ω - limProcess Y t ω‖ ^ 2 ∂P)) := by
      have h1 : Tendsto (fun k ↦ ‖(hY_mem j t ht).toLp (Y j t) -
          (hY_mem k t ht).toLp (Y k t)‖ ^ 2) atTop
          (𝓝 (‖(hY_mem j t ht).toLp (Y j t) - L‖ ^ 2)) :=
        ((tendsto_const_nhds.sub hL).norm).pow 2
      have h2 : ‖(hY_mem j t ht).toLp (Y j t) - L‖ ^ 2 =
          ∫ ω, ‖Y j t ω - limProcess Y t ω‖ ^ 2 ∂P := by
        have hLp_eq : L = (hmem_lim t ht).toLp (limProcess Y t) :=
          Lp.ext_iff.mpr ((hLp_ae t ht L hL).trans (MemLp.coeFn_toLp _).symm)
        rw [hLp_eq, ← MemLp.toLp_sub, norm_toLp_sq_eq_integral]; rfl
      rw [h2] at h1
      exact h1.congr fun k ↦ by rw [← MemLp.toLp_sub, norm_toLp_sq_eq_integral]; rfl
    refine le_of_tendsto hdist_lim ((eventually_ge_atTop j).mono fun k hjk ↦ ?_)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
    clear hjk
    have hnorm_le : ‖(hY_mem j t ht).toLp (Y j t) - (hY_mem (j + d) t ht).toLp (Y (j + d) t)‖ ≤
        2 * (1 / 2 : ℝ) ^ j - 2 * (1 / 2 : ℝ) ^ (j + d) := by
      induction d with
      | zero => simp
      | succ d ih =>
        have htri := dist_triangle ((hY_mem j t ht).toLp (Y j t))
          ((hY_mem (j + d) t ht).toLp (Y (j + d) t))
          ((hY_mem (j + d + 1) t ht).toLp (Y (j + d + 1) t))
        rw [dist_eq_norm, dist_eq_norm] at htri
        have hs := hstep_Lp (j + d) t ht
        have hpow : (1 / 2 : ℝ) ^ (j + d + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (j + d) := by
          rw [pow_succ]; ring
        have hassoc : j + (d + 1) = j + d + 1 := by omega
        rw [hassoc]
        calc ‖(hY_mem j t ht).toLp (Y j t) - (hY_mem (j + d + 1) t ht).toLp (Y (j + d + 1) t)‖
            ≤ ‖(hY_mem j t ht).toLp (Y j t) - (hY_mem (j + d) t ht).toLp (Y (j + d) t)‖ +
                dist ((hY_mem (j + d) t ht).toLp (Y (j + d) t))
                  ((hY_mem (j + d + 1) t ht).toLp (Y (j + d + 1) t)) := htri
          _ ≤ (2 * (1 / 2 : ℝ) ^ j - 2 * (1 / 2 : ℝ) ^ (j + d)) + (1 / 2 : ℝ) ^ (j + d) :=
                add_le_add ih hs
          _ = 2 * (1 / 2 : ℝ) ^ j - 2 * (1 / 2 : ℝ) ^ (j + d + 1) := by rw [hpow]; ring
    have hnorm_le' : ‖(hY_mem j t ht).toLp (Y j t) - (hY_mem (j + d) t ht).toLp (Y (j + d) t)‖ ≤
        2 * (1 / 2 : ℝ) ^ j := by
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (j + d)]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_le' 2
    rw [← MemLp.toLp_sub, norm_toLp_sq_eq_integral, mul_pow, ← h14 j] at hsq
    norm_num at hsq; exact hsq
  exact ⟨hmem_lim, hbound, hae_conv⟩

end Helpers

/-! ### $L^2$-Continuous Strongly Progressive Processes -/

section L2Progressive

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H]

/-- An $H$-valued stochastic process $y : \mathbb{R}_{\ge 0} \to \Omega \to H$ is **$L^2$-regular
strongly progressive on $[0, T]$** relative to $(\mathcal{F}, P)$ if it is strongly progressive on
$[0, T]$, belongs to $L^2(P; H)$ at every $t \le T$, and is continuous in $L^2(\Omega, H)$ on
$[0, T]$. -/
def IsL2ProgressiveOn (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (y : ℝ≥0 → Ω → H) : Prop :=
  IsStronglyProgressiveOn ℱ T y ∧ (∀ t ≤ T, MemLp (y t) 2 P) ∧
    ∀ ε > 0, ∃ δ > 0, ∀ s ≤ T, ∀ t ≤ T, |(s : ℝ) - (t : ℝ)| < δ →
      ∫ ω, ‖y s ω - y t ω‖ ^ 2 ∂P < ε

/-- Definitional expansion of `IsL2ProgressiveOn`. -/
theorem isL2ProgressiveOn_def (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (y : ℝ≥0 → Ω → H) :
    IsL2ProgressiveOn ℱ P T y = (IsStronglyProgressiveOn ℱ T y ∧ (∀ t ≤ T, MemLp (y t) 2 P) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ s ≤ T, ∀ t ≤ T, |(s : ℝ) - (t : ℝ)| < δ →
        ∫ ω, ‖y s ω - y t ω‖ ^ 2 ∂P < ε) := rfl

/-- Characterization of `IsL2ProgressiveOn`. -/
@[simp, grind =]
theorem isL2ProgressiveOn_iff {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {y : ℝ≥0 → Ω → H} :
    IsL2ProgressiveOn ℱ P T y ↔ IsStronglyProgressiveOn ℱ T y ∧ (∀ t ≤ T, MemLp (y t) 2 P) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ s ≤ T, ∀ t ≤ T, |(s : ℝ) - (t : ℝ)| < δ →
        ∫ ω, ‖y s ω - y t ω‖ ^ 2 ∂P < ε := Iff.rfl

/-- A time-independent $\mathcal{F}_0$-measurable $L^2(P; H)$ initial condition defines an
`IsL2ProgressiveOn` process on $[0, T]$. -/
theorem isL2ProgressiveOn_const {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (T : ℝ≥0)
    {y₀ : Ω → H} (hy₀_meas : StronglyMeasurable[ℱ 0] y₀) (hy₀_mem : MemLp y₀ 2 P) :
    IsL2ProgressiveOn ℱ P T (fun _ ↦ y₀) :=
  ⟨fun t _ ↦ (hy₀_meas.mono (ℱ.mono zero_le)).comp_measurable
      (@measurable_snd (Iic t) Ω _ (ℱ t)),
    fun _ _ ↦ hy₀_mem, fun ε hε ↦ ⟨1, zero_lt_one, fun _ _ _ _ _ ↦ by simpa using hε⟩⟩

/-- Pointwise addition preserves `IsL2ProgressiveOn`. -/
theorem IsL2ProgressiveOn.add {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {x y : ℝ≥0 → Ω → H} (hx : IsL2ProgressiveOn ℱ P T x) (hy : IsL2ProgressiveOn ℱ P T y) :
    IsL2ProgressiveOn ℱ P T (fun t ω ↦ x t ω + y t ω) := by
  refine ⟨hx.1.add hy.1, fun t ht ↦ (hx.2.1 t ht).add (hy.2.1 t ht), fun ε hε ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, h1⟩ := hx.2.2 (ε / 4) (by positivity)
  obtain ⟨δ₂, hδ₂, h2⟩ := hy.2.2 (ε / 4) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs t ht hst ↦ ?_⟩
  have h1' := h1 s hs t ht (hst.trans_le (min_le_left _ _))
  have h2' := h2 s hs t ht (hst.trans_le (min_le_right _ _))
  have hi1 : Integrable (fun ω ↦ ‖x s ω - x t ω‖ ^ 2) P :=
    ((hx.2.1 s hs).sub (hx.2.1 t ht)).norm.integrable_sq
  have hi2 : Integrable (fun ω ↦ ‖y s ω - y t ω‖ ^ 2) P :=
    ((hy.2.1 s hs).sub (hy.2.1 t ht)).norm.integrable_sq
  have hi0 : Integrable (fun ω ↦ ‖(x s ω + y s ω) - (x t ω + y t ω)‖ ^ 2) P :=
    (((hx.2.1 s hs).add (hy.2.1 s hs)).sub ((hx.2.1 t ht).add (hy.2.1 t ht))).norm.integrable_sq
  have hle : ∫ ω, ‖(x s ω + y s ω) - (x t ω + y t ω)‖ ^ 2 ∂P ≤
      2 * (∫ ω, ‖x s ω - x t ω‖ ^ 2 ∂P) + 2 * (∫ ω, ‖y s ω - y t ω‖ ^ 2 ∂P) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hi1.const_mul 2) (hi2.const_mul 2)]
    refine integral_mono hi0 ((hi1.const_mul 2).fun_add (hi2.const_mul 2)) fun ω ↦ ?_
    have htri : ‖(x s ω + y s ω) - (x t ω + y t ω)‖ ≤ ‖x s ω - x t ω‖ + ‖y s ω - y t ω‖ := by
      simpa [add_sub_add_comm] using norm_add_le (x s ω - x t ω) (y s ω - y t ω)
    nlinarith [sq_nonneg (‖x s ω - x t ω‖ - ‖y s ω - y t ω‖),
      norm_nonneg ((x s ω + y s ω) - (x t ω + y t ω))]
  linarith

/-- Continuity on $[0, T]$ of the expected squared norm $t \mapsto \int_\Omega \|y(t, \omega)\|^2\,
\mathrm{d}P(\omega)$ for any `IsL2ProgressiveOn` process. -/
theorem IsL2ProgressiveOn.continuousOn_integral_norm_sq {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {T : ℝ≥0} {y : ℝ≥0 → Ω → H} (hy : IsL2ProgressiveOn ℱ P T y) :
    ContinuousOn (fun t : ℝ ↦ ∫ ω, ‖y t.toNNReal ω‖ ^ 2 ∂P) (Icc 0 T) := by
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  let M₀ : ℝ := ∫ ω, ‖y t₀.toNNReal ω‖ ^ 2 ∂P
  have hM₀_nn : 0 ≤ M₀ := integral_nonneg fun _ ↦ sq_nonneg _
  let b : ℝ := Real.sqrt M₀
  let η : ℝ := min 1 ((ε / (2 * (b + 1))) ^ 2)
  have hη_pos : 0 < η := lt_min zero_lt_one (by positivity)
  obtain ⟨δ, hδ, hd⟩ := hy.2.2 η hη_pos
  refine ⟨δ, hδ, fun t ht htt₀ ↦ ?_⟩
  have ht_le : t.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr ht.2
  have ht₀_le : t₀.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr ht₀.2
  have hcoe_eq : |(t.toNNReal : ℝ) - (t₀.toNNReal : ℝ)| < δ := by
    rwa [Real.coe_toNNReal t ht.1, Real.coe_toNNReal t₀ ht₀.1]
  have hdiff_lt := hd t.toNNReal ht_le t₀.toNNReal ht₀_le hcoe_eq
  let d : ℝ := Real.sqrt (∫ ω, ‖y t.toNNReal ω - y t₀.toNNReal ω‖ ^ 2 ∂P)
  have hd_sq : d ^ 2 = ∫ ω, ‖y t.toNNReal ω - y t₀.toNNReal ω‖ ^ 2 ∂P :=
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hd_lt1 : d < 1 := by
    have h1 : d ^ 2 < 1 ^ 2 := by rw [hd_sq, one_pow]; exact hdiff_lt.trans_le (min_le_left _ _)
    nlinarith [Real.sqrt_nonneg (∫ ω, ‖y t.toNNReal ω - y t₀.toNNReal ω‖ ^ 2 ∂P)]
  have hd_lt2 : d < ε / (2 * (b + 1)) := by
    have h2 : d ^ 2 < (ε / (2 * (b + 1))) ^ 2 := by
      rw [hd_sq]; exact hdiff_lt.trans_le (min_le_right _ _)
    nlinarith [Real.sqrt_nonneg (∫ ω, ‖y t.toNNReal ω - y t₀.toNNReal ω‖ ^ 2 ∂P),
      div_pos hε (by positivity : (0 : ℝ) < 2 * (b + 1))]
  have hprod : d * (2 * (b + 1)) < ε := by
    have hmul := mul_lt_mul_of_pos_right hd_lt2 (by positivity : (0 : ℝ) < 2 * (b + 1))
    rwa [div_mul_cancel₀ _ (by positivity : (2 * (b + 1)) ≠ 0)] at hmul
  rw [Real.dist_eq]
  have hsq_bound :=
    integral_sq_sub_integral_sq_le (hy.2.1 t.toNNReal ht_le) (hy.2.1 t₀.toNNReal ht₀_le)
  change |∫ ω, ‖y t.toNNReal ω‖ ^ 2 ∂P - M₀| ≤ d * (d + 2 * b) at hsq_bound
  have hd_nn : 0 ≤ d := Real.sqrt_nonneg _
  nlinarith

/-- Every `IsL2ProgressiveOn` process has uniformly bounded second moment on $[0, T]$. -/
theorem IsL2ProgressiveOn.exists_bounded_integral_norm_sq {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {T : ℝ≥0} {y : ℝ≥0 → Ω → H} (hy : IsL2ProgressiveOn ℱ P T y) :
    ∃ M ≥ 0, ∀ t ≤ T, ∫ ω, ‖y t ω‖ ^ 2 ∂P ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hy.continuousOn_integral_norm_sq
  refine ⟨max M 0, le_max_right M 0, fun t ht ↦ ?_⟩
  have hmem : (t : ℝ) ∈ Icc (0 : ℝ) T := ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
  have hval := hM (t : ℝ) hmem
  rw [Real.toNNReal_coe, Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hval
  exact hval.trans (le_max_left M 0)

/-- Every `HasContinuousSupMoment ℱ P T 2` process satisfies `IsL2ProgressiveOn ℱ P T`. -/
theorem HasContinuousSupMoment.isL2ProgressiveOn {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {T : ℝ≥0} {y : ℝ≥0 → Ω → H} (hy : HasContinuousSupMoment ℱ P T 2 y) :
    IsL2ProgressiveOn ℱ P T y := by
  refine ⟨hy.isStronglyProgressiveOn, fun t ht ↦ hy.memLp_eval ht, fun ε hε ↦ ?_⟩
  let U : Ω → ℝ := fun ω ↦ sSup ((fun s : ℝ≥0 ↦ ‖y s ω‖) '' Iic T)
  have hU_int : Integrable (fun ω ↦ 4 * U ω ^ 2) P := by
    refine (((memLp_two_iff_integrable_sq_norm hy.2.2.aestronglyMeasurable).mp
      hy.2.2).const_mul 4).congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (Real.sSup_nonneg (s := (fun s : ℝ≥0 ↦ ‖y s ω‖) '' Iic T)
      (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _))]
  have hcont_t : ∀ t₀ : Icc (0 : ℝ) T,
      ContinuousAt (fun t : Icc (0 : ℝ) T ↦
        ∫ ω, ‖y t.1.toNNReal ω - y t₀.1.toNNReal ω‖ ^ 2 ∂P) t₀ := fun t₀ ↦ by
    refine continuousAt_of_dominated
      (F := fun (t : Icc (0 : ℝ) T) (ω : Ω) ↦ ‖y t.1.toNNReal ω - y t₀.1.toNNReal ω‖ ^ 2)
      (bound := fun ω ↦ 4 * U ω ^ 2)
      (Eventually.of_forall fun t ↦
        (((hy.memLp_eval (Real.toNNReal_le_iff_le_coe.mpr t.2.2)).sub
          (hy.memLp_eval (Real.toNNReal_le_iff_le_coe.mpr t₀.2.2))).norm).aestronglyMeasurable.pow
          2)
      (Eventually.of_forall fun t ↦ Eventually.of_forall fun ω ↦ ?_) hU_int
      (Eventually.of_forall fun ω ↦ ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hcomp : IsCompact (Iic T) := by rw [← Icc_bot]; exact isCompact_Icc
      have hbdd := (hcomp.image_of_continuousOn
        (continuous_norm.comp_continuousOn (hy.2.1 ω))).bddAbove
      have h1 : ‖y t.1.toNNReal ω‖ ≤ U ω :=
        le_csSup hbdd (mem_image_of_mem _ (Real.toNNReal_le_iff_le_coe.mpr t.2.2))
      have h2 : ‖y t₀.1.toNNReal ω‖ ≤ U ω :=
        le_csSup hbdd (mem_image_of_mem _ (Real.toNNReal_le_iff_le_coe.mpr t₀.2.2))
      have htri : ‖y t.1.toNNReal ω - y t₀.1.toNNReal ω‖ ≤ 2 * U ω := by
        linarith [norm_sub_le (y t.1.toNNReal ω) (y t₀.1.toNNReal ω)]
      nlinarith [norm_nonneg (y t.1.toNNReal ω - y t₀.1.toNNReal ω),
        Real.sSup_nonneg (s := (fun s : ℝ≥0 ↦ ‖y s ω‖) '' Iic T)
          (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)]
    · have hmaps : MapsTo Real.toNNReal (Icc (0 : ℝ) T) (Iic T) :=
        fun s hs ↦ Real.toNNReal_le_iff_le_coe.mpr hs.2
      exact (((((hy.2.1 ω).comp continuous_real_toNNReal.continuousOn hmaps).sub
        continuousOn_const).norm.pow 2).domRestrict).continuousAt
  have huc : UniformContinuousOn (fun p : ℝ × ℝ ↦
      ∫ ω, ‖y p.1.toNNReal ω - y p.2.toNNReal ω‖ ^ 2 ∂P) (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) T) := by
    refine (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous ?_
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
    rintro ⟨⟨t₁, t₂⟩, ht⟩
    have h1 := hcont_t ⟨t₁, ht.1⟩
    have h2 := hcont_t ⟨t₂, ht.2⟩
    rw [Metric.continuousAt_iff] at h1 h2 ⊢
    intro η hη
    let b0 : ℝ := Real.sqrt (∫ ω, ‖y t₁.toNNReal ω - y t₂.toNNReal ω‖ ^ 2 ∂P)
    have hb0_nn : 0 ≤ b0 := Real.sqrt_nonneg _
    let r : ℝ := min 1 (η / (2 * (2 * b0 + 3)))
    have hr_pos : 0 < r := lt_min zero_lt_one (by positivity)
    obtain ⟨δ₁, hδ₁, hd₁⟩ := h1 (r ^ 2) (by positivity)
    obtain ⟨δ₂, hδ₂, hd₂⟩ := h2 (r ^ 2) (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ⟨⟨s₁, s₂⟩, hs⟩ hdist ↦ ?_⟩
    have hd12 : max (dist s₁ t₁) (dist s₂ t₂) < min δ₁ δ₂ := hdist
    rw [max_lt_iff] at hd12
    have he1 := hd₁ (x := ⟨s₁, hs.1⟩) (hd12.1.trans_le (min_le_left _ _))
    have he2 := hd₂ (x := ⟨s₂, hs.2⟩) (hd12.2.trans_le (min_le_right _ _))
    simp only [Real.dist_eq, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, integral_zero, sub_zero] at he1 he2
    have h_s1 := hy.memLp_eval (Real.toNNReal_le_iff_le_coe.mpr hs.1.2)
    have h_t1 := hy.memLp_eval (Real.toNNReal_le_iff_le_coe.mpr ht.1.2)
    have h_s2 := hy.memLp_eval (Real.toNNReal_le_iff_le_coe.mpr hs.2.2)
    have h_t2 := hy.memLp_eval (Real.toNNReal_le_iff_le_coe.mpr ht.2.2)
    let S₁ : Lp H 2 P := h_s1.toLp (y s₁.toNNReal)
    let T₁ : Lp H 2 P := h_t1.toLp (y t₁.toNNReal)
    let S₂ : Lp H 2 P := h_s2.toLp (y s₂.toNNReal)
    let T₂ : Lp H 2 P := h_t2.toLp (y t₂.toNNReal)
    have hS1T1_sq : ‖S₁ - T₁‖ ^ 2 = ∫ ω, ‖y s₁.toNNReal ω - y t₁.toNNReal ω‖ ^ 2 ∂P := by
      dsimp only [S₁, T₁]; rw [← MemLp.toLp_sub, norm_toLp_sq_eq_integral]; rfl
    have hS2T2_sq : ‖S₂ - T₂‖ ^ 2 = ∫ ω, ‖y s₂.toNNReal ω - y t₂.toNNReal ω‖ ^ 2 ∂P := by
      dsimp only [S₂, T₂]; rw [← MemLp.toLp_sub, norm_toLp_sq_eq_integral]; rfl
    have hS1S2_sq : ‖S₁ - S₂‖ ^ 2 = ∫ ω, ‖y s₁.toNNReal ω - y s₂.toNNReal ω‖ ^ 2 ∂P := by
      dsimp only [S₁, S₂]; rw [← MemLp.toLp_sub, norm_toLp_sq_eq_integral]; rfl
    have hT1T2_sq : ‖T₁ - T₂‖ ^ 2 = ∫ ω, ‖y t₁.toNNReal ω - y t₂.toNNReal ω‖ ^ 2 ∂P := by
      dsimp only [T₁, T₂]; rw [← MemLp.toLp_sub, norm_toLp_sq_eq_integral]; rfl
    have hT1T2_eq : ‖T₁ - T₂‖ = b0 := by
      dsimp only [b0]; rw [← hT1T2_sq, Real.sqrt_sq (norm_nonneg _)]
    have hS1T1_lt : ‖S₁ - T₁‖ < r := by
      have hsq : ‖S₁ - T₁‖ ^ 2 < r ^ 2 := by
        rw [hS1T1_sq]; exact (abs_lt.mp he1).2
      nlinarith [norm_nonneg (S₁ - T₁)]
    have hS2T2_lt : ‖S₂ - T₂‖ < r := by
      have hsq : ‖S₂ - T₂‖ ^ 2 < r ^ 2 := by
        rw [hS2T2_sq]; exact (abs_lt.mp he2).2
      nlinarith [norm_nonneg (S₂ - T₂)]
    have hnorm_diff : |‖S₁ - S₂‖ - ‖T₁ - T₂‖| ≤ ‖S₁ - T₁‖ + ‖S₂ - T₂‖ := by
      have h1 : ‖S₁ - S₂‖ ≤ ‖S₁ - T₁‖ + ‖T₁ - T₂‖ + ‖S₂ - T₂‖ := by
        calc ‖S₁ - S₂‖ = ‖(S₁ - T₁) + (T₁ - T₂) + (T₂ - S₂)‖ := by congr 1; abel
          _ ≤ ‖(S₁ - T₁) + (T₁ - T₂)‖ + ‖T₂ - S₂‖ := norm_add_le _ _
          _ ≤ ‖S₁ - T₁‖ + ‖T₁ - T₂‖ + ‖T₂ - S₂‖ := by linarith [norm_add_le (S₁ - T₁) (T₁ - T₂)]
          _ = ‖S₁ - T₁‖ + ‖T₁ - T₂‖ + ‖S₂ - T₂‖ := by rw [norm_sub_rev T₂ S₂]
      have h2 : ‖T₁ - T₂‖ ≤ ‖S₁ - T₁‖ + ‖S₁ - S₂‖ + ‖S₂ - T₂‖ := by
        calc ‖T₁ - T₂‖ = ‖(T₁ - S₁) + (S₁ - S₂) + (S₂ - T₂)‖ := by congr 1; abel
          _ ≤ ‖(T₁ - S₁) + (S₁ - S₂)‖ + ‖S₂ - T₂‖ := norm_add_le _ _
          _ ≤ ‖T₁ - S₁‖ + ‖S₁ - S₂‖ + ‖S₂ - T₂‖ := by linarith [norm_add_le (T₁ - S₁) (S₁ - S₂)]
          _ = ‖S₁ - T₁‖ + ‖S₁ - S₂‖ + ‖S₂ - T₂‖ := by rw [norm_sub_rev T₁ S₁]
      rw [abs_le]; constructor <;> linarith
    have hsum_le : ‖S₁ - S₂‖ + ‖T₁ - T₂‖ ≤ 2 * b0 + 2 := by
      have h1 : ‖S₁ - S₂‖ ≤ ‖S₁ - T₁‖ + ‖T₁ - T₂‖ + ‖S₂ - T₂‖ := by
        calc ‖S₁ - S₂‖ = ‖(S₁ - T₁) + (T₁ - T₂) + (T₂ - S₂)‖ := by congr 1; abel
          _ ≤ ‖(S₁ - T₁) + (T₁ - T₂)‖ + ‖T₂ - S₂‖ := norm_add_le _ _
          _ ≤ ‖S₁ - T₁‖ + ‖T₁ - T₂‖ + ‖T₂ - S₂‖ := by linarith [norm_add_le (S₁ - T₁) (T₁ - T₂)]
          _ = ‖S₁ - T₁‖ + ‖T₁ - T₂‖ + ‖S₂ - T₂‖ := by rw [norm_sub_rev T₂ S₂]
      linarith [min_le_left (1 : ℝ) (η / (2 * (2 * b0 + 3)))]
    dsimp only [domRestrict_apply]
    rw [Real.dist_eq, ← hS1S2_sq, ← hT1T2_sq,
      show ‖S₁ - S₂‖ ^ 2 - ‖T₁ - T₂‖ ^ 2 = (‖S₁ - S₂‖ - ‖T₁ - T₂‖) * (‖S₁ - S₂‖ + ‖T₁ - T₂‖) by
        ring,
      abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have hprod1 : |‖S₁ - S₂‖ - ‖T₁ - T₂‖| * (‖S₁ - S₂‖ + ‖T₁ - T₂‖) ≤
        (2 * r) * (2 * b0 + 2) :=
      mul_le_mul (hnorm_diff.trans (by linarith)) hsum_le
        (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
    have hprod2 : (2 * r) * (2 * b0 + 2) < η := by
      have hr2 : r ≤ η / (2 * (2 * b0 + 3)) := min_le_right _ _
      have hm := mul_le_mul_of_nonneg_left hr2 (by positivity : (0 : ℝ) ≤ 2 * (2 * b0 + 3))
      rw [mul_div_cancel₀ _ (by positivity : (2 * (2 * b0 + 3)) ≠ 0)] at hm
      nlinarith
    linarith
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hd⟩ := huc ε hε
  refine ⟨δ, hδ, fun s hs t ht hst ↦ ?_⟩
  have h1 := hd ((s : ℝ), (t : ℝ)) ⟨⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs⟩,
    ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩⟩ ((t : ℝ), (t : ℝ))
    ⟨⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩, ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩⟩
    (by rw [Prod.dist_eq, max_lt_iff]; exact ⟨hst, by simp [hδ]⟩)
  have hnn : 0 ≤ ∫ ω, ‖y s ω - y t ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  simpa [Real.dist_eq, abs_of_nonneg hnn] using h1

/-- Existence of an `IsL2ProgressiveOn` modification for any adapted $L^2$-continuous process. -/
theorem exists_isStronglyProgressiveOn_ae_eq_of_l2Continuous [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] (T : ℝ≥0)
    {X : ℝ≥0 → Ω → H} (hX_adapt : ∀ t ≤ T, StronglyMeasurable[ℱ t] (X t))
    (hX_mem : ∀ t ≤ T, MemLp (X t) 2 P)
    (hX_cont : ∀ ε > 0, ∃ δ > 0, ∀ s ≤ T, ∀ t ≤ T, |(s : ℝ) - (t : ℝ)| < δ →
      ∫ ω, ‖X s ω - X t ω‖ ^ 2 ∂P < ε) :
    ∃ X' : ℝ≥0 → Ω → H, IsL2ProgressiveOn ℱ P T X' ∧ ∀ t ≤ T, X' t =ᵐ[P] X t := by
  rcases eq_or_ne T 0 with rfl | hT0
  · refine ⟨fun _ ↦ X 0, isL2ProgressiveOn_const 0 (hX_adapt 0 le_rfl) (hX_mem 0 le_rfl), ?_⟩
    intro t ht; have ht0 : t = 0 := le_antisymm ht zero_le; subst ht0; exact EventuallyEq.rfl
  · have hT_pos : (0 : ℝ) < T := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT0)
    let gIdx (m : ℕ) (t : ℝ≥0) : ℕ :=
      min (2 ^ m) (Nat.floor (((t : ℝ) / (T : ℝ)) * (2 ^ m : ℝ)))
    let gPt (m k : ℕ) : ℝ≥0 := ((k : ℝ≥0) / (2 ^ m : ℝ≥0)) * T
    let Xm (m : ℕ) (t : ℝ≥0) (ω : Ω) : H := X (gPt m (gIdx m t)) ω
    have hgPt_le (m : ℕ) {t : ℝ≥0} (_ : t ≤ T) : gPt m (gIdx m t) ≤ t := by
      rw [← NNReal.coe_le_coe]; dsimp only [gPt, gIdx]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      rcases le_total (2 ^ m) (Nat.floor (((t : ℝ) / (T : ℝ)) * (2 : ℝ) ^ m)) with hge | hle
      · rw [min_eq_left hge]; push_cast; rw [div_self h2pos.ne', one_mul]
        have hle_fl := Nat.floor_le (by positivity : 0 ≤ ((t : ℝ) / (T : ℝ)) * (2 : ℝ) ^ m)
        have hge' : (2 : ℝ) ^ m ≤ ((t : ℝ) / (T : ℝ)) * (2 : ℝ) ^ m := by
          exact_mod_cast (Nat.cast_le.mpr hge).trans hle_fl
        have hm := mul_le_mul_of_nonneg_right hge' (div_nonneg hT_pos.le h2pos.le)
        calc (T : ℝ) = (2 : ℝ) ^ m * ((T : ℝ) / (2 : ℝ) ^ m) := by field_simp [h2pos.ne']
          _ ≤ ((t : ℝ) / (T : ℝ)) * (2 : ℝ) ^ m * ((T : ℝ) / (2 : ℝ) ^ m) := hm
          _ = (t : ℝ) := by field_simp [h2pos.ne', hT_pos.ne']
      · rw [min_eq_right hle]; push_cast; rw [div_mul_eq_mul_div, div_le_iff₀ h2pos]
        have hfl := Nat.floor_le (by positivity : 0 ≤ ((t : ℝ) / (T : ℝ)) * (2 : ℝ) ^ m)
        have hm := mul_le_mul_of_nonneg_right hfl hT_pos.le
        conv_rhs at hm => rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hT_pos.ne']
        exact hm
    have hgPt_sub (m : ℕ) {t : ℝ≥0} (ht : t ≤ T) :
        (t : ℝ) - (gPt m (gIdx m t) : ℝ) ≤ (T : ℝ) / (2 : ℝ) ^ m := by
      dsimp only [gPt, gIdx]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      rcases le_total (2 ^ m) (Nat.floor (((t : ℝ) / (T : ℝ)) * (2 : ℝ) ^ m)) with hge | hle
      · rw [min_eq_left hge]; push_cast; rw [div_self h2pos.ne', one_mul]
        linarith [NNReal.coe_le_coe.mpr ht, show (0 : ℝ) ≤ (T : ℝ) / (2 : ℝ) ^ m by positivity]
      · rw [min_eq_right hle]; push_cast; rw [div_mul_eq_mul_div]
        have hfl := Nat.lt_floor_add_one (((t : ℝ) / (T : ℝ)) * (2 : ℝ) ^ m)
        have hm : (t : ℝ) * (2 : ℝ) ^ m <
            ((Nat.floor (((t : ℝ) / (T : ℝ)) * (2 : ℝ) ^ m) : ℝ) + 1) * (T : ℝ) := by
          calc (t : ℝ) * (2 : ℝ) ^ m
              = ((t : ℝ) / (T : ℝ)) * (2 : ℝ) ^ m * (T : ℝ) := by field_simp [hT_pos.ne']
            _ < ((Nat.floor (((t : ℝ) / (T : ℝ)) * (2 : ℝ) ^ m) : ℝ) + 1) * (T : ℝ) :=
              mul_lt_mul_of_pos_right hfl hT_pos
        have hd := (div_lt_div_iff_of_pos_right h2pos).mpr hm
        rw [mul_div_cancel_right₀ _ h2pos.ne', add_mul, one_mul, add_div] at hd
        linarith
    have hXm_prog (m : ℕ) : IsStronglyProgressiveOn ℱ T (Xm m) := by
      intro t ht
      let mP : MeasurableSpace (Iic t × Ω) := Subtype.instMeasurableSpace.prod (ℱ t)
      have hfst_m : @Measurable (Iic t × Ω) (Iic t) mP Subtype.instMeasurableSpace Prod.fst :=
        @measurable_fst (Iic t) Ω Subtype.instMeasurableSpace (ℱ t)
      have hcoe_m : @Measurable (Iic t × Ω) ℝ mP _ (fun p ↦ (p.1 : ℝ)) :=
        NNReal.continuous_coe.measurable.comp (measurable_subtype_coe.comp hfst_m)
      have hidx_meas : @Measurable (Iic t × Ω) ℕ mP _ (fun p ↦ gIdx m p.1) :=
        Measurable.min measurable_const
          (Nat.floor_mono.measurable.comp ((hcoe_m.div_const (T : ℝ)).mul_const ((2 : ℝ) ^ m)))
      have heq : (fun p : Iic t × Ω ↦ Xm m p.1 p.2) =
          fun p ↦ ∑ k ∈ Finset.range (2 ^ m + 1),
            {q : Iic t × Ω | gIdx m q.1 = k}.indicator (fun q ↦ X (gPt m k) q.2) p := by
        ext p
        rw [Finset.sum_eq_single (gIdx m p.1)
          (fun k _ hk ↦ indicator_of_notMem (fun h ↦ hk (mem_ofPred_eq.mp h).symm) _)
          (fun h ↦ (h (Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _)))).elim),
          indicator_of_mem rfl]
      rw [heq]
      refine Finset.stronglyMeasurable_fun_sum (Finset.range (2 ^ m + 1)) fun k _ ↦ ?_
      by_cases hex : ∃ s : Iic t, gIdx m s = k
      · obtain ⟨s, rfl⟩ := hex
        have hs_le : gPt m (gIdx m s) ≤ t := (hgPt_le m (s.2.trans ht)).trans s.2
        exact ((hX_adapt _ (hs_le.trans ht)).mono (ℱ.mono hs_le) |>.comp_measurable
          (@measurable_snd (Iic t) Ω _ (ℱ t))).indicator (hidx_meas (measurableSet_singleton _))
      · have hemp : {q : Iic t × Ω | gIdx m q.1 = k} = ∅ := by
          ext q; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
          exact fun hq ↦ hex ⟨q.1, hq⟩
        rw [hemp, indicator_empty]; exact stronglyMeasurable_zero
    have hex_N (j : ℕ) : ∃ m : ℕ, ∀ t ≤ T,
        ∫ ω, ‖Xm m t ω - X t ω‖ ^ 2 ∂P ≤ (1 / 4 : ℝ) ^ (j + 2) := by
      obtain ⟨δ, hδ, hd⟩ := hX_cont ((1 / 4 : ℝ) ^ (j + 2)) (by positivity)
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hδ hT_pos) (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨m, fun t ht ↦ (hd _ ((hgPt_le m ht).trans ht) t ht ?_).le⟩
      rw [abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr (hgPt_le m ht))), neg_sub]
      have hdiv : (T : ℝ) / (2 : ℝ) ^ m < δ := by
        rw [one_div, inv_pow] at hm
        rw [div_eq_mul_inv]; linarith [(lt_div_iff₀ hT_pos).mp hm]
      exact (hgPt_sub m ht).trans_lt hdiv
    choose N hN using hex_N
    let Y : ℕ → ℝ≥0 → Ω → H := fun j ↦ Xm (N j)
    have hY_mem (j : ℕ) (t : ℝ≥0) (ht : t ≤ T) : MemLp (Y j t) 2 P :=
      hX_mem _ ((hgPt_le (N j) ht).trans ht)
    have hY_step (j : ℕ) (t : ℝ≥0) (ht : t ≤ T) :
        ∫ ω, ‖Y (j + 1) t ω - Y j t ω‖ ^ 2 ∂P ≤ (1 / 4 : ℝ) ^ j := by
      have htri := integral_norm_sub_sq_tri_le (hY_mem (j + 1) t ht) (hX_mem t ht) (hY_mem j t ht)
      have hsym : ∫ ω, ‖X t ω - Y j t ω‖ ^ 2 ∂P = ∫ ω, ‖Y j t ω - X t ω‖ ^ 2 ∂P :=
        integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp only; rw [norm_sub_rev])
      rw [hsym] at htri
      have h1 := hN (j + 1) t ht
      have h2 := hN j t ht
      have hpow1 : (1 / 4 : ℝ) ^ (j + 1 + 2) ≤ (1 / 4 : ℝ) ^ (j + 2) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hpow2 : 4 * (1 / 4 : ℝ) ^ (j + 2) ≤ (1 / 4 : ℝ) ^ j := by
        rw [pow_succ, pow_succ]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) j]
      linarith
    obtain ⟨hmem_lim, hbound_lim, _⟩ := limProcess_tendsto_L2 hY_mem hY_step
    have hae_eq (t : ℝ≥0) (ht : t ≤ T) : limProcess Y t =ᵐ[P] X t := by
      have h0 : ∫ ω, ‖limProcess Y t ω - X t ω‖ ^ 2 ∂P = 0 := by
        refine le_antisymm (ge_of_tendsto (x := atTop) (f := fun j ↦
            2 * (4 * (1 / 4 : ℝ) ^ j) + 2 * (1 / 4 : ℝ) ^ (j + 2)) ?_
            (Eventually.of_forall fun j ↦ ?_))
          (integral_nonneg fun _ ↦ sq_nonneg _)
        · simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
            (by norm_num : (1 / 4 : ℝ) < 1)).const_mul 4 |>.const_mul 2).add
            (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
              (by norm_num : (1 / 4 : ℝ) < 1)).comp (tendsto_add_atTop_nat 2)).const_mul 2)
        · have htri := integral_norm_sub_sq_tri_le (hmem_lim t ht) (hY_mem j t ht) (hX_mem t ht)
          have hsym : ∫ ω, ‖limProcess Y t ω - Y j t ω‖ ^ 2 ∂P =
              ∫ ω, ‖Y j t ω - limProcess Y t ω‖ ^ 2 ∂P :=
            integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp only; rw [norm_sub_rev])
          rw [hsym] at htri
          linarith [hbound_lim t ht j, hN j t ht]
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
        ((hmem_lim t ht).sub (hX_mem t ht)).norm.integrable_sq).mp h0] with ω hω
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hω))
    refine ⟨limProcess Y, ⟨limProcess_isStronglyProgressiveOn fun j ↦ hXm_prog (N j),
      hmem_lim, fun ε hε ↦ ?_⟩, hae_eq⟩
    obtain ⟨δ, hδ, hd⟩ := hX_cont ε hε
    refine ⟨δ, hδ, fun s hs t ht hst ↦ ?_⟩
    have hcongr : ∫ ω, ‖limProcess Y s ω - limProcess Y t ω‖ ^ 2 ∂P =
        ∫ ω, ‖X s ω - X t ω‖ ^ 2 ∂P :=
      integral_congr_ae ((hae_eq s hs).mp ((hae_eq t ht).mono fun ω hωt hωs ↦ by
        dsimp only; rw [hωs, hωt]))
    rw [hcongr]; exact hd s hs t ht hst

end L2Progressive

/-! ### Fractional Volterra Kernel Bounds and Operators -/

section VolterraOperators

/-- Volterra $L^2$ kernel constant $k_1(\alpha, T) = \frac{T^{2\alpha - 1}}{\Gamma(\alpha)^2
(2\alpha - 1)}$ appearing in Eqs. (3.10)–(3.12). -/
noncomputable def volterraKernelConst (α T : ℝ) : ℝ :=
  T ^ (2 * α - 1) / (Real.Gamma α ^ 2 * (2 * α - 1))

/-- Definitional expansion of `volterraKernelConst`. -/
theorem volterraKernelConst_def (α T : ℝ) :
    volterraKernelConst α T = T ^ (2 * α - 1) / (Real.Gamma α ^ 2 * (2 * α - 1)) := rfl

/-- Nonnegativity of `volterraKernelConst α T` for $\alpha > 1 / 2$ and $T \ge 0$. -/
theorem volterraKernelConst_nonneg {α T : ℝ} (hα : 1 / 2 < α) (hT : 0 ≤ T) :
    0 ≤ volterraKernelConst α T := by
  rw [volterraKernelConst_def]
  have h2α : 0 < 2 * α - 1 := by linarith
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (by linarith)
  exact div_nonneg (Real.rpow_nonneg hT _) (by positivity)

/-- Integrability and upper bound for the squared singular Volterra kernel
$(t - s)^{2\alpha - 2}$. -/
theorem integral_sub_rpow_two_mul_le {α T t : ℝ} (hα : 1 / 2 < α) (ht : t ∈ Icc 0 T) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ (2 * α - 2)) (Ioo 0 t) ∧
      (∫ s in Ioo 0 t, (t - s) ^ (2 * α - 2)) = t ^ (2 * α - 1) / (2 * α - 1) ∧
      (∫ s in Ioo 0 t, (t - s) ^ (2 * α - 2)) ≤ T ^ (2 * α - 1) / (2 * α - 1) := by
  have h2α : 0 < 2 * α - 1 := by linarith
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simp [Real.zero_rpow h2α.ne', div_nonneg (Real.rpow_nonneg ht.2 _) h2α.le]
  · have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (2 * α - 2)) volume 0 t :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h1 : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (2 * α - 2)) volume 0 t := by
      simpa [sub_self] using (h0.comp_sub_left t).symm
    have hint : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (2 * α - 2)) (Ioo 0 t) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht_pos.le).mp h1
    have heval : (∫ s in Ioo 0 t, (t - s) ^ (2 * α - 2)) = t ^ (2 * α - 1) / (2 * α - 1) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht_pos.le,
        intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (2 * α - 2)) t, sub_self,
        integral_rpow (Or.inl (by linarith)), show 2 * α - 2 + 1 = 2 * α - 1 by ring,
        Real.zero_rpow h2α.ne', sub_zero, sub_zero]
    refine ⟨hint, heval, heval ▸ div_le_div_of_nonneg_right
      (Real.rpow_le_rpow ht_pos.le ht.2 h2α.le) h2α.le⟩

/-- Cauchy–Schwarz $L^2$ norm bound for the Riemann–Liouville fractional integral. -/
theorem norm_riemannLiouvilleIntegral_sq_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α T t : ℝ} {g : ℝ → E} (hα : 1 / 2 < α) (ht : t ∈ Icc 0 T)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo 0 t)))
    (hg_sq : IntegrableOn (fun s ↦ ‖g s‖ ^ 2) (Ioo 0 t)) :
    RiemannLiouvilleIntegrable α 0 g t ∧
      ‖riemannLiouvilleIntegral α 0 g t‖ ^ 2 ≤
        volterraKernelConst α T * ∫ s in Ioo 0 t, ‖g s‖ ^ 2 := by
  have h2α : 0 < 2 * α - 1 := by linarith
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (by linarith)
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · exact ⟨riemannLiouvilleIntegrable_of_le le_rfl g, by simp⟩
  · obtain ⟨hk_int, hk_val, hk_le⟩ := integral_sub_rpow_two_mul_le hα ht
    let μ : Measure ℝ := volume.restrict (Ioo 0 t)
    have hkern_meas : AEStronglyMeasurable (fun s : ℝ ↦ (t - s) ^ (α - 1)) μ :=
      ContinuousOn.aestronglyMeasurable
        ((continuousOn_const.sub continuousOn_id).rpow_const fun _ hs ↦
          Or.inl (sub_ne_zero.mpr hs.2.ne')) measurableSet_Ioo
    have hprod_bound (s : ℝ) (hs : s ∈ Ioo 0 t) :
        2 * ((t - s) ^ (α - 1) * ‖g s‖) ≤ (t - s) ^ (2 * α - 2) + ‖g s‖ ^ 2 := by
      have hsq := sq_nonneg ((t - s) ^ (α - 1) - ‖g s‖)
      have hpow : ((t - s) ^ (α - 1)) ^ 2 = (t - s) ^ (2 * α - 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (sub_pos.mpr hs.2).le]; congr 1; ring
      nlinarith
    have hprod_int : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (α - 1) * ‖g s‖) (Ioo 0 t) := by
      refine ((hk_int.add hg_sq).const_mul (1 / 2)).mono' (hkern_meas.mul hg_meas.norm)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
      rw [Real.norm_of_nonneg
        (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) (norm_nonneg _))]
      dsimp only [Pi.add_apply]; linarith [hprod_bound s hs]
    have hrl_int : RiemannLiouvilleIntegrable α 0 g t := by
      rw [riemannLiouvilleIntegrable_iff]
      refine (hprod_int.const_mul (Real.Gamma α)⁻¹).mono'
        ((hkern_meas.mul_const (Real.Gamma α)⁻¹).smul hg_meas)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_div,
        abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _), abs_of_pos hG]
      ring_nf; exact le_rfl
    refine ⟨hrl_int, ?_⟩
    let A : ℝ := ∫ s in Ioo 0 t, (t - s) ^ (2 * α - 2)
    let B : ℝ := ∫ s in Ioo 0 t, ‖g s‖ ^ 2
    let I : ℝ := ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * ‖g s‖
    have hA_pos : 0 < A := by
      dsimp only [A]; rw [hk_val]; exact div_pos (Real.rpow_pos_of_pos ht_pos _) h2α
    have hI_nn : 0 ≤ I := setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) (norm_nonneg _)
    have hI2 : I ^ 2 ≤ A * B := by
      have hquad : ∀ r : ℝ, 0 ≤ r ^ 2 * A - 2 * r * I + B := fun r ↦ by
        have hi_sq : IntegrableOn (fun s ↦ (r * (t - s) ^ (α - 1) - ‖g s‖) ^ 2) (Ioo 0 t) := by
          refine IntegrableOn.congr_fun
            (((hk_int.const_mul (r ^ 2)).sub (hprod_int.const_mul (2 * r))).add hg_sq)
            (fun s hs ↦ ?_) measurableSet_Ioo
          have hpow : ((t - s) ^ (α - 1)) ^ 2 = (t - s) ^ (2 * α - 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (sub_pos.mpr hs.2).le]; congr 1; ring
          dsimp only [Pi.add_apply, Pi.sub_apply]; nlinarith
        have hnonneg : 0 ≤ ∫ s in Ioo 0 t, (r * (t - s) ^ (α - 1) - ‖g s‖) ^ 2 :=
          setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
        have hlin : (∫ s in Ioo 0 t, (r * (t - s) ^ (α - 1) - ‖g s‖) ^ 2) =
            r ^ 2 * A - 2 * r * I + B := by
          have hcongr : (∫ s in Ioo 0 t, (r * (t - s) ^ (α - 1) - ‖g s‖) ^ 2) =
              ∫ s in Ioo 0 t, (r ^ 2 * (t - s) ^ (2 * α - 2) -
                2 * r * ((t - s) ^ (α - 1) * ‖g s‖) + ‖g s‖ ^ 2) := by
            refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
            have hpow : ((t - s) ^ (α - 1)) ^ 2 = (t - s) ^ (2 * α - 2) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (sub_pos.mpr hs.2).le]; congr 1; ring
            nlinarith
          have h12 : (∫ s in Ioo 0 t,
              (r ^ 2 * (t - s) ^ (2 * α - 2) - 2 * r * ((t - s) ^ (α - 1) * ‖g s‖))) =
              r ^ 2 * A - 2 * r * I := by
            rw [integral_sub (hk_int.const_mul (r ^ 2)) (hprod_int.const_mul (2 * r)),
              integral_const_mul, integral_const_mul]
          have h123 : (∫ s in Ioo 0 t,
              (r ^ 2 * (t - s) ^ (2 * α - 2) - 2 * r * ((t - s) ^ (α - 1) * ‖g s‖) + ‖g s‖ ^ 2)) =
              (∫ s in Ioo 0 t,
                (r ^ 2 * (t - s) ^ (2 * α - 2) - 2 * r * ((t - s) ^ (α - 1) * ‖g s‖))) + B :=
            integral_add ((hk_int.const_mul (r ^ 2)).sub (hprod_int.const_mul (2 * r))) hg_sq
          linarith
        linarith
      have hq := hquad (I / A)
      have hsimp : (I / A) ^ 2 * A - 2 * (I / A) * I + B = B - I ^ 2 / A := by
        field_simp [hA_pos.ne']; ring
      have hq' : I ^ 2 / A ≤ B := by linarith
      rwa [div_le_iff₀ hA_pos, mul_comm B A] at hq'
    have hnorm_rl : ‖riemannLiouvilleIntegral α 0 g t‖ ≤ (Real.Gamma α)⁻¹ * I := by
      rw [riemannLiouvilleIntegral_zero_base_eq, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hG)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hG.le)
      refine (norm_integral_le_of_norm_le hprod_int ?_).trans_eq rfl
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _)]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_rl 2
    rw [mul_pow, inv_pow] at hsq
    calc ‖riemannLiouvilleIntegral α 0 g t‖ ^ 2
        ≤ (Real.Gamma α ^ 2)⁻¹ * I ^ 2 := hsq
      _ ≤ (Real.Gamma α ^ 2)⁻¹ * (A * B) :=
          mul_le_mul_of_nonneg_left hI2 (by positivity)
      _ ≤ (Real.Gamma α ^ 2)⁻¹ * ((T ^ (2 * α - 1) / (2 * α - 1)) * B) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hk_le
              (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _))
            (by positivity)
      _ = volterraKernelConst α T * B := by
          rw [volterraKernelConst_def, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring

/-- Truncated Riemann–Liouville Volterra kernel $1_{(0, t)}(s) (t - s)^{\alpha - 1}$. -/
noncomputable def volterraKernel (α t s : ℝ) : ℝ :=
  if s < t then (t - s) ^ (α - 1) else 0

/-- Definitional expansion of `volterraKernel`. -/
theorem volterraKernel_def (α t s : ℝ) :
    volterraKernel α t s = if s < t then (t - s) ^ (α - 1) else 0 :=
  rfl

/-- Borel measurability of `volterraKernel α t`. -/
theorem measurable_volterraKernel (α t : ℝ) : Measurable (volterraKernel α t) := by
  have heq : volterraKernel α t = (Iio t).indicator (fun s ↦ (t - s) ^ (α - 1)) := by
    ext s; by_cases hs : s < t <;> simp [volterraKernel, hs]
  rw [heq]
  exact ((measurable_const.sub measurable_id).pow_const (α - 1)).indicator measurableSet_Iio

/-- Square-integrability of `volterraKernel α t` on $(0, T)$. -/
theorem integrableOn_volterraKernel_sq {α T t : ℝ} (hα : 1 / 2 < α) (ht : t ∈ Icc 0 T) :
    IntegrableOn (fun s ↦ volterraKernel α t s ^ 2) (Ioo 0 T) := by
  obtain ⟨hk_int, _, _⟩ := integral_sub_rpow_two_mul_le hα ht
  have heq : EqOn (fun s ↦ volterraKernel α t s ^ 2)
      ((Ioo 0 t).indicator fun s ↦ (t - s) ^ (2 * α - 2)) (Ioo 0 T) := by
    intro s hs
    by_cases hst : s < t
    · have hmem : s ∈ Ioo 0 t := ⟨hs.1, hst⟩
      simp only [volterraKernel, hst, ↓reduceIte, indicator_of_mem hmem]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (sub_pos.mpr hst).le]; congr 1; ring
    · simp [volterraKernel, hst]
  exact ((hk_int.integrable_indicator measurableSet_Ioo).integrableOn).congr_fun
    (fun s hs ↦ (heq hs).symm) measurableSet_Ioo

/-- Uniform $L^2$-continuity of the Volterra kernel family $t \mapsto \mathrm{volterraKernel}\,
\alpha\,t$ on $[0, T]$. -/
theorem tendsto_kernel_diff_sq_integral {α T : ℝ} (hα : 1 / 2 < α) (hT : 0 ≤ T) :
    ∀ ε > 0, ∃ δ > 0, ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, |t₁ - t₂| < δ →
      ∫ s in Ioo 0 T, (volterraKernel α t₁ s - volterraKernel α t₂ s) ^ 2 < ε := by
  have h2α : 0 < 2 * α - 1 := by linarith
  have hdiff_int : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
      IntegrableOn (fun s ↦ (volterraKernel α t₁ s - volterraKernel α t₂ s) ^ 2) (Ioo 0 T) := by
    intro t₁ ht₁ t₂ ht₂
    refine (((integrableOn_volterraKernel_sq hα ht₁).add
      (integrableOn_volterraKernel_sq hα ht₂)).const_mul 2).mono'
      (((measurable_volterraKernel α t₁).sub (measurable_volterraKernel α t₂)).pow_const 2
        |>.aestronglyMeasurable) (ae_restrict_of_forall_mem measurableSet_Ioo fun s _ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (volterraKernel α t₁ s + volterraKernel α t₂ s)]
  have hsym (t₁ t₂ : ℝ) :
      ∫ s in Ioo 0 T, (volterraKernel α t₂ s - volterraKernel α t₁ s) ^ 2 =
        ∫ s in Ioo 0 T, (volterraKernel α t₁ s - volterraKernel α t₂ s) ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by ring
  rcases le_or_gt α 1 with hα1 | hα1
  · have hord : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, t₁ ≤ t₂ →
        ∫ s in Ioo 0 T, (volterraKernel α t₁ s - volterraKernel α t₂ s) ^ 2 ≤
          2 * (t₂ - t₁) ^ (2 * α - 1) / (2 * α - 1) := by
      intro t₁ ht₁ t₂ ht₂ ht₁₂
      obtain ⟨hk1_int, hk1_val, _⟩ := integral_sub_rpow_two_mul_le (T := T) hα ht₁
      obtain ⟨hk2_int, hk2_val, _⟩ := integral_sub_rpow_two_mul_le (T := T) hα ht₂
      obtain ⟨hk12_int, hk12_val, _⟩ :=
        integral_sub_rpow_two_mul_le (T := T) hα ⟨sub_nonneg.mpr ht₁₂, by linarith [ht₁.1, ht₂.2]⟩
      let f1 : ℝ → ℝ := (Ioo 0 t₁).indicator fun s ↦ (t₁ - s) ^ (2 * α - 2)
      let f2 : ℝ → ℝ := (Ioo 0 t₂).indicator fun s ↦ (t₂ - s) ^ (2 * α - 2)
      let f12 : ℝ → ℝ := (Ioo t₁ t₂).indicator fun s ↦ (t₂ - s) ^ (2 * α - 2)
      have hf1_int : IntegrableOn f1 (Ioo 0 T) :=
        (hk1_int.integrable_indicator measurableSet_Ioo).integrableOn
      have hf2_int : IntegrableOn f2 (Ioo 0 T) :=
        (hk2_int.integrable_indicator measurableSet_Ioo).integrableOn
      have hf12_int : IntegrableOn f12 (Ioo 0 T) :=
        ((hk2_int.mono_set (Ioo_subset_Ioo_left ht₁.1)).integrable_indicator
          measurableSet_Ioo).integrableOn
      have hae_pt : ∀ᵐ s ∂(volume.restrict (Ioo 0 T)),
          (volterraKernel α t₁ s - volterraKernel α t₂ s) ^ 2 ≤ f1 s - f2 s + 2 * f12 s := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo,
          ae_restrict_of_ae (compl_mem_ae_iff.mpr (Real.volume_singleton (a := t₁)))] with s hs hne
        rcases lt_trichotomy s t₁ with hs1 | rfl | hs1
        · have hs2 : s < t₂ := hs1.trans_le ht₁₂
          have hm1 : s ∈ Ioo 0 t₁ := ⟨hs.1, hs1⟩
          have hm2 : s ∈ Ioo 0 t₂ := ⟨hs.1, hs2⟩
          have hnot : s ∉ Ioo t₁ t₂ := fun h ↦ hs1.not_gt h.1
          simp only [volterraKernel, hs1, hs2, ↓reduceIte, f1, f2, f12,
            indicator_of_mem hm1, indicator_of_mem hm2, indicator_of_notMem hnot]
          have hb_pos : 0 < (t₂ - s) ^ (α - 1) := Real.rpow_pos_of_pos (sub_pos.mpr hs2) _
          have ha_ge : (t₂ - s) ^ (α - 1) ≤ (t₁ - s) ^ (α - 1) :=
            Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hs1) (by linarith) (by linarith)
          have hp1 : ((t₁ - s) ^ (α - 1)) ^ 2 = (t₁ - s) ^ (2 * α - 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (sub_pos.mpr hs1).le]; congr 1; ring
          have hp2 : ((t₂ - s) ^ (α - 1)) ^ 2 = (t₂ - s) ^ (2 * α - 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (sub_pos.mpr hs2).le]; congr 1; ring
          nlinarith
        · exact absurd rfl hne
        · have hnot1 : s ∉ Ioo 0 t₁ := fun h ↦ hs1.not_gt h.2
          rcases lt_or_ge s t₂ with hs2 | hs2
          · have hm2 : s ∈ Ioo 0 t₂ := ⟨hs.1, hs2⟩
            have hm12 : s ∈ Ioo t₁ t₂ := ⟨hs1, hs2⟩
            simp only [volterraKernel, not_lt_of_gt hs1, hs2, ↓reduceIte, zero_sub, neg_sq,
              f1, f2, f12, indicator_of_notMem hnot1, indicator_of_mem hm2, indicator_of_mem hm12]
            have hp2 : ((t₂ - s) ^ (α - 1)) ^ 2 = (t₂ - s) ^ (2 * α - 2) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (sub_pos.mpr hs2).le]; congr 1; ring
            linarith
          · simp [volterraKernel, not_lt_of_gt hs1, not_lt_of_ge hs2, f1, f2, f12]
      have hf1_ev : ∫ s in Ioo 0 T, f1 s = t₁ ^ (2 * α - 1) / (2 * α - 1) := by
        rw [setIntegral_indicator measurableSet_Ioo,
          inter_eq_right.mpr (Ioo_subset_Ioo_right ht₁.2), hk1_val]
      have hf2_ev : ∫ s in Ioo 0 T, f2 s = t₂ ^ (2 * α - 1) / (2 * α - 1) := by
        rw [setIntegral_indicator measurableSet_Ioo,
          inter_eq_right.mpr (Ioo_subset_Ioo_right ht₂.2), hk2_val]
      have hf12_ev : ∫ s in Ioo 0 T, f12 s = (t₂ - t₁) ^ (2 * α - 1) / (2 * α - 1) := by
        rw [setIntegral_indicator measurableSet_Ioo,
          inter_eq_right.mpr (Ioo_subset_Ioo ht₁.1 ht₂.2)]
        rcases ht₁₂.eq_or_lt with rfl | hlt12
        · simp [Real.zero_rpow h2α.ne']
        · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlt12.le,
            intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (2 * α - 2)) t₂, sub_self,
            integral_rpow (Or.inl (by linarith)), show 2 * α - 2 + 1 = 2 * α - 1 by ring,
            Real.zero_rpow h2α.ne', sub_zero]
      have hmono := integral_mono_ae (hdiff_int t₁ ht₁ t₂ ht₂)
        ((hf1_int.sub hf2_int).add (hf12_int.const_mul 2)) hae_pt
      simp only [Pi.add_apply, Pi.sub_apply] at hmono
      rw [integral_add (f := fun x ↦ f1 x - f2 x) (g := fun x ↦ 2 * f12 x)
          (hf1_int.sub hf2_int) (hf12_int.const_mul 2),
        integral_sub hf1_int hf2_int, integral_const_mul, hf1_ev, hf2_ev, hf12_ev] at hmono
      have ht_pow : t₁ ^ (2 * α - 1) ≤ t₂ ^ (2 * α - 1) :=
        Real.rpow_le_rpow ht₁.1 ht₁₂ h2α.le
      have hdiv_le : t₁ ^ (2 * α - 1) / (2 * α - 1) ≤ t₂ ^ (2 * α - 1) / (2 * α - 1) :=
        div_le_div_of_nonneg_right ht_pow h2α.le
      rw [← mul_div_assoc 2] at hmono
      linarith
    intro ε hε
    let δ : ℝ := (ε * (2 * α - 1) / 2) ^ (1 / (2 * α - 1))
    have hδ : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
    refine ⟨δ, hδ, fun t₁ ht₁ t₂ ht₂ hdist ↦ ?_⟩
    have hstep (a b : ℝ) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hab : a ≤ b) (hba : b - a < δ) :
        ∫ s in Ioo 0 T, (volterraKernel α a s - volterraKernel α b s) ^ 2 < ε := by
      refine (hord a ha b hb hab).trans_lt ?_
      have hrp := Real.rpow_lt_rpow (sub_nonneg.mpr hab) hba h2α
      dsimp only [δ] at hrp
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h2α.ne', Real.rpow_one] at hrp
      rw [div_lt_iff₀ h2α]; linarith
    rcases le_total t₁ t₂ with h12 | h21
    · exact hstep t₁ t₂ ht₁ ht₂ h12 (by rwa [abs_of_nonpos (sub_nonpos.mpr h12), neg_sub] at hdist)
    · rw [← hsym t₁ t₂]
      exact hstep t₂ t₁ ht₂ ht₁ h21 (by rwa [abs_of_nonneg (sub_nonneg.mpr h21)] at hdist)
  · intro ε hε
    have huc := (isCompact_Icc (a := (0 : ℝ)) (b := T)).uniformContinuousOn_of_continuous
      (Real.continuous_rpow_const (q := α - 1) (by linarith : 0 ≤ α - 1)).continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    let η : ℝ := Real.sqrt (ε / (2 * (T + 1)))
    have hη : 0 < η := Real.sqrt_pos.mpr (by positivity)
    obtain ⟨δ₁, hδ₁, hd₁⟩ := huc η hη
    let C : ℝ := T ^ (2 * α - 2) + 1
    have hC : 0 < C := by positivity
    refine ⟨min δ₁ (ε / (2 * C)), lt_min hδ₁ (by positivity), fun t₁ ht₁ t₂ ht₂ hdist ↦ ?_⟩
    have hord : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, a ≤ b → |a - b| < min δ₁ (ε / (2 * C)) →
        ∫ s in Ioo 0 T, (volterraKernel α a s - volterraKernel α b s) ^ 2 < ε := by
      intro a ha b hb hab hba
      have hba_lt1 : b - a < δ₁ := by
        have := hba.trans_le (min_le_left _ _)
        rwa [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub] at this
      have hba_lt2 : b - a < ε / (2 * C) := by
        have := hba.trans_le (min_le_right _ _)
        rwa [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub] at this
      let f12 : ℝ → ℝ := (Ioo a b).indicator fun _ ↦ T ^ (2 * α - 2)
      have hf12_int : IntegrableOn f12 (Ioo 0 T) :=
        ((integrableOn_const (hs := measure_Ioo_lt_top.ne)).integrable_indicator
          measurableSet_Ioo).integrableOn
      have hae_pt : ∀ᵐ s ∂(volume.restrict (Ioo 0 T)),
          (volterraKernel α a s - volterraKernel α b s) ^ 2 ≤ η ^ 2 + f12 s := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo,
          ae_restrict_of_ae (compl_mem_ae_iff.mpr (Real.volume_singleton (a := a)))] with s hs hne
        rcases lt_trichotomy s a with hsa | rfl | hsa
        · have hsb : s < b := hsa.trans_le hab
          have hnot : s ∉ Ioo a b := fun h ↦ hsa.not_gt h.1
          simp only [volterraKernel, hsa, hsb, ↓reduceIte, f12, indicator_of_notMem hnot, add_zero]
          have h1 := hd₁ (a - s) ⟨sub_nonneg.mpr hsa.le, by linarith [ha.2, hs.1]⟩
            (b - s) ⟨sub_nonneg.mpr hsb.le, by linarith [hb.2, hs.1]⟩
            (by rw [Real.dist_eq]; ring_nf; rwa [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub])
          rw [Real.dist_eq] at h1
          nlinarith [abs_nonneg ((a - s) ^ (α - 1) - (b - s) ^ (α - 1)),
            sq_abs ((a - s) ^ (α - 1) - (b - s) ^ (α - 1))]
        · exact absurd rfl hne
        · rcases lt_or_ge s b with hsb | hsb
          · have hm : s ∈ Ioo a b := ⟨hsa, hsb⟩
            simp only [volterraKernel, not_lt_of_gt hsa, hsb, ↓reduceIte, zero_sub, neg_sq, f12,
              indicator_of_mem hm]
            have hpow_le : (b - s) ^ (α - 1) ≤ T ^ (α - 1) :=
              Real.rpow_le_rpow (sub_nonneg.mpr hsb.le) (by linarith [hb.2, hs.1]) (by linarith)
            have hp : (T ^ (α - 1)) ^ 2 = T ^ (2 * α - 2) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hT]; congr 1; ring
            nlinarith [sq_nonneg η, Real.rpow_nonneg (sub_nonneg.mpr hsb.le) (α - 1)]
          · have hnot : s ∉ Ioo a b := fun h ↦ hsb.not_gt h.2
            simp only [volterraKernel, not_lt_of_gt hsa, not_lt_of_ge hsb, ↓reduceIte, sub_self,
              ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, f12,
              indicator_of_notMem hnot, add_zero]
            exact sq_nonneg η
      have hmono := integral_mono_ae (hdiff_int a ha b hb)
        ((integrableOn_const (hs := measure_Ioo_lt_top.ne)).add hf12_int) hae_pt
      simp only [Pi.add_apply] at hmono
      rw [integral_add (integrableOn_const (hs := measure_Ioo_lt_top.ne)) hf12_int,
        setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hT, sub_zero,
        setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr (Ioo_subset_Ioo ha.1 hb.2),
        setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hab] at hmono
      have hη2 : T * η ^ 2 < ε / 2 := by
        dsimp only [η]; rw [Real.sq_sqrt (by positivity)]
        have h1 : T * (ε / (2 * (T + 1))) < (T + 1) * (ε / (2 * (T + 1))) :=
          mul_lt_mul_of_pos_right (by linarith) (by positivity)
        have h2 : (T + 1) * (ε / (2 * (T + 1))) = ε / 2 := by
          field_simp [show T + 1 ≠ 0 by linarith]
        linarith
      have hC2 : (b - a) * T ^ (2 * α - 2) < ε / 2 := by
        have h1 := mul_lt_mul_of_pos_right hba_lt2 hC
        rw [div_mul_eq_div_div, div_mul_cancel₀ _ hC.ne'] at h1
        nlinarith [sub_nonneg.mpr hab]
      linarith
    rcases le_total t₁ t₂ with h12 | h21
    · exact hord t₁ ht₁ t₂ ht₂ h12 hdist
    · rw [← hsym t₁ t₂]; exact hord t₂ ht₂ t₁ ht₁ h21 (by rwa [abs_sub_comm])

section VolterraDefs

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Deterministic fractional Volterra drift operator $G_1(y)(t) = I_{0^+}^\alpha(s \mapsto
f(s, y(s)))(t)$ from Eq. (3.7). -/
noncomputable def driftVolterra (α : ℝ) (f : ℝ → H → H) (y : ℝ≥0 → Ω → H)
    (t : ℝ≥0) (ω : Ω) : H :=
  riemannLiouvilleIntegral α 0 (fun s ↦ f s (y s.toNNReal ω)) (t : ℝ)

/-- Definitional expansion of `driftVolterra`. -/
theorem driftVolterra_def (α : ℝ) (f : ℝ → H → H) (y : ℝ≥0 → Ω → H) (t : ℝ≥0) (ω : Ω) :
    driftVolterra α f y t ω =
      riemannLiouvilleIntegral α 0 (fun s ↦ f s (y s.toNNReal ω)) (t : ℝ) := rfl

/-- At $t = 0$, `driftVolterra α f y 0 ω = 0`. -/
@[simp, grind =]
theorem driftVolterra_zero (α : ℝ) (f : ℝ → H → H) (y : ℝ≥0 → Ω → H) (ω : Ω) :
    driftVolterra α f y 0 ω = 0 := by
  simp [driftVolterra_def]

/-- Kernel-weighted diffusion integrand $s \mapsto 1_{(0, t)}(s) \frac{(t - s)^{\alpha - 1}}
{\Gamma(\alpha)} \sigma(s, y(s))$ for the stochastic Volterra integral $G_2(y)(t)$ in Eq. (3.7). -/
noncomputable def volterraDiffusionIntegrand (α : ℝ) (σ : ℝ → H → H) (y : ℝ≥0 → Ω → H)
    (t s : ℝ≥0) (ω : Ω) : H :=
  if s < t then (((t : ℝ) - (s : ℝ)) ^ (α - 1) / Real.Gamma α) • σ (s : ℝ) (y s ω) else 0

/-- Definitional expansion of `volterraDiffusionIntegrand`. -/
theorem volterraDiffusionIntegrand_def (α : ℝ) (σ : ℝ → H → H) (y : ℝ≥0 → Ω → H)
    (t s : ℝ≥0) (ω : Ω) :
    volterraDiffusionIntegrand α σ y t s ω =
      if s < t then (((t : ℝ) - (s : ℝ)) ^ (α - 1) / Real.Gamma α) • σ (s : ℝ) (y s ω) else 0 :=
  rfl

omit [NormedSpace ℝ H] in
/-- Strong progressivity of Carathéodory composition $s \mapsto g(s, y_s)$. -/
theorem comp_caratheodory_isStronglyProgressiveOn
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {g : ℝ → H → H} {y : ℝ≥0 → Ω → H}
    (hg_meas : ∀ x : H, StronglyMeasurable (indicator (Icc 0 (T : ℝ)) (g · x)))
    (hg_cont : ∀ t ∈ Icc (0 : ℝ) T, Continuous (g t))
    (hy_prog : IsStronglyProgressiveOn ℱ T y) :
    IsStronglyProgressiveOn ℱ T (fun s ω ↦ g (s : ℝ) (y s ω)) := by
  refine hy_prog.comp_caratheodory (g := fun s _ x ↦ g (s : ℝ) x) ?_
    (fun s hs _ ↦ hg_cont (s : ℝ) ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs⟩)
  intro x t ht
  let mP : MeasurableSpace (Iic t × Ω) := Subtype.instMeasurableSpace.prod (ℱ t)
  have hfst_m : @Measurable (Iic t × Ω) (Iic t) mP Subtype.instMeasurableSpace Prod.fst :=
    @measurable_fst (Iic t) Ω Subtype.instMeasurableSpace (ℱ t)
  have hcoe : @Measurable (Iic t × Ω) ℝ mP _ (fun p ↦ (p.1 : ℝ)) :=
    NNReal.continuous_coe.measurable.comp (measurable_subtype_coe.comp hfst_m)
  have heq : (fun p : Iic t × Ω ↦ g (p.1 : ℝ) x) =
      (indicator (Icc 0 (T : ℝ)) (g · x)) ∘ (fun p : Iic t × Ω ↦ (p.1 : ℝ)) := by
    ext p; dsimp only [Function.comp_apply]
    have hmem : (p.1 : ℝ) ∈ Icc (0 : ℝ) T :=
      ⟨p.1.1.coe_nonneg, NNReal.coe_le_coe.mpr (p.1.2.trans ht)⟩
    rw [indicator_of_mem hmem]
  rw [heq]; exact (hg_meas x).comp_measurable hcoe


end VolterraDefs

end VolterraOperators

end Papers.arxiv_1611_07618
