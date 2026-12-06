module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huyuan Chen, Feng Zhou, "Isolated
   singularities of positive solutions for Choquard equations in sublinear case",
   arXiv:1610.09062, https://arxiv.org/abs/1610.09062. Original paper copyright (c) 2016 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.PDE.HeatKernel.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Yukawa Resolvent Kernel and First-Derivative Regularity Estimates

Self-contained Yukawa resolvent kernel infrastructure on finite-dimensional real inner product
spaces supporting `GreenKernel.lean`, `GreenPotential.lean`, and `BrezisLionsHelpers.lean` in the
formalization of Huyuan Chen and Feng Zhou, *"Isolated singularities of positive solutions for
Choquard equations in sublinear case"*, `arXiv:1610.09062`, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `yukawaKernel`, `yukawaKernel_def`, `yukawaKernel_nonneg`, `yukawaKernel_neg`,
  `integrable_yukawaKernel`, `integral_yukawaKernel`, `exp_mul_yukawaKernel_le`,
  `integrable_exp_mul_yukawaKernel`: Yukawa kernel `G_λ(z) = ∫₀^∞ e^{-λ² t} K_t(z) dt`.
* `yukawaConv`, `yukawaConv_def`, `yukawaConv_eq_sub`,
  `yukawaConv_eq_integral_heatKernel_convolution`, `norm_yukawaConv_le`, `holderWith_yukawaConv`,
  `yukawaConv_neg_laplacian_add`, `exists_hasFDerivAt_yukawaConv`,
  `exists_norm_fderiv_yukawaConv_sub_le`: Yukawa convolution, fundamental solution identity, and
  `C^{1, 1/2}` regularity estimates.
-/

public section

noncomputable section

namespace Papers.arxiv_1610_09062

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set TauCeti Topology
open scoped ContDiff Convolution ENNReal NNReal RealInnerProductSpace

/-! ### 1. Elementary Time-Integral Bounds -/

theorem integrableOn_rpow_mul_exp_Ioi {a c : ℝ} (ha : -1 < a) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ t ^ a * Real.exp (-c * t)) (Ioi 0) volume := by
  have h01 : IntegrableOn (fun t : ℝ ↦ t ^ a * Real.exp (-c * t)) (Ioc 0 1) volume := by
    refine (intervalIntegral.intervalIntegrable_rpow' ha).1.mono'
      (((continuousOn_id.rpow_const fun t (ht : t ∈ Ioc 0 1) ↦ Or.inl ht.1.ne').mul
        (continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
        |>.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (rpow_nonneg ht.1.le _) (exp_pos _).le)]
    exact mul_le_of_le_one_right (rpow_nonneg ht.1.le _) (exp_le_one_iff.mpr (by nlinarith [ht.1]))
  have h1i : IntegrableOn (fun t : ℝ ↦ t ^ a * Real.exp (-c * t)) (Ioi 1) volume := by
    obtain ⟨m, hm⟩ := exists_nat_gt (max a 0)
    have hma : a ≤ m := (le_max_left a 0).trans hm.le
    have hpow : ∀ t ∈ Ioi (1 : ℝ),
        t ^ a ≤ (Nat.factorial m : ℝ) * (c / 2)⁻¹ ^ m * Real.exp (c / 2 * t) := fun t ht ↦ by
      have h1t : (0 : ℝ) < t := zero_lt_one.trans ht
      have hle1 : t ^ a ≤ t ^ m := by
        simpa [rpow_natCast] using rpow_le_rpow_of_exponent_le ht.le hma
      have hexp := pow_div_factorial_le_exp (c / 2 * t) (by positivity) m
      rw [div_le_iff₀ (by positivity), mul_pow] at hexp
      have hinv : (c / 2)⁻¹ ^ m * (c / 2) ^ m = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ (by positivity), one_pow]
      calc t ^ a ≤ t ^ m := hle1
        _ = (c / 2)⁻¹ ^ m * ((c / 2) ^ m * t ^ m) := by rw [← mul_assoc, hinv, one_mul]
        _ ≤ (c / 2)⁻¹ ^ m * (Real.exp (c / 2 * t) * (Nat.factorial m : ℝ)) := by gcongr
        _ = (Nat.factorial m : ℝ) * (c / 2)⁻¹ ^ m * Real.exp (c / 2 * t) := by ring
    refine ((integrableOn_exp_mul_Ioi (by linarith : -(c / 2) < 0) 1).const_mul
        ((Nat.factorial m : ℝ) * (c / 2)⁻¹ ^ m)).mono'
      (((continuousOn_id.rpow_const fun t (ht : t ∈ Ioi (1 : ℝ)) ↦
        Or.inl (zero_lt_one.trans ht).ne').mul
        (continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
        |>.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (rpow_nonneg (zero_lt_one.trans ht).le _) (exp_pos _).le)]
    calc t ^ a * Real.exp (-c * t)
        ≤ ((Nat.factorial m : ℝ) * (c / 2)⁻¹ ^ m * Real.exp (c / 2 * t)) * Real.exp (-c * t) :=
          mul_le_mul_of_nonneg_right (hpow t ht) (exp_pos _).le
      _ = (Nat.factorial m : ℝ) * (c / 2)⁻¹ ^ m * Real.exp (-(c / 2) * t) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact h01.union h1i

theorem integral_rpow_mul_exp_Ioi_eq {a c : ℝ} (hc : 0 < c) :
    (∫ t in Ioi (0 : ℝ), t ^ a * Real.exp (-c * t)) =
      c ^ (-(a + 1)) * ∫ s in Ioi (0 : ℝ), s ^ a * Real.exp (-s) := by
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun s : ℝ ↦ s ^ a * Real.exp (-s)) (0 : ℝ) hc
  simp only [mul_zero, smul_eq_mul] at hsub
  have heq : (∫ t in Ioi (0 : ℝ), (c * t) ^ a * Real.exp (-(c * t))) =
      c ^ a * ∫ t in Ioi (0 : ℝ), t ^ a * Real.exp (-c * t) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [mul_rpow hc.le ht.le, neg_mul]; ring
  rw [heq] at hsub
  have h1 : (∫ t in Ioi (0 : ℝ), t ^ a * Real.exp (-c * t)) =
      c⁻¹ * (c ^ a)⁻¹ * ∫ s in Ioi (0 : ℝ), s ^ a * Real.exp (-s) := by
    have := congrArg (fun x ↦ (c ^ a)⁻¹ * x) hsub
    rw [inv_mul_cancel_left₀ (rpow_pos_of_pos hc a).ne'] at this
    rw [this]; ring
  rw [h1, ← rpow_neg_one c, ← rpow_neg hc.le, ← rpow_add hc]; congr 2; ring

private lemma integral_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-c * t) = c⁻¹ := by
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun s : ℝ ↦ -(c⁻¹ * Real.exp (-c * s)))
      (Real.exp (-c * t)) t := fun t _ ↦ by
    refine (((hasDerivAt_id t).const_mul (-c)).exp.const_mul c⁻¹).neg.congr_deriv ?_
    simp only [id_eq]; field_simp [hc.ne']
  have hinf : Tendsto (fun s : ℝ ↦ -(c⁻¹ * Real.exp (-c * s))) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))).const_mul c⁻¹).neg
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0) hinf

/-! ### 2. Yukawa Resolvent Kernel and Convolution -/

section GeneralSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Yukawa resolvent kernel on a finite-dimensional real inner product space `E`:
`G_λ(z) = ∫₀^∞ e^{-λ² t} K_t(z) dt`, fundamental solution of `-Δ + λ²`. -/
def yukawaKernel (lam : ℝ) (z : E) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-lam ^ 2 * t) * heatKernel t z

theorem yukawaKernel_def (lam : ℝ) (z : E) :
    yukawaKernel lam z = ∫ t in Ioi (0 : ℝ), Real.exp (-lam ^ 2 * t) * heatKernel t z := by
  rw [yukawaKernel]

theorem yukawaKernel_nonneg (lam : ℝ) (z : E) : 0 ≤ yukawaKernel lam z := by
  rw [yukawaKernel_def]
  exact setIntegral_nonneg measurableSet_Ioi fun t ht ↦
    mul_nonneg (exp_pos _).le (heatKernel_pos ht z).le

@[simp] theorem yukawaKernel_neg (lam : ℝ) (z : E) :
    yukawaKernel lam (-z) = yukawaKernel lam z := by
  simp [yukawaKernel_def]

private lemma measurable_exp_mul_heatKernel [MeasurableSpace E] [BorelSpace E] (lam : ℝ) :
    Measurable (Function.uncurry fun (t : ℝ) (z : E) ↦
      Real.exp (-lam ^ 2 * t) * heatKernel t z) := by
  have hK : Measurable (Function.uncurry fun (t : ℝ) (z : E) ↦ heatKernel t z) := by
    simp only [heatKernel_apply]
    fun_prop
  exact (measurable_exp.comp (measurable_const.mul measurable_fst)).mul hK

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma integrable_prod_exp_mul_heatKernel {lam : ℝ} (hlam : 0 < lam) :
    Integrable (Function.uncurry fun (t : ℝ) (z : E) ↦
      Real.exp (-lam ^ 2 * t) * heatKernel t z)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure E)) := by
  refine (integrable_prod_iff (measurable_exp_mul_heatKernel (E := E) lam).aestronglyMeasurable).mpr
    ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    dsimp only [Function.uncurry]
    exact (integrable_heatKernel (E := E) ht).const_mul _
  · have heq : ∀ t ∈ Ioi (0 : ℝ),
        (∫ z : E, ‖Real.exp (-lam ^ 2 * t) * heatKernel t z‖) = Real.exp (-lam ^ 2 * t) := by
      intro t ht
      simp_rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (heatKernel_pos ht _).le)]
      rw [integral_const_mul, integral_heatKernel ht, mul_one]
    exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sq_pos_of_pos hlam)) 0).congr_fun
      (fun t ht ↦ (heq t ht).symm) measurableSet_Ioi

theorem integrable_yukawaKernel {lam : ℝ} (hlam : 0 < lam) :
    Integrable (yukawaKernel lam : E → ℝ) volume :=
  (integrable_prod_exp_mul_heatKernel (E := E) hlam).integral_prod_right

theorem integral_yukawaKernel {lam : ℝ} (hlam : 0 < lam) :
    ∫ z : E, yukawaKernel lam z = (lam ^ 2)⁻¹ := by
  calc ∫ z : E, yukawaKernel lam z
      = ∫ z : E, ∫ t in Ioi (0 : ℝ), Real.exp (-lam ^ 2 * t) * heatKernel t z := rfl
    _ = ∫ t in Ioi (0 : ℝ), ∫ z : E, Real.exp (-lam ^ 2 * t) * heatKernel t z :=
        (integral_integral_swap (integrable_prod_exp_mul_heatKernel (E := E) hlam)).symm
    _ = ∫ t in Ioi (0 : ℝ), Real.exp (-lam ^ 2 * t) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        rw [integral_const_mul, integral_heatKernel ht, mul_one]
    _ = (lam ^ 2)⁻¹ := integral_exp_neg_mul_Ioi (sq_pos_of_pos hlam)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise exponential weight absorption for the heat kernel:
`e^{κ ‖z‖} e^{-λ² t} K_t(z) ≤ 2^{d/2} e^{-(λ/2)² (2t)} K_{2t}(z)` whenever `0 ≤ κ` and `2κ ≤ λ`. -/
theorem exp_mul_heatKernel_le {lam κ t : ℝ} (hκ : 0 ≤ κ) (hlam : 2 * κ ≤ lam) (ht : 0 < t)
    (z : E) :
    Real.exp (κ * ‖z‖) * (Real.exp (-lam ^ 2 * t) * heatKernel t z) ≤
      (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        (Real.exp (-(lam / 2) ^ 2 * (2 * t)) * heatKernel (2 * t) z) := by
  have h1 : κ * ‖z‖ ≤ ‖z‖ ^ 2 / (8 * t) + 2 * κ ^ 2 * t := by
    have hsq : 0 ≤ (‖z‖ - 4 * κ * t) ^ 2 / (8 * t) := div_nonneg (sq_nonneg _) (by positivity)
    have heq : ‖z‖ ^ 2 / (8 * t) + 2 * κ ^ 2 * t - κ * ‖z‖ = (‖z‖ - 4 * κ * t) ^ 2 / (8 * t) := by
      field_simp; ring
    linarith
  have h2 : 2 * κ ^ 2 * t ≤ lam ^ 2 / 2 * t := mul_le_mul_of_nonneg_right (by nlinarith) ht.le
  have h3 : -(lam / 2) ^ 2 * (2 * t) = -(lam ^ 2 / 2 * t) := by ring
  have hneg : -‖z‖ ^ 2 / (8 * t) = -(‖z‖ ^ 2 / (8 * t)) := neg_div _ _
  have hexp : κ * ‖z‖ + (-lam ^ 2 * t) + (-‖z‖ ^ 2 / (8 * t)) ≤ -(lam / 2) ^ 2 * (2 * t) := by
    linarith
  rw [heatKernel_eq_mul_heatKernel_two_mul z]
  have hK : 0 ≤ heatKernel (2 * t) z := (heatKernel_pos (by positivity) z).le
  calc Real.exp (κ * ‖z‖) * (Real.exp (-lam ^ 2 * t) *
        ((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (8 * t)) *
          heatKernel (2 * t) z))
      = (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          (Real.exp (κ * ‖z‖ + (-lam ^ 2 * t) + (-‖z‖ ^ 2 / (8 * t))) * heatKernel (2 * t) z) := by
        rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          (Real.exp (-(lam / 2) ^ 2 * (2 * t)) * heatKernel (2 * t) z) := by gcongr

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise time-integrability of `t ↦ e^{-λ² t} K_t(z)` on `(0, ∞)` for `z ≠ 0`. -/
theorem integrableOn_exp_mul_heatKernel_Ioi {lam : ℝ} (hlam : 0 < lam) {z : E} (hz : z ≠ 0) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) * heatKernel t z) (Ioi 0) volume := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) * heatKernel t z) (Ioi 0) := by
    refine (continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul ?_
    simp_rw [heatKernel_apply]
    exact ((continuousOn_const.mul continuousOn_id).rpow_const fun s (hs : s ∈ Ioi (0 : ℝ)) ↦
      Or.inl (mul_pos (mul_pos (by norm_num) pi_pos) hs).ne').mul
      (continuous_exp.comp_continuousOn (continuousOn_const.div
        (continuousOn_const.mul continuousOn_id)
        fun s (hs : s ∈ Ioi (0 : ℝ)) ↦ (mul_pos (by norm_num) hs).ne'))
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · obtain ⟨m, hm⟩ := exists_nat_gt (d / 2)
    have hr : 0 < ‖z‖ ^ 2 / 4 := by positivity
    set B := (4 * π) ^ (-d / 2) * (Nat.factorial m : ℝ) * (‖z‖ ^ 2 / 4)⁻¹ ^ m
    refine (integrableOn_const (C := B) measure_Ioc_lt_top.ne).mono'
      ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs0 : 0 < s := hs.1
    rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (heatKernel_pos hs0 z).le)]
    have hexp : Real.exp (-‖z‖ ^ 2 / (4 * s)) ≤
        (Nat.factorial m : ℝ) * (‖z‖ ^ 2 / 4)⁻¹ ^ m * s ^ m := by
      have h := pow_div_factorial_le_exp (‖z‖ ^ 2 / (4 * s)) (by positivity) m
      rw [div_le_iff₀ (by positivity)] at h
      rw [show -‖z‖ ^ 2 / (4 * s) = -(‖z‖ ^ 2 / (4 * s)) by ring, Real.exp_neg,
        inv_le_iff_one_le_mul₀' (exp_pos _)]
      have h2 := mul_le_mul_of_nonneg_left h
        (by positivity : (0 : ℝ) ≤ (‖z‖ ^ 2 / 4)⁻¹ ^ m * s ^ m)
      have h1 : (‖z‖ ^ 2 / 4)⁻¹ ^ m * s ^ m * (‖z‖ ^ 2 / (4 * s)) ^ m = 1 := by
        rw [← mul_pow, ← mul_pow,
          show (‖z‖ ^ 2 / 4)⁻¹ * s * (‖z‖ ^ 2 / (4 * s)) = 1 by field_simp [hr.ne', hs0.ne'],
          one_pow]
      linarith
    have hsp : s ^ (-d / 2) * s ^ m ≤ 1 := by
      rw [← rpow_natCast s m, ← rpow_add hs0]; exact rpow_le_one hs0.le hs.2 (by linarith)
    calc Real.exp (-lam ^ 2 * s) * heatKernel s z
        ≤ 1 * heatKernel s z := by
          gcongr
          · exact (heatKernel_pos hs0 z).le
          · exact exp_le_one_iff.mpr (by nlinarith [sq_nonneg lam])
      _ = (4 * π) ^ (-d / 2) * (s ^ (-d / 2) * Real.exp (-‖z‖ ^ 2 / (4 * s))) := by
          rw [one_mul, heatKernel_apply, mul_rpow (by positivity) hs0.le]; ring
      _ ≤ B * (s ^ (-d / 2) * s ^ m) := by
          calc _ ≤ (4 * π) ^ (-d / 2) * (s ^ (-d / 2) *
                ((Nat.factorial m : ℝ) * (‖z‖ ^ 2 / 4)⁻¹ ^ m * s ^ m)) := by gcongr
            _ = _ := by dsimp only [B]; ring
      _ ≤ B := mul_le_of_le_one_right (by positivity) hsp
  · have hexp := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sq_pos_of_pos hlam)) 1
    refine (hexp.const_mul ((4 * π) ^ (-d / 2))).mono'
      ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := zero_lt_one.trans hs
    rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (heatKernel_pos hs0 z).le)]
    have hpow : (4 * π * s) ^ (-d / 2) ≤ (4 * π * 1) ^ (-d / 2) :=
      rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [pi_pos, mem_Ioi.mp hs])
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) zero_le_two)
    calc Real.exp (-lam ^ 2 * s) * heatKernel s z
        ≤ Real.exp (-lam ^ 2 * s) * (4 * π * s) ^ (-d / 2) :=
          mul_le_mul_of_nonneg_left (heatKernel_le hs0 z) (exp_pos _).le
      _ ≤ Real.exp (-lam ^ 2 * s) * (4 * π * 1) ^ (-d / 2) :=
          mul_le_mul_of_nonneg_left hpow (exp_pos _).le
      _ = _ := by rw [mul_one]; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Exponential-weight absorption for the Yukawa kernel:
`e^{κ ‖z‖} G_λ(z) ≤ 2^{d/2 - 1} G_{λ/2}(z)` for all `z ≠ 0` when `0 ≤ κ`, `0 < λ`, and
`2κ ≤ λ`. -/
theorem exp_mul_yukawaKernel_le {lam κ : ℝ} (hκ : 0 ≤ κ) (hlam : 0 < lam) (h2κ : 2 * κ ≤ lam)
    {z : E} (hz : z ≠ 0) :
    Real.exp (κ * ‖z‖) * yukawaKernel lam z ≤
      (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) / 2 * yukawaKernel (lam / 2) z := by
  have hint_rhs : IntegrableOn (fun s : ℝ ↦ Real.exp (-(lam / 2) ^ 2 * s) * heatKernel s z)
      (Ioi 0) volume :=
    integrableOn_exp_mul_heatKernel_Ioi (half_pos hlam) hz
  have hint_sub : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-(lam / 2) ^ 2 * (2 * t)) * heatKernel (2 * t) z)
      (Ioi 0) volume := by
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine (((integrable_indicator_iff measurableSet_Ioi).mpr hint_rhs).comp_mul_left'
        two_ne_zero).congr (ae_of_all _ fun t ↦ ?_)
    dsimp only
    by_cases ht : 0 < t
    · rw [Set.indicator_of_mem (mem_Ioi.mpr (mul_pos two_pos ht)),
        Set.indicator_of_mem (mem_Ioi.mpr ht)]
    · rw [Set.indicator_of_notMem (by simp only [mem_Ioi]; linarith : 2 * t ∉ Ioi (0 : ℝ)),
        Set.indicator_of_notMem (ht : t ∉ Ioi (0 : ℝ))]
  rw [yukawaKernel_def, yukawaKernel_def, ← integral_const_mul]
  refine (integral_mono_of_nonneg (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (exp_pos _).le (mul_nonneg (exp_pos _).le (heatKernel_pos ht z).le))
    (hint_sub.const_mul _) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact exp_mul_heatKernel_le hκ h2κ ht z)).trans_eq ?_
  rw [integral_const_mul]
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun s : ℝ ↦ Real.exp (-(lam / 2) ^ 2 * s) * heatKernel s z) (0 : ℝ) two_pos
  simp only [mul_zero, smul_eq_mul] at hsub
  rw [hsub]; ring

theorem integrable_exp_mul_yukawaKernel {lam κ : ℝ} (hκ : 0 ≤ κ) (hlam : 0 < lam)
    (h2κ : 2 * κ ≤ lam) :
    Integrable (fun z : E ↦ Real.exp (κ * ‖z‖) * yukawaKernel lam z) volume := by
  by_cases hE : Nontrivial E
  · have hne0 : ∀ᵐ z : E ∂volume, z ≠ 0 := by rw [ae_iff]; simp
    refine ((integrable_yukawaKernel (E := E) (half_pos hlam)).const_mul
      ((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) / 2)).mono' ?_ ?_
    · exact ((continuous_exp.comp (continuous_const.mul continuous_norm)).aestronglyMeasurable.mul
        (integrable_yukawaKernel (E := E) hlam).aestronglyMeasurable)
    · filter_upwards [hne0] with z hz
      rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (yukawaKernel_nonneg lam z))]
      exact exp_mul_yukawaKernel_le hκ hlam h2κ hz
  · rw [not_nontrivial_iff_subsingleton] at hE
    have hconst : (fun z : E ↦ Real.exp (κ * ‖z‖) * yukawaKernel lam z) =
        fun z : E ↦ Real.exp (κ * ‖(0 : E)‖) * yukawaKernel lam z := funext fun z ↦ by
      rw [Subsingleton.elim z 0]
    rw [hconst]
    exact (integrable_yukawaKernel (E := E) hlam).const_mul _

/-- Yukawa convolution operator `(G_λ ⋆ g)(x) = ∫ y, G_λ(x - y) • g y`. -/
def yukawaConv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (lam : ℝ) (g : E → F) (x : E) : F :=
  ∫ y : E, yukawaKernel lam (x - y) • g y

theorem yukawaConv_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (lam : ℝ) (g : E → F) (x : E) :
    yukawaConv lam g x = ∫ y : E, yukawaKernel lam (x - y) • g y := by
  rw [yukawaConv]

theorem yukawaConv_eq_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (lam : ℝ) (g : E → F) (x : E) :
    yukawaConv lam g x = ∫ z : E, yukawaKernel lam z • g (x - z) := by
  rw [yukawaConv_def]
  simpa [sub_sub_cancel] using
    (integral_sub_left_eq_self (fun z : E ↦ yukawaKernel lam (x - z) • g z) volume x).symm

/-- Representation of `G_λ ⋆ g` as the Laplace transform of the heat semigroup `K_t ⋆ g`. -/
theorem yukawaConv_eq_integral_heatKernel_convolution {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {lam M : ℝ} (hlam : 0 < lam) {g : E → F}
    (hg : AEStronglyMeasurable g volume) (hM : ∀ᵐ y, ‖g y‖ ≤ M) (x : E) :
    yukawaConv lam g x =
      ∫ t in Ioi (0 : ℝ), Real.exp (-lam ^ 2 * t) • (heatKernel t ⋆ g) x := by
  have hM' : ∀ᵐ z : E ∂volume, ‖g (x - z)‖ ≤ M :=
    (quasiMeasurePreserving_sub_left_of_right_invariant (volume : Measure E) x).ae hM
  have hprod : Integrable (Function.uncurry fun (t : ℝ) (z : E) ↦
      (Real.exp (-lam ^ 2 * t) * heatKernel t z) • g (x - z))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure E)) := by
    refine ((integrable_prod_exp_mul_heatKernel (E := E) hlam).mul_const M).mono' ?_ ?_
    · exact (measurable_exp_mul_heatKernel (E := E) lam).aestronglyMeasurable.smul
        (hg.comp_quasiMeasurePreserving
          ((quasiMeasurePreserving_sub_left_of_right_invariant volume x).comp
            Measure.quasiMeasurePreserving_snd))
    · have hprod_ae : ∀ᵐ p : ℝ × E ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure E)),
          0 < p.1 ∧ ‖g (x - p.2)‖ ≤ M :=
        (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)).and
          (Measure.quasiMeasurePreserving_snd.ae hM')
      filter_upwards [hprod_ae] with p ⟨ht, hgp⟩
      rw [Function.uncurry_apply_pair, norm_smul,
        Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (heatKernel_pos ht p.2).le)]
      exact mul_le_mul_of_nonneg_left hgp (mul_nonneg (exp_pos _).le (heatKernel_pos ht p.2).le)
  rw [yukawaConv_eq_sub]
  calc ∫ z : E, yukawaKernel lam z • g (x - z)
      = ∫ z : E, ∫ t in Ioi (0 : ℝ), (Real.exp (-lam ^ 2 * t) * heatKernel t z) • g (x - z) := by
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only
        rw [yukawaKernel_def, ← integral_smul_const]
    _ = ∫ t in Ioi (0 : ℝ), ∫ z : E, (Real.exp (-lam ^ 2 * t) * heatKernel t z) • g (x - z) :=
        (integral_integral_swap hprod).symm
    _ = ∫ t in Ioi (0 : ℝ), Real.exp (-lam ^ 2 * t) • (heatKernel t ⋆ g) x := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        simp_rw [mul_smul, integral_smul, convolution_def, ContinuousLinearMap.lsmul_apply]

theorem norm_yukawaConv_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {lam M : ℝ} (hlam : 0 < lam) {g : E → F} (hM : ∀ᵐ y, ‖g y‖ ≤ M) (x : E) :
    ‖yukawaConv lam g x‖ ≤ (lam ^ 2)⁻¹ * M := by
  have hM' : ∀ᵐ z : E ∂volume, ‖g (x - z)‖ ≤ M :=
    (quasiMeasurePreserving_sub_left_of_right_invariant (volume : Measure E) x).ae hM
  rw [yukawaConv_eq_sub]
  refine (norm_integral_le_of_norm_le ((integrable_yukawaKernel (E := E) hlam).mul_const M)
    (by
      filter_upwards [hM'] with z hz
      rw [norm_smul, Real.norm_of_nonneg (yukawaKernel_nonneg lam z)]
      exact mul_le_mul_of_nonneg_left hz (yukawaKernel_nonneg lam z))).trans_eq ?_
  rw [integral_mul_const, integral_yukawaKernel hlam]

theorem holderWith_yukawaConv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {lam M : ℝ} (hlam : 0 < lam) {g : E → F} (hg : AEStronglyMeasurable g volume)
    (hM : ∀ᵐ y, ‖g y‖ ≤ M) {H α : ℝ≥0} (hH : HolderWith H α g) (x y : E) :
    ‖yukawaConv lam g x - yukawaConv lam g y‖ ≤ (lam ^ 2)⁻¹ * H * ‖x - y‖ ^ (α : ℝ) := by
  have hint : ∀ u : E, Integrable (fun z : E ↦ yukawaKernel lam z • g (u - z)) volume := fun u ↦ by
    have hMu := (quasiMeasurePreserving_sub_left_of_right_invariant (volume : Measure E) u).ae hM
    refine ((integrable_yukawaKernel (E := E) hlam).mul_const M).mono'
      ((integrable_yukawaKernel (E := E) hlam).aestronglyMeasurable.smul
        (hg.comp_quasiMeasurePreserving
          (quasiMeasurePreserving_sub_left_of_right_invariant volume u))) ?_
    filter_upwards [hMu] with z hz
    rw [norm_smul, Real.norm_of_nonneg (yukawaKernel_nonneg lam z)]
    exact mul_le_mul_of_nonneg_left hz (yukawaKernel_nonneg lam z)
  rw [yukawaConv_eq_sub, yukawaConv_eq_sub, ← integral_sub (hint x) (hint y)]
  have hsub : ∀ z : E, yukawaKernel lam z • g (x - z) - yukawaKernel lam z • g (y - z) =
      yukawaKernel lam z • (g (x - z) - g (y - z)) := fun z ↦ (smul_sub _ _ _).symm
  simp_rw [hsub]
  refine (norm_integral_le_of_norm_le
    ((integrable_yukawaKernel (E := E) hlam).mul_const ((H : ℝ) * ‖x - y‖ ^ (α : ℝ)))
    (ae_of_all _ fun z ↦ ?_)).trans_eq ?_
  · rw [norm_smul, Real.norm_of_nonneg (yukawaKernel_nonneg lam z)]
    refine mul_le_mul_of_nonneg_left ?_ (yukawaKernel_nonneg lam z)
    have hd := hH.dist_le (x - z) (y - z)
    simpa [dist_eq_norm, sub_sub_sub_cancel_right] using hd
  · rw [integral_mul_const, integral_yukawaKernel hlam, mul_assoc]

/-- Fundamental solution identity for the Yukawa kernel:
for every `φ ∈ C_c²(E, F)` and `λ > 0`, `G_λ ⋆ ((-Δ + λ²) φ) = φ`. -/
theorem yukawaConv_neg_laplacian_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {lam : ℝ} (hlam : 0 < lam) {φ : E → F} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) (x : E) :
    yukawaConv lam (fun y ↦ -Δ φ y + lam ^ 2 • φ y) x = φ x := by
  obtain ⟨C₀, hC₀⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  obtain ⟨C₂, hC₂⟩ := hφ.continuous_laplacian.bounded_above_of_compact_support hφc.laplacian
  set g : E → F := fun y ↦ -Δ φ y + lam ^ 2 • φ y
  have hg_cont : Continuous g :=
    hφ.continuous_laplacian.neg.add (continuous_const.smul hφ.continuous)
  have hg_bdd : ∀ᵐ y, ‖g y‖ ≤ C₂ + lam ^ 2 * C₀ := ae_of_all _ fun y ↦ by
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (sq_nonneg lam)]
    exact add_le_add (hC₂ y) (mul_le_mul_of_nonneg_left (hC₀ y) (sq_nonneg lam))
  rw [yukawaConv_eq_integral_heatKernel_convolution hlam hg_cont.aestronglyMeasurable hg_bdd x]
  set h₀ : ℝ → F := fun t ↦ -(Real.exp (-lam ^ 2 * t) • (heatKernel t ⋆ φ) x)
  set h : ℝ → F := fun t ↦ if t = 0 then -φ x else h₀ t
  have hzero : Tendsto h₀ (𝓝[>] 0) (𝓝 (-φ x)) := by
    have ht1 : Tendsto (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t)) :=
        continuous_exp.comp (continuous_const.mul continuous_id)
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (fun t : ℝ ↦ (heatKernel t ⋆ φ) x) (𝓝[>] 0) (𝓝 (φ x)) :=
      (tendsto_heatKernel_convolution hφ.continuous.aestronglyMeasurable (ae_of_all _ hC₀)
        hφ.continuous.continuousAt).comp (tendsto_id.prodMk tendsto_const_nhds)
    simpa [h₀] using (ht1.smul ht2).neg
  have hcont : ContinuousWithinAt h (Ici 0) 0 := by
    have hIci : Ici (0 : ℝ) = Ioi 0 ∪ {0} := by
      ext s; simp [le_iff_lt_or_eq, eq_comm]
    rw [ContinuousWithinAt, show h 0 = -φ x by simp [h], hIci, nhdsWithin_union,
      nhdsWithin_singleton]
    refine Tendsto.sup ?_ (tendsto_pure_left.2 fun s hs ↦ by simpa [h] using mem_of_mem_nhds hs)
    exact hzero.congr' (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ by simp [h, ht.ne'])
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt h (Real.exp (-lam ^ 2 * t) • (heatKernel t ⋆ g) x) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-lam ^ 2 * s))
        (-lam ^ 2 * Real.exp (-lam ^ 2 * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-lam ^ 2)).exp
    have h2 : HasDerivAt (fun s : ℝ ↦ (heatKernel s ⋆ φ) x) ((heatKernel t ⋆ Δ φ) x) t :=
      hasDerivAt_heatKernel_convolution_of_hasCompactSupport hφ hφc ht x
    have hprod := (h1.smul h2).neg
    have hlin : (heatKernel t ⋆ g) x =
        -(heatKernel t ⋆ Δ φ) x + lam ^ 2 • (heatKernel t ⋆ φ) x := by
      have hI1 : Integrable (fun z : E ↦ heatKernel t z • (-Δ φ (x - z))) volume := by
        refine ((integrable_heatKernel ht).mul_const C₂).mono'
          (((contDiff_heatKernel t (k := 0)).continuous.aestronglyMeasurable).smul
            (hφ.continuous_laplacian.neg.aestronglyMeasurable.comp_quasiMeasurePreserving
              (quasiMeasurePreserving_sub_left_of_right_invariant volume x)))
          (ae_of_all _ fun z ↦ by
            rw [norm_smul, Real.norm_of_nonneg (heatKernel_pos ht z).le, norm_neg]
            exact mul_le_mul_of_nonneg_left (hC₂ _) (heatKernel_pos ht z).le)
      have hI2 : Integrable (fun z : E ↦ heatKernel t z • (lam ^ 2 • φ (x - z))) volume := by
        refine ((integrable_heatKernel ht).mul_const (lam ^ 2 * C₀)).mono'
          (((contDiff_heatKernel t (k := 0)).continuous.aestronglyMeasurable).smul
            ((continuous_const.smul hφ.continuous).aestronglyMeasurable.comp_quasiMeasurePreserving
              (quasiMeasurePreserving_sub_left_of_right_invariant volume x)))
          (ae_of_all _ fun z ↦ by
            rw [norm_smul, Real.norm_of_nonneg (heatKernel_pos ht z).le, norm_smul,
              Real.norm_of_nonneg (sq_nonneg lam)]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC₀ _) (sq_nonneg lam))
              (heatKernel_pos ht z).le)
      simp only [convolution_def, ContinuousLinearMap.lsmul_apply, g, smul_add]
      rw [integral_add hI1 hI2]
      simp_rw [smul_neg, integral_neg, smul_comm (heatKernel t _) (lam ^ 2), integral_smul]
    have heq_ev : h =ᶠ[𝓝 t] h₀ :=
      Filter.mem_of_superset (isOpen_Ioi.mem_nhds ht) fun s (hs : 0 < s) ↦ by simp [h, hs.ne']
    refine (hprod.congr_of_eventuallyEq heq_ev).congr_deriv ?_
    rw [hlin, smul_add, smul_neg, smul_smul, neg_add]
    congr 1
    rw [← neg_smul, neg_mul, neg_neg, mul_comm]
  have hinf : Tendsto h atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) * C₀) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      simp only [h, ht.ne', ↓reduceIte, h₀, norm_neg, norm_smul,
        Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (norm_heatKernel_convolution_le ht (ae_of_all _ hC₀) x)
        (exp_pos _).le
    · have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (sq_pos_of_pos hlam)))
      simpa using hexp0.mul_const C₀
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) • (heatKernel t ⋆ g) x)
      (Ioi 0) volume := by
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sq_pos_of_pos hlam)) 0).mul_const
      (C₂ + lam ^ 2 * C₀)).mono' ?_ ?_
    · have hsm : ContinuousOn (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) • (heatKernel t ⋆ g) x)
          (Ioi 0) := fun t ht ↦ by
        have hd := hasDerivAt_heatKernel_convolution ht hg_bdd x
        exact ((continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.smul
          hd.continuousAt).continuousWithinAt
      exact hsm.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (norm_heatKernel_convolution_le ht hg_bdd x) (exp_pos _).le
  simpa [h] using integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hinf

/-! ### 3. First-Derivative Estimates and `C^{1, 1/2}` Modulus for `yukawaConv` -/

theorem aestronglyMeasurable_iteratedFDeriv_heatKernel_convolution
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} (hg : AEStronglyMeasurable g volume) (M : ℝ) (hM : ∀ᵐ y, ‖g y‖ ≤ M)
    (m : ℕ) (x : E) :
    AEStronglyMeasurable (fun t : ℝ ↦ iteratedFDeriv ℝ m (heatKernel t ⋆ g) x)
      (volume.restrict (Ioi 0)) := by
  have heq : (fun t : ℝ ↦ iteratedFDeriv ℝ m (heatKernel t ⋆ g) x) =ᵐ[volume.restrict (Ioi 0)]
      fun t : ℝ ↦ ∫ z : E,
        (t ^ (-(Module.finrank ℝ E + m : ℝ) / 2) •
          iteratedFDeriv ℝ m (heatKernel 1 : E → ℝ) (t ^ (-1 / 2 : ℝ) • z)).smulRight
          (g (x - z)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [iteratedFDeriv_heatKernel_convolution ht hg hM m x]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by
      dsimp only; rw [iteratedFDeriv_heatKernel_eq_rpow_smul ht.le m z])
  refine AEStronglyMeasurable.congr ?_ heq.symm
  have h1 : ContinuousOn (fun p : ℝ × E ↦ p.1 ^ (-(Module.finrank ℝ E + m : ℝ) / 2) •
      iteratedFDeriv ℝ m (heatKernel 1 : E → ℝ) (p.1 ^ (-1 / 2 : ℝ) • p.2)) (Ioi 0 ×ˢ univ) := by
    refine (continuousOn_fst.rpow_const fun p (hp : p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set E)) ↦
      Or.inl hp.1.ne').smul ?_
    refine ((contDiff_heatKernel (E := E) 1 (k := ⊤)).continuous_iteratedFDeriv le_top)
      |>.comp_continuousOn ?_
    exact (continuousOn_fst.rpow_const fun p (hp : p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set E)) ↦
      Or.inl hp.1.ne').smul continuousOn_snd
  have h1m : AEStronglyMeasurable (fun p : ℝ × E ↦ p.1 ^ (-(Module.finrank ℝ E + m : ℝ) / 2) •
      iteratedFDeriv ℝ m (heatKernel 1 : E → ℝ) (p.1 ^ (-1 / 2 : ℝ) • p.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure E)) := by
    rw [← Measure.restrict_univ (μ := (volume : Measure E)), Measure.prod_restrict]
    exact h1.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)
  have h2m : AEStronglyMeasurable (fun p : ℝ × E ↦ g (x - p.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure E)) :=
    hg.comp_quasiMeasurePreserving
      ((quasiMeasurePreserving_sub_left_of_right_invariant volume x).comp
        Measure.quasiMeasurePreserving_snd)
  exact ((ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin m ↦ E) F).continuous₂
      |>.comp_aestronglyMeasurable (h1m.prodMk h2m)).integral_prod_right'

theorem aestronglyMeasurable_fderiv_heatKernel_convolution
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} (hg : AEStronglyMeasurable g volume) (M : ℝ) (hM : ∀ᵐ y, ‖g y‖ ≤ M) (x : E) :
    AEStronglyMeasurable (fun t : ℝ ↦ fderiv ℝ (heatKernel t ⋆ g) x)
      (volume.restrict (Ioi 0)) := by
  have heq : (fun t : ℝ ↦ fderiv ℝ (heatKernel t ⋆ g) x) = fun t : ℝ ↦
      (continuousMultilinearCurryFin1 ℝ E F) (iteratedFDeriv ℝ 1 (heatKernel t ⋆ g) x) :=
    funext fun t ↦ by ext v; simp
  rw [heq]
  exact (continuousMultilinearCurryFin1 ℝ E F).continuous.comp_aestronglyMeasurable
    (aestronglyMeasurable_iteratedFDeriv_heatKernel_convolution hg M hM 1 x)

/-- First-derivative bound for the Yukawa convolution: for bounded measurable `g : E → F`,
`G_λ ⋆ g` is Fréchet differentiable everywhere with `‖fderiv ℝ (G_λ ⋆ g) x‖ ≤ C * λ⁻¹ * M`. -/
theorem exists_hasFDerivAt_yukawaConv :
    ∃ C > 0, ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {lam M : ℝ} (_ : 0 < lam) {g : E → F} (_ : AEStronglyMeasurable g volume)
      (_ : ∀ᵐ y, ‖g y‖ ≤ M),
      (∀ x : E, HasFDerivAt (yukawaConv lam g)
        (∫ t in Ioi (0 : ℝ), Real.exp (-lam ^ 2 * t) • fderiv ℝ (heatKernel t ⋆ g) x) x) ∧
      (∀ x : E, ‖fderiv ℝ (yukawaConv lam g) x‖ ≤ C * lam⁻¹ * M) ∧
      (∀ {H : ℝ≥0} (_ : HolderWith H (1 / 2 : ℝ≥0) g) (x y : E),
        ‖fderiv ℝ (yukawaConv lam g) x - fderiv ℝ (yukawaConv lam g) y‖ ≤
          C * lam⁻¹ * H * ‖x - y‖ ^ (1 / 2 : ℝ)) := by
  obtain ⟨C₁, hC₁⟩ := exists_integral_norm_iteratedFDeriv_heatKernel_le (E := E) 1
  set C₁' := max C₁ 1
  have hC₁'_pos : 0 < C₁' := by positivity
  set I_half := ∫ s in Ioi (0 : ℝ), s ^ (-1 / 2 : ℝ) * Real.exp (-s)
  have hI_nonneg : 0 ≤ I_half :=
    setIntegral_nonneg measurableSet_Ioi fun s hs ↦ mul_nonneg (rpow_nonneg hs.le _) (exp_pos _).le
  refine ⟨C₁' * (I_half + 1), by positivity, fun {F} _ _ _ {lam M} hlam {g} hg hM ↦ ?_⟩
  have hM0 : 0 ≤ M := by
    obtain ⟨y, hy⟩ := hM.exists
    exact (norm_nonneg _).trans hy
  have hD1_le : ∀ {t : ℝ}, 0 < t → ∀ x : E,
      ‖fderiv ℝ (heatKernel t ⋆ g) x‖ ≤ C₁' * t ^ (-1 / 2 : ℝ) * M := fun {t} ht x ↦ by
    rw [← norm_iteratedFDeriv_one]
    refine (norm_iteratedFDeriv_heatKernel_convolution_le ht hM 1 x).trans ?_
    have h1 := hC₁ t ht
    rw [Nat.cast_one] at h1
    exact mul_le_mul_of_nonneg_right
      (h1.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 1) (by positivity))) hM0
  have hbound_int : ∀ c : ℝ, 0 ≤ c →
      IntegrableOn (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) * (C₁' * t ^ (-1 / 2 : ℝ) * c))
        (Ioi 0) volume := fun c _ ↦
    ((integrableOn_rpow_mul_exp_Ioi (a := -1 / 2) (c := lam ^ 2) (by norm_num)
      (sq_pos_of_pos hlam)).const_mul (C₁' * c)).congr (ae_of_all _ fun _ ↦ by ring)
  have hbound_eq : ∀ c : ℝ,
      (∫ t in Ioi (0 : ℝ), Real.exp (-lam ^ 2 * t) * (C₁' * t ^ (-1 / 2 : ℝ) * c)) =
        C₁' * I_half * lam⁻¹ * c := fun c ↦ by
    have heq : (∫ t in Ioi (0 : ℝ), Real.exp (-lam ^ 2 * t) * (C₁' * t ^ (-1 / 2 : ℝ) * c)) =
        C₁' * c * ∫ t in Ioi (0 : ℝ), t ^ (-1 / 2 : ℝ) * Real.exp (-lam ^ 2 * t) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
    rw [heq, integral_rpow_mul_exp_Ioi_eq (sq_pos_of_pos hlam)]
    have hlam_pow : (lam ^ 2) ^ (-((-1 / 2 : ℝ) + 1)) = lam⁻¹ := by
      rw [show -((-1 / 2 : ℝ) + 1) = -(1 / 2 : ℝ) by norm_num, rpow_neg (sq_nonneg lam),
        rpow_div_two_eq_sqrt _ (sq_nonneg lam), sqrt_sq hlam.le, rpow_one]
    rw [hlam_pow]; ring
  have hF'_meas : ∀ u : E, AEStronglyMeasurable
      (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) • fderiv ℝ (heatKernel t ⋆ g) u)
      (volume.restrict (Ioi 0)) := fun u ↦
    (continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.smul
      (aestronglyMeasurable_fderiv_heatKernel_convolution hg M hM u)
  have hhasDeriv : ∀ x : E, HasFDerivAt (yukawaConv lam g)
      (∫ t in Ioi (0 : ℝ), Real.exp (-lam ^ 2 * t) • fderiv ℝ (heatKernel t ⋆ g) x) x := by
    intro x
    have heq : yukawaConv lam g =
        fun u ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-lam ^ 2 * t) • (heatKernel t ⋆ g) u :=
      funext fun u ↦ yukawaConv_eq_integral_heatKernel_convolution hlam hg hM u
    rw [heq]
    have hF_meas : ∀ u : E, AEStronglyMeasurable
        (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) • (heatKernel t ⋆ g) u)
        (volume.restrict (Ioi 0)) := fun u ↦ by
      have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) • (heatKernel t ⋆ g) u)
          (Ioi 0) :=
        fun t ht ↦ ((continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.smul
          (hasDerivAt_heatKernel_convolution ht hM u).continuousAt).continuousWithinAt
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    have hF_int : Integrable (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) • (heatKernel t ⋆ g) x)
        (volume.restrict (Ioi 0)) := by
      refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sq_pos_of_pos hlam)) 0)
        |>.mul_const M).mono' (hF_meas x) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (norm_heatKernel_convolution_le ht hM x) (exp_pos _).le
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x zero_lt_one)
      (F' := fun u t ↦ Real.exp (-lam ^ 2 * t) • fderiv ℝ (heatKernel t ⋆ g) u)
      (Eventually.of_forall hF_meas) hF_int (hF'_meas x)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht u _
        rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (hD1_le ht u) (exp_pos _).le)
      (hbound_int M hM0)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht u _
        exact ((contDiff_heatKernel_convolution ht hM).differentiable (by simp) u).hasFDerivAt
          |>.const_smul _)
  refine ⟨hhasDeriv, fun x ↦ ?_, fun {H} hH x y ↦ ?_⟩
  · rw [(hhasDeriv x).fderiv]
    refine (norm_integral_le_of_norm_le (hbound_int M hM0) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (hD1_le ht x) (exp_pos _).le
    · rw [hbound_eq M]; gcongr; linarith
  · rw [(hhasDeriv x).fderiv, (hhasDeriv y).fderiv]
    have hint_D : ∀ u : E, IntegrableOn
        (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) • fderiv ℝ (heatKernel t ⋆ g) u) (Ioi 0) volume :=
      fun u ↦ (hbound_int M hM0).mono' (hF'_meas u) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (hD1_le ht u) (exp_pos _).le)
    rw [← integral_sub (hint_D x) (hint_D y)]
    have hdiff_le : ∀ {t : ℝ}, 0 < t →
        ‖fderiv ℝ (heatKernel t ⋆ g) x - fderiv ℝ (heatKernel t ⋆ g) y‖ ≤
          C₁' * t ^ (-1 / 2 : ℝ) * ((H : ℝ) * ‖x - y‖ ^ (1 / 2 : ℝ)) := fun {t} ht ↦ by
      have hcurry : ‖fderiv ℝ (heatKernel t ⋆ g) x - fderiv ℝ (heatKernel t ⋆ g) y‖ =
          ‖iteratedFDeriv ℝ 1 (heatKernel t ⋆ g) x - iteratedFDeriv ℝ 1 (heatKernel t ⋆ g) y‖ := by
        have h1 : fderiv ℝ (heatKernel t ⋆ g) x - fderiv ℝ (heatKernel t ⋆ g) y =
            (continuousMultilinearCurryFin1 ℝ E F)
              (iteratedFDeriv ℝ 1 (heatKernel t ⋆ g) x -
                iteratedFDeriv ℝ 1 (heatKernel t ⋆ g) y) := by
          ext v; simp
        rw [h1, LinearIsometryEquiv.norm_map]
      rw [hcurry, iteratedFDeriv_heatKernel_convolution ht hg hM 1 x,
        iteratedFDeriv_heatKernel_convolution ht hg hM 1 y]
      have hint_z : ∀ u : E, Integrable (fun z : E ↦
          (iteratedFDeriv ℝ 1 (heatKernel t) z).smulRight (g (u - z))) volume := fun u ↦ by
        simpa only [ConvolutionExistsAt, ContinuousMultilinearMap.smulRightL_apply] using
          convolutionExists_of_integrable_of_ae_norm_le
            (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin 1 ↦ E) F)
            (integrable_iteratedFDeriv_heatKernel ht 1) hg hM u
      rw [← integral_sub (hint_z x) (hint_z y)]
      have hsub_z : ∀ z : E,
          (iteratedFDeriv ℝ 1 (heatKernel t) z).smulRight (g (x - z)) -
            (iteratedFDeriv ℝ 1 (heatKernel t) z).smulRight (g (y - z)) =
          (iteratedFDeriv ℝ 1 (heatKernel t) z).smulRight (g (x - z) - g (y - z)) := fun z ↦ by
        ext v; simp [smul_sub]
      simp_rw [hsub_z]
      refine (norm_integral_le_of_norm_le
        ((integrable_iteratedFDeriv_heatKernel ht 1).norm.mul_const
          ((H : ℝ) * ‖x - y‖ ^ (1 / 2 : ℝ)))
        (ae_of_all _ fun z ↦ ?_)).trans ?_
      · rw [ContinuousMultilinearMap.norm_smulRight]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hd := hH.dist_le (x - z) (y - z)
        simpa [dist_eq_norm, sub_sub_sub_cancel_right] using hd
      · rw [integral_mul_const]
        have h1 := hC₁ t ht
        rw [Nat.cast_one] at h1
        exact mul_le_mul_of_nonneg_right
          (h1.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 1) (by positivity))) (by positivity)
    refine (norm_integral_le_of_norm_le
      (hbound_int ((H : ℝ) * ‖x - y‖ ^ (1 / 2 : ℝ)) (by positivity)) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (hdiff_le ht) (exp_pos _).le
    · rw [hbound_eq ((H : ℝ) * ‖x - y‖ ^ (1 / 2 : ℝ))]
      have h1 : C₁' * I_half * lam⁻¹ * ((H : ℝ) * ‖x - y‖ ^ (1 / 2 : ℝ)) ≤
          C₁' * (I_half + 1) * lam⁻¹ * ((H : ℝ) * ‖x - y‖ ^ (1 / 2 : ℝ)) := by gcongr; linarith
      simpa [mul_assoc] using h1

end GeneralSpace

/-- Uniform `C^{1, 1/2}` Hölder modulus for `fderiv ℝ (yukawaConv lam g)` when `‖g‖ ≤ M` a.e. -/
theorem exists_norm_fderiv_yukawaConv_sub_le (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∃ C > 0, ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {lam M : ℝ} (_ : 0 < lam) {g : E → F} (_ : AEStronglyMeasurable g volume)
      (_ : ∀ᵐ y, ‖g y‖ ≤ M) (x y : E),
      ‖fderiv ℝ (yukawaConv lam g) x - fderiv ℝ (yukawaConv lam g) y‖ ≤
        C * lam ^ (-1 / 2 : ℝ) * M * ‖x - y‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨C₁, hC₁⟩ := exists_integral_norm_iteratedFDeriv_heatKernel_le (E := E) 1
  obtain ⟨C₂, hC₂⟩ := exists_integral_norm_iteratedFDeriv_heatKernel_le (E := E) 2
  set C₁' := max C₁ 1; set C₂' := max C₂ 1
  set I_34 := ∫ s in Ioi (0 : ℝ), s ^ (-3 / 4 : ℝ) * Real.exp (-s)
  have hI_nn : 0 ≤ I_34 := setIntegral_nonneg measurableSet_Ioi fun s hs ↦
    mul_nonneg (rpow_nonneg hs.le _) (exp_pos _).le
  set K := √(2 * C₁' * C₂') * (I_34 + 1)
  refine ⟨K, by positivity, fun {F} _ _ _ {lam M} hlam {g} hg hM x y ↦ ?_⟩
  obtain ⟨y₀, hy₀⟩ := hM.exists
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hy₀
  obtain ⟨_, _, hYuk⟩ := exists_hasFDerivAt_yukawaConv (E := E)
  have hder := (hYuk hlam hg hM).1
  have hD1 : ∀ {t : ℝ}, 0 < t → ∀ z : E,
      ‖fderiv ℝ (heatKernel t ⋆ g) z‖ ≤ C₁' * t ^ (-1 / 2 : ℝ) * M :=
    fun {t} ht z ↦ by
      rw [← norm_iteratedFDeriv_one]
      have h1 := hC₁ t ht; rw [Nat.cast_one] at h1
      exact (norm_iteratedFDeriv_heatKernel_convolution_le ht hM 1 z).trans
        (mul_le_mul_of_nonneg_right
          (h1.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 1) (by positivity))) hM0)
  have hD2 : ∀ {t : ℝ}, 0 < t → ∀ z : E,
      ‖fderiv ℝ (fderiv ℝ (heatKernel t ⋆ g)) z‖ ≤ C₂' * t ^ (-1 : ℝ) * M :=
    fun {t} ht z ↦ by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      have h2 := hC₂ t ht
      rw [Nat.cast_ofNat, show -(2 : ℝ) / 2 = (-1 : ℝ) by norm_num] at h2
      exact (norm_iteratedFDeriv_heatKernel_convolution_le ht hM 2 z).trans
        (mul_le_mul_of_nonneg_right
          (h2.trans (mul_le_mul_of_nonneg_right (le_max_left C₂ 1) (by positivity))) hM0)
  have hint_D : ∀ u : E, IntegrableOn
      (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) • fderiv ℝ (heatKernel t ⋆ g) u)
      (Ioi 0) volume :=
    fun u ↦ ((integrableOn_rpow_mul_exp_Ioi (a := -1 / 2) (c := lam ^ 2) (by norm_num)
      (sq_pos_of_pos hlam)).const_mul (C₁' * M)).mono'
      ((continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.smul
        (aestronglyMeasurable_fderiv_heatKernel_convolution hg M hM u)) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
      exact (mul_le_mul_of_nonneg_left (hD1 ht u) (exp_pos _).le).trans_eq (by ring))
  rw [(hder x).fderiv, (hder y).fderiv, ← integral_sub (hint_D x) (hint_D y)]
  have hdiff_t : ∀ {t : ℝ}, 0 < t →
      ‖fderiv ℝ (heatKernel t ⋆ g) x - fderiv ℝ (heatKernel t ⋆ g) y‖ ≤
      √(2 * C₁' * C₂') * M * ‖x - y‖ ^ (1 / 2 : ℝ) * t ^ (-3 / 4 : ℝ) :=
    fun {t} ht ↦ by
      have hA1 : ‖fderiv ℝ (heatKernel t ⋆ g) x - fderiv ℝ (heatKernel t ⋆ g) y‖ ≤
          2 * C₁' * M * t ^ (-1 / 2 : ℝ) :=
        (norm_sub_le _ _).trans (by linarith [hD1 ht x, hD1 ht y])
      have hA2 : ‖fderiv ℝ (heatKernel t ⋆ g) x - fderiv ℝ (heatKernel t ⋆ g) y‖ ≤
          C₂' * M * ‖x - y‖ * t ^ (-1 : ℝ) := by
        have hd_df : Differentiable ℝ (fderiv ℝ (heatKernel t ⋆ g)) :=
          (contDiff_succ_iff_fderiv.mp
            ((contDiff_heatKernel_convolution ht hM).of_le (by simp))).2.2.differentiable
            one_ne_zero
        exact (Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hd_df z)
          (fun z _ ↦ hD2 ht z) convex_univ (mem_univ y) (mem_univ x)).trans_eq (by ring)
      have hrpow_t : t ^ (-1 / 2 : ℝ) * t ^ (-1 : ℝ) = (t ^ (-3 / 4 : ℝ)) ^ 2 := by
        rw [sq, ← rpow_add ht, ← rpow_add ht]; congr 1; norm_num
      have hrpow_xy : (‖x - y‖ ^ (1 / 2 : ℝ)) ^ 2 = ‖x - y‖ := by
        rw [sq, ← rpow_add' (norm_nonneg _) (by norm_num),
          show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, rpow_one]
      have hsq : ‖fderiv ℝ (heatKernel t ⋆ g) x - fderiv ℝ (heatKernel t ⋆ g) y‖ ^ 2 ≤
          (√(2 * C₁' * C₂') * M * ‖x - y‖ ^ (1 / 2 : ℝ) * t ^ (-3 / 4 : ℝ)) ^ 2 := by
        calc _ ≤ (2 * C₁' * M * t ^ (-1 / 2 : ℝ)) *
                (C₂' * M * ‖x - y‖ * t ^ (-1 : ℝ)) := by
              simpa [sq] using mul_le_mul hA1 hA2 (norm_nonneg _) (by positivity)
          _ = (√(2 * C₁' * C₂')) ^ 2 * M ^ 2 * (‖x - y‖ ^ (1 / 2 : ℝ)) ^ 2 *
                (t ^ (-3 / 4 : ℝ)) ^ 2 := by
              rw [Real.sq_sqrt (by positivity), hrpow_xy, ← hrpow_t]; ring
          _ = _ := by ring
      nlinarith [norm_nonneg (fderiv ℝ (heatKernel t ⋆ g) x - fderiv ℝ (heatKernel t ⋆ g) y),
        show 0 ≤ √(2 * C₁' * C₂') * M * ‖x - y‖ ^ (1 / 2 : ℝ) * t ^ (-3 / 4 : ℝ) by
          positivity]
  set c := √(2 * C₁' * C₂') * M * ‖x - y‖ ^ (1 / 2 : ℝ)
  have hbound_int : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) * (c * t ^ (-3 / 4 : ℝ))) (Ioi 0) volume :=
    ((integrableOn_rpow_mul_exp_Ioi (a := -3 / 4) (c := lam ^ 2) (by norm_num)
      (sq_pos_of_pos hlam)).const_mul c).congr (ae_of_all _ fun _ ↦ by ring)
  refine (norm_integral_le_of_norm_le hbound_int ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (hdiff_t ht) (exp_pos _).le
  · have heq : (∫ t in Ioi (0 : ℝ), Real.exp (-lam ^ 2 * t) * (c * t ^ (-3 / 4 : ℝ))) =
        c * ∫ t in Ioi (0 : ℝ), t ^ (-3 / 4 : ℝ) * Real.exp (-lam ^ 2 * t) := by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
    have hlam_pow : (lam ^ 2) ^ (-((-3 / 4 : ℝ) + 1)) = lam ^ (-1 / 2 : ℝ) := by
      rw [show -((-3 / 4 : ℝ) + 1) = -(1 / 4 : ℝ) by norm_num, ← rpow_natCast lam 2,
        ← rpow_mul hlam.le, Nat.cast_ofNat]; congr 1; norm_num
    rw [heq, integral_rpow_mul_exp_Ioi_eq (sq_pos_of_pos hlam), hlam_pow]
    calc c * (lam ^ (-1 / 2 : ℝ) * I_34) ≤ c * (lam ^ (-1 / 2 : ℝ) * (I_34 + 1)) := by
          gcongr; linarith
      _ = K * lam ^ (-1 / 2 : ℝ) * M * ‖x - y‖ ^ (1 / 2 : ℝ) := by dsimp [K, c]; ring

end Papers.arxiv_1610_09062
