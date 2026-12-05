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

public import Papers.arxiv_1603_06085.BoundaryCarlesonMain
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.InnerProductSpace.Coercive

/-!
# Invertibility of Nonnegative-Symbol Toeplitz Operators (`arXiv:1603.06085v1`)

Formalizes Theorem 4.2 (`\label{invertibility1}`), Theorem 4.4 (`\label{invertibility2}`), and
Corollary 4.5 (`\label{invertibility3}`) of Zipeng Wang and Xianfeng Zhao, *Toeplitz operators on
the weighted harmonic Bergman spaces* (`arXiv:1603.06085v1`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1603_06085

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate

/-! ### 3. Theorems 4.2, 4.4, and Corollary 4.5: Invertibility of Nonnegative Toeplitz Operators -/

/-- Essential invertibility of `b : ℂ → ℂ` in the Banach algebra `L^∞(ω_α)`. -/
def IsInvertibleInLInf (α : ℝ) (b : ℂ → ℂ) : Prop :=
  MemLp b ∞ (Complex.diskWeightMeasure (Complex.standardRadialWeight α)) ∧
    ∃ ψ : ℂ → ℂ, MemLp ψ ∞ (Complex.diskWeightMeasure (Complex.standardRadialWeight α)) ∧
      ∀ᵐ z ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α), b z * ψ z = 1

/-- Definitional expansion of `IsInvertibleInLInf`. -/
theorem isInvertibleInLInf_def (α : ℝ) (b : ℂ → ℂ) :
    IsInvertibleInLInf α b =
      (MemLp b ∞ (Complex.diskWeightMeasure (Complex.standardRadialWeight α)) ∧
        ∃ ψ : ℂ → ℂ, MemLp ψ ∞ (Complex.diskWeightMeasure (Complex.standardRadialWeight α)) ∧
          ∀ᵐ z ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α), b z * ψ z = 1) := by
  unfold IsInvertibleInLInf; rfl

/-- Equivalence characterization for `IsInvertibleInLInf`. -/
@[simp] theorem isInvertibleInLInf_iff (α : ℝ) (b : ℂ → ℂ) :
    IsInvertibleInLInf α b ↔
      MemLp b ∞ (Complex.diskWeightMeasure (Complex.standardRadialWeight α)) ∧
        ∃ ψ : ℂ → ℂ, MemLp ψ ∞ (Complex.diskWeightMeasure (Complex.standardRadialWeight α)) ∧
          ∀ᵐ z ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α), b z * ψ z = 1 :=
  (isInvertibleInLInf_def α b).to_iff

private lemma coercive_of_isPositive_isInvertible {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}
    (hpos : T.IsPositive) (hinv : T.IsInvertible) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : H, δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_ℂ := by
  obtain ⟨R, hR_sa, -, hRR⟩ := CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts
    hpos.isSelfAdjoint hpos.spectrumRestricts
  set B : ℝ := ‖T.inverse‖ * ‖R‖ + 1
  have hB : 0 < B := lt_add_of_le_of_pos (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_lt_one
  refine ⟨(B ^ 2)⁻¹, inv_pos.mpr (sq_pos_of_pos hB), fun x ↦ ?_⟩
  have hTx : T x = R (R x) := (DFunLike.congr_fun hRR x).symm
  have hnorm_x : ‖x‖ ≤ B * ‖R x‖ := by
    have hx_eq : x = T.inverse (R (R x)) := by
      rw [← hTx, hinv.inverse_apply_self]
    calc ‖x‖ = ‖T.inverse (R (R x))‖ := congrArg norm hx_eq
      _ ≤ ‖T.inverse‖ * ‖R (R x)‖ := T.inverse.le_opNorm _
      _ ≤ ‖T.inverse‖ * (‖R‖ * ‖R x‖) :=
          mul_le_mul_of_nonneg_left (R.le_opNorm _) (norm_nonneg _)
      _ ≤ B * ‖R x‖ := by dsimp [B]; nlinarith [norm_nonneg (R x)]
  have hre : ‖R x‖ ^ 2 = RCLike.re ⟪x, T x⟫_ℂ := by
    have hs : ⟪R x, R x⟫_ℂ = ⟪x, R (R x)⟫_ℂ := hR_sa.isSymmetric x (R x)
    rw [hTx, ← hs, inner_self_eq_norm_sq]
  rw [inv_mul_le_iff₀ (sq_pos_of_pos hB), ← hre, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg x) hnorm_x 2

private lemma continuousOn_analyticStandardKernel_pair (α : ℝ) :
    ∀ {z₀ ζ : ℂ}, ζ ∈ Metric.ball (0 : ℂ) 1 → z₀ ∈ Metric.ball (0 : ℂ) 1 →
      ContinuousAt (fun z ↦ Complex.analyticStandardKernel α z ζ) z₀ ∧
      ContinuousOn (fun w ↦ Complex.analyticStandardKernel α z₀ w) (Metric.ball (0 : ℂ) 1) :=
  fun {z₀ ζ} hζ hz₀ ↦ by
    refine ⟨?_, fun w hw ↦ ?_⟩
    · have hd : DifferentiableAt ℂ (fun w : ℂ ↦ (1 - w * ζ) ^ (-((2 + α : ℝ) : ℂ))) (star z₀) :=
        ((differentiableAt_const (1 : ℂ)).sub
          ((differentiableAt_id (𝕜 := ℂ)).mul (differentiableAt_const ζ))).cpow_const
            (Complex.ball_one_subset_slitPlane (mem_ball_iff_norm.mpr <| by
              change ‖(1 - star z₀ * ζ) - 1‖ < 1
              rw [show (1 : ℂ) - star z₀ * ζ - 1 = -(star z₀ * ζ) by ring,
                norm_neg, norm_mul, norm_star]
              nlinarith [norm_nonneg z₀, norm_nonneg ζ,
                mem_ball_zero_iff.mp hz₀, mem_ball_zero_iff.mp hζ]))
      simpa only [Complex.analyticStandardKernel_def, Function.comp_def] using
        hd.continuousAt.comp continuous_star.continuousAt
    · simp_rw [Complex.analyticStandardKernel_def]
      have hd : DifferentiableAt ℂ (fun y : ℂ ↦ (1 - star z₀ * y) ^ (-((2 + α : ℝ) : ℂ))) w :=
        ((differentiableAt_const (1 : ℂ)).sub
          ((differentiableAt_const (star z₀)).mul
            (differentiableAt_id (𝕜 := ℂ)))).cpow_const
              (Complex.ball_one_subset_slitPlane (mem_ball_iff_norm.mpr <| by
                change ‖(1 - star z₀ * w) - 1‖ < 1
                rw [show (1 : ℂ) - star z₀ * w - 1 = -(star z₀ * w) by ring,
                  norm_neg, norm_mul, norm_star]
                nlinarith [norm_nonneg z₀, norm_nonneg w,
                  mem_ball_zero_iff.mp hz₀, mem_ball_zero_iff.mp hw]))
      exact hd.differentiableWithinAt.continuousWithinAt

private lemma continuousOn_berezin_of_kernel (α : ℝ) [Fact (-1 < α)] {φ : ℂ → ℂ}
    (hφ : MemLp φ ∞ (Complex.diskWeightMeasure (Complex.standardRadialWeight α)))
    (K : ℂ → ℂ → ℂ) (D : ℂ → ℝ)
    (hK_cont_z : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ∀ z₀ ∈ Metric.ball (0 : ℂ) 1,
      ContinuousAt (fun z ↦ K z ζ) z₀)
    (hK_cont_w : ∀ z ∈ Metric.ball (0 : ℂ) 1, ContinuousOn (K z) (Metric.ball (0 : ℂ) 1))
    (hK_bd : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∃ C_r ≥ 0, ∀ z ∈ Metric.ball (0 : ℂ) r,
      ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖K z ζ‖ ^ 2 ≤ C_r)
    (hD_cont : ContinuousOn D (Metric.ball (0 : ℂ) 1))
    (hD_pos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < D z) :
    ContinuousOn (fun z ↦ ((D z : ℝ) : ℂ)⁻¹ *
      ∫ ζ, φ ζ * ((‖K z ζ‖ ^ 2 : ℝ) : ℂ)
        ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α))
      (Metric.ball (0 : ℂ) 1) := by
  set μ := Complex.diskWeightMeasure (Complex.standardRadialWeight α)
  set M_φ : ℝ := (eLpNorm φ ∞ μ).toReal
  have hae_φ : ∀ᵐ ζ ∂μ, ‖φ ζ‖ ≤ M_φ := (ae_le_eLpNormEssSup (f := φ) (μ := μ)).mono fun ζ hζ ↦ by
    have ht : eLpNormEssSup φ μ ≠ ∞ :=
      (eLpNorm_exponent_top hφ.aestronglyMeasurable).symm ▸ hφ.eLpNorm_lt_top.ne
    simpa [M_φ, eLpNorm_exponent_top hφ.aestronglyMeasurable] using ENNReal.toReal_mono ht hζ
  have hD_inv : ContinuousOn (fun z ↦ ((D z : ℝ) : ℂ)⁻¹) (Metric.ball (0 : ℂ) 1) :=
    (Complex.continuous_ofReal.comp_continuousOn hD_cont).inv₀ fun z hz ↦
      Complex.ofReal_ne_zero.mpr (hD_pos z hz).ne'
  refine hD_inv.mul fun z₀ hz₀ ↦ ContinuousAt.continuousWithinAt ?_
  have hz₀_n : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  set r : ℝ := (1 + ‖z₀‖) / 2
  have hr_oo : r ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [r]; linarith [norm_nonneg z₀], by dsimp [r]; linarith⟩
  have hz₀_r : z₀ ∈ Metric.ball (0 : ℂ) r := by rw [mem_ball_zero_iff]; dsimp [r]; linarith
  obtain ⟨C_r, hCr_nn, hCr⟩ := hK_bd r hr_oo
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ (M_φ + 1) * C_r) ?_ ?_ (integrable_const _) ?_
  · filter_upwards [isOpen_ball.mem_nhds hz₀_r] with z hz
    have hzb : z ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hr_oo.2.le hz
    exact hφ.aestronglyMeasurable.mul
      (Complex.aestronglyMeasurable_diskWeightMeasure_of_continuousOn _
        (Complex.continuous_ofReal.comp_continuousOn ((hK_cont_w z hzb).norm.pow 2)))
  · filter_upwards [isOpen_ball.mem_nhds hz₀_r] with z hz
    filter_upwards [hae_φ, Complex.ae_mem_ball_diskWeightMeasure _] with ζ hζ_φ hζ_b
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul (by linarith) (hCr z hz ζ hζ_b) (sq_nonneg _) (by linarith [norm_nonneg (φ ζ)])
  · filter_upwards [Complex.ae_mem_ball_diskWeightMeasure _] with ζ hζ_b
    exact continuousAt_const.mul
      (Complex.continuous_ofReal.continuousAt.comp (((hK_cont_z ζ hζ_b z₀ hz₀).norm).pow 2))

private lemma exists_lower_of_isInvertibleInLInf_continuousOn (α : ℝ) [Fact (-1 < α)]
    {b : ℂ → ℂ} (hb_cont : ContinuousOn b (Metric.ball (0 : ℂ) 1))
    (hb_nn : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 ≤ (b z).re ∧ (b z).im = 0)
    (hinv : IsInvertibleInLInf α b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, δ ≤ (b z).re := by
  set μ := Complex.diskWeightMeasure (Complex.standardRadialWeight α)
  obtain ⟨_, ψ, hψ, hmul⟩ := (isInvertibleInLInf_iff α b).mp hinv
  set M : ℝ := (eLpNorm ψ ∞ μ).toReal + 1
  have hM_pos : 0 < M := lt_add_of_le_of_pos ENNReal.toReal_nonneg zero_lt_one
  have hae_ψ : ∀ᵐ z ∂μ, ‖ψ z‖ ≤ M := (ae_le_eLpNormEssSup (f := ψ) (μ := μ)).mono fun z hz ↦ by
    have ht : eLpNormEssSup ψ μ ≠ ∞ :=
      (eLpNorm_exponent_top hψ.aestronglyMeasurable).symm ▸ hψ.eLpNorm_lt_top.ne
    have hle : (eLpNormEssSup ψ μ).toReal ≤ (eLpNorm ψ ∞ μ).toReal := by
      rw [eLpNorm_exponent_top hψ.aestronglyMeasurable]
    have htr := ENNReal.toReal_mono ht hz
    rw [toReal_eNorm] at htr
    dsimp [M]; linarith
  have hae_lo : ∀ᵐ z ∂μ, M⁻¹ ≤ (b z).re := by
    filter_upwards [hmul, hae_ψ, Complex.ae_mem_ball_diskWeightMeasure _] with z h1 h2 hzb
    have hbz : b z = ((b z).re : ℂ) := Complex.ext rfl (hb_nn z hzb).2
    have hnorm : (1 : ℝ) = |(b z).re| * ‖ψ z‖ := by
      have hn := congrArg norm h1
      rwa [norm_one, norm_mul, hbz, Complex.norm_real, Real.norm_eq_abs, eq_comm] at hn
    rw [abs_of_nonneg (hb_nn z hzb).1] at hnorm
    rw [inv_le_iff_one_le_mul₀ hM_pos]
    calc (1 : ℝ) = (b z).re * ‖ψ z‖ := hnorm
      _ ≤ (b z).re * M := mul_le_mul_of_nonneg_left h2 (hb_nn z hzb).1
  refine ⟨M⁻¹, inv_pos.mpr hM_pos, fun z₀ hz₀ ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have hcont_re : ContinuousOn (fun z ↦ (b z).re) (Metric.ball (0 : ℂ) 1) :=
    Complex.continuous_re.comp_continuousOn hb_cont
  obtain ⟨U, hU_open, hz₀U, hU_sub⟩ := mem_nhdsWithin.mp
    (hcont_re z₀ hz₀ (Iio_mem_nhds hlt))
  set V : Set ℂ := U ∩ Metric.ball (0 : ℂ) 1
  have hV_open : IsOpen V := hU_open.inter isOpen_ball
  obtain ⟨ρ, hρ_pos, hball_V⟩ := Metric.isOpen_iff.mp hV_open z₀ ⟨hz₀U, hz₀⟩
  have hμ_pos : 0 < μ (Metric.ball z₀ ρ) := by
    dsimp only [μ]; rw [Complex.diskWeightMeasure_def]
    have ha_pos : 0 < Complex.diskAreaMeasure (Metric.ball z₀ ρ) := by
      rw [diskAreaMeasure_ball_of_subset hρ_pos.le (hball_V.trans inter_subset_right)]
      exact ENNReal.ofReal_pos.mpr (sq_pos_of_pos hρ_pos)
    by_contra h0
    have h0' := le_antisymm (not_lt.mp h0) zero_le
    rw [withDensity_apply _ isOpen_ball.measurableSet, lintegral_eq_zero_iff'
      (Complex.IsAdmissibleDiskWeight.aemeasurable
        (w := Complex.standardRadialWeight α)).restrict] at h0'
    have hae_zero : ∀ᵐ z ∂Complex.diskAreaMeasure.restrict (Metric.ball z₀ ρ), False := by
      filter_upwards [h0', ae_restrict_of_ae (Complex.IsAdmissibleDiskWeight.ae_pos
        (w := Complex.standardRadialWeight α))] with z hz1 hz2
      exact hz2.ne' hz1
    rw [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hae_zero
    exact ha_pos.ne' hae_zero
  have hae_ball : ∀ᵐ z ∂μ.restrict (Metric.ball z₀ ρ), M⁻¹ ≤ (b z).re ∧ (b z).re < M⁻¹ := by
    filter_upwards [ae_restrict_of_ae hae_lo, ae_restrict_mem isOpen_ball.measurableSet]
      with z h1 hz_b
    exact ⟨h1, hU_sub (hball_V hz_b)⟩
  have hempty : ∀ᵐ _z ∂μ.restrict (Metric.ball z₀ ρ), False :=
    hae_ball.mono fun _ ⟨h1, h2⟩ ↦ not_lt_of_ge h1 h2
  rw [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hempty
  exact hμ_pos.ne' hempty

-- Unified `(2) => (3)` kernel-localization engine for Theorems 4.2 and 4.4
private lemma exists_superlevel_boundaryBallDensity_of_berezin_lower (α : ℝ) [Fact (-1 < α)]
    {φ : ℂ → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 ≤ φ z)
    (hφ_mem : MemLp (fun z ↦ (φ z : ℂ)) ∞
      (Complex.diskWeightMeasure (Complex.standardRadialWeight α)))
    (K : ℂ → ℂ → ℂ) (D : ℂ → ℝ)
    (hK_meas : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ContinuousOn (K z) (Metric.ball (0 : ℂ) 1))
    (hD_bounds : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (1 - ‖z‖ ^ 2) ^ (-(2 + α)) ≤ D z ∧ D z ≤ 2 * (1 - ‖z‖ ^ 2) ^ (-(2 + α)))
    (hK_int_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ∫ ζ, ‖K z ζ‖ ^ 2 ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α) = D z)
    (hK_rot : ∀ (u z ζ : ℂ), ‖u‖ = 1 → K (u * z) (u * ζ) = K z ζ)
    (hK_test_int : ∀ z₀ ∈ Metric.ball (0 : ℂ) 1,
      IntegrableOn (fun ζ ↦ ‖(Real.sqrt (1 + α) : ℂ) * K z₀ ζ *
        ((1 - ‖z₀‖ ^ 2) ^ ((2 + α) / 2) : ℝ)‖ ^ 2 * (1 - ‖ζ‖) ^ α)
        (Metric.ball (0 : ℂ) 1) Complex.diskAreaMeasure)
    (hK_dk : ∀ γ : ℝ, (α < 0 → γ ∈ Set.Ioo 1 (-α⁻¹)) → ∀ {ε : ℝ}, 0 < ε →
      ∃ s ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0, ∀ (t : ℝ), t ∈ Set.Ioo 0 1 →
        ∀ (G : Set ℂ), MeasurableSet G →
        let β : ℝ := if 0 ≤ α then 1 else 1 - 1 / γ
        let z₀ : ℂ := ((1 - s * t : ℝ) : ℂ)
        let f : ℂ → ℂ := fun ζ ↦ (Real.sqrt (1 + α) : ℂ) * K z₀ ζ *
          ((1 - ‖z₀‖ ^ 2) ^ ((2 + α) / 2) : ℝ)
        (∫ ζ in Metric.ball (0 : ℂ) 1 \ Metric.ball (1 : ℂ) t,
            ‖f ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α ∂Complex.diskAreaMeasure < ε) ∧
          (∫ ζ in G ∩ Metric.ball (1 : ℂ) t,
            ‖f ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α ∂Complex.diskAreaMeasure ≤
              C * (Complex.diskAreaMeasure.real (G ∩ Metric.ball (1 : ℂ) t) /
                Complex.diskAreaMeasure.real
                  (Metric.ball (0 : ℂ) 1 ∩ Metric.ball (1 : ℂ) t)) ^ β))
    {δ : ℝ} (hδ : 0 < δ)
    (hber_lo : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      δ ≤ (D z)⁻¹ * ∫ ζ, φ ζ * ‖K z ζ‖ ^ 2
        ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α)) :
    ∃ r_lvl : ℝ, 0 < r_lvl ∧ ∃ δ' ∈ Set.Ioo (0 : ℝ) 1,
      HasBoundaryBallDensity δ' {z ∈ Metric.ball (0 : ℂ) 1 | r_lvl < φ z} := by
  have hα : -1 < α := Fact.out
  have hα1 : 0 < 1 + α := by linarith
  set μ := Complex.diskWeightMeasure (Complex.standardRadialWeight α)
  set M_φ : ℝ := (eLpNorm (fun z ↦ (φ z : ℂ)) ∞ μ).toReal + 1
  have hMφ_pos : 0 < M_φ := lt_add_of_le_of_pos ENNReal.toReal_nonneg zero_lt_one
  have hae_φ_le : ∀ᵐ ζ ∂μ, φ ζ ≤ M_φ :=
    (ae_le_eLpNormEssSup (f := fun z ↦ (φ z : ℂ)) (μ := μ)).mono fun ζ hζ ↦ by
      have ht : eLpNormEssSup (fun z ↦ (φ z : ℂ)) μ ≠ ∞ :=
        (eLpNorm_exponent_top hφ_mem.aestronglyMeasurable).symm ▸ hφ_mem.eLpNorm_lt_top.ne
      have htr := ENNReal.toReal_mono ht hζ
      rw [← eLpNorm_exponent_top hφ_mem.aestronglyMeasurable, toReal_eNorm,
        Complex.norm_real, Real.norm_eq_abs] at htr
      dsimp [M_φ]; linarith [le_abs_self (φ ζ)]
  -- Rescaled symbol `ψ = M_φ⁻¹ * φ` satisfies `0 ≤ ψ ≤ 1` `μ`-a.e. and Berezin lower bound `δ₀`
  set ψ : ℂ → ℝ := fun z ↦ M_φ⁻¹ * φ z
  set δ₀ : ℝ := M_φ⁻¹ * δ
  have hδ₀_pos : 0 < δ₀ := mul_pos (inv_pos.mpr hMφ_pos) hδ
  set r_lvl : ℝ := (δ₀ / 4) * M_φ
  have hrlvl_pos : 0 < r_lvl := by dsimp [r_lvl]; positivity
  set G : Set ℂ := {z ∈ Metric.ball (0 : ℂ) 1 | r_lvl < φ z}
  have hGm : MeasurableSet G :=
    isOpen_ball.measurableSet.inter (measurableSet_lt measurable_const hφ_meas)
  have hG_ψ : G = {z ∈ Metric.ball (0 : ℂ) 1 | δ₀ / 4 < ψ z} := by
    ext z; simp only [G, ψ, r_lvl, Set.mem_ofPred_eq]
    exact and_congr_right fun _ ↦
      ⟨fun h ↦ by
        have hm := mul_lt_mul_of_pos_left h (inv_pos.mpr hMφ_pos)
        rwa [mul_comm (δ₀ / 4) M_φ, inv_mul_cancel_left₀ hMφ_pos.ne'] at hm,
       fun h ↦ by
        have hm := mul_lt_mul_of_pos_right h hMφ_pos
        rwa [mul_right_comm, inv_mul_cancel₀ hMφ_pos.ne', one_mul] at hm⟩
  set M_fac : ℝ := max 1 ((2 : ℝ) ^ α)
  have hMfac_pos : 0 < M_fac := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set γ : ℝ := if α < 0 then (1 + -α⁻¹) / 2 else 2
  have hγ_cond : α < 0 → γ ∈ Set.Ioo 1 (-α⁻¹) := fun hα_neg ↦ by
    have hm := mul_lt_mul_of_neg_left (by linarith : -1 < α) (inv_lt_zero.mpr hα_neg)
    rw [mul_neg_one, inv_mul_cancel₀ hα_neg.ne] at hm
    dsimp [γ]
    rw [show (if α < 0 then (1 + -α⁻¹) / 2 else 2) = (1 + -α⁻¹) / 2 by split_ifs; rfl]
    exact ⟨by linarith, by linarith⟩
  set β : ℝ := if 0 ≤ α then 1 else 1 - 1 / γ
  have hβ_pos : 0 < β := by
    dsimp [β]; split_ifs with hα0
    · exact zero_lt_one
    · push Not at hα0; rw [one_div]; linarith [inv_lt_one_of_one_lt₀ (hγ_cond hα0).1]
  set ε : ℝ := δ₀ / (2 * M_fac)
  have hε_pos : 0 < ε := div_pos hδ₀_pos (by positivity)
  obtain ⟨s, hs, C_dk, hC_dk, hdk⟩ := hK_dk γ hγ_cond hε_pos
  set δ_sm : ℝ := min (1 / 2) ((δ₀ / (4 * M_fac * C_dk)) ^ β⁻¹)
  have hδ_sm_pos : 0 < δ_sm :=
    lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hsmall : ∀ (u : ℂ) (t : ℝ), ‖u‖ = 1 → t ∈ Set.Ioo (0 : ℝ) 1 →
      δ_sm * Complex.diskAreaMeasure.real (Metric.ball (0 : ℂ) 1 ∩ Metric.ball u t) ≤
        Complex.diskAreaMeasure.real (G ∩ Metric.ball u t) := fun u t hu ht ↦ by
    set z₀ : ℂ := ((1 - s * t : ℝ) : ℂ)
    have hz₀_mem : z₀ ∈ Metric.ball (0 : ℂ) 1 := (boundaryTestPoint_mem hs ht).2.2
    set z : ℂ := u * z₀
    have hz_mem : z ∈ Metric.ball (0 : ℂ) 1 := by
      dsimp [z]; rw [mem_ball_zero_iff, norm_mul, hu, one_mul]; exact mem_ball_zero_iff.mp hz₀_mem
    have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by
      have hn := mem_ball_zero_iff.mp hz_mem; nlinarith [norm_nonneg z]
    rcases hD_bounds z hz_mem with ⟨hD_lo, hD_hi⟩
    have hDz_pos : 0 < D z := lt_of_lt_of_le (Real.rpow_pos_of_pos h1z_pos _) hD_lo
    -- Integrability of `‖K z ·‖^2` and `ψ · * ‖K z ·‖^2` against `μ`
    have hint_K : Integrable (fun ζ ↦ ‖K z ζ‖ ^ 2) μ := by
      have htest := hK_test_int z hz_mem
      have hsc_pos : 0 < ((Real.sqrt (1 + α)) * (1 - ‖z‖ ^ 2) ^ ((2 + α) / 2)) ^ 2 :=
        sq_pos_of_pos (mul_pos (Real.sqrt_pos_of_pos hα1) (Real.rpow_pos_of_pos h1z_pos _))
      have hm_K : AEStronglyMeasurable (fun ζ ↦ ‖K z ζ‖ ^ 2) μ :=
        Complex.aestronglyMeasurable_diskWeightMeasure_of_continuousOn _
          ((hK_meas z hz_mem).norm.pow 2)
      refine ⟨hm_K, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      dsimp only [μ]
      rw [Complex.diskWeightMeasure_def, lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _
        (Complex.IsAdmissibleDiskWeight.aemeasurable (w := Complex.standardRadialWeight α))
        (Complex.IsAdmissibleDiskWeight.ae_lt_top (w := Complex.standardRadialWeight α))]
      have hfin := htest.hasFiniteIntegral
      rw [hasFiniteIntegral_iff_eNorm] at hfin
      set C_sc : ℝ :=
        (1 + α) * M_fac * (((Real.sqrt (1 + α)) * (1 - ‖z‖ ^ 2) ^ ((2 + α) / 2)) ^ 2)⁻¹
      have hle_pt : ∀ᵐ ζ ∂Complex.diskAreaMeasure,
          Complex.standardRadialWeight α ζ * ‖‖K z ζ‖ ^ 2‖ₑ ≤
            ENNReal.ofReal C_sc *
              ‖‖(Real.sqrt (1 + α) : ℂ) * K z ζ *
                ((1 - ‖z‖ ^ 2) ^ ((2 + α) / 2) : ℝ)‖ ^ 2 * (1 - ‖ζ‖) ^ α‖ₑ := by
        filter_upwards [Complex.ae_mem_ball_diskAreaMeasure] with ζ hζ
        have h1ζ : 0 ≤ 1 - ‖ζ‖ := sub_nonneg.mpr (mem_ball_zero_iff.mp hζ).le
        have h1ζ2 : 0 ≤ 1 - ‖ζ‖ ^ 2 := by
          have := mem_ball_zero_iff.mp hζ; nlinarith [norm_nonneg ζ]
        rw [Complex.standardRadialWeight_apply α ζ, Real.eNorm_eq_ofReal_abs,
          Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _),
          abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg h1ζ _)),
          ← ENNReal.ofReal_mul (mul_nonneg hα1.le (Real.rpow_nonneg h1ζ2 _)),
          ← ENNReal.ofReal_mul (by dsimp [C_sc]; positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hnorm_test : ‖(Real.sqrt (1 + α) : ℂ) * K z ζ *
              ((1 - ‖z‖ ^ 2) ^ ((2 + α) / 2) : ℝ)‖ ^ 2 =
            ((Real.sqrt (1 + α)) * (1 - ‖z‖ ^ 2) ^ ((2 + α) / 2)) ^ 2 * ‖K z ζ‖ ^ 2 := by
          simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.norm_of_nonneg (Real.rpow_nonneg h1z_pos.le _)]; ring
        rw [hnorm_test]
        have hw_fac := (one_sub_norm_rpow_le_factor α hζ).2
        calc (1 + α) * (1 - ‖ζ‖ ^ 2) ^ α * ‖K z ζ‖ ^ 2
            ≤ (1 + α) * (M_fac * (1 - ‖ζ‖) ^ α) * ‖K z ζ‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw_fac hα1.le) (sq_nonneg _)
          _ = C_sc * (((Real.sqrt (1 + α)) * (1 - ‖z‖ ^ 2) ^ ((2 + α) / 2)) ^ 2 *
                ‖K z ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α) := by
              dsimp [C_sc]
              set S2 := ((Real.sqrt (1 + α)) * (1 - ‖z‖ ^ 2) ^ ((2 + α) / 2)) ^ 2
              calc (1 + α) * (M_fac * (1 - ‖ζ‖) ^ α) * ‖K z ζ‖ ^ 2
                  = ((1 + α) * M_fac * (S2⁻¹ * S2)) * ‖K z ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α := by
                    rw [inv_mul_cancel₀ hsc_pos.ne']; ring
                _ = (1 + α) * M_fac * S2⁻¹ * (S2 * ‖K z ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α) := by ring
      have hl_ball : ∫⁻ ζ,
            ‖‖(Real.sqrt (1 + α) : ℂ) * K z ζ *
              ((1 - ‖z‖ ^ 2) ^ ((2 + α) / 2) : ℝ)‖ ^ 2 * (1 - ‖ζ‖) ^ α‖ₑ ∂Complex.diskAreaMeasure =
          ∫⁻ ζ in Metric.ball (0 : ℂ) 1,
            ‖‖(Real.sqrt (1 + α) : ℂ) * K z ζ *
              ((1 - ‖z‖ ^ 2) ^ ((2 + α) / 2) : ℝ)‖ ^ 2 * (1 - ‖ζ‖) ^ α‖ₑ
                ∂Complex.diskAreaMeasure := by
        rw [Measure.restrict_eq_self_of_ae_mem Complex.ae_mem_ball_diskAreaMeasure]
      exact (lintegral_mono_ae hle_pt).trans_lt <| by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hl_ball]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
    have hae_ψ_01 : ∀ᵐ ζ ∂μ, 0 ≤ ψ ζ ∧ ψ ζ ≤ 1 := by
      filter_upwards [hae_φ_le, Complex.ae_mem_ball_diskWeightMeasure _] with ζ hle hζb
      refine ⟨mul_nonneg (inv_nonneg.mpr hMφ_pos.le) (hφ_nn ζ hζb), ?_⟩
      dsimp [ψ]; rw [inv_mul_le_iff₀ hMφ_pos, mul_one]; exact hle
    have hint_ψK : Integrable (fun ζ ↦ ψ ζ * ‖K z ζ‖ ^ 2) μ := by
      refine hint_K.mono' ((hφ_meas.const_mul _).aestronglyMeasurable.mul hint_K.1) ?_
      filter_upwards [hae_ψ_01] with ζ ⟨h0, h1⟩
      rw [Real.norm_of_nonneg (mul_nonneg h0 (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) h1
    -- Berezin lower bound for `ψ`: `δ₀ ≤ (D z)⁻¹ * ∫ ψ * ‖K z ·‖^2 ∂μ`
    have hber_ψ : δ₀ ≤ (D z)⁻¹ * ∫ ζ, ψ ζ * ‖K z ζ‖ ^ 2 ∂μ := by
      have h1 : ∫ ζ, ψ ζ * ‖K z ζ‖ ^ 2 ∂μ = M_φ⁻¹ * ∫ ζ, φ ζ * ‖K z ζ‖ ^ 2 ∂μ := by
        dsimp [ψ]; simp_rw [mul_assoc]; exact integral_const_mul _ _
      rw [h1, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hber_lo z hz_mem) (inv_nonneg.mpr hMφ_pos.le)
    -- Split `μ` into `G` and `Gᶜ`: `∫_{Gᶜ} ψ * ‖K z ·‖^2 ∂μ ≤ (δ₀ / 4) * D z`
    have hGc_le : ∫ ζ in Gᶜ, ψ ζ * ‖K z ζ‖ ^ 2 ∂μ ≤ (δ₀ / 4) * D z := by
      have hae_Gc : ∀ᵐ ζ ∂μ.restrict Gᶜ, ψ ζ * ‖K z ζ‖ ^ 2 ≤ (δ₀ / 4) * ‖K z ζ‖ ^ 2 := by
        filter_upwards [ae_restrict_mem hGm.compl,
          ae_restrict_of_ae (Complex.ae_mem_ball_diskWeightMeasure _)] with ζ hζGc hζb
        have hle_q : ψ ζ ≤ δ₀ / 4 := by
          rw [hG_ψ] at hζGc
          exact not_lt.mp fun hgt ↦ hζGc ⟨hζb, hgt⟩
        exact mul_le_mul_of_nonneg_right hle_q (sq_nonneg _)
      calc ∫ ζ in Gᶜ, ψ ζ * ‖K z ζ‖ ^ 2 ∂μ
          ≤ ∫ ζ in Gᶜ, (δ₀ / 4) * ‖K z ζ‖ ^ 2 ∂μ :=
            integral_mono_ae hint_ψK.integrableOn (hint_K.const_mul _).integrableOn hae_Gc
        _ ≤ ∫ ζ, (δ₀ / 4) * ‖K z ζ‖ ^ 2 ∂μ :=
            setIntegral_le_integral (hint_K.const_mul _)
              (Eventually.of_forall fun _ ↦ mul_nonneg (by positivity) (sq_nonneg _))
        _ = (δ₀ / 4) * D z := by rw [integral_const_mul, hK_int_eq z hz_mem]
    have hG_ge : (3 * δ₀ / 4) ≤ (1 - ‖z‖ ^ 2) ^ (2 + α) * ∫ ζ in G, ψ ζ * ‖K z ζ‖ ^ 2 ∂μ := by
      have hsum := integral_add_compl hGm hint_ψK
      have hG_pos_int : (3 * δ₀ / 4) * D z ≤ ∫ ζ in G, ψ ζ * ‖K z ζ‖ ^ 2 ∂μ := by
        have hm := (le_inv_mul_iff₀ hDz_pos).mp hber_ψ
        linarith
      have hinv_D : (D z)⁻¹ ≤ (1 - ‖z‖ ^ 2) ^ (2 + α) := by
        have h1 : ((1 - ‖z‖ ^ 2) ^ (-(2 + α)))⁻¹ = (1 - ‖z‖ ^ 2) ^ (2 + α) := by
          rw [← Real.rpow_neg h1z_pos.le, neg_neg]
        exact h1 ▸ inv_anti₀ (Real.rpow_pos_of_pos h1z_pos _) hD_lo
      calc 3 * δ₀ / 4 = (D z)⁻¹ * ((3 * δ₀ / 4) * D z) := by
            rw [mul_comm (3 * δ₀ / 4), inv_mul_cancel_left₀ hDz_pos.ne']
        _ ≤ (D z)⁻¹ * ∫ ζ in G, ψ ζ * ‖K z ζ‖ ^ 2 ∂μ :=
            mul_le_mul_of_nonneg_left hG_pos_int (inv_nonneg.mpr hDz_pos.le)
        _ ≤ (1 - ‖z‖ ^ 2) ^ (2 + α) * ∫ ζ in G, ψ ζ * ‖K z ζ‖ ^ 2 ∂μ :=
            mul_le_mul_of_nonneg_right hinv_D
              (integral_nonneg_of_ae (ae_restrict_of_ae
                (hae_ψ_01.mono fun _ h ↦ mul_nonneg h.1 (sq_nonneg _))))
    -- Further split `G = (G ∩ B(u, t)) ∪ (G \ B(u, t))` and use `ψ ≤ 1` `μ`-a.e.
    set B_ut := Metric.ball u t
    have hGK_split : ∫ ζ in G, ψ ζ * ‖K z ζ‖ ^ 2 ∂μ ≤
        ∫ ζ in G ∩ B_ut, ‖K z ζ‖ ^ 2 ∂μ +
          ∫ ζ in Metric.ball (0 : ℂ) 1 \ B_ut, ‖K z ζ‖ ^ 2 ∂μ := by
      have hsub_G : G ⊆ (G ∩ B_ut) ∪ (Metric.ball (0 : ℂ) 1 \ B_ut) := fun ζ hζG ↦ by
        by_cases h : ζ ∈ B_ut
        · exact Or.inl ⟨hζG, h⟩
        · exact Or.inr ⟨hζG.1, h⟩
      have hle_K : ∫ ζ in G, ψ ζ * ‖K z ζ‖ ^ 2 ∂μ ≤ ∫ ζ in G, ‖K z ζ‖ ^ 2 ∂μ :=
        integral_mono_ae hint_ψK.integrableOn hint_K.integrableOn
          (ae_restrict_of_ae (hae_ψ_01.mono fun _ h ↦ mul_le_of_le_one_left (sq_nonneg _) h.2))
      have hun_le : ∫ ζ in G, ‖K z ζ‖ ^ 2 ∂μ ≤
          ∫ ζ in (G ∩ B_ut) ∪ (Metric.ball (0 : ℂ) 1 \ B_ut), ‖K z ζ‖ ^ 2 ∂μ :=
        setIntegral_mono_set hint_K.integrableOn (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Eventually.of_forall hsub_G)
      have hdisj : Disjoint (G ∩ B_ut) (Metric.ball (0 : ℂ) 1 \ B_ut) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
      rw [setIntegral_union hdisj (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet)
        hint_K.integrableOn hint_K.integrableOn] at hun_le
      exact hle_K.trans hun_le
    -- Pull back both `G ∩ B_ut` and `𝔻 \ B_ut` along `ζ ↦ u * ζ` to apply Lemma 4.3 at `z₀`
    have hu0 : u ≠ 0 := by intro h; simp [h] at hu
    set G_u : Set ℂ := (fun ζ : ℂ ↦ u * ζ) ⁻¹' G
    have hGum : MeasurableSet G_u := (continuous_const_mul u).measurable hGm
    have hmp_rad := measurePreserving_mul_unit_standardRadial α hu
    set f_43 : ℂ → ℂ := fun ζ ↦ (Real.sqrt (1 + α) : ℂ) * K z₀ ζ *
      ((1 - ‖z₀‖ ^ 2) ^ ((2 + α) / 2) : ℝ)
    have hpull_upper : ∀ (S : Set ℂ), MeasurableSet S →
        (1 - ‖z‖ ^ 2) ^ (2 + α) * ∫ w in S, ‖K z w‖ ^ 2 ∂μ ≤
          M_fac * ∫ ζ in (fun ζ : ℂ ↦ u * ζ) ⁻¹' S,
            ‖f_43 ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α ∂Complex.diskAreaMeasure := fun S hSm ↦ by
      set S_u : Set ℂ := (fun ζ : ℂ ↦ u * ζ) ⁻¹' S
      have hSum : MeasurableSet S_u := (continuous_const_mul u).measurable hSm
      have hp : ∫ w in S, ‖K z w‖ ^ 2 ∂μ = ∫ ζ in S_u, ‖K z (u * ζ)‖ ^ 2 ∂μ := by
        rw [← integral_indicator hSm, ← integral_indicator hSum,
          ← hmp_rad.integral_comp (Homeomorph.mulLeft₀ u hu0).measurableEmbedding
            (S.indicator fun w ↦ ‖K z w‖ ^ 2)]
        refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
        change (S.indicator fun w ↦ ‖K z w‖ ^ 2) (u * ζ) =
          (S_u.indicator fun ζ ↦ ‖K z (u * ζ)‖ ^ 2) ζ
        by_cases hζ : u * ζ ∈ S
        · have hζ' : ζ ∈ S_u := hζ
          simp [indicator_of_mem hζ, indicator_of_mem hζ']
        · have hζ' : ζ ∉ S_u := hζ
          simp [indicator_of_notMem hζ, indicator_of_notMem hζ']
      have hint_Su : IntegrableOn (fun ζ ↦ ‖K z (u * ζ)‖ ^ 2) S_u μ :=
        (hmp_rad.integrable_comp_of_integrable (g := fun w ↦ ‖K z w‖ ^ 2) hint_K).integrableOn
      have hzn_eq : ‖z‖ = ‖z₀‖ := by dsimp [z]; rw [norm_mul, hu, one_mul]
      have h1z₀_pos : 0 < 1 - ‖z₀‖ ^ 2 := by rw [← hzn_eq]; exact h1z_pos
      have hf43_int : IntegrableOn (fun ζ ↦ ‖f_43 ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α)
          (Metric.ball (0 : ℂ) 1 ∩ S_u) Complex.diskAreaMeasure :=
        (hK_test_int z₀ hz₀_mem).mono_set inter_subset_left
      have hnn_f43 : ∀ᵐ ζ ∂Complex.diskAreaMeasure, 0 ≤ ‖f_43 ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α :=
        Complex.ae_mem_ball_diskAreaMeasure.mono fun ζ hζ ↦
          mul_nonneg (sq_nonneg _)
            (Real.rpow_nonneg (sub_nonneg.mpr (mem_ball_zero_iff.mp hζ).le) _)
      have hcap_Su : ∫ ζ in S_u, ‖f_43 ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α ∂Complex.diskAreaMeasure =
          ∫ ζ in Metric.ball (0 : ℂ) 1 ∩ S_u,
            ‖f_43 ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α ∂Complex.diskAreaMeasure := by
        rw [diskAreaMeasure_restrict_ball_inter]
      rw [hp, hcap_Su, hzn_eq]
      have hL : ENNReal.ofReal ((1 - ‖z₀‖ ^ 2) ^ (2 + α) * ∫ ζ in S_u, ‖K z (u * ζ)‖ ^ 2 ∂μ) ≤
          ENNReal.ofReal (M_fac * ∫ ζ in Metric.ball (0 : ℂ) 1 ∩ S_u,
            ‖f_43 ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α ∂Complex.diskAreaMeasure) := by
        dsimp only [μ] at hint_Su ⊢
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg h1z₀_pos.le _),
          ENNReal.ofReal_mul hMfac_pos.le,
          ofReal_integral_eq_lintegral_ofReal hint_Su (Eventually.of_forall fun _ ↦ sq_nonneg _),
          ofReal_integral_eq_lintegral_ofReal hf43_int (ae_restrict_of_ae hnn_f43),
          Complex.diskWeightMeasure_def, MeasureTheory.restrict_withDensity hSum,
          lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _
            (Complex.IsAdmissibleDiskWeight.aemeasurable
              (w := Complex.standardRadialWeight α)).restrict
            (ae_restrict_of_ae (Complex.IsAdmissibleDiskWeight.ae_lt_top
              (w := Complex.standardRadialWeight α))),
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        have hcap_l : ∫⁻ ζ in S_u,
              ENNReal.ofReal ((1 - ‖z₀‖ ^ 2) ^ (2 + α)) *
                (Complex.standardRadialWeight α ζ * ENNReal.ofReal (‖K z (u * ζ)‖ ^ 2))
                  ∂Complex.diskAreaMeasure =
            ∫⁻ ζ in Metric.ball (0 : ℂ) 1 ∩ S_u,
              ENNReal.ofReal ((1 - ‖z₀‖ ^ 2) ^ (2 + α)) *
                (Complex.standardRadialWeight α ζ * ENNReal.ofReal (‖K z (u * ζ)‖ ^ 2))
                  ∂Complex.diskAreaMeasure := by
          rw [diskAreaMeasure_restrict_ball_inter]
        dsimp only [Pi.mul_apply]
        rw [hcap_l]
        refine setLIntegral_mono' (isOpen_ball.measurableSet.inter hSum) fun ζ ⟨hζb, _⟩ ↦ ?_
        have h1ζ2 : 0 ≤ 1 - ‖ζ‖ ^ 2 := by
          have := mem_ball_zero_iff.mp hζb; nlinarith [norm_nonneg ζ]
        rw [Complex.standardRadialWeight_apply α ζ,
          ← ENNReal.ofReal_mul (mul_nonneg hα1.le (Real.rpow_nonneg h1ζ2 _)),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg h1z₀_pos.le _),
          ← ENNReal.ofReal_mul hMfac_pos.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have hrot_eq : K z (u * ζ) = K z₀ ζ := hK_rot u z₀ ζ hu
        have hf43_sq : ‖f_43 ζ‖ ^ 2 =
            (1 + α) * (1 - ‖z₀‖ ^ 2) ^ (2 + α) * ‖K z₀ ζ‖ ^ 2 := by
          dsimp [f_43]
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.norm_of_nonneg (Real.rpow_nonneg h1z₀_pos.le _), mul_pow, mul_pow,
            Real.sq_sqrt hα1.le, ← Real.rpow_natCast ((1 - ‖z₀‖ ^ 2) ^ _) 2,
            ← Real.rpow_mul h1z₀_pos.le,
            show (2 + α) / 2 * (2 : ℕ) = 2 + α by push_cast; ring]
          ring
        have hw_fac := (one_sub_norm_rpow_le_factor α hζb).2
        rw [hrot_eq, hf43_sq]
        calc (1 - ‖z₀‖ ^ 2) ^ (2 + α) * ((1 + α) * (1 - ‖ζ‖ ^ 2) ^ α * ‖K z₀ ζ‖ ^ 2)
            ≤ (1 - ‖z₀‖ ^ 2) ^ (2 + α) *
                ((1 + α) * (M_fac * (1 - ‖ζ‖) ^ α) * ‖K z₀ ζ‖ ^ 2) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hw_fac hα1.le) (sq_nonneg _))
                (Real.rpow_nonneg h1z₀_pos.le _)
          _ = M_fac * ((1 + α) * (1 - ‖z₀‖ ^ 2) ^ (2 + α) * ‖K z₀ ζ‖ ^ 2 *
                (1 - ‖ζ‖) ^ α) := by ring
      exact (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg hMfac_pos.le (integral_nonneg_of_ae (ae_restrict_of_ae hnn_f43)))).mp hL
    have hpre_GK : (fun ζ : ℂ ↦ u * ζ) ⁻¹' (G ∩ B_ut) = G_u ∩ Metric.ball (1 : ℂ) t := by
      ext ζ; simp only [G_u, B_ut, mem_preimage, mem_inter_iff, mem_ball_iff_norm]
      rw [show u * ζ - u = u * (ζ - 1) by ring, norm_mul, hu, one_mul]
    have hpre_compl : (fun ζ : ℂ ↦ u * ζ) ⁻¹' (Metric.ball (0 : ℂ) 1 \ B_ut) =
        Metric.ball (0 : ℂ) 1 \ Metric.ball (1 : ℂ) t := by
      ext ζ; simp only [B_ut, mem_preimage, Set.mem_sdiff, mem_ball_iff_norm, sub_zero]
      rw [norm_mul, hu, one_mul, show u * ζ - u = u * (ζ - 1) by ring, norm_mul, hu, one_mul]
    have hup1 := hpull_upper (G ∩ B_ut) (hGm.inter isOpen_ball.measurableSet)
    have hup2 := hpull_upper (Metric.ball (0 : ℂ) 1 \ B_ut)
      (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet)
    rw [hpre_GK] at hup1; rw [hpre_compl] at hup2
    rcases hdk t ht G_u hGum with ⟨hdk1, hdk2⟩
    have hcomb_z : 3 * δ₀ / 4 ≤ M_fac * C_dk *
        (Complex.diskAreaMeasure.real (G_u ∩ Metric.ball (1 : ℂ) t) /
          Complex.diskAreaMeasure.real (Metric.ball (0 : ℂ) 1 ∩ Metric.ball (1 : ℂ) t)) ^ β +
        M_fac * ε := by
      have hm := hG_ge.trans (mul_le_mul_of_nonneg_left hGK_split (Real.rpow_nonneg h1z_pos.le _))
      rw [mul_add] at hm
      have hb1 : M_fac * ∫ ζ in G_u ∩ Metric.ball (1 : ℂ) t,
            ‖f_43 ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α ∂Complex.diskAreaMeasure ≤
          M_fac * (C_dk * (Complex.diskAreaMeasure.real (G_u ∩ Metric.ball (1 : ℂ) t) /
            Complex.diskAreaMeasure.real (Metric.ball (0 : ℂ) 1 ∩ Metric.ball (1 : ℂ) t)) ^ β) :=
        mul_le_mul_of_nonneg_left hdk2 hMfac_pos.le
      have hb2 : M_fac * ∫ ζ in Metric.ball (0 : ℂ) 1 \ Metric.ball (1 : ℂ) t,
            ‖f_43 ζ‖ ^ 2 * (1 - ‖ζ‖) ^ α ∂Complex.diskAreaMeasure ≤ M_fac * ε :=
        mul_le_mul_of_nonneg_left hdk1.le hMfac_pos.le
      linarith
    have hMε : M_fac * ε = δ₀ / 2 := by
      dsimp [ε]; field_simp [hMfac_pos.ne']
    have hmp_area := measurePreserving_mul_unit_diskArea hu
    have hpre_DK : (fun ζ : ℂ ↦ u * ζ) ⁻¹' (Metric.ball (0 : ℂ) 1 ∩ B_ut) =
        Metric.ball (0 : ℂ) 1 ∩ Metric.ball (1 : ℂ) t := by
      ext ζ; simp only [B_ut, mem_preimage, mem_inter_iff, mem_ball_iff_norm, sub_zero]
      rw [norm_mul, hu, one_mul, show u * ζ - u = u * (ζ - 1) by ring, norm_mul, hu, one_mul]
    have harea_GK : Complex.diskAreaMeasure.real (G_u ∩ Metric.ball (1 : ℂ) t) =
        Complex.diskAreaMeasure.real (G ∩ B_ut) := by
      rw [Measure.real_def, Measure.real_def, ← hpre_GK,
        hmp_area.measure_preimage (hGm.inter isOpen_ball.measurableSet).nullMeasurableSet]
    have harea_DK : Complex.diskAreaMeasure.real (Metric.ball (0 : ℂ) 1 ∩ Metric.ball (1 : ℂ) t) =
        Complex.diskAreaMeasure.real (Metric.ball (0 : ℂ) 1 ∩ B_ut) := by
      rw [Measure.real_def, Measure.real_def, ← hpre_DK,
        hmp_area.measure_preimage (isOpen_ball.measurableSet.inter
          isOpen_ball.measurableSet).nullMeasurableSet]
    rw [harea_GK, harea_DK, hMε] at hcomb_z
    set ratio : ℝ := Complex.diskAreaMeasure.real (G ∩ B_ut) /
      Complex.diskAreaMeasure.real (Metric.ball (0 : ℂ) 1 ∩ B_ut)
    have hrat_nn : 0 ≤ ratio := div_nonneg measureReal_nonneg measureReal_nonneg
    have hpow_ge : δ₀ / (4 * M_fac * C_dk) ≤ ratio ^ β := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hrat_ge : (δ₀ / (4 * M_fac * C_dk)) ^ β⁻¹ ≤ ratio := by
      have h1 := Real.rpow_le_rpow (by positivity) hpow_ge (inv_pos.mpr hβ_pos).le
      rwa [← Real.rpow_mul hrat_nn, mul_inv_cancel₀ hβ_pos.ne', Real.rpow_one] at h1
    have hDK_pos : 0 < Complex.diskAreaMeasure.real (Metric.ball (0 : ℂ) 1 ∩ B_ut) :=
      lt_of_lt_of_le (div_pos (sq_pos_of_pos ht.1) (by norm_num))
        (diskAreaMeasure_real_inter_ball_unit_bounds hu ht.1 ht.2.le).1
    exact (le_div_iff₀ hDK_pos).mp ((min_le_right _ _).trans hrat_ge)
  exact ⟨r_lvl, hrlvl_pos,
    hasBoundaryBallDensity_of_forall_Ioo hδ_sm_pos (min_le_left _ _) hsmall⟩

/-- **Theorem 4.2 (`\label{invertibility1}`, `main.tex:1049–1059`)**:
for a nonnegative measurable symbol `φ` in `L^∞(ω_α)`, invertibility of `T_φ` on `L_h^2(ω_α)`,
invertibility of `\widetilde{φ}` in `L^∞(ω_α)`, reverse Carleson property of a superlevel set
`{z ∈ 𝔻 | φ(z) > r}`, and quadratic-form coercivity on `L_h^2(ω_α)` are all equivalent. -/
theorem invertible_harmonicToeplitz_nonneg_tfae (α : ℝ) [Fact (-1 < α)]
    {φ : ℂ → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 ≤ φ z)
    (hφ_mem : MemLp (fun z ↦ (φ z : ℂ)) ∞
      (Complex.diskWeightMeasure (Complex.standardRadialWeight α))) :
    List.TFAE
      [(harmonicToeplitz α (fun z ↦ (φ z : ℂ))).IsInvertible,
       IsInvertibleInLInf α (harmonicBerezin α (fun z ↦ (φ z : ℂ))),
       ∃ r : ℝ, 0 < r ∧
         IsReverseCarlesonSet (Complex.standardRadialWeight α)
           {z ∈ Metric.ball (0 : ℂ) 1 | r < φ z},
       ∃ C : ℝ, 0 < C ∧
         ∀ f : Complex.DiskMeasureHarmonicBergmanSpace 2 (Complex.standardRadialWeight α),
           C * ‖f‖ ^ 2 ≤
             ∫ z, ‖f z‖ ^ 2 * φ z
               ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α)] := by
  set μ := Complex.diskWeightMeasure (Complex.standardRadialWeight α)
  set φc : ℂ → ℂ := fun z ↦ (φ z : ℂ)
  set T := harmonicToeplitz α φc
  have hT_pos : T.IsPositive := by
    rw [ContinuousLinearMap.isPositive_def]
    refine ⟨fun f g ↦ ?_, fun f ↦ ?_⟩
    · change ⟪T f, g⟫_ℂ = ⟪f, T g⟫_ℂ
      rw [← inner_conj_symm (T f) g, inner_harmonicToeplitz α hφ_mem g f,
        inner_harmonicToeplitz α hφ_mem f g, Complex.star_def, ← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only [φc]
      simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]; ring
    · change 0 ≤ RCLike.re ⟪T f, f⟫_ℂ
      rw [inner_re_symm, inner_harmonicToeplitz α hφ_mem f f]
      have hcon : ∫ z, star (f z) * φc z * f z ∂μ =
          ((∫ z, ‖f z‖ ^ 2 * φ z ∂μ : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        dsimp only [φc]
        rw [mul_right_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
          ← Complex.ofReal_mul]
      rw [hcon]; change 0 ≤ (((∫ z, ‖f z‖ ^ 2 * φ z ∂μ : ℝ) : ℂ)).re
      rw [Complex.ofReal_re]
      exact integral_nonneg_of_ae ((Complex.ae_mem_ball_diskWeightMeasure _).mono fun z hz ↦
        mul_nonneg (sq_nonneg _) (hφ_nn z hz))
  have hre_T : ∀ f : Complex.DiskMeasureHarmonicBergmanSpace 2 (Complex.standardRadialWeight α),
      RCLike.re ⟪f, T f⟫_ℂ = ∫ z, ‖f z‖ ^ 2 * φ z ∂μ := fun f ↦ by
    rw [inner_harmonicToeplitz α hφ_mem f f]
    have hcon : ∫ z, star (f z) * φc z * f z ∂μ =
        ((∫ z, ‖f z‖ ^ 2 * φ z ∂μ : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only [φc]
      rw [mul_right_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        ← Complex.ofReal_mul]
    rw [hcon]; exact Complex.ofReal_re _
  have hber_real : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      harmonicBerezin α φc z =
        (((‖Complex.DiskMeasureHarmonicBergmanSpace.reproducingKernel
            (Complex.standardRadialWeight α) z‖ ^ 2)⁻¹ *
          ∫ ζ, φ ζ * ‖Complex.harmonicStandardKernel α z ζ‖ ^ 2 ∂μ : ℝ) : ℂ) := fun z hz ↦ by
    rw [harmonicBerezin_apply_of_mem α φc hz, Complex.ofReal_mul, Complex.ofReal_inv,
      ← integral_complex_ofReal]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
    dsimp only [φc]; rw [Complex.ofReal_mul]
  have hber_cont : ContinuousOn (harmonicBerezin α φc) (Metric.ball (0 : ℂ) 1) := by
    refine (continuousOn_berezin_of_kernel α hφ_mem (Complex.harmonicStandardKernel α)
      (fun z ↦ 2 * (1 - ‖z‖ ^ 2) ^ (-(2 + α)) - 1)
      (fun ζ hζ z₀ hz₀ ↦ by
        have hc := (continuousOn_analyticStandardKernel_pair α hζ hz₀).1
        simp_rw [Complex.harmonicStandardKernel_def]
        exact (hc.add hc.star).sub continuousAt_const)
      (fun z hz ↦ by
        have hc := (continuousOn_analyticStandardKernel_pair α (mem_ball_self zero_lt_one) hz).2
        have hdef : Complex.harmonicStandardKernel α z =
            fun w ↦ Complex.analyticStandardKernel α z w +
              star (Complex.analyticStandardKernel α z w) - 1 :=
          funext fun w ↦ Complex.harmonicStandardKernel_def α z w
        rw [hdef]
        exact (hc.add (continuous_star.comp_continuousOn hc)).sub continuousOn_const)
      (fun r hr ↦ ⟨((2 + (2 : ℝ) ^ (2 + α)) * (1 - r) ^ (-(2 + α))) ^ 2, sq_nonneg _,
        fun z hzr ζ hζ ↦ by
          have hzb : z ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hr.2.le hzr
          have h1 := norm_harmonicStandardKernel_le_mul_analytic α hzb hζ
          have hzn : ‖z‖ < r := mem_ball_zero_iff.mp hzr
          have hden : 1 - r ≤ ‖1 - star z * ζ‖ := by
            have htri := norm_sub_norm_le (1 : ℂ) (star z * ζ)
            rw [norm_one, norm_mul, norm_star] at htri
            linarith [mul_le_of_le_one_right (norm_nonneg z) (mem_ball_zero_iff.mp hζ).le]
          have hne : 1 - star z * ζ ≠ 0 := norm_pos_iff.mp (by linarith [hr.2])
          have hK : ‖Complex.analyticStandardKernel α z ζ‖ ≤ (1 - r) ^ (-(2 + α)) := by
            rw [Complex.analyticStandardKernel_def, Complex.norm_cpow_of_ne_zero hne]
            have him : (-((2 + α : ℝ) : ℂ)).im = 0 := by simp
            have hre : (-((2 + α : ℝ) : ℂ)).re = -(2 + α) := by simp
            rw [him, hre, mul_zero, Real.exp_zero, div_one]
            exact Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hr.2) hden
              (by linarith [(Fact.out : -1 < α)])
          exact pow_le_pow_left₀ (norm_nonneg _)
            (h1.trans (mul_le_mul_of_nonneg_left hK (by positivity))) 2⟩)
      (fun z hz ↦ by
        refine (((ContinuousAt.rpow (continuousAt_const.sub (continuous_norm.continuousAt.pow 2))
          continuousAt_const (Or.inl <| by
            change (1 - ‖z‖ ^ 2 : ℝ) ≠ 0
            have := mem_ball_zero_iff.mp hz; nlinarith [norm_nonneg z])).const_mul 2).sub
          continuousAt_const).continuousWithinAt)
      (fun z hz ↦ by
        have h1z : 0 < 1 - ‖z‖ ^ 2 := by
          have := mem_ball_zero_iff.mp hz; nlinarith [norm_nonneg z]
        have hge1 : 1 ≤ (1 - ‖z‖ ^ 2) ^ (-(2 + α)) :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos h1z (by nlinarith [sq_nonneg ‖z‖])
            (by linarith [(Fact.out : -1 < α)])
        linarith)).congr fun z hz ↦ by
      rw [harmonicBerezin_apply_of_mem α φc hz,
        Complex.norm_sq_reproducingKernel_standardRadialWeight α hz]
  have hber_mem : MemLp (harmonicBerezin α φc) ∞ μ := by
    refine MemLp.of_bound
      (Complex.aestronglyMeasurable_diskWeightMeasure_of_continuousOn _ hber_cont)
      ‖T‖ ((Complex.ae_mem_ball_diskWeightMeasure _).mono fun z hz ↦ ?_)
    rw [harmonicBerezin_eq_inner α hφ_mem hz, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _)]
    set Kz := Complex.DiskMeasureHarmonicBergmanSpace.reproducingKernel
      (Complex.standardRadialWeight α) z
    have hKz_pos : 0 < ‖Kz‖ ^ 2 := by
      rw [Complex.norm_sq_reproducingKernel_standardRadialWeight α hz]
      have h1z : 0 < 1 - ‖z‖ ^ 2 := by
        have := mem_ball_zero_iff.mp hz; nlinarith [norm_nonneg z]
      have hge1 : 1 ≤ (1 - ‖z‖ ^ 2) ^ (-(2 + α)) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos h1z
          (by nlinarith [sq_nonneg ‖z‖]) (by linarith [(Fact.out : -1 < α)])
      linarith
    rw [inv_mul_le_iff₀ hKz_pos, mul_comm]
    calc ‖⟪Kz, T Kz⟫_ℂ‖ ≤ ‖Kz‖ * (‖T‖ * ‖Kz‖) :=
          (norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (T.le_opNorm Kz) (norm_nonneg _))
      _ = ‖T‖ * ‖Kz‖ ^ 2 := by ring
  tfae_have 1 → 2
  | hinv => by
      obtain ⟨δ, hδ, hcoer⟩ := coercive_of_isPositive_isInvertible hT_pos hinv
      refine (isInvertibleInLInf_iff α _).mpr ⟨hber_mem,
        (Metric.ball (0 : ℂ) 1).indicator (fun z ↦ (harmonicBerezin α φc z)⁻¹), ?_, ?_⟩
      · have hber_lo : ∀ z ∈ Metric.ball (0 : ℂ) 1, δ ≤ ‖harmonicBerezin α φc z‖ := fun z hz ↦ by
          set Kz := Complex.DiskMeasureHarmonicBergmanSpace.reproducingKernel
            (Complex.standardRadialWeight α) z
          have hKz_pos : 0 < ‖Kz‖ ^ 2 := by
            rw [Complex.norm_sq_reproducingKernel_standardRadialWeight α hz]
            have h1z : 0 < 1 - ‖z‖ ^ 2 := by
              have := mem_ball_zero_iff.mp hz; nlinarith [norm_nonneg z]
            have hge1 : 1 ≤ (1 - ‖z‖ ^ 2) ^ (-(2 + α)) :=
              Real.one_le_rpow_of_pos_of_le_one_of_nonpos h1z
                (by nlinarith [sq_nonneg ‖z‖]) (by linarith [(Fact.out : -1 < α)])
            linarith
          rw [harmonicBerezin_eq_inner α hφ_mem hz, norm_mul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (sq_nonneg _), le_inv_mul_iff₀ hKz_pos, mul_comm]
          exact (hcoer Kz).trans (RCLike.re_le_norm _)
        refine MemLp.of_bound ?_ δ⁻¹ ((Complex.ae_mem_ball_diskWeightMeasure _).mono fun z hz ↦ ?_)
        · exact (Complex.aestronglyMeasurable_diskWeightMeasure_of_continuousOn _
            (hber_cont.inv₀ fun z hz ↦
              norm_pos_iff.mp (lt_of_lt_of_le hδ (hber_lo z hz)))).indicator
            isOpen_ball.measurableSet
        · rw [indicator_of_mem hz, norm_inv]
          exact inv_anti₀ hδ (hber_lo z hz)
      · filter_upwards [Complex.ae_mem_ball_diskWeightMeasure _] with z hz
        rw [indicator_of_mem hz]
        set Kz := Complex.DiskMeasureHarmonicBergmanSpace.reproducingKernel
          (Complex.standardRadialWeight α) z
        have hKz_pos : 0 < ‖Kz‖ ^ 2 := by
          rw [Complex.norm_sq_reproducingKernel_standardRadialWeight α hz]
          have h1z : 0 < 1 - ‖z‖ ^ 2 := by
            have := mem_ball_zero_iff.mp hz; nlinarith [norm_nonneg z]
          have hge1 : 1 ≤ (1 - ‖z‖ ^ 2) ^ (-(2 + α)) :=
            Real.one_le_rpow_of_pos_of_le_one_of_nonpos h1z
              (by nlinarith [sq_nonneg ‖z‖]) (by linarith [(Fact.out : -1 < α)])
          linarith
        have hne : harmonicBerezin α φc z ≠ 0 := by
          intro h0
          have hc := hcoer Kz
          have heq := harmonicBerezin_eq_inner α hφ_mem hz
          rw [h0, eq_comm, mul_eq_zero, inv_eq_zero, Complex.ofReal_eq_zero] at heq
          rcases heq with h1 | h2
          · linarith
          · rw [h2, map_zero] at hc; nlinarith
        exact mul_inv_cancel₀ hne
  tfae_have 2 → 3
  | hinv_ber => by
      have hber_nn : ∀ z ∈ Metric.ball (0 : ℂ) 1,
          0 ≤ (harmonicBerezin α φc z).re ∧ (harmonicBerezin α φc z).im = 0 := fun z hz ↦ by
        rw [hber_real z hz, Complex.ofReal_re, Complex.ofReal_im]
        refine ⟨mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
          (integral_nonneg_of_ae ((Complex.ae_mem_ball_diskWeightMeasure _).mono fun ζ hζ ↦
            mul_nonneg (hφ_nn ζ hζ) (sq_nonneg _))), rfl⟩
      obtain ⟨δ, hδ, hlo⟩ :=
        exists_lower_of_isInvertibleInLInf_continuousOn α hber_cont hber_nn hinv_ber
      obtain ⟨r_lvl, hr_pos, δ', hδ', hbd⟩ :=
        exists_superlevel_boundaryBallDensity_of_berezin_lower α hφ_meas hφ_nn hφ_mem
          (Complex.harmonicStandardKernel α)
          (fun z ↦ ‖Complex.DiskMeasureHarmonicBergmanSpace.reproducingKernel
            (Complex.standardRadialWeight α) z‖ ^ 2)
          (fun z hz ↦ by
            have hc := (continuousOn_analyticStandardKernel_pair α (mem_ball_self zero_lt_one) hz).2
            have hdef : Complex.harmonicStandardKernel α z =
                fun w ↦ Complex.analyticStandardKernel α z w +
                  star (Complex.analyticStandardKernel α z w) - 1 :=
              funext fun w ↦ Complex.harmonicStandardKernel_def α z w
            rw [hdef]
            exact (hc.add (continuous_star.comp_continuousOn hc)).sub continuousOn_const)
          (fun z hz ↦ by
            rw [Complex.norm_sq_reproducingKernel_standardRadialWeight α hz]
            have h1z : 0 < 1 - ‖z‖ ^ 2 := by
              have := mem_ball_zero_iff.mp hz; nlinarith [norm_nonneg z]
            have hge1 : 1 ≤ (1 - ‖z‖ ^ 2) ^ (-(2 + α)) :=
              Real.one_le_rpow_of_pos_of_le_one_of_nonpos h1z
                (by nlinarith [sq_nonneg ‖z‖]) (by linarith [(Fact.out : -1 < α)])
            exact ⟨by linarith, by linarith⟩)
          (fun z hz ↦ by
            set Kz := Complex.DiskMeasureHarmonicBergmanSpace.reproducingKernel
              (Complex.standardRadialWeight α) z
            rw [Complex.DiskMeasureHarmonicBergmanSpace.norm_sq_eq_integral Kz]
            exact integral_congr_ae ((Complex.ae_mem_ball_diskWeightMeasure _).mono fun ζ hζ ↦ by
              change ‖Complex.harmonicStandardKernel α z ζ‖ ^ 2 = ‖Kz ζ‖ ^ 2
              rw [Complex.reproducingKernel_standardRadialWeight_apply α hz hζ]))
          (fun u z ζ hu ↦ by
            simp only [Complex.harmonicStandardKernel_def, Complex.analyticStandardKernel_def]
            have hus : u * star u = 1 := by
              rw [Complex.star_def, Complex.mul_conj', hu, Complex.ofReal_one, one_pow]
            have heq : 1 - star (u * z) * (u * ζ) = 1 - star z * ζ := by
              congr 1
              calc star (u * z) * (u * ζ) = (u * star u) * (star z * ζ) := by
                    rw [star_mul']; ring
                _ = star z * ζ := by rw [hus, one_mul]
            rw [heq])
          (fun z₀ hz₀ ↦ integrableOn_boundaryBall_test_harmonic α hz₀)
          (fun γ hγ {ε} hε ↦ exists_boundaryBall_test_harmonic α γ hγ hε)
          hδ (fun z hz ↦ by have h := hlo z hz; rwa [hber_real z hz, Complex.ofReal_re] at h)
      exact ⟨r_lvl, hr_pos, (isReverseCarlesonSet_standardRadialWeight_iff α
        (isOpen_ball.measurableSet.inter
          (measurableSet_lt measurable_const hφ_meas))).mp ⟨δ', hδ', hbd⟩⟩
  tfae_have 3 → 4
  | ⟨r, hr, hrc⟩ => by
      set G : Set ℂ := {z ∈ Metric.ball (0 : ℂ) 1 | r < φ z}
      have hGm : MeasurableSet G :=
        isOpen_ball.measurableSet.inter (measurableSet_lt measurable_const hφ_meas)
      obtain ⟨C, hC, hbd⟩ := (isReverseCarlesonSet_iff _ G).mp hrc
      refine ⟨r / C, div_pos hr hC, fun f ↦ ?_⟩
      have hint_fφ : Integrable (fun z ↦ ‖f z‖ ^ 2 * φ z) μ := by
        have hm_lp : MemLp (f : ℂ → ℂ) 2 μ := f.memLp_two
        have hint_c : Integrable (fun z ↦ star (f z) * (φc z * f z)) μ := by
          simpa [Pi.mul_def] using hm_lp.star.integrable_mul
            (hφ_mem.smul hm_lp : MemLp (φc • (f : ℂ → ℂ)) 2 μ)
        exact (Complex.reCLM.integrable_comp hint_c).congr (Eventually.of_forall fun z ↦ by
          dsimp only [Function.comp_apply, Complex.reCLM_apply, φc]
          rw [← mul_assoc, mul_right_comm, Complex.star_def, Complex.conj_mul',
            ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re])
      have hG_le : r * ∫ z in G, ‖f z‖ ^ 2 ∂μ ≤ ∫ z in G, ‖f z‖ ^ 2 * φ z ∂μ := by
        rw [← integral_const_mul]
        exact setIntegral_mono_on (f.integrable_norm_sq.integrableOn.const_mul r)
          hint_fφ.integrableOn hGm fun z hz ↦ by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left hz.2.le (sq_nonneg _)
      have hall_ge : ∫ z in G, ‖f z‖ ^ 2 * φ z ∂μ ≤ ∫ z, ‖f z‖ ^ 2 * φ z ∂μ :=
        setIntegral_le_integral hint_fφ
          ((Complex.ae_mem_ball_diskWeightMeasure _).mono fun z hz ↦
            mul_nonneg (sq_nonneg _) (hφ_nn z hz))
      calc (r / C) * ‖f‖ ^ 2 ≤ (r / C) * (C * ∫ z in G, ‖f z‖ ^ 2 ∂μ) :=
            mul_le_mul_of_nonneg_left (hbd f) (div_pos hr hC).le
        _ = r * ∫ z in G, ‖f z‖ ^ 2 ∂μ := by rw [← mul_assoc, div_mul_cancel₀ r hC.ne']
        _ ≤ ∫ z, ‖f z‖ ^ 2 * φ z ∂μ := hG_le.trans hall_ge
  tfae_have 4 → 1
  | ⟨C, hC, hcoer⟩ => by
      have hu : IsUnit T := ContinuousLinearMap.isUnit_of_coercive T hC fun f ↦ by
        rw [inner_re_symm, hre_T f]; exact hcoer f
      rcases hu with ⟨u, hu_eq⟩
      rw [← hu_eq]
      exact ContinuousLinearMap.IsInvertible.of_inverse (g := ↑(u⁻¹)) u.val_inv u.inv_val
  tfae_finish

/-- **Theorem 4.4 (`\label{invertibility2}`, `main.tex:1143–1155`)**:
for a nonnegative measurable symbol `φ` in `L^∞(ω_α)`, invertibility of `\mathbb{T}_φ` on
`L_a^2(ω_α)`, invertibility of `\widehat{φ}` in `L^∞(ω_α)`, analytic reverse Carleson property of
a superlevel set `G = {z ∈ 𝔻 | φ(z) > r}`, boundary-ball density of `G`, and quadratic-form
coercivity on `L_a^2(ω_α)` are all equivalent. -/
theorem invertible_analyticToeplitz_nonneg_tfae (α : ℝ) [Fact (-1 < α)]
    {φ : ℂ → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 ≤ φ z)
    (hφ_mem : MemLp (fun z ↦ (φ z : ℂ)) ∞
      (Complex.diskWeightMeasure (Complex.standardRadialWeight α))) :
    List.TFAE
      [(analyticToeplitz α (fun z ↦ (φ z : ℂ))).IsInvertible,
       IsInvertibleInLInf α (analyticBerezin α (fun z ↦ (φ z : ℂ))),
       ∃ r : ℝ, 0 < r ∧
         IsAnalyticReverseCarlesonSet (Complex.standardRadialWeight α)
           {z ∈ Metric.ball (0 : ℂ) 1 | r < φ z},
       ∃ r : ℝ, 0 < r ∧ ∃ δ ∈ Set.Ioo (0 : ℝ) 1,
         HasBoundaryBallDensity δ {z ∈ Metric.ball (0 : ℂ) 1 | r < φ z},
       ∃ C : ℝ, 0 < C ∧
         ∀ f : Complex.DiskMeasureBergmanSpace 2 (Complex.standardRadialWeight α),
           C * ‖f‖ ^ 2 ≤
             ∫ z, ‖f z‖ ^ 2 * φ z
               ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α)] := by
  set μ := Complex.diskWeightMeasure (Complex.standardRadialWeight α)
  set φc : ℂ → ℂ := fun z ↦ (φ z : ℂ)
  set T := analyticToeplitz α φc
  have hT_pos : T.IsPositive := by
    rw [ContinuousLinearMap.isPositive_def]
    refine ⟨fun f g ↦ ?_, fun f ↦ ?_⟩
    · change ⟪T f, g⟫_ℂ = ⟪f, T g⟫_ℂ
      rw [← inner_conj_symm (T f) g, inner_analyticToeplitz α hφ_mem g f,
        inner_analyticToeplitz α hφ_mem f g, Complex.star_def, ← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only [φc]
      simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]; ring
    · change 0 ≤ RCLike.re ⟪T f, f⟫_ℂ
      rw [inner_re_symm, inner_analyticToeplitz α hφ_mem f f]
      have hcon : ∫ z, star (f z) * φc z * f z ∂μ =
          ((∫ z, ‖f z‖ ^ 2 * φ z ∂μ : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        dsimp only [φc]
        rw [mul_right_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
          ← Complex.ofReal_mul]
      rw [hcon]; change 0 ≤ (((∫ z, ‖f z‖ ^ 2 * φ z ∂μ : ℝ) : ℂ)).re
      rw [Complex.ofReal_re]
      exact integral_nonneg_of_ae ((Complex.ae_mem_ball_diskWeightMeasure _).mono fun z hz ↦
        mul_nonneg (sq_nonneg _) (hφ_nn z hz))
  have hre_T : ∀ f : Complex.DiskMeasureBergmanSpace 2 (Complex.standardRadialWeight α),
      RCLike.re ⟪f, T f⟫_ℂ = ∫ z, ‖f z‖ ^ 2 * φ z ∂μ := fun f ↦ by
    rw [inner_analyticToeplitz α hφ_mem f f]
    have hcon : ∫ z, star (f z) * φc z * f z ∂μ =
        ((∫ z, ‖f z‖ ^ 2 * φ z ∂μ : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only [φc]
      rw [mul_right_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        ← Complex.ofReal_mul]
    rw [hcon]; exact Complex.ofReal_re _
  have hber_real : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      analyticBerezin α φc z =
        (((‖Complex.DiskMeasureBergmanSpace.analyticReproducingKernel
            (Complex.standardRadialWeight α) z‖ ^ 2)⁻¹ *
          ∫ ζ, φ ζ * ‖Complex.analyticStandardKernel α z ζ‖ ^ 2 ∂μ : ℝ) : ℂ) := fun z hz ↦ by
    rw [analyticBerezin_apply_of_mem α φc hz, Complex.ofReal_mul, Complex.ofReal_inv,
      ← integral_complex_ofReal]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
    dsimp only [φc]; rw [Complex.ofReal_mul]
  have hber_cont : ContinuousOn (analyticBerezin α φc) (Metric.ball (0 : ℂ) 1) := by
    refine (continuousOn_berezin_of_kernel α hφ_mem (Complex.analyticStandardKernel α)
      (fun z ↦ (1 - ‖z‖ ^ 2) ^ (-(2 + α)))
      (fun ζ hζ z₀ hz₀ ↦ (continuousOn_analyticStandardKernel_pair α hζ hz₀).1)
      (fun z hz ↦ (continuousOn_analyticStandardKernel_pair α (mem_ball_self zero_lt_one) hz).2)
      (fun r hr ↦ ⟨((1 - r) ^ (-(2 + α))) ^ 2, sq_nonneg _, fun z hzr ζ hζ ↦ by
        have hden : 1 - r ≤ ‖1 - star z * ζ‖ := by
          have htri := norm_sub_norm_le (1 : ℂ) (star z * ζ)
          rw [norm_one, norm_mul, norm_star] at htri
          linarith [mem_ball_zero_iff.mp hzr,
            mul_le_of_le_one_right (norm_nonneg z) (mem_ball_zero_iff.mp hζ).le]
        have hne : 1 - star z * ζ ≠ 0 := norm_pos_iff.mp (by linarith [hr.2])
        have hK : ‖Complex.analyticStandardKernel α z ζ‖ ≤ (1 - r) ^ (-(2 + α)) := by
          rw [Complex.analyticStandardKernel_def, Complex.norm_cpow_of_ne_zero hne]
          have him : (-((2 + α : ℝ) : ℂ)).im = 0 := by simp
          have hre : (-((2 + α : ℝ) : ℂ)).re = -(2 + α) := by simp
          rw [him, hre, mul_zero, Real.exp_zero, div_one]
          exact Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hr.2) hden
            (by linarith [(Fact.out : -1 < α)])
        exact pow_le_pow_left₀ (norm_nonneg _) hK 2⟩)
      (fun z hz ↦ (ContinuousAt.rpow (continuousAt_const.sub (continuous_norm.continuousAt.pow 2))
        continuousAt_const (Or.inl <| by
          change (1 - ‖z‖ ^ 2 : ℝ) ≠ 0
          have := mem_ball_zero_iff.mp hz; nlinarith [norm_nonneg z])).continuousWithinAt)
      (fun z hz ↦ Real.rpow_pos_of_pos
        (by have := mem_ball_zero_iff.mp hz; nlinarith [norm_nonneg z]) _)).congr fun z hz ↦ by
      rw [analyticBerezin_apply_of_mem α φc hz,
        Complex.norm_sq_analyticReproducingKernel_standardRadialWeight α hz]
  have hber_mem : MemLp (analyticBerezin α φc) ∞ μ := by
    refine MemLp.of_bound
      (Complex.aestronglyMeasurable_diskWeightMeasure_of_continuousOn _ hber_cont)
      ‖T‖ ((Complex.ae_mem_ball_diskWeightMeasure _).mono fun z hz ↦ ?_)
    rw [analyticBerezin_eq_inner α hφ_mem hz, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _)]
    set Kz := Complex.DiskMeasureBergmanSpace.analyticReproducingKernel
      (Complex.standardRadialWeight α) z
    have hKz_pos : 0 < ‖Kz‖ ^ 2 := by
      rw [Complex.norm_sq_analyticReproducingKernel_standardRadialWeight α hz]
      exact Real.rpow_pos_of_pos (by have := mem_ball_zero_iff.mp hz; nlinarith [norm_nonneg z]) _
    rw [inv_mul_le_iff₀ hKz_pos, mul_comm]
    calc ‖⟪Kz, T Kz⟫_ℂ‖ ≤ ‖Kz‖ * (‖T‖ * ‖Kz‖) :=
          (norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (T.le_opNorm Kz) (norm_nonneg _))
      _ = ‖T‖ * ‖Kz‖ ^ 2 := by ring
  tfae_have 1 → 2
  | hinv => by
      obtain ⟨δ, hδ, hcoer⟩ := coercive_of_isPositive_isInvertible hT_pos hinv
      refine (isInvertibleInLInf_iff α _).mpr ⟨hber_mem,
        (Metric.ball (0 : ℂ) 1).indicator (fun z ↦ (analyticBerezin α φc z)⁻¹), ?_, ?_⟩
      · have hber_lo : ∀ z ∈ Metric.ball (0 : ℂ) 1, δ ≤ ‖analyticBerezin α φc z‖ := fun z hz ↦ by
          set Kz := Complex.DiskMeasureBergmanSpace.analyticReproducingKernel
            (Complex.standardRadialWeight α) z
          have hKz_pos : 0 < ‖Kz‖ ^ 2 := by
            rw [Complex.norm_sq_analyticReproducingKernel_standardRadialWeight α hz]
            exact Real.rpow_pos_of_pos
              (by have := mem_ball_zero_iff.mp hz; nlinarith [norm_nonneg z]) _
          rw [analyticBerezin_eq_inner α hφ_mem hz, norm_mul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (sq_nonneg _), le_inv_mul_iff₀ hKz_pos, mul_comm]
          exact (hcoer Kz).trans (RCLike.re_le_norm _)
        refine MemLp.of_bound
          ((Complex.aestronglyMeasurable_diskWeightMeasure_of_continuousOn _
            (hber_cont.inv₀ fun z hz ↦
              norm_pos_iff.mp (lt_of_lt_of_le hδ (hber_lo z hz)))).indicator
            isOpen_ball.measurableSet)
          δ⁻¹ ((Complex.ae_mem_ball_diskWeightMeasure _).mono fun z hz ↦ ?_)
        rw [indicator_of_mem hz, norm_inv]; exact inv_anti₀ hδ (hber_lo z hz)
      · filter_upwards [Complex.ae_mem_ball_diskWeightMeasure _] with z hz
        rw [indicator_of_mem hz]
        set Kz := Complex.DiskMeasureBergmanSpace.analyticReproducingKernel
          (Complex.standardRadialWeight α) z
        have hKz_pos : 0 < ‖Kz‖ ^ 2 := by
          rw [Complex.norm_sq_analyticReproducingKernel_standardRadialWeight α hz]
          exact Real.rpow_pos_of_pos
            (by have := mem_ball_zero_iff.mp hz; nlinarith [norm_nonneg z]) _
        have hne : analyticBerezin α φc z ≠ 0 := by
          intro h0
          have hc := hcoer Kz
          have heq := analyticBerezin_eq_inner α hφ_mem hz
          rw [h0, eq_comm, mul_eq_zero, inv_eq_zero, Complex.ofReal_eq_zero] at heq
          rcases heq with h1 | h2
          · linarith
          · rw [h2, map_zero] at hc; nlinarith
        exact mul_inv_cancel₀ hne
  tfae_have 2 → 4
  | hinv_ber => by
      have hber_nn : ∀ z ∈ Metric.ball (0 : ℂ) 1,
          0 ≤ (analyticBerezin α φc z).re ∧ (analyticBerezin α φc z).im = 0 := fun z hz ↦ by
        rw [hber_real z hz, Complex.ofReal_re, Complex.ofReal_im]
        exact ⟨mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
          (integral_nonneg_of_ae ((Complex.ae_mem_ball_diskWeightMeasure _).mono fun ζ hζ ↦
            mul_nonneg (hφ_nn ζ hζ) (sq_nonneg _))), rfl⟩
      obtain ⟨δ, hδ, hlo⟩ :=
        exists_lower_of_isInvertibleInLInf_continuousOn α hber_cont hber_nn hinv_ber
      exact exists_superlevel_boundaryBallDensity_of_berezin_lower α hφ_meas hφ_nn hφ_mem
        (Complex.analyticStandardKernel α)
        (fun z ↦ ‖Complex.DiskMeasureBergmanSpace.analyticReproducingKernel
          (Complex.standardRadialWeight α) z‖ ^ 2)
        (fun z hz ↦ (continuousOn_analyticStandardKernel_pair α (mem_ball_self zero_lt_one) hz).2)
        (fun z hz ↦ by
          rw [Complex.norm_sq_analyticReproducingKernel_standardRadialWeight α hz]
          have h1z : 0 < 1 - ‖z‖ ^ 2 := by
            have := mem_ball_zero_iff.mp hz; nlinarith [norm_nonneg z]
          have hp : 0 < (1 - ‖z‖ ^ 2) ^ (-(2 + α)) := Real.rpow_pos_of_pos h1z (-(2 + α))
          exact ⟨le_rfl, by linarith⟩)
        (fun z hz ↦ by
          set Kz := Complex.DiskMeasureBergmanSpace.analyticReproducingKernel
            (Complex.standardRadialWeight α) z
          rw [Complex.DiskMeasureBergmanSpace.norm_sq_eq_integral Kz]
          exact integral_congr_ae ((Complex.ae_mem_ball_diskWeightMeasure _).mono fun ζ hζ ↦ by
            change ‖Complex.analyticStandardKernel α z ζ‖ ^ 2 = ‖Kz ζ‖ ^ 2
            rw [Complex.analyticReproducingKernel_standardRadialWeight_apply α hz hζ]))
        (fun u z ζ hu ↦ by
          simp only [Complex.analyticStandardKernel_def]
          have hus : u * star u = 1 := by
            rw [Complex.star_def, Complex.mul_conj', hu, Complex.ofReal_one, one_pow]
          congr 2
          calc star (u * z) * (u * ζ) = (u * star u) * (star z * ζ) := by rw [star_mul']; ring
            _ = star z * ζ := by rw [hus, one_mul])
        (fun z₀ hz₀ ↦ integrableOn_boundaryBall_test_analytic α hz₀)
        (fun γ hγ {ε} hε ↦ exists_boundaryBall_test_analytic α γ hγ hε)
        hδ (fun z hz ↦ by have h := hlo z hz; rwa [hber_real z hz, Complex.ofReal_re] at h)
  tfae_have 4 ↔ 3 := exists_congr fun r ↦ and_congr_right fun _ ↦
    isAnalyticReverseCarlesonSet_standardRadialWeight_iff α
      (isOpen_ball.measurableSet.inter (measurableSet_lt measurable_const hφ_meas))
  tfae_have 3 → 5
  | ⟨r, hr, hrc⟩ => by
      set G : Set ℂ := {z ∈ Metric.ball (0 : ℂ) 1 | r < φ z}
      have hGm : MeasurableSet G :=
        isOpen_ball.measurableSet.inter (measurableSet_lt measurable_const hφ_meas)
      obtain ⟨C, hC, hbd⟩ := (isAnalyticReverseCarlesonSet_iff _ G).mp hrc
      refine ⟨r / C, div_pos hr hC, fun f ↦ ?_⟩
      have hm_lp : MemLp (f : ℂ → ℂ) 2 μ := by simpa [ENNReal.ofReal_ofNat] using f.memLp
      have hint_fφ : Integrable (fun z ↦ ‖f z‖ ^ 2 * φ z) μ := by
        have hint_c : Integrable (fun z ↦ star (f z) * (φc z * f z)) μ := by
          simpa [Pi.mul_def] using hm_lp.star.integrable_mul
            (hφ_mem.smul hm_lp : MemLp (φc • (f : ℂ → ℂ)) 2 μ)
        exact (Complex.reCLM.integrable_comp hint_c).congr (Eventually.of_forall fun z ↦ by
          dsimp only [Function.comp_apply, Complex.reCLM_apply, φc]
          rw [← mul_assoc, mul_right_comm, Complex.star_def, Complex.conj_mul',
            ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re])
      have hint_sq : Integrable (fun z ↦ ‖f z‖ ^ 2) μ :=
        (memLp_two_iff_integrable_sq_norm
          (Complex.aestronglyMeasurable_diskWeightMeasure_of_continuousOn _
            f.continuousOn)).mp hm_lp
      have hG_le : r * ∫ z in G, ‖f z‖ ^ 2 ∂μ ≤ ∫ z in G, ‖f z‖ ^ 2 * φ z ∂μ := by
        rw [← integral_const_mul]
        exact setIntegral_mono_on (hint_sq.integrableOn.const_mul r) hint_fφ.integrableOn hGm
          fun z hz ↦ by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hz.2.le (sq_nonneg _)
      have hall_ge : ∫ z in G, ‖f z‖ ^ 2 * φ z ∂μ ≤ ∫ z, ‖f z‖ ^ 2 * φ z ∂μ :=
        setIntegral_le_integral hint_fφ
          ((Complex.ae_mem_ball_diskWeightMeasure _).mono fun z hz ↦
            mul_nonneg (sq_nonneg _) (hφ_nn z hz))
      calc (r / C) * ‖f‖ ^ 2 ≤ (r / C) * (C * ∫ z in G, ‖f z‖ ^ 2 ∂μ) :=
            mul_le_mul_of_nonneg_left (hbd f) (div_pos hr hC).le
        _ = r * ∫ z in G, ‖f z‖ ^ 2 ∂μ := by rw [← mul_assoc, div_mul_cancel₀ r hC.ne']
        _ ≤ ∫ z, ‖f z‖ ^ 2 * φ z ∂μ := hG_le.trans hall_ge
  tfae_have 5 → 1
  | ⟨C, hC, hcoer⟩ => by
      have hu : IsUnit T := ContinuousLinearMap.isUnit_of_coercive T hC fun f ↦ by
        rw [inner_re_symm, hre_T f]; exact hcoer f
      rcases hu with ⟨u, hu_eq⟩
      rw [← hu_eq]
      exact ContinuousLinearMap.IsInvertible.of_inverse (g := ↑(u⁻¹)) u.val_inv u.inv_val
  tfae_finish

/-- **Corollary 4.5 (`\label{invertibility3}`, `main.tex:1165–1171`)**:
for a nonnegative bounded measurable function `φ` on `𝔻`, invertibility of `\mathbb{T}_φ` on
`L_a^2(ω_α)`, invertibility of `T_φ` on `L_h^2(ω_α)`, invertibility of `\widehat{φ}` in
`L^∞(ω_α)`, and invertibility of `\widetilde{φ}` in `L^∞(ω_α)` are all equivalent. -/
theorem invertible_nonneg_toeplitz_analytic_harmonic_tfae (α : ℝ) [Fact (-1 < α)]
    {φ : ℂ → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 ≤ φ z)
    (hφ_mem : MemLp (fun z ↦ (φ z : ℂ)) ∞
      (Complex.diskWeightMeasure (Complex.standardRadialWeight α))) :
    List.TFAE
      [(analyticToeplitz α (fun z ↦ (φ z : ℂ))).IsInvertible,
       (harmonicToeplitz α (fun z ↦ (φ z : ℂ))).IsInvertible,
       IsInvertibleInLInf α (analyticBerezin α (fun z ↦ (φ z : ℂ))),
       IsInvertibleInLInf α (harmonicBerezin α (fun z ↦ (φ z : ℂ)))] := by
  have hT_harm := invertible_harmonicToeplitz_nonneg_tfae α hφ_meas hφ_nn hφ_mem
  have hT_an := invertible_analyticToeplitz_nonneg_tfae α hφ_meas hφ_nn hφ_mem
  tfae_have 1 ↔ 3 := hT_an.out 1 2
  tfae_have 2 ↔ 4 := hT_harm.out 1 2
  tfae_have 1 ↔ 2 := by
    refine (hT_an.out 1 4).trans ((exists_congr fun r ↦ and_congr_right fun _ ↦
      isReverseCarlesonSet_standardRadialWeight_iff α
        (isOpen_ball.measurableSet.inter (measurableSet_lt measurable_const hφ_meas))).trans
      (hT_harm.out 1 3).symm)
  tfae_finish


end Papers.arxiv_1603_06085
