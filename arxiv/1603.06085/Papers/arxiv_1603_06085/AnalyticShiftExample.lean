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

public import Papers.arxiv_1603_06085.InvertibilityAnalytic
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Bilateral Shift Counterexample for Analytic Toeplitz Invertibility (`arXiv:1603.06085v1`)

Formalizes the second half of Theorem 4.6 (`Analytic`, Section 4) of Zipeng Wang and Xianfeng
Zhao, *Toeplitz operators on the weighted harmonic Bergman spaces* (`arXiv:1603.06085v1`): for
$\varphi(z) = z \in H^\infty(\mathbb{D})$, $\varphi$ is not invertible in
$L^\infty(\omega_\alpha)$ (nor in $H^\infty$), yet $T_z$ is invertible on $L_h^2(\omega_\alpha)$
as a bilateral weighted shift on the orthogonal $\mathbb{Z}$-basis
$\{z^m / \|z^m\|,\, \bar{z}^{n+1} / \|z^{n+1}\|\}$, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1603_06085

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate

local instance instFactOneLeTwoAnalyticShift : Fact ((1 : ℝ) ≤ 2) := ⟨by norm_num⟩

/-! ### 1. The Coordinate Symbol `φ(z) = z` in `H^∞(𝔻)` Is Not Invertible in `L^∞(ω_α)` -/

/-- The coordinate function `z ↦ z` belongs to `H^∞(𝔻)`. -/
theorem isBoundedAnalyticSymbol_id (α : ℝ) [Fact (-1 < α)] :
    IsBoundedAnalyticSymbol α (fun z : ℂ ↦ z) :=
  IsBoundedAnalyticSymbol.of_bound α differentiableOn_id (M := 1) fun _ hz ↦
    (mem_ball_zero_iff.mp hz).le

/-- The symbol `z ↦ z` is not invertible in `L^∞(ω_α)`. -/
theorem not_isInvertibleLInf_id (α : ℝ) [Fact (-1 < α)] :
    ¬ ∃ ψ : ℂ → ℂ, MemLp ψ ∞ (Complex.diskWeightMeasure (Complex.standardRadialWeight α)) ∧
      ∀ᵐ z ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α), z * ψ z = 1 := by
  rintro ⟨ψ, hψ, hmul⟩
  set μ := Complex.diskWeightMeasure (Complex.standardRadialWeight α)
  set M : ℝ := (eLpNorm ψ ∞ μ).toReal
  have hae_bd : ∀ᵐ z ∂μ, ‖ψ z‖ ≤ M := (ae_le_eLpNormEssSup (f := ψ) (μ := μ)).mono fun z hz ↦ by
    have ht : eLpNormEssSup ψ μ ≠ ∞ := by
      rw [← eLpNorm_exponent_top hψ.aestronglyMeasurable]; exact hψ.eLpNorm_lt_top.ne
    dsimp only [M]; rw [eLpNorm_exponent_top hψ.aestronglyMeasurable]
    exact ENNReal.toReal_mono ht hz
  set r : ℝ := (2 * max M 1)⁻¹
  have hM1 : (1 : ℝ) ≤ max M 1 := le_max_right M 1
  have hr_pos : 0 < r := by positivity
  have hr_le : r ≤ 1 / 2 := by
    rw [one_div]; exact (inv_le_inv₀ (by positivity) (by norm_num)).mpr (by linarith)
  set c : ℂ := ((r / 2 : ℝ) : ℂ)
  have hc_ball : c ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
  have hex : ∃ z ∈ Metric.ball c (r / 2), z * ψ z = 1 ∧ ‖ψ z‖ ≤ M := by
    by_contra hnone
    let g : ℂ → ℝ := fun z ↦ max (r / 2 - ‖z - c‖) 0
    have hg_cont : ContinuousOn g (Metric.ball (0 : ℂ) 1) :=
      ((continuous_const.sub (continuous_id.sub continuous_const).norm).sup
        continuous_const).continuousOn
    have hg_ae : g =ᵐ[μ] 0 := (hmul.and hae_bd).mono fun z ⟨h1, h2⟩ ↦ by
      have hz_not : z ∉ Metric.ball c (r / 2) := fun hz ↦ hnone ⟨z, hz, h1, h2⟩
      rw [Metric.mem_ball, dist_eq_norm, not_lt] at hz_not
      exact max_eq_right (sub_nonpos.mpr hz_not)
    have hc0 : g c = 0 :=
      eqOn_ball_of_ae_eq_diskWeightMeasure hg_cont continuousOn_const hg_ae hc_ball
    dsimp only [g] at hc0
    rw [sub_self, norm_zero, sub_zero, max_eq_left (by positivity)] at hc0
    linarith
  obtain ⟨z, hzc, hzmul, hzbd⟩ := hex
  have hzn : ‖z‖ < r := by
    have h1 : ‖z - c‖ < r / 2 := mem_ball_iff_norm.mp hzc
    have h2 : ‖c‖ = r / 2 := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc ‖z‖ = ‖(z - c) + c‖ := by ring_nf
      _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
      _ < r / 2 + r / 2 := by linarith
      _ = r := by ring
  have h1 : (1 : ℝ) = ‖z‖ * ‖ψ z‖ := by simpa [norm_mul] using congrArg norm hzmul.symm
  have hle : 1 ≤ r * M := h1 ▸ mul_le_mul hzn.le hzbd (norm_nonneg _) hr_pos.le
  have hrM : r * M ≤ 1 / 2 := by
    have hMle : M ≤ max M 1 := le_max_left M 1
    calc r * M ≤ r * max M 1 := mul_le_mul_of_nonneg_left hMle hr_pos.le
      _ = (2 * max M 1)⁻¹ * max M 1 := rfl
      _ = 1 / 2 := by field_simp
  linarith

/-- The symbol `z ↦ z` is not invertible in `H^∞(𝔻)`. -/
theorem not_isInvertibleAnalyticSymbol_id (α : ℝ) [Fact (-1 < α)] :
    ¬ IsInvertibleAnalyticSymbol α (fun z : ℂ ↦ z) := by
  rw [isInvertibleAnalyticSymbol_iff]
  rintro ⟨_, ψ, hψ, hm⟩
  rw [isBoundedAnalyticSymbol_iff] at hψ
  exact not_isInvertibleLInf_id α ⟨ψ, hψ.2, hm⟩

/-! ### 2. Monomial Norms and Orthogonal `ℤ`-Basis of `L_h^2(ω_α)` -/

/-- Squared `L_a^2(ω_α)`-norm of the monomial `z^n`. -/
noncomputable def stdMonomNormSq (α : ℝ) [Fact (-1 < α)] (n : ℕ) : ℝ :=
  ‖Complex.DiskMeasureBergmanSpace.monomialStandardRadial α n‖ ^ 2

/-- Definitional expansion of `stdMonomNormSq`. -/
theorem stdMonomNormSq_def (α : ℝ) [Fact (-1 < α)] (n : ℕ) :
    stdMonomNormSq α n = ‖Complex.DiskMeasureBergmanSpace.monomialStandardRadial α n‖ ^ 2 := by
  unfold stdMonomNormSq; rfl

/-- Explicit Gamma formula for `‖z^n‖_{L_a^2(ω_α)}^2`. -/
theorem stdMonomNormSq_eq (α : ℝ) [Fact (-1 < α)] (n : ℕ) :
    stdMonomNormSq α n =
      (1 + α) * (Real.Gamma ((n : ℝ) + 1) * Real.Gamma (α + 1) /
        Real.Gamma ((n : ℝ) + α + 2)) := by
  rw [stdMonomNormSq_def, Complex.DiskMeasureBergmanSpace.norm_sq_eq_integral,
    Complex.integral_standardRadialWeight_eq, smul_eq_mul]
  let mn := Complex.DiskWeightedBergmanSpace.monomial 2 α n
  have heq : (∫ z, ‖Complex.DiskMeasureBergmanSpace.monomialStandardRadial α n z‖ ^ 2
      ∂Complex.weightedDiskAreaMeasure α) = ‖mn‖ ^ 2 := by
    have hnorm := Complex.DiskWeightedBergmanSpace.norm_rpow_eq_integral mn
    simp only [Real.rpow_ofNat] at hnorm
    rw [hnorm]
    refine integral_congr_ae ((Complex.ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦ ?_)
    dsimp only
    rw [Complex.DiskMeasureBergmanSpace.monomialStandardRadial_apply_of_mem α n hz,
      Complex.DiskWeightedBergmanSpace.monomial_apply_of_mem 2 α n hz]
  rw [heq]
  have hrpow := Complex.DiskWeightedBergmanSpace.norm_monomial_rpow (p := 2) (α := α) n
  simp only [Real.rpow_ofNat] at hrpow
  have hmul2 : (n : ℝ) * 2 / 2 = (n : ℝ) := by ring
  rw [hrpow, hmul2]

/-- Positivity of `stdMonomNormSq α n`. -/
theorem stdMonomNormSq_pos (α : ℝ) [Fact (-1 < α)] (n : ℕ) : 0 < stdMonomNormSq α n := by
  rw [stdMonomNormSq_eq]
  have hα : 0 < 1 + α := by linarith [(Fact.out : -1 < α)]
  have hG1 : 0 < Real.Gamma ((n : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hG2 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hG3 : 0 < Real.Gamma ((n : ℝ) + α + 2) := Real.Gamma_pos_of_pos (by linarith [hα])
  positivity

/-- Ratio identity `‖z^{n+1}‖^2 / ‖z^n‖^2 = (n + 1) / (n + α + 2)`. -/
theorem stdMonomNormSq_succ_div (α : ℝ) [Fact (-1 < α)] (n : ℕ) :
    stdMonomNormSq α (n + 1) / stdMonomNormSq α n = ((n : ℝ) + 1) / ((n : ℝ) + α + 2) := by
  rw [stdMonomNormSq_eq, stdMonomNormSq_eq]
  have hα : 0 < 1 + α := by linarith [(Fact.out : -1 < α)]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hna : (n : ℝ) + α + 2 ≠ 0 := by linarith
  have hG1 : Real.Gamma ((n : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG2 : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG3 : Real.Gamma ((n : ℝ) + α + 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h1 : Real.Gamma (((n + 1 : ℕ) : ℝ) + 1) =
      ((n : ℝ) + 1) * Real.Gamma ((n : ℝ) + 1) := by
    push_cast; rw [show (n : ℝ) + 1 + 1 = ((n : ℝ) + 1) + 1 by ring, Real.Gamma_add_one hn1]
  have h2 : Real.Gamma (((n + 1 : ℕ) : ℝ) + α + 2) =
      ((n : ℝ) + α + 2) * Real.Gamma ((n : ℝ) + α + 2) := by
    push_cast
    rw [show (n : ℝ) + 1 + α + 2 = ((n : ℝ) + α + 2) + 1 by ring, Real.Gamma_add_one hna]
  rw [h1, h2]
  field_simp

/-- `L_a^2(ω_α)`-norm `‖z^n‖`. -/
noncomputable def stdMonomNorm (α : ℝ) [Fact (-1 < α)] (n : ℕ) : ℝ :=
  ‖Complex.DiskMeasureBergmanSpace.monomialStandardRadial α n‖

/-- Positivity of `stdMonomNorm α n`. -/
theorem stdMonomNorm_pos (α : ℝ) [Fact (-1 < α)] (n : ℕ) : 0 < stdMonomNorm α n := by
  have hsq : 0 < stdMonomNorm α n ^ 2 := stdMonomNormSq_pos α n
  exact norm_pos_iff.mpr fun h0 ↦ by simp [stdMonomNorm, h0] at hsq

/-- Identity `(stdMonomNorm α n)^2 = stdMonomNormSq α n`. -/
theorem stdMonomNorm_sq (α : ℝ) [Fact (-1 < α)] (n : ℕ) :
    stdMonomNorm α n ^ 2 = stdMonomNormSq α n := by
  unfold stdMonomNorm stdMonomNormSq; rfl

/-- Orthogonality of distinct powers `(star z)^m * z^n` against `ω_α`. -/
theorem integral_star_pow_mul_pow_standardRadial (α : ℝ) [Fact (-1 < α)] {m n : ℕ}
    (hmn : m ≠ n) :
    ∫ z, (star z) ^ m * z ^ n ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α) =
      0 := by
  let fm := Complex.DiskMeasureBergmanSpace.monomialStandardRadial α m
  let fn := Complex.DiskMeasureBergmanSpace.monomialStandardRadial α n
  have hint : Integrable (fun z ↦ (star z) ^ m * z ^ n)
      (Complex.diskWeightMeasure (Complex.standardRadialWeight α)) := by
    refine (Complex.DiskMeasureHarmonicBergmanSpace.integrable_star_mul fm.toHarmonic
      fn.toHarmonic).congr ((Complex.ae_mem_ball_diskWeightMeasure _).mono fun z hz ↦ ?_)
    dsimp only
    rw [Complex.DiskMeasureBergmanSpace.toHarmonic_apply,
      Complex.DiskMeasureBergmanSpace.toHarmonic_apply,
      Complex.DiskMeasureBergmanSpace.monomialStandardRadial_apply_of_mem α m hz,
      Complex.DiskMeasureBergmanSpace.monomialStandardRadial_apply_of_mem α n hz, star_pow]
  have hint_w : Integrable (fun z ↦ (star z) ^ m * z ^ n)
      (Complex.weightedDiskAreaMeasure α) :=
    (Complex.integrable_standardRadialWeight_iff α).mp hint
  rw [Complex.integral_standardRadialWeight_eq,
    Complex.integral_weightedDiskAreaMeasure_eq_integral_circleAverage hint_w]
  have hzero : ∀ r ∈ Ioo (0 : ℝ) 1,
      (2 * r * (1 - r ^ 2) ^ α) • Real.circleAverage (fun z ↦ (star z) ^ m * z ^ n) 0 r = 0 := by
    intro r _
    rw [Real.circleAverage_def]
    let c : ℂ := (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * Complex.I
    have hc : c ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr (sub_ne_zero.mpr (by omega))) Complex.I_ne_zero
    have hint_c : (∫ θ in (0 : ℝ)..2 * Real.pi,
        (star (circleMap 0 r θ)) ^ m * (circleMap 0 r θ) ^ n) =
        ((r : ℂ) ^ (m + n)) * ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp (c * (θ : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hmap : circleMap 0 r θ = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
        simp [circleMap]
      have hstar : star (circleMap 0 r θ) =
          (r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)) := by
        rw [hmap, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
        simp [mul_comm]
      rw [hstar, hmap, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      calc ((r : ℂ) ^ m * Complex.exp (↑m * -((θ : ℂ) * Complex.I))) *
            ((r : ℂ) ^ n * Complex.exp (↑n * ((θ : ℂ) * Complex.I)))
        _ = (r : ℂ) ^ (m + n) * (Complex.exp (↑n * ((θ : ℂ) * Complex.I)) *
            Complex.exp (-(↑m * ((θ : ℂ) * Complex.I)))) := by
          rw [pow_add, mul_neg]; ring
        _ = (r : ℂ) ^ (m + n) * Complex.exp (c * (θ : ℂ)) := by
          rw [← Complex.exp_add]; congr 2; simp only [c, Int.cast_sub, Int.cast_natCast]; ring
    have hexp0 : (∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp (c * (θ : ℂ))) = 0 := by
      rw [integral_exp_mul_complex hc]
      have hper : Complex.exp (c * (2 * (Real.pi : ℂ))) = 1 := by
        rw [show c * (2 * (Real.pi : ℂ)) =
          (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
          simp only [c]; push_cast; ring]
        exact Complex.exp_int_mul_two_pi_mul_I _
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, hper, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, sub_self, zero_div]
    rw [hint_c, hexp0, mul_zero, smul_zero, smul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioo hzero]
  simp

/-- Normalized orthogonal `ℤ`-basis `{z^m / ‖z^m‖ (m ≥ 0), \bar{z}^{n+1} / ‖z^{n+1}‖ (n ≥ 0)}`. -/
noncomputable def harmBasisVec (α : ℝ) [Fact (-1 < α)] :
    ℤ → Complex.DiskMeasureHarmonicBergmanSpace 2 (Complex.standardRadialWeight α)
  | Int.ofNat m =>
      ((stdMonomNorm α m : ℂ)⁻¹) •
        (Complex.DiskMeasureBergmanSpace.monomialStandardRadial α m).toHarmonic
  | Int.negSucc n =>
      ((stdMonomNorm α (n + 1) : ℂ)⁻¹) •
        (Complex.DiskMeasureBergmanSpace.monomialStandardRadial α (n + 1)).toHarmonic.«conj»

private lemma inner_monomialStandardRadial_eq (α : ℝ) [Fact (-1 < α)] (m n : ℕ) :
    ⟪Complex.DiskMeasureBergmanSpace.monomialStandardRadial α m,
      Complex.DiskMeasureBergmanSpace.monomialStandardRadial α n⟫_ℂ =
      if m = n then (stdMonomNormSq α m : ℂ) else 0 := by
  by_cases hmn : m = n
  · subst hmn
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), inner_self_eq_norm_sq_to_K]
    simp [stdMonomNormSq_def]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hmn h).elim), Complex.DiskMeasureBergmanSpace.inner_def]
    have heq : (∫ z, star (Complex.DiskMeasureBergmanSpace.monomialStandardRadial α m z) *
        Complex.DiskMeasureBergmanSpace.monomialStandardRadial α n z
        ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α)) =
        ∫ z, (star z) ^ m * z ^ n
          ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α) := by
      refine integral_congr_ae ((Complex.ae_mem_ball_diskWeightMeasure _).mono fun z hz ↦ ?_)
      dsimp only
      rw [Complex.DiskMeasureBergmanSpace.monomialStandardRadial_apply_of_mem α m hz,
        Complex.DiskMeasureBergmanSpace.monomialStandardRadial_apply_of_mem α n hz, star_pow]
    rw [heq, integral_star_pow_mul_pow_standardRadial α hmn]

private lemma inner_monomial_toHarmonic_conj (α : ℝ) [Fact (-1 < α)] (m n : ℕ) :
    ⟪(Complex.DiskMeasureBergmanSpace.monomialStandardRadial α m).toHarmonic,
      (Complex.DiskMeasureBergmanSpace.monomialStandardRadial α (n + 1)).toHarmonic.«conj»⟫_ℂ =
      0 := by
  rw [Complex.DiskMeasureHarmonicBergmanSpace.inner_def]
  have heq : (∫ z,
      star ((Complex.DiskMeasureBergmanSpace.monomialStandardRadial α m).toHarmonic z) *
      (Complex.DiskMeasureBergmanSpace.monomialStandardRadial α (n + 1)).toHarmonic.«conj» z
      ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α)) =
      star (∫ z, z ^ (m + n + 1)
        ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α)) := by
    rw [Complex.star_def, ← integral_conj]
    refine integral_congr_ae ((Complex.ae_mem_ball_diskWeightMeasure _).mono fun z hz ↦ ?_)
    dsimp only
    rw [Complex.DiskMeasureHarmonicBergmanSpace.conj_apply,
      Complex.DiskMeasureBergmanSpace.toHarmonic_apply,
      Complex.DiskMeasureBergmanSpace.toHarmonic_apply,
      Complex.DiskMeasureBergmanSpace.monomialStandardRadial_apply_of_mem α m hz,
      Complex.DiskMeasureBergmanSpace.monomialStandardRadial_apply_of_mem α (n + 1) hz,
      ← Complex.star_def, ← star_mul, ← pow_add]
    ring_nf
  have hharm : HarmonicOnNhd (fun z : ℂ ↦ z ^ (m + n + 1)) (Metric.ball (0 : ℂ) 1) :=
    fun z _ ↦ (analyticAt_id.pow _).harmonicAt
  have hint : Integrable (fun z : ℂ ↦ z ^ (m + n + 1))
      (Complex.diskWeightMeasure (Complex.standardRadialWeight α)) := by
    have hi := (Complex.DiskMeasureBergmanSpace.monomialStandardRadial α
      (m + n + 1)).toHarmonic.memLp_two.integrable one_le_two
    refine hi.congr ((Complex.ae_mem_ball_diskWeightMeasure _).mono fun z hz ↦ ?_)
    dsimp only
    rw [Complex.DiskMeasureBergmanSpace.toHarmonic_apply,
      Complex.DiskMeasureBergmanSpace.monomialStandardRadial_apply_of_mem α (m + n + 1) hz]
  rw [heq, Complex.integral_standardRadialWeight_eq_eval_zero α hharm hint]
  simp [zero_pow (by omega : m + n + 1 ≠ 0)]

/-- Orthonormality of `harmBasisVec α` in `L_h^2(ω_α)`. -/
theorem orthonormal_harmBasisVec (α : ℝ) [Fact (-1 < α)] : Orthonormal ℂ (harmBasisVec α) := by
  rw [orthonormal_iff_ite]; intro i j
  cases i with
  | ofNat m =>
    cases j with
    | ofNat n =>
      dsimp only [harmBasisVec]
      rw [inner_smul_left, inner_smul_right, Complex.DiskMeasureBergmanSpace.inner_toHarmonic,
        inner_monomialStandardRadial_eq]
      by_cases hmn : m = n
      · subst hmn
        have hpos : (stdMonomNorm α m : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (stdMonomNorm_pos α m).ne'
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          map_inv₀, Complex.conj_ofReal, ← stdMonomNorm_sq]
        push_cast; field_simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hmn h).elim),
          ite_eq_right_iff.mpr (fun h ↦ absurd (Int.ofNat.inj h) hmn), mul_zero, mul_zero]
    | negSucc n =>
      dsimp only [harmBasisVec]
      rw [inner_smul_left, inner_smul_right, inner_monomial_toHarmonic_conj, mul_zero, mul_zero]
      exact (ite_eq_right_iff.mpr (fun h ↦ by cases h)).symm
  | negSucc m =>
    cases j with
    | ofNat n =>
      dsimp only [harmBasisVec]
      rw [inner_smul_left, inner_smul_right, ← inner_conj_symm, inner_monomial_toHarmonic_conj,
        map_zero, mul_zero, mul_zero]
      exact (ite_eq_right_iff.mpr (fun h ↦ by cases h)).symm
    | negSucc n =>
      dsimp only [harmBasisVec]
      rw [inner_smul_left, inner_smul_right,
        Complex.DiskMeasureHarmonicBergmanSpace.inner_conj_conj,
        Complex.DiskMeasureBergmanSpace.inner_toHarmonic, inner_monomialStandardRadial_eq]
      by_cases hmn : m = n
      · subst hmn
        have hpos : (stdMonomNorm α (m + 1) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (stdMonomNorm_pos α (m + 1)).ne'
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          map_inv₀, Complex.conj_ofReal, ← stdMonomNorm_sq]
        push_cast; field_simp
      · have hsucc : n + 1 ≠ m + 1 := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ (hsucc h).elim),
          ite_eq_right_iff.mpr (fun h ↦ absurd (Int.negSucc.inj h) hmn), mul_zero, mul_zero]

private lemma harmBasisVec_orthogonal_eq_bot (α : ℝ) [Fact (-1 < α)] :
    (Submodule.span ℂ (Set.range (harmBasisVec α)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro f hf
  rw [Submodule.mem_orthogonal] at hf
  obtain ⟨g, h, hg0, rfl, _, _⟩ :=
    Complex.DiskMeasureHarmonicBergmanSpace.exists_orthogonal_decomposition α f
  have horth_m (m : ℕ) :
      ⟪(Complex.DiskMeasureBergmanSpace.monomialStandardRadial α m).toHarmonic,
        g.toHarmonic + h.toHarmonic.«conj»⟫_ℂ = 0 := by
    have h1 := hf (harmBasisVec α (Int.ofNat m)) (Submodule.subset_span ⟨_, rfl⟩)
    dsimp only [harmBasisVec] at h1
    rw [inner_smul_left] at h1
    have hinv : star ((stdMonomNorm α m : ℂ)⁻¹) ≠ 0 := by
      rw [star_inv₀]
      exact inv_ne_zero (star_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (stdMonomNorm_pos α m).ne'))
    exact (mul_eq_zero.mp h1).resolve_left hinv
  have hh0 : h 0 = 0 := by
    have h0 := horth_m 0
    rw [inner_add_right] at h0
    have hg_zero : ⟪(Complex.DiskMeasureBergmanSpace.monomialStandardRadial α 0).toHarmonic,
        g.toHarmonic⟫_ℂ = 0 := by
      rw [Complex.DiskMeasureBergmanSpace.inner_toHarmonic, ← oneElem_def, inner_oneElem_left,
        hg0]
    have hh_eval : ⟪(Complex.DiskMeasureBergmanSpace.monomialStandardRadial α 0).toHarmonic,
        h.toHarmonic.«conj»⟫_ℂ = star (h 0) := by
      rw [Complex.DiskMeasureHarmonicBergmanSpace.inner_def]
      have heq : (∫ z, star ((Complex.DiskMeasureBergmanSpace.monomialStandardRadial α
            0).toHarmonic z) * h.toHarmonic.«conj» z
          ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α)) =
          star (∫ z, h z ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α)) := by
        rw [Complex.star_def, ← integral_conj]
        refine integral_congr_ae ((Complex.ae_mem_ball_diskWeightMeasure _).mono fun z hz ↦ ?_)
        dsimp only
        rw [Complex.DiskMeasureHarmonicBergmanSpace.conj_apply,
          Complex.DiskMeasureBergmanSpace.toHarmonic_apply,
          Complex.DiskMeasureBergmanSpace.toHarmonic_apply,
          Complex.DiskMeasureBergmanSpace.monomialStandardRadial_apply_of_mem α 0 hz, pow_zero,
          map_one, one_mul, ← Complex.star_def]
      have hint : Integrable (fun z ↦ h z)
          (Complex.diskWeightMeasure (Complex.standardRadialWeight α)) :=
        (h.toHarmonic.memLp_two.integrable one_le_two).congr
          (Eventually.of_forall fun z ↦ Complex.DiskMeasureBergmanSpace.toHarmonic_apply h z)
      rw [heq, Complex.integral_standardRadialWeight_eq_eval_zero α
        (fun z hz ↦ (h.analyticOnNhd z hz).harmonicAt) hint]
    rw [hg_zero, zero_add, hh_eval] at h0
    exact star_eq_zero.mp h0
  have hg_orth : ∀ m : ℕ,
      ⟪Complex.DiskMeasureBergmanSpace.monomialStandardRadial α m, g⟫_ℂ = 0 := fun m ↦ by
    have hm := horth_m m
    rw [inner_add_right, Complex.DiskMeasureBergmanSpace.inner_toHarmonic] at hm
    cases m with
    | zero =>
      rw [← oneElem_def, inner_oneElem_left, hg0]
    | succ k =>
      have hk0 : Complex.DiskMeasureBergmanSpace.monomialStandardRadial α (k + 1) 0 = 0 := by
        rw [Complex.DiskMeasureBergmanSpace.monomialStandardRadial_apply_of_mem α (k + 1)
          (Metric.mem_ball_self zero_lt_one), zero_pow (Nat.succ_ne_zero k)]
      rw [Complex.DiskMeasureHarmonicBergmanSpace.inner_toHarmonic_conj_eq_zero α hk0,
        add_zero] at hm
      exact hm
  have eq_zero_of_orth (v : Complex.DiskMeasureBergmanSpace 2 (Complex.standardRadialWeight α))
      (hv : ∀ m : ℕ, ⟪Complex.DiskMeasureBergmanSpace.monomialStandardRadial α m, v⟫_ℂ = 0) :
      v = 0 := by
    have hcl : IsClosed {x : Complex.DiskMeasureBergmanSpace 2 (Complex.standardRadialWeight α) |
        ⟪x, v⟫_ℂ = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    have hsub : (Submodule.span ℂ
        (Set.range (Complex.DiskMeasureBergmanSpace.monomialStandardRadial α)) :
          Set (Complex.DiskMeasureBergmanSpace 2 (Complex.standardRadialWeight α))) ⊆
        {x | ⟪x, v⟫_ℂ = 0} := by
      intro x hx
      refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
        (fun a b _ _ ha hb ↦ by
          simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [inner_add_left, ha, hb, add_zero])
        (fun c a _ ha ↦ by
          simp only [Set.mem_ofPred_eq] at ha ⊢; rw [inner_smul_left, ha, mul_zero]) hx
      rcases hy with ⟨m, rfl⟩
      exact hv m
    have hall : (Set.univ :
        Set (Complex.DiskMeasureBergmanSpace 2 (Complex.standardRadialWeight α))) ⊆
        {x | ⟪x, v⟫_ℂ = 0} := by
      have hcl_eq :=
        (Complex.DiskMeasureBergmanSpace.dense_span_monomial_standardRadialWeight α).closure_eq
      rw [← hcl_eq]
      exact closure_minimal hsub hcl
    exact inner_self_eq_zero.mp (hall (Set.mem_univ v))
  have hg_zero : g = 0 := eq_zero_of_orth g hg_orth
  have hh_orth : ∀ m : ℕ,
      ⟪Complex.DiskMeasureBergmanSpace.monomialStandardRadial α m, h⟫_ℂ = 0 := fun m ↦ by
    cases m with
    | zero => rw [← oneElem_def, inner_oneElem_left, hh0]
    | succ n =>
      have h1 := hf (harmBasisVec α (Int.negSucc n)) (Submodule.subset_span ⟨_, rfl⟩)
      dsimp only [harmBasisVec] at h1
      rw [hg_zero, Complex.DiskMeasureBergmanSpace.toHarmonic_zero, zero_add, inner_smul_left,
        Complex.DiskMeasureHarmonicBergmanSpace.inner_conj_conj,
        Complex.DiskMeasureBergmanSpace.inner_toHarmonic] at h1
      have hinv : star ((stdMonomNorm α (n + 1) : ℂ)⁻¹) ≠ 0 := by
        rw [star_inv₀]
        exact inv_ne_zero
          (star_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (stdMonomNorm_pos α (n + 1)).ne'))
      rw [← inner_conj_symm, (mul_eq_zero.mp h1).resolve_left hinv, map_zero]
  have hh_zero : h = 0 := eq_zero_of_orth h hh_orth
  rw [hg_zero, hh_zero, Complex.DiskMeasureBergmanSpace.toHarmonic_zero,
    Complex.DiskMeasureHarmonicBergmanSpace.conj_zero, add_zero]

/-- Complete `ℤ`-indexed Hilbert basis `{z^m / ‖z^m‖, \bar{z}^{n+1} / ‖z^{n+1}‖}`
of `L_h^2(ω_α)`. -/
noncomputable def harmHilbertBasis (α : ℝ) [Fact (-1 < α)] :
    HilbertBasis ℤ ℂ (Complex.DiskMeasureHarmonicBergmanSpace 2 (Complex.standardRadialWeight α)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_harmBasisVec α)
    (harmBasisVec_orthogonal_eq_bot α)

private lemma harmHilbertBasis_apply (α : ℝ) [Fact (-1 < α)] (k : ℤ) :
    harmHilbertBasis α k = harmBasisVec α k := by
  unfold harmHilbertBasis
  exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot (orthonormal_harmBasisVec α)
    (harmBasisVec_orthogonal_eq_bot α)) k

/-! ### 3. Bilateral Weighted Shift Representation of `T_z` and Its Bounded Inverse `S` -/

/-- Bilateral shift weights `w_k = ‖z^{m+1}‖ / ‖z^m‖` (`k = m ≥ 0`) or
`‖z^{n+1}‖ / ‖z^n‖` (`k = -(n + 1) < 0`). -/
noncomputable def shiftWeight (α : ℝ) [Fact (-1 < α)] : ℤ → ℝ
  | Int.ofNat m => stdMonomNorm α (m + 1) / stdMonomNorm α m
  | Int.negSucc n => stdMonomNorm α (n + 1) / stdMonomNorm α n

private lemma stdMonomNorm_ratio_bounds (α : ℝ) [Fact (-1 < α)] (n : ℕ) :
    (Real.sqrt (α + 2))⁻¹ ≤ stdMonomNorm α (n + 1) / stdMonomNorm α n ∧
      stdMonomNorm α (n + 1) / stdMonomNorm α n ≤ 1 := by
  have hα : 0 < 1 + α := by linarith [(Fact.out : -1 < α)]
  have hsq : (stdMonomNorm α (n + 1) / stdMonomNorm α n) ^ 2 =
      ((n : ℝ) + 1) / ((n : ℝ) + α + 2) := by
    rw [div_pow, stdMonomNorm_sq, stdMonomNorm_sq, stdMonomNormSq_succ_div]
  have hpos : 0 ≤ stdMonomNorm α (n + 1) / stdMonomNorm α n :=
    div_nonneg (stdMonomNorm_pos α _).le (stdMonomNorm_pos α _).le
  have hlo : (α + 2)⁻¹ ≤ ((n : ℝ) + 1) / ((n : ℝ) + α + 2) := by
    rw [← one_div, div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hhi : ((n : ℝ) + 1) / ((n : ℝ) + α + 2) ≤ 1 :=
    (div_le_one (by linarith)).mpr (by linarith)
  refine ⟨?_, ?_⟩
  · have := Real.sqrt_le_sqrt (hlo.trans_eq hsq.symm)
    rwa [Real.sqrt_inv, Real.sqrt_sq hpos] at this
  · have := Real.sqrt_le_sqrt (hsq.symm ▸ hhi)
    rwa [Real.sqrt_one, Real.sqrt_sq hpos] at this

/-- Uniform bounds `(α + 2)^(-1/2) ≤ shiftWeight α k ≤ 1` for all `k : ℤ`. -/
theorem shiftWeight_bounds (α : ℝ) [Fact (-1 < α)] (k : ℤ) :
    (Real.sqrt (α + 2))⁻¹ ≤ shiftWeight α k ∧ shiftWeight α k ≤ 1 := by
  cases k with
  | ofNat m => exact stdMonomNorm_ratio_bounds α m
  | negSucc n => exact stdMonomNorm_ratio_bounds α n

/-- Action of `T_z` on the orthonormal basis `harmBasisVec α`: `T_z e_k = w_k e_{k+1}`. -/
theorem harmonicToeplitz_id_harmBasisVec (α : ℝ) [Fact (-1 < α)] (k : ℤ) :
    harmonicToeplitz α (fun z ↦ z) (harmBasisVec α k) =
      (shiftWeight α k : ℂ) • harmBasisVec α (k + 1) := by
  refine (harmHilbertBasis α).repr.injective (lp.ext (funext fun j ↦ ?_))
  rw [HilbertBasis.repr_apply_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    harmHilbertBasis_apply, ← harmHilbertBasis_apply α (k + 1),
    (harmHilbertBasis α).repr_self (k + 1), lp.single_apply,
    inner_harmonicToeplitz α
      ((isBoundedAnalyticSymbol_iff α _).mp (isBoundedAnalyticSymbol_id α)).2]
  simp only [Pi.single_apply]
  cases k with
  | ofNat m =>
    have hmn0 : stdMonomNorm α m ≠ 0 := (stdMonomNorm_pos α m).ne'
    cases j with
    | ofNat p =>
      have hpn0 : stdMonomNorm α p ≠ 0 := (stdMonomNorm_pos α p).ne'
      have hint : (∫ z, star (harmBasisVec α (Int.ofNat p) z) * z *
            harmBasisVec α (Int.ofNat m) z
          ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α)) =
          ((stdMonomNorm α p : ℂ)⁻¹ * (stdMonomNorm α m : ℂ)⁻¹) *
            ∫ z, (star z) ^ p * z ^ (m + 1)
              ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α) := by
        rw [← integral_const_mul]
        refine integral_congr_ae ((Complex.ae_mem_ball_diskWeightMeasure _).mono fun z hz ↦ ?_)
        dsimp only [harmBasisVec]
        rw [Complex.DiskMeasureHarmonicBergmanSpace.smul_apply,
          Complex.DiskMeasureHarmonicBergmanSpace.smul_apply,
          Complex.DiskMeasureBergmanSpace.toHarmonic_apply,
          Complex.DiskMeasureBergmanSpace.toHarmonic_apply,
          Complex.DiskMeasureBergmanSpace.monomialStandardRadial_apply_of_mem α p hz,
          Complex.DiskMeasureBergmanSpace.monomialStandardRadial_apply_of_mem α m hz,
          star_mul', star_inv₀, star_pow, pow_succ', Complex.star_def, Complex.conj_ofReal,
          ← Complex.star_def]
        ring
      rw [hint]
      by_cases hpm : p = m + 1
      · subst hpm
        have hint_sq : (∫ z, (star z) ^ (m + 1) * z ^ (m + 1)
            ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α)) =
            (stdMonomNormSq α (m + 1) : ℂ) := by
          have hs := inner_monomialStandardRadial_eq α (m + 1) (m + 1)
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
            Complex.DiskMeasureBergmanSpace.inner_def] at hs
          rw [← hs]
          refine integral_congr_ae ((Complex.ae_mem_ball_diskWeightMeasure _).mono fun z hz ↦ ?_)
          dsimp only
          rw [Complex.DiskMeasureBergmanSpace.monomialStandardRadial_apply_of_mem α (m + 1) hz,
            star_pow]
        have hkn : Int.ofNat (m + 1) = Int.ofNat m + 1 := rfl
        rw [hint_sq, ite_eq_left_iff.mpr (fun h ↦ absurd hkn h), mul_one, ← stdMonomNorm_sq]
        dsimp only [shiftWeight]
        push_cast; field_simp
      · have hne : Int.ofNat p ≠ Int.ofNat m + 1 := fun h ↦ hpm (Int.ofNat.inj h)
        rw [integral_star_pow_mul_pow_standardRadial α hpm, mul_zero,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
    | negSucc q =>
      have hqn0 : stdMonomNorm α (q + 1) ≠ 0 := (stdMonomNorm_pos α (q + 1)).ne'
      have hint : (∫ z, star (harmBasisVec α (Int.negSucc q) z) * z *
            harmBasisVec α (Int.ofNat m) z
          ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α)) =
          ((stdMonomNorm α (q + 1) : ℂ)⁻¹ * (stdMonomNorm α m : ℂ)⁻¹) *
            ∫ z, (star z) ^ 0 * z ^ (q + m + 2)
              ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α) := by
        rw [← integral_const_mul]
        refine integral_congr_ae ((Complex.ae_mem_ball_diskWeightMeasure _).mono fun z hz ↦ ?_)
        dsimp only [harmBasisVec]
        rw [Complex.DiskMeasureHarmonicBergmanSpace.smul_apply,
          Complex.DiskMeasureHarmonicBergmanSpace.smul_apply,
          Complex.DiskMeasureHarmonicBergmanSpace.conj_apply,
          Complex.DiskMeasureBergmanSpace.toHarmonic_apply,
          Complex.DiskMeasureBergmanSpace.toHarmonic_apply,
          Complex.DiskMeasureBergmanSpace.monomialStandardRadial_apply_of_mem α (q + 1) hz,
          Complex.DiskMeasureBergmanSpace.monomialStandardRadial_apply_of_mem α m hz,
          star_mul', star_inv₀, star_star, pow_zero, one_mul, Complex.star_def,
          Complex.conj_ofReal]
        rw [show q + m + 2 = (q + 1) + 1 + m by omega, pow_add, pow_add, pow_one]
        ring
      have hne : Int.negSucc q ≠ Int.ofNat m + 1 := fun h ↦ by cases h
      rw [hint, integral_star_pow_mul_pow_standardRadial α (by omega : 0 ≠ q + m + 2),
        mul_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
  | negSucc n =>
    have hnn0 : stdMonomNorm α (n + 1) ≠ 0 := (stdMonomNorm_pos α (n + 1)).ne'
    cases j with
    | ofNat p =>
      have hint : (∫ z, star (harmBasisVec α (Int.ofNat p) z) * z *
            harmBasisVec α (Int.negSucc n) z
          ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α)) =
          ((stdMonomNorm α p : ℂ)⁻¹ * (stdMonomNorm α (n + 1) : ℂ)⁻¹) *
            ∫ z, (star z) ^ (p + n + 1) * z ^ 1
              ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α) := by
        rw [← integral_const_mul]
        refine integral_congr_ae ((Complex.ae_mem_ball_diskWeightMeasure _).mono fun z hz ↦ ?_)
        dsimp only [harmBasisVec]
        rw [Complex.DiskMeasureHarmonicBergmanSpace.smul_apply,
          Complex.DiskMeasureHarmonicBergmanSpace.smul_apply,
          Complex.DiskMeasureHarmonicBergmanSpace.conj_apply,
          Complex.DiskMeasureBergmanSpace.toHarmonic_apply,
          Complex.DiskMeasureBergmanSpace.toHarmonic_apply,
          Complex.DiskMeasureBergmanSpace.monomialStandardRadial_apply_of_mem α p hz,
          Complex.DiskMeasureBergmanSpace.monomialStandardRadial_apply_of_mem α (n + 1) hz,
          star_mul', star_inv₀, ← star_pow, pow_one, Complex.star_def,
          Complex.conj_ofReal, ← Complex.star_def]
        simp only [show p + n + 1 = p + (n + 1) by omega, pow_add, pow_succ, star_mul]
        ring
      rw [hint]
      by_cases hpn : p = 0 ∧ n = 0
      · rcases hpn with ⟨rfl, rfl⟩
        have hint_sq : (∫ z, (star z) ^ (0 + 0 + 1) * z ^ 1
            ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α)) =
            (stdMonomNormSq α 1 : ℂ) := by
          have hs := inner_monomialStandardRadial_eq α 1 1
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
            Complex.DiskMeasureBergmanSpace.inner_def] at hs
          rw [← hs]
          refine integral_congr_ae ((Complex.ae_mem_ball_diskWeightMeasure _).mono fun z hz ↦ ?_)
          dsimp only
          rw [Complex.DiskMeasureBergmanSpace.monomialStandardRadial_apply_of_mem α 1 hz,
            star_pow]
        have hkn : Int.ofNat 0 = Int.negSucc 0 + 1 := rfl
        have h0 : stdMonomNorm α 0 ≠ 0 := (stdMonomNorm_pos α 0).ne'
        rw [hint_sq, ite_eq_left_iff.mpr (fun h ↦ absurd hkn h), mul_one, ← stdMonomNorm_sq]
        dsimp only [shiftWeight]
        push_cast; field_simp
      · have hne1 : p + n + 1 ≠ 1 := by omega
        have hne2 : Int.ofNat p ≠ Int.negSucc n + 1 := fun h ↦ by
          simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at h; omega
        rw [integral_star_pow_mul_pow_standardRadial α hne1, mul_zero,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne2), mul_zero]
    | negSucc q =>
      have hqn0 : stdMonomNorm α (q + 1) ≠ 0 := (stdMonomNorm_pos α (q + 1)).ne'
      have hint : (∫ z, star (harmBasisVec α (Int.negSucc q) z) * z *
            harmBasisVec α (Int.negSucc n) z
          ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α)) =
          ((stdMonomNorm α (q + 1) : ℂ)⁻¹ * (stdMonomNorm α (n + 1) : ℂ)⁻¹) *
            ∫ z, (star z) ^ (n + 1) * z ^ (q + 2)
              ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α) := by
        rw [← integral_const_mul]
        refine integral_congr_ae ((Complex.ae_mem_ball_diskWeightMeasure _).mono fun z hz ↦ ?_)
        dsimp only [harmBasisVec]
        rw [Complex.DiskMeasureHarmonicBergmanSpace.smul_apply,
          Complex.DiskMeasureHarmonicBergmanSpace.smul_apply,
          Complex.DiskMeasureHarmonicBergmanSpace.conj_apply,
          Complex.DiskMeasureHarmonicBergmanSpace.conj_apply,
          Complex.DiskMeasureBergmanSpace.toHarmonic_apply,
          Complex.DiskMeasureBergmanSpace.toHarmonic_apply,
          Complex.DiskMeasureBergmanSpace.monomialStandardRadial_apply_of_mem α (q + 1) hz,
          Complex.DiskMeasureBergmanSpace.monomialStandardRadial_apply_of_mem α (n + 1) hz,
          star_mul', star_inv₀, star_star, star_pow, Complex.star_def, Complex.conj_ofReal,
          ← Complex.star_def]
        rw [show q + 2 = (q + 1) + 1 by omega, pow_succ]
        ring
      rw [hint]
      by_cases hnq : n = q + 1
      · subst hnq
        have hint_sq : (∫ z, (star z) ^ (q + 1 + 1) * z ^ (q + 2)
            ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α)) =
            (stdMonomNormSq α (q + 2) : ℂ) := by
          have hs := inner_monomialStandardRadial_eq α (q + 2) (q + 2)
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
            Complex.DiskMeasureBergmanSpace.inner_def] at hs
          rw [← hs]
          refine integral_congr_ae ((Complex.ae_mem_ball_diskWeightMeasure _).mono fun z hz ↦ ?_)
          dsimp only
          rw [Complex.DiskMeasureBergmanSpace.monomialStandardRadial_apply_of_mem α (q + 2) hz,
            star_pow]
        have hkn : Int.negSucc q = Int.negSucc (q + 1) + 1 := by
          simp only [Int.negSucc_eq]; omega
        have hq2 : stdMonomNorm α (q + 2) ≠ 0 := (stdMonomNorm_pos α (q + 2)).ne'
        rw [hint_sq, ite_eq_left_iff.mpr (fun h ↦ absurd hkn h), mul_one, ← stdMonomNorm_sq]
        dsimp only [shiftWeight]
        push_cast; field_simp
      · have hne1 : n + 1 ≠ q + 2 := by omega
        have hne2 : Int.negSucc q ≠ Int.negSucc n + 1 := fun h ↦ by
          simp only [Int.negSucc_eq] at h; omega
        rw [integral_star_pow_mul_pow_standardRadial α hne1, mul_zero,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne2), mul_zero]

private lemma shiftBack_sum_le (α : ℝ) [Fact (-1 < α)] (c : lp (fun _ : ℤ ↦ ℂ) 2)
    (s : Finset ℤ) :
    ∑ k ∈ s, ‖((shiftWeight α k : ℂ)⁻¹ * c (k + 1))‖ ^ (2 : ℝ) ≤
      (Real.sqrt (α + 2) * ‖c‖) ^ (2 : ℝ) := by
  have hα2 : 0 < α + 2 := by linarith [(Fact.out : -1 < α)]
  have hterm : ∀ k : ℤ,
      ‖(shiftWeight α k : ℂ)⁻¹ * c (k + 1)‖ ^ (2 : ℝ) ≤ (α + 2) * ‖c (k + 1)‖ ^ (2 : ℝ) := by
    intro k
    have hbd := (shiftWeight_bounds α k).1
    have hpos_w : 0 < shiftWeight α k := lt_of_lt_of_le (inv_pos.mpr (by positivity)) hbd
    have hinv_le : (shiftWeight α k)⁻¹ ≤ Real.sqrt (α + 2) := by
      rw [← inv_inv (Real.sqrt (α + 2))]; exact inv_anti₀ (by positivity) hbd
    have hnorm_w : ‖(shiftWeight α k : ℂ)⁻¹‖ = (shiftWeight α k)⁻¹ := by
      rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos_w.le)]
    rw [norm_mul, hnorm_w, Real.mul_rpow (inv_nonneg.mpr hpos_w.le) (norm_nonneg _),
      Real.rpow_two, Real.rpow_two]
    calc (shiftWeight α k)⁻¹ ^ 2 * ‖c (k + 1)‖ ^ 2
      _ ≤ Real.sqrt (α + 2) ^ 2 * ‖c (k + 1)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [inv_nonneg.mpr hpos_w.le]) hinv_le)
          (sq_nonneg _)
      _ = (α + 2) * ‖c (k + 1)‖ ^ 2 := by rw [Real.sq_sqrt hα2.le]
  have hsum : ∑ k ∈ s, ‖c (k + 1)‖ ^ (2 : ℝ) ≤ ‖c‖ ^ (2 : ℝ) := by
    have hinj : Function.Injective (fun k : ℤ ↦ k + 1) := fun a b h ↦ by dsimp only at h; omega
    rw [← Finset.sum_image (f := fun j ↦ ‖c j‖ ^ (2 : ℝ)) (fun _ _ _ _ h ↦ hinj h)]
    have hle := (memℓp_gen_iff' (p := 2) (by norm_num)).mp (lp.memℓp c) (s.image (· + 1))
    have hc_norm : ∑' i : ℤ, ‖c i‖ ^ (2 : ℝ) = ‖c‖ ^ (2 : ℝ) := by
      have hnt := lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) c
      simp only [ENNReal.toReal_ofNat] at hnt
      rw [hnt, ← Real.rpow_mul (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      norm_num
    exact hle.trans_eq hc_norm
  calc ∑ k ∈ s, ‖(shiftWeight α k : ℂ)⁻¹ * c (k + 1)‖ ^ (2 : ℝ)
    _ ≤ ∑ k ∈ s, (α + 2) * ‖c (k + 1)‖ ^ (2 : ℝ) := Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (α + 2) * ∑ k ∈ s, ‖c (k + 1)‖ ^ (2 : ℝ) := by rw [← Finset.mul_sum]
    _ ≤ (α + 2) * ‖c‖ ^ (2 : ℝ) := mul_le_mul_of_nonneg_left hsum hα2.le
    _ = (Real.sqrt (α + 2) * ‖c‖) ^ (2 : ℝ) := by
      simp only [Real.mul_rpow (Real.sqrt_nonneg _) (norm_nonneg _), Real.rpow_two,
        Real.sq_sqrt hα2.le]

/-- Explicit continuous inverse `S : L_h^2(ω_α) →L[ℂ] L_h^2(ω_α)` of `T_z`:
`S e_{k+1} = w_k⁻¹ e_k`. -/
noncomputable def shiftBackCLM (α : ℝ) [Fact (-1 < α)] :
    Complex.DiskMeasureHarmonicBergmanSpace 2 (Complex.standardRadialWeight α) →L[ℂ]
      Complex.DiskMeasureHarmonicBergmanSpace 2 (Complex.standardRadialWeight α) :=
  let S_lp : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
    LinearMap.mkContinuous
      { toFun := fun c ↦
          ⟨fun k ↦ (shiftWeight α k : ℂ)⁻¹ * c (k + 1),
            memℓp_gen' (C := (Real.sqrt (α + 2) * ‖c‖) ^ (2 : ℝ)) (shiftBack_sum_le α c)⟩
        map_add' := fun c₁ c₂ ↦ lp.ext <| funext fun k ↦ by
          simp only [lp.coeFn_add, Pi.add_apply]; ring
        map_smul' := fun a c ↦ lp.ext <| funext fun k ↦ by
          simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
      (Real.sqrt (α + 2))
      fun c ↦ lp.norm_le_of_forall_sum_le (by norm_num) (by positivity) (shiftBack_sum_le α c)
  ((harmHilbertBasis α).repr.symm.toContinuousLinearEquiv : _ →L[ℂ] _).comp
    (S_lp.comp ((harmHilbertBasis α).repr.toContinuousLinearEquiv : _ →L[ℂ] _))

private lemma shiftBackCLM_apply_basis (α : ℝ) [Fact (-1 < α)] (k : ℤ) :
    shiftBackCLM α (harmBasisVec α (k + 1)) = (shiftWeight α k : ℂ)⁻¹ • harmBasisVec α k := by
  refine (harmHilbertBasis α).repr.injective (lp.ext (funext fun j ↦ ?_))
  have heq : ((harmHilbertBasis α).repr (shiftBackCLM α (harmBasisVec α (k + 1)))) j =
      (shiftWeight α j : ℂ)⁻¹ *
        ((harmHilbertBasis α).repr (harmBasisVec α (k + 1))) (j + 1) := by
    dsimp only [shiftBackCLM]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change ((harmHilbertBasis α).repr ((harmHilbertBasis α).repr.symm _)) j = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  rw [heq, ← harmHilbertBasis_apply α (k + 1), (harmHilbertBasis α).repr_self (k + 1),
    map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← harmHilbertBasis_apply α k,
    (harmHilbertBasis α).repr_self k, lp.single_apply, lp.single_apply]
  by_cases hjk : j = k
  · subst hjk; simp
  · have hj1 : j + 1 ≠ k + 1 := by omega
    simp [hjk, hj1]

/-- **Theorem 4.6 (`\label{Analytic}`, part 2a)**: `T_z` is invertible on `L_h^2(ω_α)`. -/
theorem harmonicToeplitz_id_isInvertible (α : ℝ) [Fact (-1 < α)] :
    (harmonicToeplitz α (fun z : ℂ ↦ z)).IsInvertible := by
  have hα2 : 0 < α + 2 := by linarith [(Fact.out : -1 < α)]
  have hw_ne (k : ℤ) : (shiftWeight α k : ℂ) ≠ 0 := by
    have hbd := (shiftWeight_bounds α k).1
    exact Complex.ofReal_ne_zero.mpr
      (lt_of_lt_of_le (inv_pos.mpr (Real.sqrt_pos.mpr hα2)) hbd).ne'
  have hfn : ⇑(harmHilbertBasis α) = harmBasisVec α := funext (harmHilbertBasis_apply α)
  have hdense : Dense (Submodule.span ℂ (Set.range (harmBasisVec α)) :
      Set (Complex.DiskMeasureHarmonicBergmanSpace 2 (Complex.standardRadialWeight α))) := by
    rw [← hfn]
    exact Submodule.dense_iff_topologicalClosure_eq_top.mpr (harmHilbertBasis α).dense_span
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := shiftBackCLM α) ?_ ?_
  · refine ContinuousLinearMap.ext_on hdense (Set.forall_mem_range.mpr fun k ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id', id_eq]
    have hk : (k - 1) + 1 = k := by omega
    conv_lhs => rhs; rw [← hk]
    rw [shiftBackCLM_apply_basis, map_smul, harmonicToeplitz_id_harmBasisVec, hk, smul_smul,
      inv_mul_cancel₀ (hw_ne (k - 1)), one_smul]
  · refine ContinuousLinearMap.ext_on hdense (Set.forall_mem_range.mpr fun k ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id', id_eq]
    rw [harmonicToeplitz_id_harmBasisVec, map_smul, shiftBackCLM_apply_basis, smul_smul,
      mul_inv_cancel₀ (hw_ne k), one_smul]

/-- **Theorem 4.6 (`\label{Analytic}`, part 2b)**: there exists `φ ∈ H^∞(𝔻)` (namely `φ(z) = z`)
which is not invertible in `L^∞(ω_α)` (or `H^∞(𝔻)`), yet `T_φ` is invertible on `L_h^2(ω_α)`. -/
theorem exists_not_invertible_LInf_harmonicToeplitz_isInvertible (α : ℝ) [Fact (-1 < α)] :
    ∃ φ : ℂ → ℂ, IsBoundedAnalyticSymbol α φ ∧ ¬ IsInvertibleAnalyticSymbol α φ ∧
      (¬ ∃ ψ : ℂ → ℂ, MemLp ψ ∞ (Complex.diskWeightMeasure (Complex.standardRadialWeight α)) ∧
        ∀ᵐ z ∂Complex.diskWeightMeasure (Complex.standardRadialWeight α), φ z * ψ z = 1) ∧
      (harmonicToeplitz α φ).IsInvertible :=
  ⟨fun z ↦ z, isBoundedAnalyticSymbol_id α, not_isInvertibleAnalyticSymbol_id α,
    not_isInvertibleLInf_id α, harmonicToeplitz_id_isInvertible α⟩

end Papers.arxiv_1603_06085
