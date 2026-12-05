module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. V. Nazarenko, Yu. A. Kulinich,
   "Relativistic Kinematics of Two-Parametric Riemann Surface in Genus Two", arXiv:1608.05340,
   https://arxiv.org/abs/1608.05340. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_1608_05340.Defs
public import Papers.arxiv_1608_05340.IsoperimetricOrbits
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic

import PaperLib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Dilogarithm Continuation and Large-Perimeter Weil–Petersson Area Asymptotics

Formalization of Appendix A and the large-perimeter asymptotic convergence in §3.2 of
Nazarenko & Kulinich (`arXiv:1608.05340`), under standard Lean axioms.

## Main declarations

* `arcoshApprox4`, `arcoshApprox4SourceRaw`, `arcosh_le_arcoshApprox4`,
  `abs_arcosh_sub_arcoshApprox4_le`, `arcoshApprox4SourceRaw_err_lower`,
  `zero_le_log_two_mul_sub_arcosh`, `log_two_mul_sub_arcosh_le_log_two`,
  `log_two_mul_sub_arcosh_le`, `log_two_mul_sub_arcosh_le_four_div_sq`: four-term asymptotic
  expansion of `Real.arcosh` for large `z` (repairing the `z⁴` typo in `RieSurfKin.tex`, eq. (42))
  and leading `log (2 z)` bounds.
* `dilogC`, `dilogC_hasSum`, `not_summable_dilogSeries_of_one_lt_norm`,
  `not_summable_dilogSeries_T_term`, `FAsympC`, `FAsymp`, `im_FAsympC_eq_zero`: analytic
  continuation `dilogC z = Li₂(1 - z)` of eq. (45), divergence of the raw series
  outside `‖1 - z‖ ≤ 1`, and vanishing imaginary part of `FAsympC T ξ` on `TReg < T < 1`,
  `0 < ξ < √(2T² - 1)`.
* `polylog_two_ofReal_re_eq_integral`, `hasDerivAt_polylog_two_ofReal_re`,
  `hasDerivAt_dilogC_ofReal_re`, `hasDerivAt_dilogC_comp_re`, `hasDerivAt_FAsymp`,
  `areaWPLogApprox`, `areaWPLogApprox_eq_integral`: branch-cut real-part integral and derivative
  for `Li₂(x)` on `(1, ∞)`, exact antiderivative identity for `FAsymp T`, and logarithmic integral
  identity (eqs. (20), (43)) for `A_WP^(0)(P)`.
* `areaWP_le_areaWPLogApprox`, `tendsto_areaWP_sub_areaWPLogApprox`: large-perimeter asymptotic
  convergence `A_WP(P) - A_WP^(0)(P) → 0` as `P → +∞` (`RieSurfKin.tex`, §3.2 & Fig. 2).

## Source correspondence

* `RieSurfKin.tex:390-392, 676-715` (eqs. (20), (42)–(45)).

## Formalization notes

* Erratum 5 (`RieSurfKin.tex:681-682`): the fourth term in the expansion of `arcosh z` is printed
  as `-(1·3·5)/(2·4·6·6 z⁴)` (`-5/(96 z⁴)`); the true coefficient requires `z⁻⁶`
  (`arcoshApprox4`), leaving `O(z⁻⁸)` error (`abs_arcosh_sub_arcoshApprox4_le`), whereas
  `arcoshApprox4SourceRaw` incurs an `Ω(z⁻⁴)` discrepancy (`arcoshApprox4SourceRaw_err_lower`).
* Erratum 6 (`RieSurfKin.tex:713`): defining `dilog z` solely by `∑_{p≥1} (1 - z)^p / p²`
  diverges at terms of `F(T, ξ)` such as `(T + ξ)/(T - 1)` where `‖1 - z‖ > 1`
  (`not_summable_dilogSeries_T_term`); analytic continuation `dilogC z = Li₂(1 - z)` is required.
-/

public section

noncomputable section

namespace Papers.arxiv_1608_05340

open Complex Filter MeasureTheory Real Set
open scoped Topology

/-! ### 1. Asymptotic Expansion of `arcosh` and Leading Logarithmic Bounds -/

section ArcoshAsymptotics

/-- Corrected four-term asymptotic approximation of `arcosh z` (`RieSurfKin.tex`,
eq. (42)), repairing the printed `z⁴` in the fourth denominator to `z⁶`. -/
def arcoshApprox4 (z : ℝ) : ℝ :=
  Real.log (2 * z) - 1 / (4 * z ^ 2) - 3 / (32 * z ^ 4) - 5 / (96 * z ^ 6)

theorem arcoshApprox4_def (z : ℝ) :
    arcoshApprox4 z =
      Real.log (2 * z) - 1 / (4 * z ^ 2) - 3 / (32 * z ^ 4) - 5 / (96 * z ^ 6) := by rfl

/-- Raw printed four-term approximation of `arcosh z` from `RieSurfKin.tex`, eq. (42), with the
erroneous `5 / (96 * z ^ 4)` fourth term. -/
def arcoshApprox4SourceRaw (z : ℝ) : ℝ :=
  Real.log (2 * z) - 1 / (4 * z ^ 2) - 3 / (32 * z ^ 4) - 5 / (96 * z ^ 4)

theorem arcoshApprox4SourceRaw_def (z : ℝ) :
    arcoshApprox4SourceRaw z =
      Real.log (2 * z) - 1 / (4 * z ^ 2) - 3 / (32 * z ^ 4) - 5 / (96 * z ^ 4) := by rfl

private lemma tendsto_const_mul_inv_pow_atTop (c : ℝ) {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun t : ℝ ↦ c * (t ^ k)⁻¹) atTop (𝓝 0) := by
  simpa only [Function.comp_def, mul_zero] using
    (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hk)).const_mul c

private lemma tendsto_arcosh_sub_arcoshApprox4_atTop :
    Tendsto (fun t : ℝ ↦ Real.arcosh t - arcoshApprox4 t) atTop (𝓝 0) := by
  have hsub : Tendsto (fun t : ℝ ↦ 1 - (t ^ 2)⁻¹) atTop (𝓝 1) := by
    simpa only [Function.comp_def, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero))
  have hlog : Tendsto (fun t : ℝ ↦ Real.log ((1 + Real.sqrt (1 - (t ^ 2)⁻¹)) / 2))
      atTop (𝓝 0) := by
    have hinner : Tendsto (fun t : ℝ ↦ (1 + Real.sqrt (1 - (t ^ 2)⁻¹)) / 2) atTop (𝓝 1) := by
      simpa [Function.comp_def] using ((tendsto_const_nhds (x := (1 : ℝ))).add
        ((Real.continuous_sqrt.tendsto 1).comp hsub)).div_const 2
    simpa [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hinner
  have hrem : Tendsto (fun t : ℝ ↦ (1 / 4 : ℝ) * (t ^ 2)⁻¹ +
      (3 / 32 : ℝ) * (t ^ 4)⁻¹ + (5 / 96 : ℝ) * (t ^ 6)⁻¹) atTop (𝓝 0) := by
    simpa only [add_zero] using
      ((tendsto_const_mul_inv_pow_atTop (1 / 4 : ℝ) (k := 2) (by norm_num)).add
        (tendsto_const_mul_inv_pow_atTop (3 / 32 : ℝ) (k := 4) (by norm_num))).add
        (tendsto_const_mul_inv_pow_atTop (5 / 96 : ℝ) (k := 6) (by norm_num))
  rw [show (𝓝 (0 : ℝ)) = 𝓝 ((0 : ℝ) + 0) by simp]
  refine (hlog.add hrem).congr' ((eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ ?_)
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hdiv : Real.arcosh t - Real.log (2 * t) =
      Real.log ((1 + Real.sqrt (1 - (t ^ 2)⁻¹)) / 2) := by
    rw [Real.arcosh_def, ← Real.log_div (Real.add_sqrt_sq_sub_one_pos ht).ne' (by positivity)]
    congr 1
    rw [← show Real.sqrt (t ^ 2 - 1) / t = Real.sqrt (1 - (t ^ 2)⁻¹) by
      rw [show 1 - (t ^ 2)⁻¹ = (t ^ 2 - 1) / t ^ 2 by field_simp [ht0.ne'],
        Real.sqrt_div (by nlinarith), Real.sqrt_sq ht0.le]]
    field_simp [ht0.ne']
  dsimp only; rw [arcoshApprox4_def]; ring_nf at *; linarith

private def arcoshRemDeriv (t : ℝ) : ℝ :=
  (Real.sqrt (t ^ 2 - 1))⁻¹ - (t⁻¹ + 1 / (2 * t ^ 3) + 3 / (8 * t ^ 5) + 5 / (16 * t ^ 7))

private lemma hasDerivAt_const_div_mul_pow {t : ℝ} (ht : t ≠ 0) (c d : ℝ) (hd : d ≠ 0)
    (k : ℕ) (hk : k ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ c / (d * x ^ k)) (-(c * k / (d * t ^ (k + 1)))) t := by
  refine (((hasDerivAt_pow k t).const_mul d).inv
    (mul_ne_zero hd (pow_ne_zero k ht)) |>.const_mul c).congr_deriv ?_
  rw [show t ^ k = t ^ (k - 1) * t by rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)],
    show t ^ (k + 1) = t ^ (k - 1) * t ^ 2 by rw [show k + 1 = (k - 1) + 2 by omega, pow_add]]
  field_simp [ht, hd]

private lemma hasDerivAt_arcosh_sub_arcoshApprox4 {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun x : ℝ ↦ Real.arcosh x - arcoshApprox4 x) (arcoshRemDeriv t) t := by
  have ht0 : t ≠ 0 := (zero_lt_one.trans ht).ne'
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (2 * x)) t⁻¹ t :=
    (((hasDerivAt_id' t).const_mul 2).log (by linarith)).congr_deriv (by field_simp [ht0])
  rw [show (fun x : ℝ ↦ Real.arcosh x - arcoshApprox4 x) = fun x ↦ Real.arcosh x -
      (Real.log (2 * x) - 1 / (4 * x ^ 2) - 3 / (32 * x ^ 4) - 5 / (96 * x ^ 6)) from
    funext fun x ↦ by rw [arcoshApprox4_def]]
  refine ((Real.hasDerivAt_arcosh ht).sub (((h2.sub
    (hasDerivAt_const_div_mul_pow ht0 1 4 (by norm_num) 2 (by norm_num))).sub
    (hasDerivAt_const_div_mul_pow ht0 3 32 (by norm_num) 4 (by norm_num))).sub
    (hasDerivAt_const_div_mul_pow ht0 5 96 (by norm_num) 6 (by norm_num)))).congr_deriv ?_
  rw [arcoshRemDeriv]; norm_num; ring

private lemma diff_inv_sqrt_sub_poly {s u P : ℝ} (hs : s ^ 2 = 1 - u) (hs0 : s ≠ 0)
    (hden : s + (1 - u) * P ≠ 0) :
    s⁻¹ - P = (1 - (1 - u) * P ^ 2) / (s + (1 - u) * P) := by
  rw [eq_div_iff hden]; field_simp [hs0]; linear_combination -P * hs

private lemma arcoshRemDeriv_bounds {t : ℝ} (ht : 2 ≤ t) :
    0 ≤ arcoshRemDeriv t ∧ arcoshRemDeriv t ≤ 5 / (12 * t ^ 9) := by
  have ht0 : 0 < t := by linarith
  set u := (t ^ 2)⁻¹
  have hu_nn : 0 ≤ u := by dsimp [u]; positivity
  have hu_le : u ≤ 1 / 4 := by
    dsimp [u]; rw [inv_le_iff_one_le_mul₀ (sq_pos_of_pos ht0)]; nlinarith
  have hs_ge : 3 / 4 ≤ Real.sqrt (1 - u) := Real.le_sqrt_of_sq_le (by linarith)
  have hs_pos : 0 < Real.sqrt (1 - u) := by linarith
  set P := 1 + u / 2 + 3 * u ^ 2 / 8 + 5 * u ^ 3 / 16
  have hid_poly : 1 - (1 - u) * P ^ 2 =
      u ^ 4 * (140 + 56 * u + 35 * u ^ 2 + 25 * u ^ 3) / 256 := by dsimp [P]; ring
  have hpoly_nn : 0 ≤ 1 - (1 - u) * P ^ 2 := by rw [hid_poly]; positivity
  have hpoly_le : 1 - (1 - u) * P ^ 2 ≤ 5 / 8 * u ^ 4 := by
    rw [hid_poly]; have : 140 + 56 * u + 35 * u ^ 2 + 25 * u ^ 3 ≤ 160 := by nlinarith
    nlinarith [pow_nonneg hu_nn 4]
  have hP_ge : 1 ≤ P := by dsimp [P]; nlinarith [pow_nonneg hu_nn 2, pow_nonneg hu_nn 3]
  have hden_ge : 3 / 2 ≤ Real.sqrt (1 - u) + (1 - u) * P := by nlinarith
  have hsqrt_t : Real.sqrt (t ^ 2 - 1) = t * Real.sqrt (1 - u) := by
    rw [show t ^ 2 - 1 = t ^ 2 * (1 - u) by dsimp [u]; field_simp [ht0.ne'],
      Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht0.le]
  have hP_t : t⁻¹ * P = t⁻¹ + 1 / (2 * t ^ 3) + 3 / (8 * t ^ 5) + 5 / (16 * t ^ 7) := by
    dsimp [P, u]; field_simp [ht0.ne']
  rw [show arcoshRemDeriv t = t⁻¹ * ((Real.sqrt (1 - u))⁻¹ - P) from by
      rw [arcoshRemDeriv, hsqrt_t, ← hP_t, mul_inv, mul_sub],
    diff_inv_sqrt_sub_poly (P := P) (Real.sq_sqrt (by linarith : 0 ≤ 1 - u))
      hs_pos.ne' (by linarith)]
  refine ⟨mul_nonneg (by positivity) (div_nonneg hpoly_nn (by linarith)), ?_⟩
  have hstep : (1 - (1 - u) * P ^ 2) / (Real.sqrt (1 - u) + (1 - u) * P) ≤
      (5 / 8 * u ^ 4) / (3 / 2) := div_le_div₀ (by positivity) hpoly_le (by norm_num) hden_ge
  exact (mul_le_mul_of_nonneg_left hstep (by positivity)).trans_eq
    (by dsimp [u]; field_simp [ht0.ne']; ring)

private lemma continuousOn_arcoshRemDeriv {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ContinuousOn arcoshRemDeriv (Set.uIcc a b) := fun t ht ↦ by
  rw [Set.uIcc_of_le hab] at ht
  have ht0 : 0 < t := by linarith [ht.1]
  have hsq_pos : Real.sqrt (t ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith [ht.1])).ne'
  exact ((by fun_prop (disch := exact hsq_pos) :
      ContinuousAt (fun x : ℝ ↦ (Real.sqrt (x ^ 2 - 1))⁻¹) t).sub
    (by fun_prop (disch := positivity) : ContinuousAt (fun x : ℝ ↦
      x⁻¹ + 1 / (2 * x ^ 3) + 3 / (8 * x ^ 5) + 5 / (16 * x ^ 7)) t)).continuousWithinAt

private lemma arcoshApprox4_sub_arcosh_bounds {z : ℝ} (hz : 2 ≤ z) :
    0 ≤ arcoshApprox4 z - Real.arcosh z ∧
      arcoshApprox4 z - Real.arcosh z ≤ 5 / (96 * z ^ 8) := by
  let R : ℝ → ℝ := fun x ↦ Real.arcosh x - arcoshApprox4 x
  have hbound_M : ∀ M : ℝ, z ≤ M →
      0 ≤ R M - R z ∧ R M - R z ≤ 5 / (96 * z ^ 8) - 5 / (96 * M ^ 8) := fun M hM ↦ by
    have hcont := continuousOn_arcoshRemDeriv hz hM
    have hFTC : R M - R z = ∫ t in z..M, arcoshRemDeriv t :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ by
        rw [Set.uIcc_of_le hM] at ht
        exact hasDerivAt_arcosh_sub_arcoshApprox4 (by linarith [ht.1]))
        hcont.intervalIntegrable).symm
    have hG_cont : ContinuousOn (fun t : ℝ ↦ 5 / (12 * t ^ 9)) (Set.uIcc z M) :=
      continuousOn_const.div (continuousOn_const.mul (continuousOn_pow 9)) fun t ht ↦ by
        rw [Set.uIcc_of_le hM] at ht; have ht0 : 0 < t := (by linarith [ht.1]); positivity
    have hG_FTC : ∫ t in z..M, 5 / (12 * t ^ 9) = 5 / (96 * z ^ 8) - 5 / (96 * M ^ 8) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ by
        rw [Set.uIcc_of_le hM] at ht
        simpa using (hasDerivAt_const_div_mul_pow (by linarith [ht.1] : t ≠ 0) 5 96
          (by norm_num) 8 (by norm_num)).fun_neg.congr_deriv (by norm_num; ring))
        hG_cont.intervalIntegrable]; ring
    exact ⟨hFTC ▸ intervalIntegral.integral_nonneg hM fun t ht ↦
        (arcoshRemDeriv_bounds (hz.trans ht.1)).1,
      hFTC ▸ hG_FTC ▸ intervalIntegral.integral_mono_on hM hcont.intervalIntegrable
        hG_cont.intervalIntegrable fun t ht ↦ (arcoshRemDeriv_bounds (hz.trans ht.1)).2⟩
  have hlim_lhs : Tendsto (fun M : ℝ ↦ R M - R z) atTop (𝓝 (-R z)) := by
    simpa using tendsto_arcosh_sub_arcoshApprox4_atTop.sub_const (R z)
  have hlim_rhs : Tendsto (fun M : ℝ ↦ 5 / (96 * z ^ 8) - (5 / 96 : ℝ) * (M ^ 8)⁻¹)
      atTop (𝓝 (5 / (96 * z ^ 8))) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_const_mul_inv_pow_atTop (5 / 96 : ℝ) (k := 8) (by norm_num))
  exact ⟨by have h0 := ge_of_tendsto hlim_lhs ((eventually_ge_atTop z).mono fun M hM ↦
        (hbound_M M hM).1); dsimp [R] at h0; linarith,
    by have hub := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ((eventually_ge_atTop z).mono
        fun M hM ↦ by simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
          (hbound_M M hM).2); dsimp [R] at hub; linarith⟩

/-- For `z ≥ 2`, `Real.arcosh z ≤ arcoshApprox4 z`. -/
theorem arcosh_le_arcoshApprox4 {z : ℝ} (hz : 2 ≤ z) : Real.arcosh z ≤ arcoshApprox4 z := by
  linarith [(arcoshApprox4_sub_arcosh_bounds hz).1]

/-- Four-term remainder bound (`Erratum 5` repair): for `z ≥ 2`, `Real.arcosh z` differs from
`arcoshApprox4 z` by at most `5 / (96 * z ^ 8)`. -/
theorem abs_arcosh_sub_arcoshApprox4_le {z : ℝ} (hz : 2 ≤ z) :
    |Real.arcosh z - arcoshApprox4 z| ≤ 5 / (96 * z ^ 8) := by
  obtain ⟨hlo, hhi⟩ := arcoshApprox4_sub_arcosh_bounds hz
  rw [abs_le]; exact ⟨by linarith, by linarith⟩

/-- Erratum 5 lower bound: for `z ≥ 2`, the raw printed formula `arcoshApprox4SourceRaw z`
from `RieSurfKin.tex`, eq. (42), has an `Ω(z⁻⁴)` error against `Real.arcosh z`. -/
theorem arcoshApprox4SourceRaw_err_lower {z : ℝ} (hz : 2 ≤ z) :
    1 / (32 * z ^ 4) ≤ |Real.arcosh z - arcoshApprox4SourceRaw z| := by
  have hz0 : 0 < z := by linarith
  obtain ⟨_, hhi⟩ := arcoshApprox4_sub_arcosh_bounds hz
  have hdiff : arcoshApprox4 z - arcoshApprox4SourceRaw z =
      5 / (96 * z ^ 4) - 5 / (96 * z ^ 6) := by
    rw [arcoshApprox4_def, arcoshApprox4SourceRaw_def]; ring
  have hrew : 5 / (96 * z ^ 4) - 5 / (96 * z ^ 6) - 5 / (96 * z ^ 8) - 1 / (32 * z ^ 4) =
      (2 * z ^ 4 - 5 * z ^ 2 - 5) / (96 * z ^ 8) := by field_simp [hz0.ne']; ring
  have hpos : 0 ≤ (2 * z ^ 4 - 5 * z ^ 2 - 5) / (96 * z ^ 8) :=
    div_nonneg (by nlinarith [show 4 ≤ z ^ 2 by nlinarith]) (by positivity)
  exact (show 1 / (32 * z ^ 4) ≤ Real.arcosh z - arcoshApprox4SourceRaw z by linarith).trans
    (le_abs_self _)

/-- For `1 ≤ z`, `Real.arcosh z ≤ Real.log (2 * z)`. -/
theorem zero_le_log_two_mul_sub_arcosh {z : ℝ} (hz : 1 ≤ z) :
    0 ≤ Real.log (2 * z) - Real.arcosh z := by
  have hs : Real.sqrt (z ^ 2 - 1) ≤ z := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  rw [sub_nonneg, Real.arcosh_def]
  exact Real.log_le_log (Real.add_sqrt_sq_sub_one_pos hz) (by linarith)

/-- For `1 ≤ z`, `Real.log (2 * z) - Real.arcosh z ≤ Real.log 2`. -/
theorem log_two_mul_sub_arcosh_le_log_two {z : ℝ} (hz : 1 ≤ z) :
    Real.log (2 * z) - Real.arcosh z ≤ Real.log 2 := by
  have hz0 : 0 < z := zero_lt_one.trans_le hz
  have h1 : 0 < z + Real.sqrt (z ^ 2 - 1) := Real.add_sqrt_sq_sub_one_pos hz
  rw [Real.arcosh_def, ← Real.log_div (by positivity) h1.ne']
  exact Real.log_le_log (by positivity)
    (div_le_of_le_mul₀ h1.le (by norm_num) (by linarith [Real.sqrt_nonneg (z ^ 2 - 1)]))

/-- Sharp leading logarithmic remainder bound: for `z ≥ 2`,
`Real.log (2 * z) - Real.arcosh z ≤ 1 / (2 * z ^ 2)`. -/
theorem log_two_mul_sub_arcosh_le {z : ℝ} (hz : 2 ≤ z) :
    Real.log (2 * z) - Real.arcosh z ≤ 1 / (2 * z ^ 2) := by
  have hz0 : 0 < z := by linarith
  have h1 : 0 < z + Real.sqrt (z ^ 2 - 1) := Real.add_sqrt_sq_sub_one_pos (by linarith)
  rw [Real.arcosh_def, ← Real.log_div (by positivity) h1.ne']
  have hlog := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < 2 * z) h1)
  have hsub : 2 * z / (z + Real.sqrt (z ^ 2 - 1)) - 1 = 1 / (z + Real.sqrt (z ^ 2 - 1)) ^ 2 := by
    have hsq : Real.sqrt (z ^ 2 - 1) ^ 2 = z ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
    field_simp [h1.ne']; linear_combination -hsq
  have hs_ge : z / 2 ≤ Real.sqrt (z ^ 2 - 1) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hdiv_le : 1 / (z + Real.sqrt (z ^ 2 - 1)) ^ 2 ≤ 1 / (2 * z ^ 2) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  linarith

/-- Global uniform leading logarithmic remainder bound for all `1 ≤ z`:
`Real.log (2 * z) - Real.arcosh z ≤ 4 / z ^ 2`. -/
theorem log_two_mul_sub_arcosh_le_four_div_sq {z : ℝ} (hz : 1 ≤ z) :
    Real.log (2 * z) - Real.arcosh z ≤ 4 / z ^ 2 := by
  by_cases hz2 : 2 ≤ z
  · have hz2_pos : 0 < z ^ 2 := sq_pos_of_pos (by linarith)
    exact (log_two_mul_sub_arcosh_le hz2).trans
      ((one_div_le_one_div_of_le hz2_pos (by linarith)).trans
        (div_le_div_of_nonneg_right (by norm_num) hz2_pos.le))
  · push Not at hz2
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
    have h4 : (1 : ℝ) ≤ 4 / z ^ 2 := by rw [le_div_iff₀ (by nlinarith)]; nlinarith
    exact (log_two_mul_sub_arcosh_le_log_two hz).trans (hlog2.trans h4)

end ArcoshAsymptotics

/-! ### 2. Complex Dilogarithm `dilogC`, Series Divergence, and `F(T, ξ)` -/

section ComplexDilogarithmAndFAsymp

/-- Analytic continuation of `dilog z = ∑_{p=1}^∞ (1 - z)^p / p²` (`RieSurfKin.tex`, eq. (45)),
defined via the principal complex dilogarithm as `Li₂(1 - z)`. -/
def dilogC (z : ℂ) : ℂ := TauCeti.Polylog.polylog 2 (1 - z)

theorem dilogC_def (z : ℂ) : dilogC z = TauCeti.Polylog.polylog 2 (1 - z) := by rfl

@[simp]
theorem dilogC_one : dilogC 1 = 0 := by
  rw [dilogC_def, sub_self, TauCeti.Polylog.polylog_zero]

@[simp]
theorem dilogC_zero : dilogC 0 = (Real.pi ^ 2 / 6 : ℂ) := by
  rw [dilogC_def, sub_zero, TauCeti.Polylog.polylog_two_one]

/-- On the closed unit disk `‖1 - z‖ ≤ 1`, `dilogC z` equals the power series of eq. (45). -/
theorem dilogC_hasSum {z : ℂ} (hz : ‖1 - z‖ ≤ 1) :
    HasSum (fun p : ℕ ↦ (1 - z) ^ (p + 1) / (p + 1 : ℂ) ^ 2) (dilogC z) := by
  rw [dilogC_def]; exact TauCeti.Polylog.hasSum_polylog_two hz

private lemma pow_ge_cubic_binom {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ m : ℕ, ((m : ℝ) * (m - 1) * (m - 2) / 6) * δ ^ 3 ≤ (1 + δ) ^ m := by
  have h2 : ∀ m : ℕ, ((m : ℝ) * (m - 1) / 2) * δ ^ 2 ≤ (1 + δ) ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ih =>
      have hk1 : (k : ℝ) * δ ≤ (1 + δ) ^ k := by
        linarith [one_add_mul_le_pow (by linarith : -2 ≤ δ) k]
      calc ((↑(k + 1) : ℝ) * (↑(k + 1) - 1) / 2) * δ ^ 2
          = ((k : ℝ) * (k - 1) / 2) * δ ^ 2 + δ * ((k : ℝ) * δ) := by push_cast; ring
        _ ≤ (1 + δ) ^ k + δ * (1 + δ) ^ k := add_le_add ih (mul_le_mul_of_nonneg_left hk1 hδ)
        _ = (1 + δ) ^ (k + 1) := by rw [pow_succ]; ring
  intro m; induction m with
  | zero => simp
  | succ k ih =>
    calc ((↑(k + 1) : ℝ) * (↑(k + 1) - 1) * (↑(k + 1) - 2) / 6) * δ ^ 3
        = ((k : ℝ) * (k - 1) * (k - 2) / 6) * δ ^ 3 +
            δ * (((k : ℝ) * (k - 1) / 2) * δ ^ 2) := by push_cast; ring
      _ ≤ (1 + δ) ^ k + δ * (1 + δ) ^ k := add_le_add ih (mul_le_mul_of_nonneg_left (h2 k) hδ)
      _ = (1 + δ) ^ (k + 1) := by rw [pow_succ]; ring

/-- Erratum 6: outside the closed disk `‖1 - z‖ ≤ 1`, the power series of eq. (45) diverges. -/
theorem not_summable_dilogSeries_of_one_lt_norm {z : ℂ} (hz : 1 < ‖1 - z‖) :
    ¬ Summable (fun p : ℕ ↦ (1 - z) ^ (p + 1) / (p + 1 : ℂ) ^ 2) := by
  intro hsum
  have hlim : Tendsto (fun p : ℕ ↦ ‖(1 - z) ^ (p + 1) / (p + 1 : ℂ) ^ 2‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hsum.tendsto_atTop_zero.norm
  set δ := ‖1 - z‖ - 1
  have hδ : 0 < δ := sub_pos.mpr hz
  obtain ⟨N, hN⟩ := exists_nat_gt (24 / δ ^ 3)
  have hterm_ge_one : ∀ q : ℕ, max N 4 ≤ q → 1 ≤ ‖(1 - z) ^ (q + 1) / (q + 1 : ℂ) ^ 2‖ := by
    intro q hq
    have hq4 : (4 : ℝ) ≤ q := by exact_mod_cast (le_trans (le_max_right N 4) hq)
    have hqN : 24 / δ ^ 3 < (q : ℝ) :=
      hN.trans_le (Nat.cast_le.mpr (le_trans (le_max_left N 4) hq))
    have hpow := pow_ge_cubic_binom hδ.le (q + 1)
    rw [show (1 + δ : ℝ) = ‖1 - z‖ by dsimp [δ]; ring] at hpow
    rw [norm_div, norm_pow, norm_pow, ← Nat.cast_add_one (R := ℂ), Complex.norm_natCast,
      Nat.cast_add_one]
    have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by linarith
    have hrew : ((↑(q + 1) : ℝ) * (↑(q + 1) - 1) * (↑(q + 1) - 2) / 6) * δ ^ 3 /
        (q + 1 : ℝ) ^ 2 = (q : ℝ) * (q - 1) / (6 * (q + 1)) * δ ^ 3 := by
      push_cast; field_simp [hq1_pos.ne']; ring
    have hfrac : (q : ℝ) / 24 ≤ (q : ℝ) * (q - 1) / (6 * (q + 1)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    have hmul : 1 ≤ (q : ℝ) / 24 * δ ^ 3 := by linarith [(div_lt_iff₀ (pow_pos hδ 3)).mp hqN]
    refine (show 1 ≤ ((↑(q + 1) : ℝ) * (↑(q + 1) - 1) * (↑(q + 1) - 2) / 6) * δ ^ 3 /
        (q + 1 : ℝ) ^ 2 by rw [hrew]; nlinarith [pow_pos hδ 3]).trans
      (div_le_div_of_nonneg_right hpow (by positivity))
  obtain ⟨q, hq1, hq2⟩ :=
    ((eventually_ge_atTop (max N 4)).and (hlim.eventually (gt_mem_nhds zero_lt_one))).exists
  exact absurd (hterm_ge_one q hq1) (not_le.mpr hq2)

/-- Complex-valued asymptotic antiderivative `F(T, ξ)` (`RieSurfKin.tex`, eq. (44))
defined via the analytic continuation `dilogC z = Li₂(1 - z)`. -/
def FAsympC (T ξ : ℝ) : ℂ :=
  ((16 * Real.log (2 / Real.sqrt (1 - T ^ 2)) * Real.artanh ξ +
      8 * Real.log ξ * Real.log (1 + ξ) : ℝ) : ℂ) +
    8 * dilogC ξ + 8 * dilogC (1 + ξ) +
    4 * ∑ ε ∈ ({1, -1} : Finset ℝ),
      (dilogC ((T + ε * ξ) / (T - ε)) - dilogC ((T + ε * ξ) / (T + ε)) +
        dilogC ((1 - ξ) / 2 + ε * Complex.I * ((1 + ξ) / 2)) -
        dilogC ((1 + ξ) / 2 + ε * Complex.I * ((1 - ξ) / 2)) +
        dilogC ((Real.sqrt (2 * T ^ 2 - 1) + ε * ξ) / (Real.sqrt (2 * T ^ 2 - 1) + ε)) -
        dilogC ((Real.sqrt (2 * T ^ 2 - 1) + ε * ξ) / (Real.sqrt (2 * T ^ 2 - 1) - ε)))

theorem FAsympC_def (T ξ : ℝ) :
    FAsympC T ξ =
      ((16 * Real.log (2 / Real.sqrt (1 - T ^ 2)) * Real.artanh ξ +
          8 * Real.log ξ * Real.log (1 + ξ) : ℝ) : ℂ) +
        8 * dilogC ξ + 8 * dilogC (1 + ξ) +
        4 * ∑ ε ∈ ({1, -1} : Finset ℝ),
          (dilogC ((T + ε * ξ) / (T - ε)) - dilogC ((T + ε * ξ) / (T + ε)) +
            dilogC ((1 - ξ) / 2 + ε * Complex.I * ((1 + ξ) / 2)) -
            dilogC ((1 + ξ) / 2 + ε * Complex.I * ((1 - ξ) / 2)) +
            dilogC ((Real.sqrt (2 * T ^ 2 - 1) + ε * ξ) / (Real.sqrt (2 * T ^ 2 - 1) + ε)) -
            dilogC ((Real.sqrt (2 * T ^ 2 - 1) + ε * ξ) /
              (Real.sqrt (2 * T ^ 2 - 1) - ε))) := by rfl

/-- Real-valued asymptotic antiderivative `F(T, ξ) = Re FAsympC(T, ξ)` (`RieSurfKin.tex`,
eqs. (43)–(44)). -/
def FAsymp (T ξ : ℝ) : ℝ := (FAsympC T ξ).re

theorem FAsymp_def (T ξ : ℝ) : FAsymp T ξ = (FAsympC T ξ).re := by rfl

private lemma two_mul_sq_sub_one_pos_of_TReg_lt {T : ℝ} (hT : TReg < T) :
    0 < 2 * T ^ 2 - 1 := by
  have hTsq : TReg ^ 2 < T ^ 2 := by nlinarith [TReg_pos]
  rw [TReg_sq] at hTsq
  have : 5 < 4 * Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

private lemma sqrt_two_mul_sq_sub_one_lt {T : ℝ} (hT0 : TReg < T) (hT1 : T < 1) :
    Real.sqrt (2 * T ^ 2 - 1) < T := by
  have hTpos : 0 < T := lt_trans TReg_pos hT0
  have hsq : Real.sqrt (2 * T ^ 2 - 1) ^ 2 < T ^ 2 := by
    rw [Real.sq_sqrt (two_mul_sq_sub_one_pos_of_TReg_lt hT0).le]; nlinarith
  nlinarith [Real.sqrt_nonneg (2 * T ^ 2 - 1)]

/-- Erratum 6 concrete divergence witness inside `FAsympC`: for `TReg < T < 1` and `0 < ξ`,
the `(T + ξ) / (T - 1)` term of `F(T, ξ)` lies outside the convergence disk of eq. (45). -/
theorem not_summable_dilogSeries_T_term {T ξ : ℝ} (hT0 : TReg < T) (hT1 : T < 1)
    (hξ0 : 0 < ξ) :
    ¬ Summable (fun p : ℕ ↦
      (1 - (((T + ξ) / (T - 1) : ℝ) : ℂ)) ^ (p + 1) / (p + 1 : ℂ) ^ 2) := by
  refine not_summable_dilogSeries_of_one_lt_norm ?_
  have h1T : 0 < 1 - T := sub_pos.mpr hT1
  have hrew : (1 : ℂ) - (((T + ξ) / (T - 1) : ℝ) : ℂ) = (((1 + ξ) / (1 - T) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, show 1 - (T + ξ) / (T - 1) = (1 + ξ) / (1 - T)
      by field_simp [h1T.ne', (sub_ne_zero.mpr hT1.ne : T - 1 ≠ 0)]; ring]
  rw [hrew, Complex.norm_of_nonneg (by positivity), one_lt_div h1T]
  linarith [lt_trans TReg_pos hT0]

private lemma im_dilogC_ofReal_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    (dilogC (x : ℂ)).im = 0 := by
  have hb := TauCeti.Polylog.blochWigner_ofReal (1 - x)
  rw [TauCeti.Polylog.blochWigner_def,
    show Complex.arg (1 - ((1 - x : ℝ) : ℂ)) = 0 by
      rw [show 1 - ((1 - x : ℝ) : ℂ) = (x : ℂ) by push_cast; ring,
        Complex.arg_ofReal_of_nonneg hx], zero_mul, add_zero] at hb
  simpa [dilogC_def, Complex.ofReal_sub] using hb

private lemma im_dilogC_ofReal_of_neg {x : ℝ} (hx : x < 0) :
    (dilogC (x : ℂ)).im = -Real.pi * Real.log (1 - x) := by
  rw [dilogC_def, show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; rfl]
  exact TauCeti.Polylog.im_polylog_two_ofReal_of_one_lt (by linarith)

private lemma im_dilogC_add_conj_eq_zero {z : ℂ} (hz : z.im ≠ 0) :
    (dilogC z + dilogC (starRingEnd ℂ z)).im = 0 := by
  have hconj : dilogC (starRingEnd ℂ z) = starRingEnd ℂ (dilogC z) := by
    rw [dilogC_def, dilogC_def, show 1 - starRingEnd ℂ z = starRingEnd ℂ (1 - z) by simp]
    exact TauCeti.Polylog.polylog_two_conj (Or.inl (Or.inr (by simpa using hz)))
  rw [hconj, Complex.add_im, Complex.conj_im]; ring

private lemma im_dilogC_div_add (a b ε η : ℝ) :
    (dilogC (((a : ℂ) + (ε : ℂ) * (b : ℂ)) / ((a : ℂ) + (η : ℂ)))).im =
      (dilogC (((a + ε * b) / (a + η) : ℝ) : ℂ)).im := by push_cast; rfl

private lemma im_dilogC_div_sub (a b ε η : ℝ) :
    (dilogC (((a : ℂ) + (ε : ℂ) * (b : ℂ)) / ((a : ℂ) - (η : ℂ)))).im =
      (dilogC (((a + ε * b) / (a - η) : ℝ) : ℂ)).im := by push_cast; rfl

/-- On the domain `TReg < T < 1`, `0 < ξ < √(2T² - 1)`, the branch-cut imaginary parts of
the real terms and conjugate pairs in `FAsympC T ξ` cancel identically, so
`(FAsympC T ξ).im = 0`. -/
theorem im_FAsympC_eq_zero {T ξ : ℝ} (hT0 : TReg < T) (hT1 : T < 1)
    (hξ0 : 0 < ξ) (hξ1 : ξ < Real.sqrt (2 * T ^ 2 - 1)) :
    (FAsympC T ξ).im = 0 := by
  set S := Real.sqrt (2 * T ^ 2 - 1)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (two_mul_sq_sub_one_pos_of_TReg_lt hT0)
  have hS_lt_T : S < T := sqrt_two_mul_sq_sub_one_lt hT0 hT1
  have hT_pos : 0 < T := lt_trans TReg_pos hT0
  have hξ_lt_T : ξ < T := hξ1.trans hS_lt_T; have hξ_lt_1 : ξ < 1 := hξ_lt_T.trans hT1
  have him_sum : (∑ ε ∈ ({1, -1} : Finset ℝ),
      (dilogC ((T + ε * ξ) / (T - ε)) - dilogC ((T + ε * ξ) / (T + ε)) +
        dilogC ((1 - ξ) / 2 + ε * Complex.I * ((1 + ξ) / 2)) -
        dilogC ((1 + ξ) / 2 + ε * Complex.I * ((1 - ξ) / 2)) +
        dilogC ((S + ε * ξ) / (S + ε)) - dilogC ((S + ε * ξ) / (S - ε)))).im = 0 := by
    rw [Finset.sum_pair (by norm_num : (1 : ℝ) ≠ -1)]
    set z1 : ℂ := (1 - (ξ : ℂ)) / 2 + Complex.I * ((1 + (ξ : ℂ)) / 2)
    set z2 : ℂ := (1 + (ξ : ℂ)) / 2 + Complex.I * ((1 - (ξ : ℂ)) / 2)
    have hc1 := im_dilogC_add_conj_eq_zero (z := z1) (by simp [z1]; linarith)
    have hc2 := im_dilogC_add_conj_eq_zero (z := z2) (by simp [z2]; linarith)
    rw [Complex.add_im] at hc1 hc2
    have hz1p : (1 - (ξ : ℂ)) / 2 + ((1 : ℝ) : ℂ) * Complex.I * ((1 + (ξ : ℂ)) / 2) = z1 := by
      simp [z1]
    have hz1n : (1 - (ξ : ℂ)) / 2 + ((-1 : ℝ) : ℂ) * Complex.I * ((1 + (ξ : ℂ)) / 2) =
        starRingEnd ℂ z1 := by
      simp only [z1, map_add, map_sub, map_div₀, map_mul, map_one, map_ofNat,
        Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg, Complex.ofReal_one]; ring
    have hz2p : (1 + (ξ : ℂ)) / 2 + ((1 : ℝ) : ℂ) * Complex.I * ((1 - (ξ : ℂ)) / 2) = z2 := by
      simp [z2]
    have hz2n : (1 + (ξ : ℂ)) / 2 + ((-1 : ℝ) : ℂ) * Complex.I * ((1 - (ξ : ℂ)) / 2) =
        starRingEnd ℂ z2 := by
      simp only [z2, map_add, map_sub, map_div₀, map_mul, map_one, map_ofNat,
        Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg, Complex.ofReal_one]; ring
    have hlog_pair (A : ℝ) (hA0 : 0 < A) (hA1 : A < 1) :
        Real.log (1 - (A + 1 * ξ) / (A - 1)) - Real.log (1 - (A + (-1) * ξ) / (A + (-1))) =
          Real.log (1 + ξ) - Real.log (1 - ξ) := by
      rw [show 1 - (A + 1 * ξ) / (A - 1) = (1 + ξ) / (1 - A) by
          field_simp [(by linarith : A - 1 ≠ 0), (by linarith : 1 - A ≠ 0)]; ring,
        show 1 - (A + (-1) * ξ) / (A + (-1)) = (1 - ξ) / (1 - A) by
          field_simp [(by linarith : A + (-1) ≠ 0), (by linarith : 1 - A ≠ 0)]; ring,
        Real.log_div (by linarith) (by linarith), Real.log_div (by linarith) (by linarith)]; ring
    simp only [Complex.add_im, Complex.sub_im, im_dilogC_div_add, im_dilogC_div_sub,
      hz1p, hz1n, hz2p, hz2n]
    rw [im_dilogC_ofReal_of_neg (div_neg_of_pos_of_neg (by linarith) (by linarith)),
      im_dilogC_ofReal_of_nonneg (div_nonneg (by linarith) (by linarith)),
      im_dilogC_ofReal_of_nonneg (div_nonneg (by linarith) (by linarith)),
      im_dilogC_ofReal_of_neg (div_neg_of_pos_of_neg (by linarith) (by linarith)),
      im_dilogC_ofReal_of_nonneg (div_nonneg (by linarith) (by linarith)),
      im_dilogC_ofReal_of_neg (div_neg_of_pos_of_neg (by linarith) (by linarith)),
      im_dilogC_ofReal_of_neg (div_neg_of_pos_of_neg (by linarith) (by linarith)),
      im_dilogC_ofReal_of_nonneg (div_nonneg (by linarith) (by linarith))]
    linear_combination -Real.pi * hlog_pair T hT_pos hT1 +
      Real.pi * hlog_pair S hS_pos (hS_lt_T.trans hT1) + hc1 - hc2
  dsimp only [S] at him_sum; rw [FAsympC_def]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    show (8 : ℂ).re = 8 from rfl, show (8 : ℂ).im = 0 from rfl,
    show (4 : ℂ).re = 4 from rfl, show (4 : ℂ).im = 0 from rfl]
  rw [him_sum, im_dilogC_ofReal_of_nonneg hξ0.le,
    show (1 : ℂ) + (ξ : ℂ) = ((1 + ξ : ℝ) : ℂ) by push_cast; rfl,
    im_dilogC_ofReal_of_nonneg (by linarith)]; ring

end ComplexDilogarithmAndFAsymp

/-! ### 3. Branch-Cut Derivative, `hasDerivAt_FAsymp`, and Exact Integral Identity -/

section AntiderivativeAndIntegral

private lemma intervalIntegrable_neg_log_one_sub_div_one :
    IntervalIntegrable (fun t : ℝ ↦ (-Complex.log (1 - (t : ℂ))) / (t : ℂ)) volume 0 1 := by
  have hleft : IntervalIntegrable (fun t : ℝ ↦ (-Complex.log (1 - (t : ℂ))) / (t : ℂ))
      volume 0 (1 / 2) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ (-Complex.log (1 - (t : ℂ))) / (t : ℂ))
        (Set.Ioc 0 (1 / 2)) := fun t ht ↦ by
      have hmem : 1 - (t : ℂ) ∈ Complex.slitPlane := Or.inl (by
        simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]; linarith [ht.2])
      have hlog := (Complex.differentiableAt_log hmem).continuousAt.comp
        (f := fun x : ℝ ↦ (1 : ℂ) - (x : ℂ))
        (continuousAt_const.sub Complex.continuous_ofReal.continuousAt)
      exact (hlog.neg.div Complex.continuous_ofReal.continuousAt
        (Complex.ofReal_ne_zero.mpr ht.1.ne')).continuousWithinAt
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    refine IntegrableOn.of_bound measure_Ioc_lt_top (hcont.aestronglyMeasurable measurableSet_Ioc)
      2 ?_
    rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with t ht
    have h1mt : 0 < 1 - t := by linarith [ht.2]
    rw [show (-Complex.log (1 - (t : ℂ))) / (t : ℂ) = ((-Real.log (1 - t) / t : ℝ) : ℂ) by
        rw [show (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_log h1mt.le]; push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (neg_nonneg.mpr
        (Real.log_nonpos h1mt.le (by linarith [ht.1]))) ht.1.le), div_le_iff₀ ht.1]
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mt)
    rw [Real.log_inv] at hinv
    have hsub : (1 - t)⁻¹ - 1 = t / (1 - t) := by field_simp [h1mt.ne']; ring
    have hdiv : t / (1 - t) ≤ 2 * t := by rw [div_le_iff₀ h1mt]; nlinarith [ht.1, ht.2]
    linarith
  have hright : IntervalIntegrable (fun t : ℝ ↦ (-Complex.log (1 - (t : ℂ))) / (t : ℂ))
      volume (1 / 2) 1 := by
    have hlogR : IntervalIntegrable (fun t : ℝ ↦ Real.log (1 - t)) volume (1 / 2) 1 := by
      simpa using (intervalIntegral.intervalIntegrable_log'
        (a := 1 - 1) (b := 1 - 1 / 2)).symm.comp_sub_left 1
    have hlogC : IntervalIntegrable (fun t : ℝ ↦ -(Real.log (1 - t) : ℂ)) volume (1 / 2) 1 :=
      IntervalIntegrable.neg
        ⟨Complex.ofRealCLM.integrable_comp hlogR.1, Complex.ofRealCLM.integrable_comp hlogR.2⟩
    have hinv : ContinuousOn (fun t : ℝ ↦ ((t : ℂ))⁻¹) (Set.uIcc (1 / 2) 1) :=
      ContinuousOn.inv₀ Complex.continuous_ofReal.continuousOn fun t ht ↦ by
        rw [Set.uIcc_of_le (by norm_num)] at ht
        exact Complex.ofReal_ne_zero.mpr (by linarith [ht.1])
    refine (hlogC.mul_continuousOn hinv).congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]; filter_upwards with t ht
    rw [Set.uIoc_of_le (by norm_num)] at ht
    by_cases ht1 : t = 1
    · subst ht1; simp
    · have h1mt : 0 < 1 - t := lt_of_le_of_ne (by linarith [ht.2]) (fun h ↦ ht1 (by linarith))
      rw [show (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_log h1mt.le, div_eq_mul_inv]
  exact hleft.trans hright

private lemma integral_neg_log_one_sub_div_eq :
    ∫ t : ℝ in (0 : ℝ)..1, (-Real.log (1 - t)) / t = Real.pi ^ 2 / 6 := by
  have hre : (∫ t : ℝ in (0 : ℝ)..1, (-Complex.log (1 - (t : ℂ))) / (t : ℂ)).re =
      ∫ t : ℝ in (0 : ℝ)..1, ((-Complex.log (1 - (t : ℂ))) / (t : ℂ)).re := by
    simpa [Complex.reCLM_apply] using
      (Complex.reCLM.intervalIntegral_comp_comm intervalIntegrable_neg_log_one_sub_div_one).symm
  have hp : TauCeti.Polylog.polylog 2 1 =
      ∫ t : ℝ in (0 : ℝ)..1, (-Complex.log (1 - (t : ℂ))) / (t : ℂ) := by
    simpa using TauCeti.Polylog.polylog_two_eq_integral 1
  have hval : (∫ t : ℝ in (0 : ℝ)..1, (-Complex.log (1 - (t : ℂ))) / (t : ℂ)).re =
      Real.pi ^ 2 / 6 := by
    rw [← hp, TauCeti.Polylog.polylog_two_one,
      show (Real.pi ^ 2 / 6 : ℂ) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  rw [← hval, hre]; refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [show ∀ᵐ t : ℝ ∂(volume : Measure ℝ), t ≠ 1 by rw [ae_iff]; simp] with t ht1 hmem
  rw [Set.uIoc_of_le zero_le_one] at hmem
  have h1mt : 0 < 1 - t := lt_of_le_of_ne (by linarith [hmem.2]) (fun h ↦ ht1 (by linarith))
  rw [show (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_log h1mt.le,
    show (-((Real.log (1 - t) : ℝ) : ℂ)) / (t : ℂ) = ((-Real.log (1 - t) / t : ℝ) : ℂ) by
      push_cast; rfl, Complex.ofReal_re]

/-- Real part of `Li₂(x)` on the branch cut `(1, ∞)`:
`Re Li₂(x) = π² / 6 - ∫ s in 1..x, log(s - 1) / s`. -/
theorem polylog_two_ofReal_re_eq_integral {x : ℝ} (hx : 1 < x) :
    (TauCeti.Polylog.polylog 2 (x : ℂ)).re =
      Real.pi ^ 2 / 6 - ∫ s in (1 : ℝ)..x, Real.log (s - 1) / s := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hinv_pos : 0 < x⁻¹ := inv_pos.mpr hx0
  have hinv_lt : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
  have hleft : IntervalIntegrable (fun t : ℝ ↦ (-Complex.log (1 - (t : ℂ) * (x : ℂ))) / (t : ℂ))
      volume 0 x⁻¹ := by
    have hcomp : IntervalIntegrable (fun t : ℝ ↦
        (-Complex.log (1 - ((x * t : ℝ) : ℂ))) / ((x * t : ℝ) : ℂ)) volume 0 x⁻¹ := by
      simpa [mul_zero, mul_inv_cancel₀ hx0.ne'] using
        intervalIntegrable_neg_log_one_sub_div_one.comp_mul_left (c := x)
    refine (hcomp.const_mul (x : ℂ)).congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]; filter_upwards with t ht
    rw [Set.uIoc_of_le hinv_pos.le] at ht; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr ht.1.ne', Complex.ofReal_ne_zero.mpr hx0.ne']
  have hright : IntervalIntegrable (fun t : ℝ ↦ (-Complex.log (1 - (t : ℂ) * (x : ℂ))) / (t : ℂ))
      volume x⁻¹ 1 := by
    have hlog : IntervalIntegrable (fun t : ℝ ↦ Real.log (x * t - 1)) volume x⁻¹ 1 := by
      simpa [sub_add_cancel, mul_div_cancel_left₀ _ hx0.ne', div_self hx0.ne'] using
        ((intervalIntegral.intervalIntegrable_log' (a := x * x⁻¹ - 1)
          (b := x * 1 - 1)).comp_sub_right 1).comp_mul_left (c := x)
    have hnum : IntervalIntegrable
        (fun t : ℝ ↦ -((Real.log (x * t - 1) : ℂ) + (Real.pi : ℂ) * Complex.I)) volume x⁻¹ 1 :=
      IntervalIntegrable.neg (IntervalIntegrable.add
        ⟨Complex.ofRealCLM.integrable_comp hlog.1, Complex.ofRealCLM.integrable_comp hlog.2⟩
        (intervalIntegrable_const (c := (Real.pi : ℂ) * Complex.I)))
    have hinv_cont : ContinuousOn (fun t : ℝ ↦ ((t : ℂ))⁻¹) (Set.uIcc x⁻¹ 1) :=
      ContinuousOn.inv₀ Complex.continuous_ofReal.continuousOn fun t ht ↦ by
        rw [Set.uIcc_of_le hinv_lt.le] at ht
        exact Complex.ofReal_ne_zero.mpr (hinv_pos.trans_le ht.1).ne'
    refine (hnum.mul_continuousOn hinv_cont).congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]; filter_upwards with t ht
    rw [Set.uIoc_of_le hinv_lt.le] at ht
    have hpos : 0 < x * t - 1 := by
      have := mul_lt_mul_of_pos_left ht.1 hx0; rw [mul_inv_cancel₀ hx0.ne'] at this; linarith
    rw [show 1 - (t : ℂ) * (x : ℂ) = ((x * t - 1 : ℝ) : ℂ) * (-1 : ℂ) by push_cast; ring,
      Complex.log_ofReal_mul hpos (by norm_num), Complex.log_neg_one, div_eq_mul_inv]
  have hint := hleft.trans hright
  have hint_re : IntervalIntegrable
      (fun t : ℝ ↦ ((-Complex.log (1 - (t : ℂ) * (x : ℂ))) / (t : ℂ)).re) volume 0 1 :=
    ⟨Complex.reCLM.integrable_comp hint.1, Complex.reCLM.integrable_comp hint.2⟩
  have hmem_uIcc : x⁻¹ ∈ Set.uIcc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le zero_le_one]; exact ⟨hinv_pos.le, hinv_lt.le⟩
  have hre : (TauCeti.Polylog.polylog 2 (x : ℂ)).re =
      ∫ t : ℝ in (0 : ℝ)..1, ((-Complex.log (1 - (t : ℂ) * (x : ℂ))) / (t : ℂ)).re := by
    rw [TauCeti.Polylog.polylog_two_eq_integral]
    simpa [Complex.reCLM_apply] using (Complex.reCLM.intervalIntegral_comp_comm hint).symm
  rw [hre, ← intervalIntegral.integral_add_adjacent_intervals
    (hint_re.mono_set (Set.uIcc_subset_uIcc_left hmem_uIcc))
    (hint_re.mono_set (Set.uIcc_subset_uIcc_right hmem_uIcc))]
  have hleft_val :
      ∫ t : ℝ in (0 : ℝ)..x⁻¹, ((-Complex.log (1 - (t : ℂ) * (x : ℂ))) / (t : ℂ)).re =
        Real.pi ^ 2 / 6 := by
    rw [show ∫ t : ℝ in (0 : ℝ)..x⁻¹, ((-Complex.log (1 - (t : ℂ) * (x : ℂ))) / (t : ℂ)).re =
        ∫ t : ℝ in (0 : ℝ)..x⁻¹, x * ((-Real.log (1 - x * t)) / (x * t)) by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [show ∀ᵐ t : ℝ ∂(volume : Measure ℝ), t ≠ x⁻¹ by rw [ae_iff]; simp]
          with t htx ht
        rw [Set.uIoc_of_le hinv_pos.le] at ht
        have hpos : 0 < 1 - x * t := by
          have := mul_lt_mul_of_pos_left (lt_of_le_of_ne ht.2 htx) hx0
          rw [mul_inv_cancel₀ hx0.ne'] at this; linarith
        rw [show 1 - (t : ℂ) * (x : ℂ) = ((1 - x * t : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_log hpos.le, show (-((Real.log (1 - x * t) : ℝ) : ℂ)) / (t : ℂ) =
            ((x * ((-Real.log (1 - x * t)) / (x * t)) : ℝ) : ℂ) by
            push_cast; field_simp [hx0.ne', ht.1.ne'], Complex.ofReal_re],
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun u : ℝ ↦ (-Real.log (1 - u)) / u) hx0.ne']
    simp only [mul_zero, mul_inv_cancel₀ hx0.ne', smul_eq_mul, ← mul_assoc, one_mul]
    exact integral_neg_log_one_sub_div_eq
  have hright_val :
      ∫ t : ℝ in x⁻¹..1, ((-Complex.log (1 - (t : ℂ) * (x : ℂ))) / (t : ℂ)).re =
        -∫ s in (1 : ℝ)..x, Real.log (s - 1) / s := by
    rw [show ∫ t : ℝ in x⁻¹..1, ((-Complex.log (1 - (t : ℂ) * (x : ℂ))) / (t : ℂ)).re =
        ∫ t : ℝ in x⁻¹..1, -(x * (Real.log (x * t - 1) / (x * t))) by
        refine intervalIntegral.integral_congr_ae ?_; filter_upwards with t ht
        rw [Set.uIoc_of_le hinv_lt.le] at ht
        have hpos : 0 < x * t - 1 := by
          have := mul_lt_mul_of_pos_left ht.1 hx0; rw [mul_inv_cancel₀ hx0.ne'] at this; linarith
        rw [show 1 - (t : ℂ) * (x : ℂ) = ((x * t - 1 : ℝ) : ℂ) * (-1 : ℂ) by push_cast; ring,
          Complex.log_ofReal_mul hpos (by norm_num), Complex.log_neg_one, div_eq_mul_inv,
          ← Complex.ofReal_inv, neg_mul, Complex.neg_re, Complex.mul_re]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, mul_zero, sub_zero, add_zero, zero_mul, sub_self]
        field_simp [hx0.ne', (hinv_pos.trans ht.1).ne'],
      intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun s : ℝ ↦ Real.log (s - 1) / s) hx0.ne']
    simp only [mul_inv_cancel₀ hx0.ne', mul_one, smul_eq_mul, ← mul_assoc, one_mul]
  rw [hleft_val, hright_val, sub_eq_add_neg]

/-- Derivative of `y ↦ Re Li₂(y)` along the branch cut `(1, ∞)`:
`(d/dy) Re Li₂(y) = -log(y - 1) / y`. -/
theorem hasDerivAt_polylog_two_ofReal_re {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun y : ℝ ↦ (TauCeti.Polylog.polylog 2 (y : ℂ)).re)
      (-Real.log (x - 1) / x) x := by
  let a := (1 + x) / 2
  have ha1 : 1 < a := by dsimp [a]; linarith
  have hax : a < x := by dsimp [a]; linarith
  have hcont : ContinuousOn (fun s : ℝ ↦ Real.log (s - 1) / s) (Set.Icc a (x + 1)) := fun s hs ↦
    (((Real.continuousAt_log (by linarith [hs.1] : s - 1 ≠ 0)).comp (f := fun y : ℝ ↦ y - 1)
      (continuousAt_id.sub continuousAt_const)).div continuousAt_id
      (by linarith [hs.1] : s ≠ 0)).continuousWithinAt
  have hint_ax :=
    (hcont.mono (Set.Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc
      (μ := volume) hax.le
  have hint_1a : IntervalIntegrable (fun s : ℝ ↦ Real.log (s - 1) / s) volume 1 a := by
    have hlog : IntervalIntegrable (fun s : ℝ ↦ Real.log (s - 1)) volume 1 a := by
      simpa using
        (intervalIntegral.intervalIntegrable_log' (a := 1 - 1) (b := a - 1)).comp_sub_right 1
    have hinv : ContinuousOn (fun s : ℝ ↦ s⁻¹) (Set.uIcc 1 a) := fun s hs ↦ by
      rw [Set.uIcc_of_le ha1.le] at hs
      exact ((hasDerivAt_id' s).continuousAt.inv₀ (by linarith [hs.1])).continuousWithinAt
    simpa only [div_eq_mul_inv] using hlog.mul_continuousOn hinv
  have hftc : HasDerivAt (fun y : ℝ ↦
      (Real.pi ^ 2 / 6 - ∫ s in (1 : ℝ)..a, Real.log (s - 1) / s) -
        ∫ s in a..y, Real.log (s - 1) / s) (-Real.log (x - 1) / x) x := by
    have hmeas := ContinuousOn.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo
      (hcont.mono Ioo_subset_Icc_self) x (Set.mem_Ioo.mpr ⟨hax, by linarith⟩)
    have hx_cont : ContinuousAt (fun s : ℝ ↦ Real.log (s - 1) / s) x :=
      ((Real.continuousAt_log (by linarith : x - 1 ≠ 0)).comp (f := fun y : ℝ ↦ y - 1)
        (continuousAt_id.sub continuousAt_const)).div continuousAt_id (by linarith)
    simpa [neg_div] using (intervalIntegral.integral_hasDerivAt_right hint_ax hmeas
      hx_cont).const_sub (Real.pi ^ 2 / 6 - ∫ s in (1 : ℝ)..a, Real.log (s - 1) / s)
  refine hftc.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hax (by linarith : x < x + 1)] with y hy
  have hint_ay := (hcont.mono (Set.Icc_subset_Icc_right hy.2.le)).intervalIntegrable_of_Icc
    (μ := volume) hy.1.le
  rw [polylog_two_ofReal_re_eq_integral (ha1.trans hy.1),
    ← intervalIntegral.integral_add_adjacent_intervals hint_1a hint_ay]; ring

/-- Derivative of `y ↦ Re dilogC(y)` along `ℝ \ {0, 1}`: `log |x| / (1 - x)`. -/
theorem hasDerivAt_dilogC_ofReal_re {x : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    HasDerivAt (fun y : ℝ ↦ (dilogC (y : ℂ)).re) (Real.log |x| / (1 - x)) x := by
  rcases lt_or_gt_of_ne hx0 with hneg | hpos
  · rw [show (fun y : ℝ ↦ (dilogC (y : ℂ)).re) =
        fun y : ℝ ↦ (TauCeti.Polylog.polylog 2 ((1 - y : ℝ) : ℂ)).re from funext fun y ↦ by
          rw [dilogC_def]; congr 2; push_cast; rfl]
    refine ((hasDerivAt_polylog_two_ofReal_re (by linarith)).comp x
      ((hasDerivAt_id' x).const_sub 1)).congr_deriv ?_
    rw [abs_of_neg hneg, show (1 - x) - 1 = -x by ring]; ring
  · have h1x_ne : (1 - (x : ℂ)) ≠ 0 := fun h ↦
      hx1 (Complex.ofReal_injective (sub_eq_zero.mp h).symm)
    have hp := TauCeti.Polylog.hasDerivAt_polylog_two (Or.inl (by simp [hpos])) h1x_ne
    have hp_real : HasDerivAt (fun y : ℝ ↦ TauCeti.Polylog.polylog 2 (1 - (y : ℂ)))
        ((-Complex.log (1 - (1 - (x : ℂ))) / (1 - (x : ℂ))) * (-1 : ℂ)) x := by
      refine ((hp.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x (by
        simpa using Complex.ofRealCLM.hasDerivAt.const_sub 1)).congr_deriv ?_
      simp [smul_eq_mul]
    have hrew : (-Complex.log (1 - (1 - (x : ℂ))) / (1 - (x : ℂ))) * (-1 : ℂ) =
        ((Real.log x / (1 - x) : ℝ) : ℂ) := by
      rw [show 1 - (1 - (x : ℂ)) = (x : ℂ) by ring, ← Complex.ofReal_log hpos.le]
      push_cast; field_simp [sub_ne_zero.mpr hx1.symm]
    refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hp_real).congr_deriv ?_
    rw [Complex.reCLM_apply, hrew, Complex.ofReal_re, abs_of_pos hpos]

/-- Derivative of `s ↦ Re dilogC(w s)` for a curve `w : ℝ → ℂ` with `w t ∈ slitPlane`,
`w t ≠ 1`. -/
theorem hasDerivAt_dilogC_comp_re {w : ℝ → ℂ} {w' : ℂ} {t : ℝ}
    (hw : HasDerivAt w w' t) (hwt : w t ∈ Complex.slitPlane) (hw1 : w t ≠ 1) :
    HasDerivAt (fun s : ℝ ↦ (dilogC (w s)).re)
      (((Complex.log (w t) / (1 - w t)) * w').re) t := by
  have hp := TauCeti.Polylog.hasDerivAt_polylog_two
    (by simpa using hwt) (sub_ne_zero.mpr hw1.symm)
  have hcomp : HasDerivAt (fun s : ℝ ↦ dilogC (w s))
      ((-Complex.log (1 - (1 - w t)) / (1 - w t)) * (-w')) t := by
    change HasDerivAt (fun s : ℝ ↦ TauCeti.Polylog.polylog 2 (1 - w s)) _ t
    refine ((hp.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hw.const_sub 1)).congr_deriv ?_
    simp [smul_eq_mul, mul_comm]
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hcomp).congr_deriv ?_
  rw [Complex.reCLM_apply, show (-Complex.log (1 - (1 - w t)) / (1 - w t)) * (-w') =
    (Complex.log (w t) / (1 - w t)) * w' by rw [show 1 - (1 - w t) = w t by ring]; ring]

private lemma dilogC_complex_symm_deriv {ξ η : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (hη : η = 1 ∨ η = -1) :
    HasDerivAt (fun s : ℝ ↦
      (dilogC ((1 - (η : ℂ) * (s : ℂ)) / 2 +
        ((1 : ℝ) : ℂ) * Complex.I * ((1 + (η : ℂ) * (s : ℂ)) / 2))).re +
      (dilogC ((1 - (η : ℂ) * (s : ℂ)) / 2 +
        ((-1 : ℝ) : ℂ) * Complex.I * ((1 + (η : ℂ) * (s : ℂ)) / 2))).re)
      (-(η / (1 + η * ξ)) * Real.log ((1 + ξ ^ 2) / 2)) ξ := by
  have h1ηξ : 1 + η * ξ ≠ 0 := by rcases hη with rfl | rfl <;> linarith
  have haux : ∀ ε : ℝ, ε = 1 ∨ ε = -1 →
      HasDerivAt (fun s : ℝ ↦
        (dilogC ((1 - (η : ℂ) * (s : ℂ)) / 2 +
          (ε : ℂ) * Complex.I * ((1 + (η : ℂ) * (s : ℂ)) / 2))).re)
        (-(η / (2 * (1 + η * ξ))) * Real.log ((1 + ξ ^ 2) / 2)) ξ := by
    intro ε hε
    have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    let w : ℝ → ℂ := fun s ↦ (1 - (η : ℂ) * (s : ℂ)) / 2 +
      (ε : ℂ) * Complex.I * ((1 + (η : ℂ) * (s : ℂ)) / 2)
    let w' : ℂ := (-(η : ℂ) + (ε : ℂ) * Complex.I * (η : ℂ)) / 2
    have hw : HasDerivAt w w' ξ := by
      have hs := Complex.ofRealCLM.hasDerivAt (x := ξ)
      have hA := ((hasDerivAt_const ξ (1 : ℂ)).sub (hs.const_mul (η : ℂ))).div_const (2 : ℂ)
      have hB := (((hasDerivAt_const ξ (1 : ℂ)).add (hs.const_mul (η : ℂ))).div_const (2 : ℂ))
      refine (hA.add (hB.const_mul ((ε : ℂ) * Complex.I))).congr_deriv ?_; dsimp [w']; ring
    have hw_im : (w ξ).im = ε * ((1 + η * ξ) / 2) := by dsimp [w]; simp
    have hw_im0 : (w ξ).im ≠ 0 := by
      rw [hw_im]; exact mul_ne_zero hε0 (div_ne_zero h1ηξ (by norm_num))
    have hw_ne : w ξ ≠ 1 := fun h ↦ hw_im0 (by simpa using congrArg Complex.im h)
    have hq : w' / (1 - w ξ) = ((-η / (1 + η * ξ) : ℝ) : ℂ) := by
      have h1ξC : (1 + (η : ℂ) * (ξ : ℂ)) ≠ 0 := by exact_mod_cast h1ηξ
      have h1εC : (1 - (ε : ℂ) * Complex.I) ≠ 0 :=
        fun h ↦ hε0 (by simpa using congrArg Complex.im h)
      rw [show 1 - w ξ = ((1 + (η : ℂ) * (ξ : ℂ)) / 2) * (1 - (ε : ℂ) * Complex.I) by
          dsimp [w]; ring,
        show w' = -((η : ℂ) * ((1 - (ε : ℂ) * Complex.I) / 2)) by dsimp [w']; ring]
      push_cast; field_simp [h1ξC, h1εC]
    have hnorm : ‖w ξ‖ ^ 2 = (1 + ξ ^ 2) / 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        show (w ξ).re = (1 - η * ξ) / 2 by dsimp [w]; simp, hw_im]
      rcases hη with rfl | rfl <;> rcases hε with rfl | rfl <;> ring
    refine (hasDerivAt_dilogC_comp_re hw (Or.inr hw_im0) hw_ne).congr_deriv ?_
    rw [show (Complex.log (w ξ) / (1 - w ξ)) * w' = Complex.log (w ξ) * (w' / (1 - w ξ)) by ring,
      hq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.log_re, show Real.log ((1 + ξ ^ 2) / 2) = (2 : ℝ) * Real.log ‖w ξ‖ by
        rw [← hnorm, Real.log_pow, Nat.cast_ofNat]]
    field_simp [h1ηξ]
  refine ((haux 1 (Or.inl rfl)).add (haux (-1) (Or.inr rfl))).congr_deriv ?_
  field_simp [h1ηξ]; ring

private lemma complex_pair_dilogC_deriv {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    HasDerivAt (fun s : ℝ ↦
      (dilogC ((1 - (s : ℂ)) / 2 + ((1 : ℝ) : ℂ) * Complex.I * ((1 + (s : ℂ)) / 2))).re +
      (dilogC ((1 - (s : ℂ)) / 2 + ((-1 : ℝ) : ℂ) * Complex.I * ((1 + (s : ℂ)) / 2))).re)
      (-(1 / (1 + ξ)) * Real.log ((1 + ξ ^ 2) / 2)) ξ ∧
    HasDerivAt (fun s : ℝ ↦
      (dilogC ((1 + (s : ℂ)) / 2 + ((1 : ℝ) : ℂ) * Complex.I * ((1 - (s : ℂ)) / 2))).re +
      (dilogC ((1 + (s : ℂ)) / 2 + ((-1 : ℝ) : ℂ) * Complex.I * ((1 - (s : ℂ)) / 2))).re)
      ((1 / (1 - ξ)) * Real.log ((1 + ξ ^ 2) / 2)) ξ := by
  refine ⟨by simpa only [Complex.ofReal_one, one_mul, one_div] using
      dilogC_complex_symm_deriv hξ0 hξ1 (Or.inl rfl),
    ((dilogC_complex_symm_deriv hξ0 hξ1 (Or.inr rfl)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by
        simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul, sub_neg_eq_add,
          ← sub_eq_add_neg])).congr_deriv (by norm_num; ring)⟩

private lemma hasDerivAt_FAsymp_base_terms {T ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    HasDerivAt (fun s : ℝ ↦
      16 * Real.log (2 / Real.sqrt (1 - T ^ 2)) * Real.artanh s +
      8 * Real.log s * Real.log (1 + s) +
      8 * (dilogC (s : ℂ)).re + 8 * (dilogC ((1 + s : ℝ) : ℂ)).re)
      ((16 / (1 - ξ ^ 2)) * (Real.log (2 / Real.sqrt (1 - T ^ 2)) + Real.log ξ)) ξ := by
  have h1ξ : 1 - ξ ^ 2 ≠ 0 := by nlinarith
  have hd_artanh : HasDerivAt
      (fun s : ℝ ↦ 16 * Real.log (2 / Real.sqrt (1 - T ^ 2)) * Real.artanh s)
      (16 * Real.log (2 / Real.sqrt (1 - T ^ 2)) / (1 - ξ ^ 2)) ξ :=
    ((Real.hasDerivAt_artanh ⟨by linarith, hξ1⟩).const_mul
      (16 * Real.log (2 / Real.sqrt (1 - T ^ 2)))).congr_deriv (by ring)
  have hd_loglog : HasDerivAt (fun s : ℝ ↦ 8 * Real.log s * Real.log (1 + s))
      (8 * (Real.log (1 + ξ) / ξ + Real.log ξ / (1 + ξ))) ξ :=
    (((Real.hasDerivAt_log hξ0.ne').const_mul 8).mul
      (((hasDerivAt_id' ξ).const_add 1).log (by linarith))).congr_deriv (by ring)
  have hd_d0 : HasDerivAt (fun s : ℝ ↦ 8 * (dilogC (s : ℂ)).re)
      (8 * (Real.log ξ / (1 - ξ))) ξ := by
    simpa [abs_of_pos hξ0] using (hasDerivAt_dilogC_ofReal_re hξ0.ne' hξ1.ne).const_mul 8
  have hd_d1 : HasDerivAt (fun s : ℝ ↦ 8 * (dilogC ((1 + s : ℝ) : ℂ)).re)
      (8 * (-(Real.log (1 + ξ) / ξ))) ξ := by
    refine (((hasDerivAt_dilogC_ofReal_re (by linarith) (by linarith)).comp ξ
      ((hasDerivAt_id' ξ).const_add 1)).const_mul 8).congr_deriv ?_
    rw [abs_of_pos (by linarith)]; ring
  refine (((hd_artanh.add hd_loglog).add hd_d0).add hd_d1).congr_deriv ?_
  field_simp [hξ0.ne', (by linarith : 1 + ξ ≠ 0), (by linarith : 1 - ξ ≠ 0), h1ξ]; ring

private lemma dilogC_param_term_deriv {A ξ ε η : ℝ} (hA1 : A < 1) (hξ0 : 0 < ξ) (hξA : ξ < A)
    (hε : ε = 1 ∨ ε = -1) (hη : η = 1 ∨ η = -1) :
    HasDerivAt (fun s : ℝ ↦ (dilogC (((A + ε * s) / (A + η) : ℝ) : ℂ)).re)
      (((ε * η) / (1 - (ε * η) * ξ)) * (Real.log (A + ε * ξ) - Real.log (1 + η * A))) ξ := by
  have hA0 : 0 < A := hξ0.trans hξA
  have h1A_pos : 0 < 1 + η * A := by rcases hη with rfl | rfl <;> linarith
  have hAεξ_pos : 0 < A + ε * ξ := by rcases hε with rfl | rfl <;> linarith
  have hAη_ne : A + η ≠ 0 := by rcases hη with rfl | rfl <;> linarith
  have hne0 : (A + ε * ξ) / (A + η) ≠ 0 := div_ne_zero hAεξ_pos.ne' hAη_ne
  have hne1 : (A + ε * ξ) / (A + η) ≠ 1 := fun h ↦ by
    have heq : A + ε * ξ = A + η := (div_eq_one_iff_eq hAη_ne).mp h
    rcases hε with rfl | rfl <;> rcases hη with rfl | rfl <;> linarith
  have hf : HasDerivAt (fun s : ℝ ↦ (A + ε * s) / (A + η)) (ε / (A + η)) ξ := by
    simpa [mul_div_assoc] using (((hasDerivAt_id' ξ).const_mul ε).const_add A).div_const (A + η)
  refine ((hasDerivAt_dilogC_ofReal_re hne0 hne1).comp ξ hf).congr_deriv ?_
  have habs_den : |A + η| = 1 + η * A := by
    rcases hη with rfl | rfl <;>
      [rw [abs_of_pos (by linarith)]; rw [abs_of_neg (by linarith)]] <;> ring
  rw [abs_div, abs_of_pos hAεξ_pos, habs_den, Real.log_div hAεξ_pos.ne' h1A_pos.ne']
  have hden1 : 1 - (A + ε * ξ) / (A + η) ≠ 0 := sub_ne_zero.mpr hne1.symm
  rcases hε with rfl | rfl <;> rcases hη with rfl | rfl <;>
    · field_simp [hAη_ne, hden1, (by linarith : 1 + ξ ≠ 0), (by linarith : 1 - ξ ≠ 0),
        (by linarith : (-1 : ℝ) - ξ ≠ 0), (by linarith : (-1 : ℝ) + ξ ≠ 0)]; ring

private lemma hasDerivAt_FAsymp_param_pair {A ξ : ℝ} (hA1 : A < 1) (hξ0 : 0 < ξ) (hξA : ξ < A) :
    HasDerivAt (fun s : ℝ ↦
      (dilogC (((A + 1 * s) / (A - 1) : ℝ) : ℂ)).re +
      (dilogC (((A + (-1) * s) / (A - (-1)) : ℝ) : ℂ)).re -
      ((dilogC (((A + 1 * s) / (A + 1) : ℝ) : ℂ)).re +
       (dilogC (((A + (-1) * s) / (A + (-1)) : ℝ) : ℂ)).re))
      (-(2 / (1 - ξ ^ 2)) * (Real.log (A ^ 2 - ξ ^ 2) - Real.log (1 - A ^ 2))) ξ := by
  have hd_p1 : HasDerivAt (fun s : ℝ ↦ (dilogC (((A + 1 * s) / (A - 1) : ℝ) : ℂ)).re)
      (((1 * (-1)) / (1 - (1 * (-1)) * ξ)) *
        (Real.log (A + 1 * ξ) - Real.log (1 + (-1) * A))) ξ := by
    simpa only [sub_eq_add_neg] using
      dilogC_param_term_deriv hA1 hξ0 hξA (Or.inl rfl) (Or.inr rfl)
  have hd_m1 : HasDerivAt (fun s : ℝ ↦ (dilogC (((A + (-1) * s) / (A - (-1)) : ℝ) : ℂ)).re)
      ((((-1) * 1) / (1 - ((-1) * 1) * ξ)) *
        (Real.log (A + (-1) * ξ) - Real.log (1 + 1 * A))) ξ := by
    simpa only [sub_eq_add_neg, neg_neg] using
      dilogC_param_term_deriv hA1 hξ0 hξA (Or.inr rfl) (Or.inl rfl)
  refine ((hd_p1.add hd_m1).sub
    ((dilogC_param_term_deriv hA1 hξ0 hξA (Or.inl rfl) (Or.inl rfl)).add
      (dilogC_param_term_deriv hA1 hξ0 hξA (Or.inr rfl) (Or.inr rfl)))).congr_deriv ?_
  have hlogA : Real.log (A + ξ) + Real.log (A - ξ) = Real.log (A ^ 2 - ξ ^ 2) := by
    rw [← Real.log_mul (by linarith) (by linarith)]; congr 1; ring
  have hlog1A : Real.log (1 + A) + Real.log (1 - A) = Real.log (1 - A ^ 2) := by
    rw [← Real.log_mul (by linarith) (by linarith)]; congr 1; ring
  have hξ_lt_1 : ξ < 1 := hξA.trans hA1
  norm_num; simp only [← sub_eq_add_neg]; rw [← hlogA, ← hlog1A]
  field_simp [(by linarith : 1 + ξ ≠ 0), (by linarith : 1 - ξ ≠ 0),
    (by nlinarith : 1 - ξ ^ 2 ≠ 0)]; ring

private lemma log_two_mul_fFunc_half_sq {T ξ : ℝ} (hT0 : TReg < T) (hT1 : T < 1)
    (hξ0 : 0 < ξ) (hξS : ξ < Real.sqrt (2 * T ^ 2 - 1)) :
    Real.log (2 * fFunc ((1 + ξ ^ 2) / 2) T) =
      Real.log (2 / Real.sqrt (1 - T ^ 2)) + Real.log ξ - (1 / 2) * Real.log (1 + ξ ^ 2) +
        (1 / 2) * Real.log ((2 * T ^ 2 - 1) - ξ ^ 2) - (1 / 2) * Real.log (T ^ 2 - ξ ^ 2) := by
  set S := Real.sqrt (2 * T ^ 2 - 1)
  have hS_sq : S ^ 2 = 2 * T ^ 2 - 1 := Real.sq_sqrt (two_mul_sq_sub_one_pos_of_TReg_lt hT0).le
  have hξT : ξ < T := hξS.trans (sqrt_two_mul_sq_sub_one_lt hT0 hT1)
  have h1T : 0 < 1 - T ^ 2 := by nlinarith [lt_trans TReg_pos hT0]
  have hsq2 : Real.sqrt 2 * Real.sqrt (1 / 2) = 1 := by
    rw [← Real.sqrt_mul (by norm_num), show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.sqrt_one]
  have hf_val : 2 * fFunc ((1 + ξ ^ 2) / 2) T =
      (2 / Real.sqrt (1 - T ^ 2)) * (ξ / Real.sqrt (1 + ξ ^ 2)) *
        Real.sqrt ((S ^ 2 - ξ ^ 2) / (T ^ 2 - ξ ^ 2)) := by
    rw [fFunc_def, show (2 * ((1 + ξ ^ 2) / 2) - 1) / ((1 + ξ ^ 2) / 2) =
        2 * (ξ ^ 2 / (1 + ξ ^ 2)) by field_simp; ring,
      show (T ^ 2 - (1 + ξ ^ 2) / 2) / (T ^ 2 - 2 * ((1 + ξ ^ 2) / 2) + 1) =
        (1 / 2) * ((S ^ 2 - ξ ^ 2) / (T ^ 2 - ξ ^ 2)) by
        rw [hS_sq, show T ^ 2 - 2 * ((1 + ξ ^ 2) / 2) + 1 = T ^ 2 - ξ ^ 2 by ring]
        field_simp [(by nlinarith : T ^ 2 - ξ ^ 2 ≠ 0)]; ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num),
      Real.sqrt_div (sq_nonneg ξ), Real.sqrt_sq hξ0.le]
    calc 2 * (1 / Real.sqrt (1 - T ^ 2) * (Real.sqrt 2 * (ξ / Real.sqrt (1 + ξ ^ 2))) *
          (Real.sqrt (1 / 2) * Real.sqrt ((S ^ 2 - ξ ^ 2) / (T ^ 2 - ξ ^ 2))))
        = (2 / Real.sqrt (1 - T ^ 2)) * (ξ / Real.sqrt (1 + ξ ^ 2)) *
            Real.sqrt ((S ^ 2 - ξ ^ 2) / (T ^ 2 - ξ ^ 2)) *
            (Real.sqrt 2 * Real.sqrt (1 / 2)) := by ring
      _ = _ := by rw [hsq2, mul_one]
  have hs3 : 0 < Real.sqrt ((S ^ 2 - ξ ^ 2) / (T ^ 2 - ξ ^ 2)) :=
    Real.sqrt_pos.mpr (div_pos (by nlinarith) (by nlinarith))
  rw [hf_val, Real.log_mul (by positivity) hs3.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_div hξ0.ne' (Real.sqrt_pos.mpr (by positivity)).ne',
    Real.log_sqrt (by positivity), Real.log_sqrt (div_nonneg (by nlinarith) (by nlinarith)),
    show Real.log ((S ^ 2 - ξ ^ 2) / (T ^ 2 - ξ ^ 2)) =
      Real.log (S ^ 2 - ξ ^ 2) - Real.log (T ^ 2 - ξ ^ 2) from
      Real.log_div (by nlinarith) (by nlinarith), hS_sq]; ring

/-- Exact antiderivative identity (`RieSurfKin.tex`, eqs. (20), (43)–(44)):
for `TReg < T < 1` and `ξ ∈ (0, √(2T² - 1))`,
`(d/dξ) F(T, ξ) = (16 / (1 - ξ²)) * log (2 f((1 + ξ²)/2, T))`. -/
theorem hasDerivAt_FAsymp {T ξ : ℝ} (hT0 : TReg < T) (hT1 : T < 1)
    (hξ : ξ ∈ Set.Ioo 0 (Real.sqrt (2 * T ^ 2 - 1))) :
    HasDerivAt (FAsymp T) ((16 / (1 - ξ ^ 2)) * Real.log (2 * fFunc ((1 + ξ ^ 2) / 2) T)) ξ := by
  set S := Real.sqrt (2 * T ^ 2 - 1)
  have hS_sq : S ^ 2 = 2 * T ^ 2 - 1 := Real.sq_sqrt (two_mul_sq_sub_one_pos_of_TReg_lt hT0).le
  have hS_lt_T : S < T := sqrt_two_mul_sq_sub_one_lt hT0 hT1
  have hξ0 : 0 < ξ := hξ.1; have hξS : ξ < S := hξ.2
  have hξT : ξ < T := hξS.trans hS_lt_T; have hξ1 : ξ < 1 := hξT.trans hT1
  let B : ℝ → ℝ := fun s ↦ 16 * Real.log (2 / Real.sqrt (1 - T ^ 2)) * Real.artanh s +
    8 * Real.log s * Real.log (1 + s) + 8 * (dilogC (s : ℂ)).re +
    8 * (dilogC ((1 + s : ℝ) : ℂ)).re
  let P : ℝ → ℝ → ℝ := fun A s ↦
    (dilogC (((A + 1 * s) / (A - 1) : ℝ) : ℂ)).re +
      (dilogC (((A + (-1) * s) / (A - (-1)) : ℝ) : ℂ)).re -
    ((dilogC (((A + 1 * s) / (A + 1) : ℝ) : ℂ)).re +
      (dilogC (((A + (-1) * s) / (A + (-1)) : ℝ) : ℂ)).re)
  let C₁ : ℝ → ℝ := fun s ↦
    (dilogC ((1 - (s : ℂ)) / 2 + ((1 : ℝ) : ℂ) * Complex.I * ((1 + (s : ℂ)) / 2))).re +
      (dilogC ((1 - (s : ℂ)) / 2 + ((-1 : ℝ) : ℂ) * Complex.I * ((1 + (s : ℂ)) / 2))).re
  let C₂ : ℝ → ℝ := fun s ↦
    (dilogC ((1 + (s : ℂ)) / 2 + ((1 : ℝ) : ℂ) * Complex.I * ((1 - (s : ℂ)) / 2))).re +
      (dilogC ((1 + (s : ℂ)) / 2 + ((-1 : ℝ) : ℂ) * Complex.I * ((1 - (s : ℂ)) / 2))).re
  have hF_fun : FAsymp T = fun s : ℝ ↦ B s + 4 * (P T s + C₁ s - C₂ s - P S s) := by
    funext s; rw [FAsymp_def, FAsympC_def, Finset.sum_pair (by norm_num : (1 : ℝ) ≠ -1)]
    have hre_add (a b ε η : ℝ) : (dilogC (((a : ℂ) + (ε : ℂ) * (b : ℂ)) / ((a : ℂ) + η))).re =
        (dilogC (((a + ε * b) / (a + η) : ℝ) : ℂ)).re := by push_cast; rfl
    have hre_sub (a b ε η : ℝ) : (dilogC (((a : ℂ) + (ε : ℂ) * (b : ℂ)) / ((a : ℂ) - η))).re =
        (dilogC (((a + ε * b) / (a - η) : ℝ) : ℂ)).re := by push_cast; rfl
    dsimp only [B, P, C₁, C₂, S]
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
      show (8 : ℂ).re = 8 from rfl, show (8 : ℂ).im = 0 from rfl,
      show (4 : ℂ).re = 4 from rfl, show (4 : ℂ).im = 0 from rfl, zero_mul, sub_zero,
      show (1 : ℂ) + (s : ℂ) = ((1 + s : ℝ) : ℂ) by push_cast; rfl, hre_add, hre_sub]; ring
  rw [hF_fun]
  have hd_base : HasDerivAt B _ ξ := hasDerivAt_FAsymp_base_terms (T := T) hξ0 hξ1
  have hd_T : HasDerivAt (P T) _ ξ := hasDerivAt_FAsymp_param_pair hT1 hξ0 hξT
  have hd_S : HasDerivAt (P S) _ ξ :=
    hasDerivAt_FAsymp_param_pair (hS_lt_T.trans hT1) hξ0 hξS
  obtain ⟨hd_c1, hd_c2⟩ := complex_pair_dilogC_deriv hξ0 hξ1
  refine (hd_base.add ((((hd_T.add hd_c1).sub hd_c2).sub hd_S).const_mul 4)).congr_deriv ?_
  have hc_comb : -(1 / (1 + ξ)) * Real.log ((1 + ξ ^ 2) / 2) -
      (1 / (1 - ξ)) * Real.log ((1 + ξ ^ 2) / 2) =
      -(2 / (1 - ξ ^ 2)) * (Real.log (1 + ξ ^ 2) - Real.log 2) := by
    rw [Real.log_div (by positivity) (by norm_num)]
    field_simp [(by linarith : 1 + ξ ≠ 0), (by linarith : 1 - ξ ≠ 0),
      (by nlinarith : 1 - ξ ^ 2 ≠ 0)]; ring
  have hlogS : Real.log (1 - S ^ 2) = Real.log 2 + Real.log (1 - T ^ 2) := by
    rw [show 1 - S ^ 2 = 2 * (1 - T ^ 2) by linear_combination -hS_sq,
      Real.log_mul (by norm_num) (by nlinarith [lt_trans TReg_pos hT0] : 1 - T ^ 2 ≠ 0)]
  rw [log_two_mul_fFunc_half_sq hT0 hT1 hξ0 hξS, ← hS_sq]
  linear_combination 4 * hc_comb - (8 / (1 - ξ ^ 2)) * hlogS

/-- Leading logarithmic approximation `A_WP^(0)(P)` of the Weil–Petersson area
(`RieSurfKin.tex`, eq. (43)). -/
def areaWPLogApprox (P : ℝ) : ℝ :=
  FAsymp (tanhPerim P) (Real.sqrt (2 * xPlus (tanhPerim P) - 1)) -
    FAsymp (tanhPerim P) (Real.sqrt (2 * xMinus (tanhPerim P) - 1))

theorem areaWPLogApprox_def (P : ℝ) :
    areaWPLogApprox P =
      FAsymp (tanhPerim P) (Real.sqrt (2 * xPlus (tanhPerim P) - 1)) -
        FAsymp (tanhPerim P) (Real.sqrt (2 * xMinus (tanhPerim P) - 1)) := by rfl

private lemma tanhPerim_bounds {P : ℝ} (hP : PReg < P) :
    TReg < tanhPerim P ∧ tanhPerim P < 1 :=
  ⟨by rw [← tanhPerim_PReg, tanhPerim_def, tanhPerim_def, Real.tanh_lt_tanh_iff]; linarith,
    by rw [tanhPerim_def, Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos _)]
       nlinarith [Real.cosh_sq_sub_sinh_sq (P / 16), Real.cosh_pos (P / 16)]⟩

private lemma continuousOn_log_two_mul_fFunc_integrand {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) :
    ContinuousOn (fun x ↦ (8 / ((1 - x) * Real.sqrt (2 * x - 1))) *
      Real.log (2 * fFunc x T)) (Set.Icc (xMinus T) (xPlus T)) := by
  have hf_cont : ContinuousOn (fun x ↦ fFunc x T) (Set.Icc (xMinus T) (xPlus T)) := by
    rw [show (fun x ↦ fFunc x T) = fun x ↦ (1 / Real.sqrt (1 - T ^ 2)) *
        Real.sqrt ((2 * x - 1) / x) * Real.sqrt ((T ^ 2 - x) / (T ^ 2 - 2 * x + 1)) from
      funext fun x ↦ fFunc_def x T]
    refine (continuousOn_const.mul (ContinuousOn.sqrt (ContinuousOn.div (by fun_prop)
      (by fun_prop) fun x hx ↦ by linarith [half_lt_xMinus hT0 hT1, hx.1]))).mul
      (ContinuousOn.sqrt (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ ?_))
    have hx2 := lt_of_le_of_lt hx.2 (xPlus_lt_sq hT0 hT1)
    have hT_pos := lt_of_lt_of_le TReg_pos hT0; nlinarith
  have hlog_cont : ContinuousOn (fun x ↦ Real.log (2 * fFunc x T))
      (Set.Icc (xMinus T) (xPlus T)) := fun x hx ↦
    (Real.continuousAt_log
      (by linarith [one_le_fFunc_of_mem_Icc hT0 hT1 hx])).comp_continuousWithinAt
      ((hf_cont x hx).const_mul 2)
  have hpref_cont : ContinuousOn (fun x ↦ 8 / ((1 - x) * Real.sqrt (2 * x - 1)))
      (Set.Icc (xMinus T) (xPlus T)) :=
    ContinuousOn.div continuousOn_const
      ((continuousOn_const.sub continuousOn_id).mul (by fun_prop)) fun x hx ↦
      mul_ne_zero (by linarith [lt_of_le_of_lt hx.2 (xPlus_lt_one hT0 hT1)])
        (Real.sqrt_pos.mpr (by linarith [lt_of_lt_of_le (half_lt_xMinus hT0 hT1) hx.1])).ne'
  exact hpref_cont.mul hlog_cont

/-- Exact integral identity (`RieSurfKin.tex`, eqs. (20), (43)): for `P > PReg`,
`areaWPLogApprox P = ∫ x in xMinus T..xPlus T, 8 / ((1 - x) √(2x - 1)) * log(2 f(x, T))`. -/
theorem areaWPLogApprox_eq_integral {P : ℝ} (hP : PReg < P) :
    areaWPLogApprox P =
      ∫ x in xMinus (tanhPerim P)..xPlus (tanhPerim P),
        (8 / ((1 - x) * Real.sqrt (2 * x - 1))) * Real.log (2 * fFunc x (tanhPerim P)) := by
  obtain ⟨hT0, hT1⟩ := tanhPerim_bounds hP
  set T := tanhPerim P
  set ξ₁ := Real.sqrt (2 * xMinus T - 1)
  set ξ₂ := Real.sqrt (2 * xPlus T - 1)
  have hx_half : 1 / 2 < xMinus T := half_lt_xMinus hT0.le hT1
  have hx_lt : xMinus T < xPlus T := xMinus_lt_xPlus hT0
  have hx_T2 : xPlus T < T ^ 2 := xPlus_lt_sq hT0.le hT1
  have hξ₁_pos : 0 < ξ₁ := Real.sqrt_pos.mpr (by linarith)
  have hξ₁_lt_ξ₂ : ξ₁ < ξ₂ := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hξ₂_lt_S : ξ₂ < Real.sqrt (2 * T ^ 2 - 1) := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hIcc_sub : ∀ ξ ∈ Set.uIcc ξ₁ ξ₂, ξ ∈ Set.Ioo 0 (Real.sqrt (2 * T ^ 2 - 1)) := fun ξ hξ ↦ by
    rw [Set.uIcc_of_le hξ₁_lt_ξ₂.le] at hξ
    exact ⟨lt_of_lt_of_le hξ₁_pos hξ.1, lt_of_le_of_lt hξ.2 hξ₂_lt_S⟩
  have hcont_g := continuousOn_log_two_mul_fFunc_integrand hT0.le hT1
  have hmap : (fun ξ : ℝ ↦ (1 + ξ ^ 2) / 2) '' Set.uIcc ξ₁ ξ₂ ⊆ Set.Icc (xMinus T) (xPlus T) := by
    rintro x ⟨ξ, hξ, rfl⟩; rw [Set.uIcc_of_le hξ₁_lt_ξ₂.le] at hξ
    have h1 : ξ₁ ^ 2 ≤ ξ ^ 2 := by nlinarith [hξ₁_pos, hξ.1]
    have h2 : ξ ^ 2 ≤ ξ₂ ^ 2 := by nlinarith [hξ₁_pos, hξ.1, hξ.2]
    rw [Real.sq_sqrt (by linarith)] at h1 h2; exact ⟨by linarith, by linarith⟩
  have hrel : ∀ ξ ∈ Set.uIcc ξ₁ ξ₂,
      (16 / (1 - ξ ^ 2)) * Real.log (2 * fFunc ((1 + ξ ^ 2) / 2) T) =
        (8 / ((1 - (1 + ξ ^ 2) / 2) * Real.sqrt (2 * ((1 + ξ ^ 2) / 2) - 1))) *
          Real.log (2 * fFunc ((1 + ξ ^ 2) / 2) T) * ξ := fun ξ hξ ↦ by
    have hξ0 : 0 < ξ := (hIcc_sub ξ hξ).1
    have hξ1 : ξ < 1 := (hIcc_sub ξ hξ).2.trans ((sqrt_two_mul_sq_sub_one_lt hT0 hT1).trans hT1)
    rw [show 2 * ((1 + ξ ^ 2) / 2) - 1 = ξ ^ 2 by ring, Real.sqrt_sq hξ0.le,
      show 1 - (1 + ξ ^ 2) / 2 = (1 - ξ ^ 2) / 2 by ring]
    field_simp [hξ0.ne', (by nlinarith : 1 - ξ ^ 2 ≠ 0)]; ring
  have hcont_F' : ContinuousOn (fun ξ : ℝ ↦
      (16 / (1 - ξ ^ 2)) * Real.log (2 * fFunc ((1 + ξ ^ 2) / 2) T)) (Set.uIcc ξ₁ ξ₂) :=
    ContinuousOn.congr
      ((hcont_g.comp ((continuousOn_const.add (continuousOn_id.pow 2)).div_const 2)
        (Set.mapsTo_iff_image_subset.mpr hmap)).mul continuousOn_id) hrel
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun ξ hξ ↦ hasDerivAt_FAsymp hT0 hT1 (hIcc_sub ξ hξ)) hcont_F'.intervalIntegrable
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := ξ₁) (b := ξ₂)
    (f := fun ξ : ℝ ↦ (1 + ξ ^ 2) / 2) (f' := fun ξ : ℝ ↦ ξ)
    (g := fun x : ℝ ↦ (8 / ((1 - x) * Real.sqrt (2 * x - 1))) * Real.log (2 * fFunc x T))
    (fun ξ _ ↦ by simpa using ((hasDerivAt_pow 2 ξ).const_add 1).div_const 2)
    continuousOn_id (hcont_g.mono hmap)
  dsimp only [Function.comp_def] at hsub
  rw [areaWPLogApprox_def]; change FAsymp T ξ₂ - FAsymp T ξ₁ = _
  rw [← hFTC, intervalIntegral.integral_congr hrel, hsub,
    show (1 + ξ₁ ^ 2) / 2 = xMinus T by rw [Real.sq_sqrt (by linarith)]; ring,
    show (1 + ξ₂ ^ 2) / 2 = xPlus T by rw [Real.sq_sqrt (by linarith)]; ring]

end AntiderivativeAndIntegral

/-! ### 4. Large-Perimeter Asymptotic Convergence `A_WP(P) - A_WP^(0)(P) → 0` -/

section LargePerimeterLimit

private lemma TReg_sq_lt_seven_eighths : TReg ^ 2 < 7 / 8 := by
  rw [TReg_sq]
  have h : (2 * Real.sqrt 2) ^ 2 < (23 / 8 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [Real.sqrt_nonneg 2]

private lemma three_fourths_mem_Ioo {T : ℝ} (hT_sq : 7 / 8 < T ^ 2) (hTReg : TReg < T) :
    (3 / 4 : ℝ) ∈ Set.Ioo (xMinus T) (xPlus T) := by
  have hpos_q : 0 < (2 + T ^ 2) * (3 / 4) - 2 * (3 / 4) ^ 2 - 1 := by linarith
  have hid : (2 + T ^ 2) * (3 / 4) - 2 * (3 / 4) ^ 2 - 1 =
      2 * (3 / 4 - xMinus T) * (xPlus T - 3 / 4) := by
    rw [show 2 * (3 / 4 - xMinus T) * (xPlus T - 3 / 4) =
      3 / 2 * (xMinus T + xPlus T) - 2 * (xMinus T * xPlus T) - 9 / 8 by ring,
      xMinus_add_xPlus T, xMinus_mul_xPlus hTReg.le]; ring
  have hxm_lt := xMinus_lt_xPlus hTReg; exact ⟨by nlinarith, by nlinarith⟩

/-- For `P > PReg`, `areaWP P ≤ areaWPLogApprox P`. -/
theorem areaWP_le_areaWPLogApprox {P : ℝ} (hP : PReg < P) :
    areaWP P ≤ areaWPLogApprox P := by
  obtain ⟨hT0, hT1⟩ := tanhPerim_bounds hP
  set T := tanhPerim P
  rw [areaWP_def, areaWPLogApprox_eq_integral hP]
  refine intervalIntegral.integral_mono_on (xMinus_le_xPlus T)
    (intervalIntegrable_areaWPIntegrand hT0.le hT1)
    ((continuousOn_log_two_mul_fFunc_integrand hT0.le hT1).intervalIntegrable_of_Icc
      (xMinus_le_xPlus T)) fun x hx ↦ ?_
  rw [areaWPIntegrand_def]
  have hpref : 0 ≤ 8 / ((1 - x) * Real.sqrt (2 * x - 1)) := div_nonneg (by norm_num)
    (mul_nonneg (by linarith [xPlus_lt_one hT0.le hT1, hx.2]) (Real.sqrt_nonneg _))
  exact mul_le_mul_of_nonneg_left
    (sub_nonneg.mp (zero_le_log_two_mul_sub_arcosh (one_le_fFunc_of_mem_Icc hT0.le hT1 hx))) hpref

private lemma TReg_lt_of_sq {T : ℝ} (hT : 7 / 8 < T ^ 2) (hT0 : 0 < T) : TReg < T := by
  have := lt_trans TReg_sq_lt_seven_eighths hT; nlinarith [TReg_pos]

private lemma diff_integrand_core_bound {T x : ℝ} (hT_sq : 7 / 8 < T ^ 2) (hT0 : 0 < T)
    (hT1 : T < 1) (hx : x ∈ Set.Icc (xMinus T) (xPlus T)) :
    let D := (8 / ((1 - x) * Real.sqrt (2 * x - 1))) *
      (Real.log (2 * fFunc x T) - Real.arcosh (fFunc x T))
    0 ≤ D ∧ D ≤ 8 / ((1 - x) * Real.sqrt (2 * x - 1)) ∧
      D ≤ 64 * (1 - T ^ 2) / (Real.sqrt (2 * x - 1) * (2 * x - 1) * (T ^ 2 - x)) := by
  have hTReg := TReg_lt_of_sq hT_sq hT0
  have hx_half : 1 / 2 < x := lt_of_lt_of_le (half_lt_xMinus hTReg.le hT1) hx.1
  have hx_T2 : x < T ^ 2 := lt_of_le_of_lt hx.2 (xPlus_lt_sq hTReg.le hT1)
  have hx_pos : 0 < x := by linarith
  have hx_lt_one : x < 1 := by nlinarith
  have h2x1 : 0 < 2 * x - 1 := by linarith
  have hs_pos : 0 < Real.sqrt (2 * x - 1) := Real.sqrt_pos.mpr h2x1
  have hf_ge : 1 ≤ fFunc x T := one_le_fFunc_of_mem_Icc hTReg.le hT1 hx
  have hg_one : Real.log (2 * fFunc x T) - Real.arcosh (fFunc x T) ≤ 1 :=
    (log_two_mul_sub_arcosh_le_log_two hf_ge).trans
      (by linarith [Real.log_le_sub_one_of_pos zero_lt_two])
  have hT2x_pos : 0 < T ^ 2 - 2 * x + 1 := by nlinarith
  have hf_sq : fFunc x T ^ 2 =
      ((2 * x - 1) * (T ^ 2 - x)) / ((1 - T ^ 2) * x * (T ^ 2 - 2 * x + 1)) := by
    rw [fFunc_def, mul_pow, mul_pow, div_pow, one_pow, Real.sq_sqrt (by nlinarith),
      Real.sq_sqrt (div_nonneg h2x1.le hx_pos.le),
      Real.sq_sqrt (div_nonneg (by linarith) hT2x_pos.le)]
    field_simp [(by nlinarith : 1 - T ^ 2 ≠ 0), hx_pos.ne', hT2x_pos.ne']
  have hw_pos : 0 ≤ 8 / ((1 - x) * Real.sqrt (2 * x - 1)) :=
    div_nonneg (by norm_num) (mul_nonneg (by linarith) hs_pos.le)
  refine ⟨mul_nonneg hw_pos (zero_le_log_two_mul_sub_arcosh hf_ge),
    by simpa using mul_le_mul_of_nonneg_left hg_one hw_pos, ?_⟩
  have hnum : 32 * (1 - T ^ 2) * x * (T ^ 2 - 2 * x + 1) ≤ 64 * (1 - T ^ 2) * (1 - x) := by
    have h1 : 32 * (1 - T ^ 2) * x ≤ 32 * (1 - T ^ 2) * 1 :=
      mul_le_mul_of_nonneg_left hx_lt_one.le (by nlinarith)
    have h2 : T ^ 2 - 2 * x + 1 ≤ 2 * (1 - x) := by nlinarith
    nlinarith
  have hden_pos : 0 < (1 - x) * Real.sqrt (2 * x - 1) * (2 * x - 1) * (T ^ 2 - x) :=
    mul_pos (mul_pos (mul_pos (by linarith) hs_pos) h2x1) (by linarith)
  calc (8 / ((1 - x) * Real.sqrt (2 * x - 1))) *
        (Real.log (2 * fFunc x T) - Real.arcosh (fFunc x T))
      ≤ (8 / ((1 - x) * Real.sqrt (2 * x - 1))) * (4 / fFunc x T ^ 2) :=
        mul_le_mul_of_nonneg_left (log_two_mul_sub_arcosh_le_four_div_sq hf_ge) hw_pos
    _ = 32 * (1 - T ^ 2) * x * (T ^ 2 - 2 * x + 1) /
        ((1 - x) * Real.sqrt (2 * x - 1) * (2 * x - 1) * (T ^ 2 - x)) := by
        rw [hf_sq]; field_simp [(by linarith : 1 - x ≠ 0), hs_pos.ne', h2x1.ne',
          (by linarith : T ^ 2 - x ≠ 0), (by nlinarith : 1 - T ^ 2 ≠ 0), hx_pos.ne', hT2x_pos.ne']
        ring
    _ ≤ 64 * (1 - T ^ 2) * (1 - x) /
        ((1 - x) * Real.sqrt (2 * x - 1) * (2 * x - 1) * (T ^ 2 - x)) :=
        div_le_div_of_nonneg_right hnum hden_pos.le
    _ = 64 * (1 - T ^ 2) / (Real.sqrt (2 * x - 1) * (2 * x - 1) * (T ^ 2 - x)) := by
        field_simp [(by linarith : 1 - x ≠ 0), hs_pos.ne', h2x1.ne',
          (by linarith : T ^ 2 - x ≠ 0)]

private lemma integral_le_div_sub_of_le {f : ℝ → ℝ} {a b c m : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hm : ∀ x ∈ Set.uIcc a b, 0 < m - x)
    (hle : ∀ x ∈ Set.Icc a b, f x ≤ c / (m - x)) :
    ∫ x in a..b, f x ≤ c * (Real.log (m - a) - Real.log (m - b)) := by
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t ↦ -(c * Real.log (m - t))) (c / (m - x)) x :=
    fun x hx ↦ ((((hasDerivAt_id' x).const_sub m).log
      (hm x hx).ne').const_mul c).fun_neg.congr_deriv (by ring)
  have hc : ContinuousOn (fun x ↦ c / (m - x)) (Set.uIcc a b) := fun x hx ↦
    (continuousAt_const.div (continuousAt_const.sub continuousAt_id)
      (hm x hx).ne').continuousWithinAt
  exact (intervalIntegral.integral_mono_on hab hf hc.intervalIntegrable hle).trans_eq (by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]; ring)

private lemma integral_le_const_div_sqrt {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (ha : 1 / 2 < a)
    (hle : ∀ x ∈ Set.Icc a b, f x ≤ c / Real.sqrt (2 * x - 1)) :
    ∫ x in a..b, f x ≤ c * (Real.sqrt (2 * b - 1) - Real.sqrt (2 * a - 1)) := by
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t ↦ c * Real.sqrt (2 * t - 1))
      (c / Real.sqrt (2 * x - 1)) x := fun x hx ↦ by
    rw [Set.uIcc_of_le hab] at hx; have h2x1 : 0 < 2 * x - 1 := by linarith [hx.1]
    refine ((((hasDerivAt_id' x).const_mul 2).sub_const 1).sqrt h2x1.ne' |>.const_mul
      c).congr_deriv ?_; field_simp [(Real.sqrt_pos.mpr h2x1).ne']
  have hc : ContinuousOn (fun x ↦ c / Real.sqrt (2 * x - 1)) (Set.uIcc a b) := fun x hx ↦ by
    rw [Set.uIcc_of_le hab] at hx
    exact (continuousAt_const.div (Continuous.continuousAt (by fun_prop)).sqrt
      (Real.sqrt_pos.mpr (by linarith [hx.1])).ne').continuousWithinAt
  exact (intervalIntegral.integral_mono_on hab hf hc.intervalIntegrable hle).trans_eq (by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]; ring)

private lemma integral_le_const_div_mul_sqrt {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (ha : 1 / 2 < a)
    (hle : ∀ x ∈ Set.Icc a b, f x ≤ c / ((2 * x - 1) * Real.sqrt (2 * x - 1))) :
    ∫ x in a..b, f x ≤ c * ((Real.sqrt (2 * a - 1))⁻¹ - (Real.sqrt (2 * b - 1))⁻¹) := by
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t ↦ -(c * (Real.sqrt (2 * t - 1))⁻¹))
      (c / ((2 * x - 1) * Real.sqrt (2 * x - 1))) x := fun x hx ↦ by
    rw [Set.uIcc_of_le hab] at hx; have h2x1 : 0 < 2 * x - 1 := by linarith [hx.1]
    have hs_pos : 0 < Real.sqrt (2 * x - 1) := Real.sqrt_pos.mpr h2x1
    refine (((((hasDerivAt_id' x).const_mul 2).sub_const 1).sqrt h2x1.ne').inv hs_pos.ne'
      |>.const_mul c |>.fun_neg).congr_deriv ?_
    field_simp [hs_pos.ne', h2x1.ne']; rw [Real.sq_sqrt h2x1.le]
  have hc : ContinuousOn (fun x ↦ c / ((2 * x - 1) * Real.sqrt (2 * x - 1))) (Set.uIcc a b) :=
    fun x hx ↦ by
      rw [Set.uIcc_of_le hab] at hx; have h2x1 : 0 < 2 * x - 1 := by linarith [hx.1]
      have hlin : ContinuousAt (fun t : ℝ ↦ 2 * t - 1) x := Continuous.continuousAt (by fun_prop)
      exact (continuousAt_const.div (hlin.mul hlin.sqrt)
        (mul_ne_zero h2x1.ne' (Real.sqrt_pos.mpr h2x1).ne')).continuousWithinAt
  exact (intervalIntegral.integral_mono_on hab hf hc.intervalIntegrable hle).trans_eq (by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]; ring)

private lemma areaWPLogApprox_sub_areaWP_left_le {T : ℝ} (hT_sq : 7 / 8 < T ^ 2) (hT0 : 0 < T)
    (hT1 : T < 1)
    (hD_L : IntervalIntegrable (fun x ↦ (8 / ((1 - x) * Real.sqrt (2 * x - 1))) *
      (Real.log (2 * fFunc x T) - Real.arcosh (fFunc x T))) volume (xMinus T) (3 / 4)) :
    (∫ x in xMinus T..(3 / 4), (8 / ((1 - x) * Real.sqrt (2 * x - 1))) *
      (Real.log (2 * fFunc x T) - Real.arcosh (fFunc x T))) ≤
      544 * Real.sqrt (1 - T ^ 2) := by
  set ε := 1 - T ^ 2
  set D : ℝ → ℝ := fun x ↦ (8 / ((1 - x) * Real.sqrt (2 * x - 1))) *
    (Real.log (2 * fFunc x T) - Real.arcosh (fFunc x T))
  have hTReg := TReg_lt_of_sq hT_sq hT0
  have hε_pos : 0 < ε := by dsimp [ε]; nlinarith
  have h34_mem := three_fourths_mem_Ioo hT_sq hTReg
  set c₁ := max (xMinus T) (1 / 2 + ε / 2)
  have hc₁_ge_xm : xMinus T ≤ c₁ := le_max_left _ _
  have hc₁_lt_34 : c₁ < 3 / 4 := max_lt h34_mem.1 (by dsimp [ε]; linarith)
  have hc₁_uIcc : c₁ ∈ Set.uIcc (xMinus T) (3 / 4) :=
    (Set.uIcc_of_le h34_mem.1.le).symm ▸ ⟨hc₁_ge_xm, hc₁_lt_34.le⟩
  have hx_half := half_lt_xMinus hTReg.le hT1
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hD_L.mono_set (Set.uIcc_subset_uIcc_left hc₁_uIcc))
    (hD_L.mono_set (Set.uIcc_subset_uIcc_right hc₁_uIcc))]
  have hL1 : ∫ x in xMinus T..c₁, D x ≤ 32 * Real.sqrt ε := by
    rcases le_total (xMinus T) (1 / 2 + ε / 2) with hle | hgt
    · have hc₁_eq : c₁ = 1 / 2 + ε / 2 := max_eq_right hle
      have hmono := integral_le_const_div_sqrt hc₁_ge_xm
        (hD_L.mono_set (Set.uIcc_subset_uIcc_left hc₁_uIcc)) hx_half fun x hx ↦ by
          have hcore := (diff_integrand_core_bound hT_sq hT0 hT1
            ⟨hx.1, (hx.2.trans hc₁_lt_34.le).trans h34_mem.2.le⟩).2.1
          have hs_pos : 0 < Real.sqrt (2 * x - 1) := Real.sqrt_pos.mpr (by linarith [hx.1])
          exact hcore.trans (by
            rw [show 32 / Real.sqrt (2 * x - 1) = 8 / ((1 / 4) * Real.sqrt (2 * x - 1)) by ring]
            gcongr; linarith [hx.2])
      rw [hc₁_eq, show 2 * (1 / 2 + ε / 2) - 1 = ε by ring] at hmono
      rw [hc₁_eq]; linarith [Real.sqrt_nonneg (2 * xMinus T - 1)]
    · rw [show c₁ = xMinus T from max_eq_left hgt, intervalIntegral.integral_same]; positivity
  have hL2 : ∫ x in c₁..(3 / 4), D x ≤ 512 * Real.sqrt ε := by
    have hmono := integral_le_const_div_mul_sqrt hc₁_lt_34.le
      (hD_L.mono_set (Set.uIcc_subset_uIcc_right hc₁_uIcc)) (hx_half.trans_le hc₁_ge_xm)
      fun x hx ↦ by
        have hcore := (diff_integrand_core_bound hT_sq hT0 hT1
          ⟨hc₁_ge_xm.trans hx.1, hx.2.trans h34_mem.2.le⟩).2.2
        have h2x1 : 0 < 2 * x - 1 := by linarith [hc₁_ge_xm.trans hx.1]
        have hs_pos : 0 < Real.sqrt (2 * x - 1) := Real.sqrt_pos.mpr h2x1
        refine hcore.trans ?_
        rw [show 512 * ε / ((2 * x - 1) * Real.sqrt (2 * x - 1)) =
          64 * ε / (Real.sqrt (2 * x - 1) * (2 * x - 1) * (1 / 8)) by
          field_simp [hs_pos.ne', h2x1.ne']; ring]
        gcongr; linarith [hx.2]
    have hc₁_ge : 1 / 2 + ε / 2 ≤ c₁ := le_max_right _ _
    have hinv_le : (Real.sqrt (2 * c₁ - 1))⁻¹ ≤ (Real.sqrt ε)⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr hε_pos) (Real.sqrt_le_sqrt (by linarith))
    exact hmono.trans ((mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity))
      (by positivity)).trans ((mul_le_mul_of_nonneg_left hinv_le (by positivity)).trans_eq (by
        field_simp [(Real.sqrt_pos.mpr hε_pos).ne']; rw [Real.sq_sqrt hε_pos.le])))
  linarith

private lemma areaWPLogApprox_sub_areaWP_right_le {T : ℝ} (hT_sq : 7 / 8 < T ^ 2) (hT0 : 0 < T)
    (hT1 : T < 1)
    (hD_R : IntervalIntegrable (fun x ↦ (8 / ((1 - x) * Real.sqrt (2 * x - 1))) *
      (Real.log (2 * fFunc x T) - Real.arcosh (fFunc x T))) volume (3 / 4) (xPlus T)) :
    (∫ x in (3 / 4)..xPlus T, (8 / ((1 - x) * Real.sqrt (2 * x - 1))) *
      (Real.log (2 * fFunc x T) - Real.arcosh (fFunc x T))) ≤
      16 * Real.sqrt (1 - T ^ 2) + 512 * (-(1 - T ^ 2) * Real.log (1 - T ^ 2)) := by
  set ε := 1 - T ^ 2
  set D : ℝ → ℝ := fun x ↦ (8 / ((1 - x) * Real.sqrt (2 * x - 1))) *
    (Real.log (2 * fFunc x T) - Real.arcosh (fFunc x T))
  have hTReg := TReg_lt_of_sq hT_sq hT0
  have hε_pos : 0 < ε := by dsimp [ε]; nlinarith
  have h34_mem := three_fourths_mem_Ioo hT_sq hTReg
  have hxp_lt_T2 : xPlus T < T ^ 2 := xPlus_lt_sq hTReg.le hT1
  have hsε_lt : Real.sqrt ε < 1 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; dsimp [ε]; linarith
  set c₂ := min (xPlus T) (T ^ 2 - ε * Real.sqrt ε)
  have hc₂_gt_34 : 3 / 4 < c₂ := lt_min h34_mem.2 (by dsimp [ε]; nlinarith)
  have hc₂_le_xp : c₂ ≤ xPlus T := min_le_left _ _
  have hc₂_uIcc : c₂ ∈ Set.uIcc (3 / 4) (xPlus T) :=
    (Set.uIcc_of_le h34_mem.2.le).symm ▸ ⟨hc₂_gt_34.le, hc₂_le_xp⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hD_R.mono_set (Set.uIcc_subset_uIcc_left hc₂_uIcc))
    (hD_R.mono_set (Set.uIcc_subset_uIcc_right hc₂_uIcc))]
  have hR1 : ∫ x in (3 / 4)..c₂, D x ≤ 512 * (-(ε * Real.log ε)) := by
    have hT2_ge : ∀ x ∈ Set.uIcc (3 / 4) c₂, 0 < T ^ 2 - x := fun x hx ↦ by
      rw [Set.uIcc_of_le hc₂_gt_34.le] at hx
      have : 0 < ε * Real.sqrt ε := mul_pos hε_pos (Real.sqrt_pos.mpr hε_pos)
      linarith [hx.2, min_le_right (xPlus T) (T ^ 2 - ε * Real.sqrt ε)]
    have hmono := integral_le_div_sub_of_le hc₂_gt_34.le
      (hD_R.mono_set (Set.uIcc_subset_uIcc_left hc₂_uIcc)) hT2_ge fun x hx ↦ by
        have hcore := (diff_integrand_core_bound hT_sq hT0 hT1
          ⟨h34_mem.1.le.trans hx.1, hx.2.trans hc₂_le_xp⟩).2.2
        have h2x1 : 1 / 2 ≤ 2 * x - 1 := by linarith [hx.1]
        have hs_ge : 1 / 2 ≤ Real.sqrt (2 * x - 1) := Real.le_sqrt_of_sq_le (by linarith [hx.1])
        have hTx := hT2_ge x (by rw [Set.uIcc_of_le hc₂_gt_34.le]; exact hx)
        refine hcore.trans ?_
        rw [show 256 * ε / (T ^ 2 - x) = 64 * ε / ((1 / 2) * (1 / 2) * (T ^ 2 - x)) by
          field_simp [hTx.ne']; ring]
        gcongr
    have h34_log : Real.log (T ^ 2 - 3 / 4) ≤ 0 := Real.log_nonpos (by linarith) (by nlinarith)
    have hε_sq : ε ^ 2 ≤ T ^ 2 - c₂ := by
      have : ε ≤ Real.sqrt ε := Real.le_sqrt_of_sq_le (by dsimp [ε]; nlinarith)
      nlinarith [min_le_right (xPlus T) (T ^ 2 - ε * Real.sqrt ε)]
    have hlog_c₂ : 2 * Real.log ε ≤ Real.log (T ^ 2 - c₂) := by
      simpa [Real.log_pow] using Real.log_le_log (sq_pos_of_pos hε_pos) hε_sq
    nlinarith
  have hR2 : ∫ x in c₂..xPlus T, D x ≤ 16 * Real.sqrt ε := by
    rcases le_total (xPlus T) (T ^ 2 - ε * Real.sqrt ε) with hle | hgt
    · rw [show c₂ = xPlus T from min_eq_left hle, intervalIntegral.integral_same]; positivity
    · have hc₂_eq : c₂ = T ^ 2 - ε * Real.sqrt ε := min_eq_right hgt
      have h1mx_pos : ∀ x ∈ Set.uIcc c₂ (xPlus T), 0 < 1 - x := fun x hx ↦ by
        rw [Set.uIcc_of_le hc₂_le_xp] at hx; nlinarith [lt_of_le_of_lt hx.2 hxp_lt_T2]
      have hmono := integral_le_div_sub_of_le hc₂_le_xp
        (hD_R.mono_set (Set.uIcc_subset_uIcc_right hc₂_uIcc)) h1mx_pos fun x hx ↦ by
          have hcore := (diff_integrand_core_bound hT_sq hT0 hT1
            ⟨h34_mem.1.le.trans (hc₂_gt_34.le.trans hx.1), hx.2⟩).2.1
          have hs_ge : 1 / 2 ≤ Real.sqrt (2 * x - 1) :=
            Real.le_sqrt_of_sq_le (by linarith [hc₂_gt_34, hx.1])
          have h1mx := h1mx_pos x (by rw [Set.uIcc_of_le hc₂_le_xp]; exact hx)
          refine hcore.trans ?_
          rw [show 16 / (1 - x) = 8 / ((1 - x) * (1 / 2)) by field_simp [h1mx.ne']; ring]
          gcongr
      have hlog_xp : Real.log ε ≤ Real.log (1 - xPlus T) :=
        Real.log_le_log hε_pos (by dsimp [ε]; linarith)
      have hlog_sub : Real.log (1 - c₂) - Real.log (1 - xPlus T) ≤ Real.sqrt ε := by
        rw [hc₂_eq, show 1 - (T ^ 2 - ε * Real.sqrt ε) = ε * (1 + Real.sqrt ε) by dsimp [ε]; ring,
          Real.log_mul hε_pos.ne' (by positivity)]
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Real.sqrt ε)]
      linarith
  linarith

private lemma areaWPLogApprox_sub_areaWP_le {P : ℝ} (hP : PReg < P)
    (hT_sq : 7 / 8 < tanhPerim P ^ 2) :
    areaWPLogApprox P - areaWP P ≤
      560 * Real.sqrt (1 - tanhPerim P ^ 2) +
        512 * (-(1 - tanhPerim P ^ 2) * Real.log (1 - tanhPerim P ^ 2)) := by
  obtain ⟨hTReg, hT1⟩ := tanhPerim_bounds hP
  set T := tanhPerim P
  have hT_pos : 0 < T := lt_trans TReg_pos hTReg
  have h34_mem := three_fourths_mem_Ioo hT_sq hTReg
  let D : ℝ → ℝ := fun x ↦ (8 / ((1 - x) * Real.sqrt (2 * x - 1))) *
    (Real.log (2 * fFunc x T) - Real.arcosh (fFunc x T))
  have hint_log := (continuousOn_log_two_mul_fFunc_integrand hTReg.le
    hT1).intervalIntegrable_of_Icc (μ := volume) (xMinus_le_xPlus T)
  have hint_wp := intervalIntegrable_areaWPIntegrand hTReg.le hT1
  have hD_eq : D = fun x ↦ (8 / ((1 - x) * Real.sqrt (2 * x - 1))) * Real.log (2 * fFunc x T) -
      areaWPIntegrand x T := funext fun x ↦ by rw [areaWPIntegrand_def]; ring
  have hD_int : IntervalIntegrable D volume (xMinus T) (xPlus T) :=
    hD_eq ▸ (hint_log.sub hint_wp)
  have h34_uIcc : (3 / 4 : ℝ) ∈ Set.uIcc (xMinus T) (xPlus T) := by
    rw [Set.uIcc_of_le (xMinus_le_xPlus T)]; exact ⟨h34_mem.1.le, h34_mem.2.le⟩
  have hD_L := hD_int.mono_set (Set.uIcc_subset_uIcc_left h34_uIcc)
  have hD_R := hD_int.mono_set (Set.uIcc_subset_uIcc_right h34_uIcc)
  rw [areaWPLogApprox_eq_integral hP, areaWP_def,
    ← intervalIntegral.integral_sub hint_log hint_wp, ← hD_eq,
    ← intervalIntegral.integral_add_adjacent_intervals hD_L hD_R]
  linarith [areaWPLogApprox_sub_areaWP_left_le hT_sq hT_pos hT1 hD_L,
    areaWPLogApprox_sub_areaWP_right_le hT_sq hT_pos hT1 hD_R]

/-- Large-perimeter asymptotic convergence (`RieSurfKin.tex`, §3.2 & Fig. 2):
`areaWP P - areaWPLogApprox P → 0` as `P → +∞`. -/
theorem tendsto_areaWP_sub_areaWPLogApprox :
    Tendsto (fun P ↦ areaWP P - areaWPLogApprox P) atTop (𝓝 0) := by
  have htanh : Tendsto tanhPerim atTop (𝓝 1) := by
    rw [show tanhPerim = fun P ↦ Real.tanh (P / 16) from funext tanhPerim_def]
    exact Real.tendsto_tanh_atTop.comp (tendsto_id.atTop_div_const (by norm_num))
  have hε : Tendsto (fun P ↦ 1 - tanhPerim P ^ 2) atTop (𝓝 0) := by
    simpa only [one_pow, sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub (htanh.pow 2)
  have hbound_lim : Tendsto (fun P ↦
      560 * Real.sqrt (1 - tanhPerim P ^ 2) +
        512 * (-(1 - tanhPerim P ^ 2) * Real.log (1 - tanhPerim P ^ 2))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero, mul_zero, zero_mul, neg_zero, neg_mul,
        add_zero] using
      ((((Real.continuous_sqrt.tendsto 0).comp hε).const_mul 560).add
        (((Real.continuous_mul_log.tendsto 0).comp hε).neg.const_mul 512))
  have hev_P : ∀ᶠ P : ℝ in atTop, PReg < P := eventually_gt_atTop PReg
  have hev_T2 : ∀ᶠ P : ℝ in atTop, 7 / 8 < tanhPerim P ^ 2 :=
    (htanh.pow 2).eventually (lt_mem_nhds (by norm_num : (7 / 8 : ℝ) < 1 ^ 2))
  have hdiff_lim : Tendsto (fun P ↦ areaWPLogApprox P - areaWP P) atTop (𝓝 0) :=
    squeeze_zero' (hev_P.mono fun P hP ↦ sub_nonneg.mpr (areaWP_le_areaWPLogApprox hP))
      ((hev_P.and hev_T2).mono fun P ⟨hP, hT2⟩ ↦ areaWPLogApprox_sub_areaWP_le hP hT2)
      hbound_lim
  simpa only [neg_sub, neg_zero] using hdiff_lim.neg

end LargePerimeterLimit

end Papers.arxiv_1608_05340
