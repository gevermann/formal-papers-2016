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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_1608_05340.CanonicalVariables
public import Papers.arxiv_1608_05340.Defs
public import Papers.arxiv_1608_05340.IsoperimetricOrbits

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# `ℤ₂` Duality for `QVar`, Uniform Orbit Estimates, and Action--Angle Asymptotics

Formalization of the algebraic orbit factorizations, `T → 1⁻` boundary limits, uniform
`QVarTrig` derivative bounds, tangent-to-`QVar` estimates, exact `ℤ₂` duality identity for `QVar`
and `anglePhi`, continuity of `areaWP` and `actionJ` on `[P_reg, ∞)`, and linear/quadratic
asymptotic growth of `Q_+(tanh(P/16))`, `J(P)`, and `A_WP(P)` for Nazarenko & Kulinich
(`arXiv:1608.05340`), under standard Lean axioms.

## Main declarations

* Algebraic factorizations & `T → 1⁻` limits: `two_mul_one_sub_xPlus_mul_one_sub_xMinus`,
  `two_mul_sq_sub_xPlus_mul_sq_sub_xMinus`, `one_sub_sq_sq_lt_sq_sub_xPlus`,
  `tendsto_xMinus_nhdsWithin_one`, `tendsto_xPlus_nhdsWithin_one`,
  `tendsto_aMinus_nhdsWithin_one`, `tendsto_aPlus_nhdsWithin_one`,
  `TReg_sq_lt_eleven_div_twelve`, `xPlus_sub_xMinus_gt_one_third`,
  `sq_sub_xMinus_gt_one_fourth`, `sq_sub_xPlus_lt_two_mul_sq`.
* Uniform `QVarTrig` derivative & tangent bounds: `deriv_QVarTrig_gt_sqrt`,
  `deriv_QVarTrig_gt_tight`, `deriv_QVarTrig_lt_sqrt`, `two_fifths_lt_deriv_QVarTrig`,
  `one_fourth_lt_deriv_QVarTrig`, `abs_tan_le_four_mul_QVar`,
  `abs_tan_le_four_mul_QPlus_sub_QVar`.
* Exact `ℤ₂` duality complement identity: `dualX`, `dualX_eq`, `dualX_xMinus`, `dualX_xPlus`,
  `hasDerivAt_QVar_dualX_add`, `continuousOn_QVar`, `QVar_dualX_add_QVar`,
  `bParam_sq_eq_dualX`, `QVar_dual_add_QVar`, `anglePhi_dual`.
* Continuity on `[P_reg, ∞)` & asymptotic growth: `continuousOn_areaWP_Ici`,
  `continuousOn_actionJ_Ici`, `QPlus_tanhPerim_le`, `le_QPlus_tanhPerim`,
  `exists_linear_bounds_QPlus_tanhPerim`, `tendsto_QPlus_tanhPerim_atTop`,
  `exists_quadratic_le_actionJ`, `exists_actionJ_le_quadratic`, `tendsto_actionJ_atTop`,
  `tendsto_areaWP_atTop`, `tendsto_QPlus_div_actionJ_atTop`.

## Source correspondence

* `RieSurfKin.tex:291-300` (eq. (14)): `ℤ₂` pants-decomposition duality `a ↔ b`, `α̃ ↔ -α̃`.
* `RieSurfKin.tex:330-338, 381-394` (eqs. (17), (20)–(21)): orbit
  endpoints, `T → 1⁻` boundary behavior, and Weil--Petersson area `A_WP(P)`.
* `RieSurfKin.tex:396-462` (eqs. (22)–(23), (25)–(26), (28)): `Q(x, T)`,
  `dA_WP/dP = 2 Q_+(T)`, action--angle variables `(J, Φ)`, and large-perimeter growth.

## Formalization notes

None in the results proved here.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology

namespace Papers.arxiv_1608_05340

/-! ### 1. Algebraic Factorizations, `T → 1⁻` Limits, and Near-Boundary Estimates -/

section AlgebraicAndBoundary

private lemma sqrt_two_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private lemma xMinus_add_xPlus_half {T : ℝ} (hT : TReg ≤ T) :
    xMinus T + xPlus T = (2 + T ^ 2) / 2 ∧ xMinus T * xPlus T = 1 / 2 :=
  ⟨xMinus_add_xPlus T, xMinus_mul_xPlus hT⟩

/-- Algebraic factorization `2 (1 - x_+(T)) (1 - x_-(T)) = 1 - T²` for `T ≥ T_reg`. -/
theorem two_mul_one_sub_xPlus_mul_one_sub_xMinus (T : ℝ) (hT : TReg ≤ T) :
    2 * (1 - xPlus T) * (1 - xMinus T) = 1 - T ^ 2 := by
  obtain ⟨ha, hm⟩ := xMinus_add_xPlus_half hT
  linear_combination -2 * ha + 2 * hm

/-- Algebraic factorization `2 (T² - x_+(T)) (T² - x_-(T)) = (1 - T²)²` for `T ≥ T_reg`. -/
theorem two_mul_sq_sub_xPlus_mul_sq_sub_xMinus (T : ℝ) (hT : TReg ≤ T) :
    2 * (T ^ 2 - xPlus T) * (T ^ 2 - xMinus T) = (1 - T ^ 2) ^ 2 := by
  obtain ⟨ha, hm⟩ := xMinus_add_xPlus_half hT
  linear_combination -2 * T ^ 2 * ha + 2 * hm

/-- Lower bound `(1 - T²)² < T² - x_+(T)` for `T_reg ≤ T < 1`. -/
theorem one_sub_sq_sq_lt_sq_sub_xPlus {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) :
    (1 - T ^ 2) ^ 2 < T ^ 2 - xPlus T := by
  have hT_pos := lt_of_lt_of_le TReg_pos hT0
  have hT2_lt : T ^ 2 < 1 := by nlinarith
  have hx_half := half_lt_xMinus hT0 hT1
  have hTx := sub_pos.mpr (xPlus_lt_sq hT0 hT1)
  have hlt1 : 2 * (T ^ 2 - xMinus T) < 1 := by linarith
  rw [← two_mul_sq_sub_xPlus_mul_sq_sub_xMinus T hT0]
  nlinarith

private lemma continuous_xMinus : Continuous xMinus := by
  rw [show xMinus = fun T ↦ ((2 + T ^ 2) - Real.sqrt ((2 + T ^ 2) ^ 2 - 8)) / 4 from
    funext xMinus_def]
  fun_prop

private lemma continuous_xPlus : Continuous xPlus := by
  rw [show xPlus = fun T ↦ ((2 + T ^ 2) + Real.sqrt ((2 + T ^ 2) ^ 2 - 8)) / 4 from
    funext xPlus_def]
  fun_prop

private lemma xMinus_one : xMinus 1 = 1 / 2 := by
  rw [xMinus_def]
  norm_num

private lemma xPlus_one : xPlus 1 = 1 := by
  rw [xPlus_def]
  norm_num

private lemma aMinus_one : aMinus 1 = (Real.sqrt 2)⁻¹ := by
  rw [aMinus_def]
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  rw [show (2 : ℝ) + 1 ^ 2 - Real.sqrt ((2 + 1 ^ 2) ^ 2 - 8) = 2 by norm_num]
  field_simp [hs]
  linarith [sqrt_two_sq]

private lemma aPlus_one : aPlus 1 = 1 := by
  rw [aPlus_def]
  norm_num
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Limit `x_-(T) → 1 / 2` as `T → 1⁻`. -/
theorem tendsto_xMinus_nhdsWithin_one : Tendsto xMinus (𝓝[<] 1) (𝓝 (1 / 2)) := by
  conv_rhs => rw [← xMinus_one]
  exact continuous_xMinus.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- Limit `x_+(T) → 1` as `T → 1⁻`. -/
theorem tendsto_xPlus_nhdsWithin_one : Tendsto xPlus (𝓝[<] 1) (𝓝 1) := by
  conv_rhs => rw [← xPlus_one]
  exact continuous_xPlus.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- Limit `a_-(T) → 1 / √2` as `T → 1⁻`. -/
theorem tendsto_aMinus_nhdsWithin_one : Tendsto aMinus (𝓝[<] 1) (𝓝 ((Real.sqrt 2)⁻¹)) := by
  conv_rhs => rw [← aMinus_one]
  have hc : Continuous aMinus := by
    rw [show aMinus = fun T ↦ (1 / 2) * Real.sqrt (2 + T ^ 2 - Real.sqrt ((2 + T ^ 2) ^ 2 - 8))
      from funext aMinus_def]
    fun_prop
  exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- Limit `a_+(T) → 1` as `T → 1⁻`. -/
theorem tendsto_aPlus_nhdsWithin_one : Tendsto aPlus (𝓝[<] 1) (𝓝 1) := by
  conv_rhs => rw [← aPlus_one]
  have hc : Continuous aPlus := by
    rw [show aPlus = fun T ↦ (1 / 2) * Real.sqrt (2 + T ^ 2 + Real.sqrt ((2 + T ^ 2) ^ 2 - 8))
      from funext aPlus_def]
    fun_prop
  exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- Regular octagon bound `T_reg² < 11 / 12`. -/
theorem TReg_sq_lt_eleven_div_twelve : TReg ^ 2 < 11 / 12 := by
  rw [TReg_sq]
  have hsq : (2 * Real.sqrt 2) ^ 2 < (35 / 12 : ℝ) ^ 2 := by
    rw [mul_pow, sqrt_two_sq]; norm_num
  have hlt : 2 * Real.sqrt 2 < 35 / 12 := by nlinarith [Real.sqrt_nonneg 2]
  linarith

private lemma TReg_lt_of_eleven_div_twelve_le_sq {T : ℝ} (hT_pos : 0 < T)
    (hT : 11 / 12 ≤ T ^ 2) : TReg < T := by
  have hsq : TReg ^ 2 < T ^ 2 := lt_of_lt_of_le TReg_sq_lt_eleven_div_twelve hT
  nlinarith [TReg_pos]

/-- Near-boundary separation `1 / 3 < x_+(T) - x_-(T)` when `0 < T` and `11 / 12 ≤ T²`. -/
theorem xPlus_sub_xMinus_gt_one_third {T : ℝ} (hT_pos : 0 < T) (hT : 11 / 12 ≤ T ^ 2) :
    1 / 3 < xPlus T - xMinus T := by
  have hT_gt := TReg_lt_of_eleven_div_twelve_le_sq hT_pos hT
  have hd_pos : 0 < (2 + T ^ 2) ^ 2 - 8 := sub_pos.mpr (eight_lt_two_add_sq_sq hT_gt)
  have hd_gt : (2 / 3 : ℝ) ^ 2 < (2 + T ^ 2) ^ 2 - 8 := by nlinarith
  have hsqrt : (2 / 3 : ℝ) < Real.sqrt ((2 + T ^ 2) ^ 2 - 8) := by
    nlinarith [Real.sqrt_nonneg ((2 + T ^ 2) ^ 2 - 8), Real.sq_sqrt hd_pos.le]
  rw [xPlus_def, xMinus_def]
  linarith

/-- Near-boundary separation `1 / 4 < T² - x_-(T)` when `0 < T` and `11 / 12 ≤ T²`. -/
theorem sq_sub_xMinus_gt_one_fourth {T : ℝ} (hT_pos : 0 < T) (hT : 11 / 12 ≤ T ^ 2) :
    1 / 4 < T ^ 2 - xMinus T := by
  have hsub := xPlus_sub_xMinus_gt_one_third hT_pos hT
  have hadd := xMinus_add_xPlus T
  linarith

/-- Near-boundary bound `T² - x_+(T) < 2 (1 - T²)²` when `0 < T < 1` and `11 / 12 ≤ T²`. -/
theorem sq_sub_xPlus_lt_two_mul_sq {T : ℝ} (hT_pos : 0 < T) (hT : 11 / 12 ≤ T ^ 2)
    (hT1 : T < 1) : T ^ 2 - xPlus T < 2 * (1 - T ^ 2) ^ 2 := by
  have hT_gt := TReg_lt_of_eleven_div_twelve_le_sq hT_pos hT
  have hTxm := sq_sub_xMinus_gt_one_fourth hT_pos hT
  have hTxp := sub_pos.mpr (xPlus_lt_sq hT_gt.le hT1)
  have hfac := two_mul_sq_sub_xPlus_mul_sq_sub_xMinus T hT_gt.le
  nlinarith

end AlgebraicAndBoundary

/-! ### 2. Uniform `QVarTrig` Derivative Bounds and Tangent-to-`QVar` Inequalities -/

section DerivativeAndTangentBounds

private lemma deriv_QVarTrig_eq {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) (θ : ℝ) :
    deriv (fun t ↦ QVarTrig t T) θ =
      (Real.sqrt 2 / 4) * ((T ^ 2 - orbitXTrig θ T) ^ 2 + (1 - orbitXTrig θ T) ^ 2) /
        (Real.sqrt (T ^ 2 - orbitXTrig θ T) * (1 - orbitXTrig θ T) *
          (T ^ 2 - 2 * orbitXTrig θ T + 1)) :=
  (hasDerivAt_QVarTrig hT0 hT1 θ).deriv

private lemma orbit_uv_bounds {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) (θ : ℝ) :
    let u := T ^ 2 - orbitXTrig θ T
    let v := 1 - orbitXTrig θ T
    0 < u ∧ u < v ∧ v < 1 / 2 ∧ T ^ 2 - 2 * orbitXTrig θ T + 1 = u + v := by
  have hx := orbitXTrig_mem_Icc (T := T) θ
  have hT_pos := lt_of_lt_of_le TReg_pos hT0
  have hT2_lt : T ^ 2 < 1 := by nlinarith
  have h1 : 1 / 2 < orbitXTrig θ T := lt_of_lt_of_le (half_lt_xMinus hT0 hT1) hx.1
  have h2 : orbitXTrig θ T < T ^ 2 := lt_of_le_of_lt hx.2 (xPlus_lt_sq hT0 hT1)
  exact ⟨by linarith, by linarith, by linarith, by ring⟩

/-- Tight lower bound `(√2 / 5) / √(T² - x(θ, T)) < ∂_θ QVarTrig θ T`. -/
theorem deriv_QVarTrig_gt_tight {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) (θ : ℝ) :
    (Real.sqrt 2 / 5) / Real.sqrt (T ^ 2 - orbitXTrig θ T) < deriv (fun t ↦ QVarTrig t T) θ := by
  rw [deriv_QVarTrig_eq hT0 hT1 θ]
  set u := T ^ 2 - orbitXTrig θ T
  set v := 1 - orbitXTrig θ T
  obtain ⟨hu, huv, _, huv_eq⟩ := orbit_uv_bounds hT0 hT1 θ
  rw [huv_eq]
  have hv_pos : 0 < v := lt_trans hu huv
  have hs_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hden_pos : 0 < Real.sqrt u * v * (u + v) := by positivity
  rw [div_lt_div_iff₀ hs_pos hden_pos]
  have halg : 5 * (u ^ 2 + v ^ 2) - 4 * v * (u + v) = (2 * u - v) ^ 2 + u ^ 2 := by ring
  have hpos : 4 * v * (u + v) < 5 * (u ^ 2 + v ^ 2) := by
    nlinarith [sq_nonneg (2 * u - v), sq_pos_of_pos hu]
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : (Real.sqrt 2 / 5) * (Real.sqrt u * v * (u + v)) =
      (Real.sqrt 2 * Real.sqrt u / 20) * (4 * v * (u + v)) := by ring
  have h2 : (Real.sqrt 2 / 4) * (u ^ 2 + v ^ 2) * Real.sqrt u =
      (Real.sqrt 2 * Real.sqrt u / 20) * (5 * (u ^ 2 + v ^ 2)) := by ring
  rw [h1, h2]
  exact mul_lt_mul_of_pos_left hpos (by positivity)

/-- Lower bound `(√2 / 8) / √(T² - x(θ, T)) < ∂_θ QVarTrig θ T`. -/
theorem deriv_QVarTrig_gt_sqrt {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) (θ : ℝ) :
    (Real.sqrt 2 / 8) / Real.sqrt (T ^ 2 - orbitXTrig θ T) < deriv (fun t ↦ QVarTrig t T) θ := by
  have h := deriv_QVarTrig_gt_tight hT0 hT1 θ
  have hu : 0 < T ^ 2 - orbitXTrig θ T := (orbit_uv_bounds hT0 hT1 θ).1
  have hs_pos : 0 < Real.sqrt (T ^ 2 - orbitXTrig θ T) := Real.sqrt_pos.mpr hu
  have hcmp : (Real.sqrt 2 / 8) / Real.sqrt (T ^ 2 - orbitXTrig θ T) <
      (Real.sqrt 2 / 5) / Real.sqrt (T ^ 2 - orbitXTrig θ T) := by
    have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    exact div_lt_div_of_pos_right (by linarith) hs_pos
  exact hcmp.trans h

/-- Upper bound `∂_θ QVarTrig θ T < (√2 / 2) / √(T² - x(θ, T))`. -/
theorem deriv_QVarTrig_lt_sqrt {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) (θ : ℝ) :
    deriv (fun t ↦ QVarTrig t T) θ < (Real.sqrt 2 / 2) / Real.sqrt (T ^ 2 - orbitXTrig θ T) := by
  rw [deriv_QVarTrig_eq hT0 hT1 θ]
  set u := T ^ 2 - orbitXTrig θ T
  set v := 1 - orbitXTrig θ T
  obtain ⟨hu, huv, _, huv_eq⟩ := orbit_uv_bounds hT0 hT1 θ
  rw [huv_eq]
  have hv_pos : 0 < v := lt_trans hu huv
  have hs_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hden_pos : 0 < Real.sqrt u * v * (u + v) := by positivity
  rw [div_lt_div_iff₀ hden_pos hs_pos]
  have halg : 2 * v * (u + v) - (u ^ 2 + v ^ 2) = (v - u) * (v + u) + 2 * u * v := by ring
  have hpos : u ^ 2 + v ^ 2 < 2 * v * (u + v) := by nlinarith
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : (Real.sqrt 2 / 4) * (u ^ 2 + v ^ 2) * Real.sqrt u =
      (Real.sqrt 2 * Real.sqrt u / 4) * (u ^ 2 + v ^ 2) := by ring
  have h2 : (Real.sqrt 2 / 2) * (Real.sqrt u * v * (u + v)) =
      (Real.sqrt 2 * Real.sqrt u / 4) * (2 * v * (u + v)) := by ring
  rw [h1, h2]
  exact mul_lt_mul_of_pos_left hpos (by positivity)

/-- Uniform lower bound `2 / 5 < ∂_θ QVarTrig θ T` for `T_reg ≤ T < 1`. -/
theorem two_fifths_lt_deriv_QVarTrig {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) (θ : ℝ) :
    2 / 5 < deriv (fun t ↦ QVarTrig t T) θ := by
  obtain ⟨hu, huv, hv, _⟩ := orbit_uv_bounds hT0 hT1 θ
  have hs_pos : 0 < Real.sqrt (T ^ 2 - orbitXTrig θ T) := Real.sqrt_pos.mpr hu
  have hs_lt : Real.sqrt (T ^ 2 - orbitXTrig θ T) < (Real.sqrt 2)⁻¹ := by
    have hsq : Real.sqrt (T ^ 2 - orbitXTrig θ T) ^ 2 < ((Real.sqrt 2)⁻¹) ^ 2 := by
      rw [Real.sq_sqrt hu.le, inv_pow, sqrt_two_sq]; linarith
    nlinarith [inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
  have h25 : 2 / 5 < (Real.sqrt 2 / 5) / Real.sqrt (T ^ 2 - orbitXTrig θ T) := by
    rw [lt_div_iff₀ hs_pos]
    have hmul : 2 / 5 * Real.sqrt (T ^ 2 - orbitXTrig θ T) < 2 / 5 * (Real.sqrt 2)⁻¹ := by
      nlinarith
    have heq : 2 / 5 * (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 5 := by
      have hs : Real.sqrt 2 ≠ 0 := by positivity
      field_simp [hs]; linarith [sqrt_two_sq]
    linarith
  exact h25.trans (deriv_QVarTrig_gt_tight hT0 hT1 θ)

/-- Uniform lower bound `1 / 4 < ∂_θ QVarTrig θ T` for `T_reg ≤ T < 1`. -/
theorem one_fourth_lt_deriv_QVarTrig {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) (θ : ℝ) :
    1 / 4 < deriv (fun t ↦ QVarTrig t T) θ :=
  lt_trans (by norm_num) (two_fifths_lt_deriv_QVarTrig hT0 hT1 θ)

private lemma continuous_deriv_QVarTrig {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) :
    Continuous (deriv (fun t ↦ QVarTrig t T)) := by
  rw [show deriv (fun t ↦ QVarTrig t T) = fun θ ↦
      (Real.sqrt 2 / 4) * ((T ^ 2 - orbitXTrig θ T) ^ 2 + (1 - orbitXTrig θ T) ^ 2) /
        (Real.sqrt (T ^ 2 - orbitXTrig θ T) * (1 - orbitXTrig θ T) *
          (T ^ 2 - 2 * orbitXTrig θ T + 1)) from funext (deriv_QVarTrig_eq hT0 hT1)]
  have hc : Continuous (fun θ ↦ orbitXTrig θ T) := by simp_rw [orbitXTrig_def]; fun_prop
  refine continuous_iff_continuousAt.mpr fun θ ↦ ?_
  obtain ⟨hu, huv, _, huv_eq⟩ := orbit_uv_bounds hT0 hT1 θ
  have h1x : 0 < 1 - orbitXTrig θ T := lt_trans hu huv
  have hT2x : 0 < T ^ 2 - 2 * orbitXTrig θ T + 1 := by linarith
  fun_prop (disch := positivity)

private lemma QVarTrig_eq_integral {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) {a b : ℝ} :
    QVarTrig b T - QVarTrig a T = ∫ t in a..b, deriv (fun s ↦ QVarTrig s T) t :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ (hasDerivAt_QVarTrig hT0 hT1 t).congr_deriv (deriv_QVarTrig_eq hT0 hT1 t).symm)
    ((continuous_deriv_QVarTrig hT0 hT1).intervalIntegrable a b)).symm

private lemma abs_tan_αt_lt_one (p : AdmissibleParam) : |Real.tan p.αt| < 1 := by
  have h1 : Real.tan p.αt < 1 := by
    rw [← Real.tan_pi_div_four]
    exact Real.strictMonoOn_tan
      ⟨by linarith [p.αt_gt, Real.pi_pos], by linarith [p.αt_lt, Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ p.αt_lt
  have h2 : -1 < Real.tan p.αt := by
    rw [← Real.tan_pi_div_four, ← Real.tan_neg]
    exact Real.strictMonoOn_tan
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [p.αt_gt, Real.pi_pos], by linarith [p.αt_lt, Real.pi_pos]⟩ p.αt_gt
  exact abs_lt.mpr ⟨h2, h1⟩

private lemma ellipticAmp_mem_Icc_and_orbitXTrig {T x : ℝ} (hT0 : TReg < T)
    (hx : x ∈ Set.Icc (xMinus T) (xPlus T)) :
    ellipticAmp x T ∈ Set.Icc 0 (Real.pi / 2) ∧ orbitXTrig (ellipticAmp x T) T = x := by
  have hd := sub_pos.mpr (xMinus_lt_xPlus hT0)
  have hu0 : 0 ≤ (x - xMinus T) / (xPlus T - xMinus T) := div_nonneg (sub_nonneg.mpr hx.1) hd.le
  have hu1 : (x - xMinus T) / (xPlus T - xMinus T) ≤ 1 := (div_le_one hd).mpr (by linarith [hx.2])
  have hs0 : 0 ≤ Real.sqrt ((x - xMinus T) / (xPlus T - xMinus T)) := Real.sqrt_nonneg _
  have hs1 : Real.sqrt ((x - xMinus T) / (xPlus T - xMinus T)) ≤ 1 := Real.sqrt_le_one.mpr hu1
  have hθ : ellipticAmp x T ∈ Set.Icc 0 (Real.pi / 2) := by
    rw [ellipticAmp_def]
    exact ⟨Real.arcsin_nonneg.mpr hs0, Real.arcsin_le_pi_div_two _⟩
  refine ⟨hθ, ?_⟩
  rw [orbitXTrig_def, ellipticAmp_def, Real.sin_arcsin (by linarith) hs1, Real.sq_sqrt hu0]
  field_simp [hd.ne']; ring

private lemma abs_tan_αt_le_sin_cos (p : AdmissibleParam)
    (hT0 : TReg < tanhPerim (perimVal p.a p.α)) :
    let T := tanhPerim (perimVal p.a p.α); let θ := ellipticAmp (p.a ^ 2) T
    |Real.tan p.αt| ≤
      (Real.sqrt 2 / 2) * Real.sin θ * Real.cos θ / Real.sqrt (T ^ 2 - p.a ^ 2) := by
  set T := tanhPerim (perimVal p.a p.α)
  set θ := ellipticAmp (p.a ^ 2) T
  have hT1 := tanhPerim_lt_one p
  have hT_pos := lt_trans TReg_pos hT0
  obtain ⟨hθ, hx_eq⟩ := ellipticAmp_mem_Icc_and_orbitXTrig hT0 (a_sq_mem_Icc_xMinus_xPlus p)
  have hTx := sub_pos.mpr (a_sq_lt_tanhPerim_sq p)
  have hd_pos := sub_pos.mpr (xMinus_lt_xPlus hT0)
  have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hcos_nn := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hpoly : (2 + T ^ 2) * p.a ^ 2 - 2 * (p.a ^ 2) ^ 2 - 1 =
      2 * (p.a ^ 2 - xMinus T) * (xPlus T - p.a ^ 2) := by
    have ha := xMinus_add_xPlus T; have hm := xMinus_mul_xPlus hT0.le
    linear_combination -2 * p.a ^ 2 * ha + 2 * hm
  have htrig : p.a ^ 2 - xMinus T = (xPlus T - xMinus T) * Real.sin θ ^ 2 := by
    dsimp only [θ]
    conv_lhs => rw [← hx_eq, orbitXTrig_def]
    ring
  have htrig2 : xPlus T - p.a ^ 2 = (xPlus T - xMinus T) * Real.cos θ ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq (ellipticAmp (p.a ^ 2) T)
    dsimp only [θ]
    conv_lhs => rw [← hx_eq, orbitXTrig_def]
    linear_combination -(xPlus T - xMinus T) * hsc
  have hsq_eq : (Real.sqrt (T ^ 2 - p.a ^ 2) * |Real.tan p.αt|) ^ 2 =
      (Real.sqrt 2 * T * (xPlus T - xMinus T) * Real.sin θ * Real.cos θ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hTx.le, sq_abs, tan_sq_αt_eq p, hpoly, htrig, htrig2]
    rw [mul_pow, mul_pow, mul_pow, mul_pow, sqrt_two_sq]; ring
  have hprod_eq : Real.sqrt (T ^ 2 - p.a ^ 2) * |Real.tan p.αt| =
      Real.sqrt 2 * T * (xPlus T - xMinus T) * Real.sin θ * Real.cos θ := by
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq_eq
  have hhalf_bd : T * (xPlus T - xMinus T) ≤ 1 / 2 := by
    have hx1 := xPlus_lt_one hT0.le hT1
    have hxm := half_lt_xMinus hT0.le hT1
    nlinarith
  have hsqrt_pos : 0 < Real.sqrt (T ^ 2 - p.a ^ 2) := Real.sqrt_pos.mpr hTx
  rw [le_div_iff₀ hsqrt_pos, mul_comm |Real.tan p.αt|]
  calc Real.sqrt (T ^ 2 - p.a ^ 2) * |Real.tan p.αt|
      = Real.sqrt 2 * (T * (xPlus T - xMinus T)) * (Real.sin θ * Real.cos θ) := by
        rw [hprod_eq]; ring
    _ ≤ Real.sqrt 2 * (1 / 2) * (Real.sin θ * Real.cos θ) := by gcongr
    _ = Real.sqrt 2 / 2 * Real.sin θ * Real.cos θ := by ring

/-- Tangent-to-position inequality `|tan α̃| ≤ 4 Q(a², T)` for all `p : AdmissibleParam`. -/
theorem abs_tan_le_four_mul_QVar (p : AdmissibleParam) :
    |Real.tan p.αt| ≤ 4 * QVar (p.a ^ 2) (tanhPerim (perimVal p.a p.α)) := by
  by_cases hp : p.a = aReg ∧ p.α = alphaReg
  · have hαt : p.αt = 0 := by
      rw [AdmissibleParam.αt_def, hp.2, alphaReg_def, tildeAlpha_pi_div_four]
    rw [hαt, Real.tan_zero, abs_zero, hp.1, hp.2, perimVal_aReg_alphaReg, tanhPerim_PReg,
      ← xMinus_TReg, QVar_xMinus, mul_zero]
  · set T := tanhPerim (perimVal p.a p.α)
    have hT0 := (TReg_lt_tanhPerim_iff p).mpr (not_and_or.mp hp)
    have hT1 := tanhPerim_lt_one p
    set θ := ellipticAmp (p.a ^ 2) T
    obtain ⟨hθ, hx_eq⟩ := ellipticAmp_mem_Icc_and_orbitXTrig hT0 (a_sq_mem_Icc_xMinus_xPlus p)
    have hQ : QVar (p.a ^ 2) T = QVarTrig θ T := by rw [← hx_eq, QVar_orbitXTrig hT0 hθ]
    rw [hQ, show QVarTrig θ T = ∫ t in (0 : ℝ)..θ, deriv (fun s ↦ QVarTrig s T) t by
      have hi := QVarTrig_eq_integral (a := 0) (b := θ) hT0.le hT1
      rw [QVarTrig_zero, sub_zero] at hi
      exact hi]
    rcases le_or_gt (Real.pi / 4) θ with hpi4 | hpi4
    · have hle : ∫ t in (0 : ℝ)..θ, (2 / 5 : ℝ) ≤
          ∫ t in (0 : ℝ)..θ, deriv (fun s ↦ QVarTrig s T) t :=
        intervalIntegral.integral_mono_on hθ.1 intervalIntegrable_const
          ((continuous_deriv_QVarTrig hT0.le hT1).intervalIntegrable 0 θ)
          fun t _ ↦ (two_fifths_lt_deriv_QVarTrig hT0.le hT1 t).le
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
      have h1 : 1 < 2 * Real.pi / 5 := by linarith [Real.pi_gt_three]
      exact (abs_tan_αt_lt_one p).le.trans (by nlinarith)
    · have hTx := sub_pos.mpr (a_sq_lt_tanhPerim_sq p)
      have hs_pos : 0 < Real.sqrt (T ^ 2 - p.a ^ 2) := Real.sqrt_pos.mpr hTx
      have hcos_sq : 1 / 2 ≤ Real.cos θ ^ 2 := by
        have hc : Real.cos (Real.pi / 4) ≤ Real.cos θ :=
          Real.strictAntiOn_cos.antitoneOn ⟨hθ.1, by linarith [Real.pi_pos]⟩
            ⟨by positivity, by linarith [Real.pi_pos]⟩ hpi4.le
        rw [Real.cos_pi_div_four] at hc
        have hhalf : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, sqrt_two_sq]; norm_num
        have hnn : 0 ≤ Real.sqrt 2 / 2 := by positivity
        nlinarith
      have hbd : ∀ t ∈ Set.Icc (0 : ℝ) θ,
          (1 / 5 : ℝ) / Real.sqrt (T ^ 2 - p.a ^ 2) ≤ deriv (fun s ↦ QVarTrig s T) t := by
        intro t _
        have hut_pos : 0 < T ^ 2 - orbitXTrig t T := (orbit_uv_bounds hT0.le hT1 t).1
        have hut_le : T ^ 2 - orbitXTrig t T ≤ 2 * (T ^ 2 - p.a ^ 2) := by
          have hxp_nn : 0 ≤ T ^ 2 - xPlus T := (sub_pos.mpr (xPlus_lt_sq hT0.le hT1)).le
          have hxd_nn : 0 ≤ xPlus T - xMinus T := sub_nonneg.mpr (xMinus_le_xPlus T)
          have hfx (s : ℝ) : T ^ 2 - orbitXTrig s T =
              (T ^ 2 - xPlus T) + (xPlus T - xMinus T) * Real.cos s ^ 2 := by
            have hsc := Real.sin_sq_add_cos_sq s
            rw [orbitXTrig_def]; linear_combination -(xPlus T - xMinus T) * hsc
          rw [hfx t, ← hx_eq, hfx θ]
          nlinarith [Real.cos_sq_le_one t]
        have hs_le :
            Real.sqrt (T ^ 2 - orbitXTrig t T) ≤ Real.sqrt 2 * Real.sqrt (T ^ 2 - p.a ^ 2) := by
          rw [← Real.sqrt_mul (by norm_num)]
          exact Real.sqrt_le_sqrt hut_le
        have hinv : (1 / 5 : ℝ) / Real.sqrt (T ^ 2 - p.a ^ 2) ≤
            (Real.sqrt 2 / 5) / Real.sqrt (T ^ 2 - orbitXTrig t T) := by
          rw [div_le_div_iff₀ hs_pos (Real.sqrt_pos.mpr hut_pos)]
          have h2 : Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt (T ^ 2 - p.a ^ 2)) =
              2 * Real.sqrt (T ^ 2 - p.a ^ 2) := by
            calc Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt (T ^ 2 - p.a ^ 2))
                = Real.sqrt 2 ^ 2 * Real.sqrt (T ^ 2 - p.a ^ 2) := by ring
              _ = 2 * Real.sqrt (T ^ 2 - p.a ^ 2) := by rw [sqrt_two_sq]
          nlinarith [Real.sqrt_nonneg 2]
        exact hinv.trans (deriv_QVarTrig_gt_tight hT0.le hT1 t).le
      have hint :
          ∫ t in (0 : ℝ)..θ, (1 / 5 : ℝ) / Real.sqrt (T ^ 2 - p.a ^ 2) ≤
          ∫ t in (0 : ℝ)..θ, deriv (fun s ↦ QVarTrig s T) t :=
        intervalIntegral.integral_mono_on hθ.1 intervalIntegrable_const
          ((continuous_deriv_QVarTrig hT0.le hT1).intervalIntegrable 0 θ) hbd
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
      have htan := abs_tan_αt_le_sin_cos p hT0
      dsimp only at htan
      have hsin_le : Real.sin θ ≤ θ := Real.sin_le hθ.1
      have hsc_le : Real.sqrt 2 / 2 ≤ 4 / 5 := by
        nlinarith [sqrt_two_sq, Real.sqrt_nonneg 2]
      have h1 : (Real.sqrt 2 / 2) * Real.sin θ * Real.cos θ / Real.sqrt (T ^ 2 - p.a ^ 2) ≤
          (4 / 5 : ℝ) * θ / Real.sqrt (T ^ 2 - p.a ^ 2) := by
        refine div_le_div_of_nonneg_right ?_ hs_pos.le
        have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
        have hcos_nn := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
        have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
        calc (Real.sqrt 2 / 2) * Real.sin θ * Real.cos θ
            ≤ (Real.sqrt 2 / 2) * Real.sin θ * 1 := by gcongr
          _ ≤ (4 / 5) * θ := by nlinarith
      have h4 : (4 / 5 : ℝ) * θ / Real.sqrt (T ^ 2 - p.a ^ 2) =
          4 * (θ * ((1 / 5 : ℝ) / Real.sqrt (T ^ 2 - p.a ^ 2))) := by ring
      exact htan.trans (h1.trans (by linarith))

/-- Tangent-to-complement inequality `|tan α̃| ≤ 4 (Q_+(T) - Q(a², T))`. -/
theorem abs_tan_le_four_mul_QPlus_sub_QVar (p : AdmissibleParam) :
    |Real.tan p.αt| ≤ 4 * (QPlus (tanhPerim (perimVal p.a p.α)) -
      QVar (p.a ^ 2) (tanhPerim (perimVal p.a p.α))) := by
  by_cases hp : p.a = aReg ∧ p.α = alphaReg
  · have hαt : p.αt = 0 := by
      rw [AdmissibleParam.αt_def, hp.2, alphaReg_def, tildeAlpha_pi_div_four]
    rw [hαt, Real.tan_zero, abs_zero, hp.1, hp.2, perimVal_aReg_alphaReg, tanhPerim_PReg,
      QPlus_def, xPlus_TReg, ← xMinus_TReg, QVar_xMinus, sub_self, mul_zero]
  · set T := tanhPerim (perimVal p.a p.α)
    have hT0 := (TReg_lt_tanhPerim_iff p).mpr (not_and_or.mp hp)
    have hT1 := tanhPerim_lt_one p
    set θ := ellipticAmp (p.a ^ 2) T
    obtain ⟨hθ, hx_eq⟩ := ellipticAmp_mem_Icc_and_orbitXTrig hT0 (a_sq_mem_Icc_xMinus_xPlus p)
    have hQ : QPlus T - QVar (p.a ^ 2) T = QVarTrig (Real.pi / 2) T - QVarTrig θ T := by
      rw [QPlus_eq_QVarTrig hT0, ← hx_eq, QVar_orbitXTrig hT0 hθ]
    rw [hQ, QVarTrig_eq_integral hT0.le hT1]
    rcases le_or_gt θ (Real.pi / 4) with hpi4 | hpi4
    · have hle : ∫ t in θ..(Real.pi / 2), (2 / 5 : ℝ) ≤
          ∫ t in θ..(Real.pi / 2), deriv (fun s ↦ QVarTrig s T) t :=
        intervalIntegral.integral_mono_on hθ.2 intervalIntegrable_const
          ((continuous_deriv_QVarTrig hT0.le hT1).intervalIntegrable θ (Real.pi / 2))
          fun t _ ↦ (two_fifths_lt_deriv_QVarTrig hT0.le hT1 t).le
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      have h1 : 1 < 2 * Real.pi / 5 := by linarith [Real.pi_gt_three]
      exact (abs_tan_αt_lt_one p).le.trans (by nlinarith)
    · have hTx := sub_pos.mpr (a_sq_lt_tanhPerim_sq p)
      have hs_pos : 0 < Real.sqrt (T ^ 2 - p.a ^ 2) := Real.sqrt_pos.mpr hTx
      have hbd : ∀ t ∈ Set.Icc θ (Real.pi / 2),
          (Real.sqrt 2 / 5) / Real.sqrt (T ^ 2 - p.a ^ 2) ≤ deriv (fun s ↦ QVarTrig s T) t := by
        intro t ht
        have hut_pos : 0 < T ^ 2 - orbitXTrig t T := (orbit_uv_bounds hT0.le hT1 t).1
        have hut_le : T ^ 2 - orbitXTrig t T ≤ T ^ 2 - p.a ^ 2 := by
          have hxd_nn : 0 ≤ xPlus T - xMinus T := sub_nonneg.mpr (xMinus_le_xPlus T)
          have hsin_le : Real.sin θ ≤ Real.sin t :=
            Real.strictMonoOn_sin.monotoneOn
              ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
              ⟨by linarith [hθ.1, ht.1, Real.pi_pos], ht.2⟩ ht.1
          have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
          have hsin_sq : Real.sin θ ^ 2 ≤ Real.sin t ^ 2 := by nlinarith
          rw [← hx_eq, orbitXTrig_def, orbitXTrig_def]
          nlinarith
        have hs_le : Real.sqrt (T ^ 2 - orbitXTrig t T) ≤ Real.sqrt (T ^ 2 - p.a ^ 2) :=
          Real.sqrt_le_sqrt hut_le
        have hinv : (Real.sqrt 2 / 5) / Real.sqrt (T ^ 2 - p.a ^ 2) ≤
            (Real.sqrt 2 / 5) / Real.sqrt (T ^ 2 - orbitXTrig t T) :=
          div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hut_pos) hs_le
        exact hinv.trans (deriv_QVarTrig_gt_tight hT0.le hT1 t).le
      have hint :
          ∫ t in θ..(Real.pi / 2), (Real.sqrt 2 / 5) / Real.sqrt (T ^ 2 - p.a ^ 2) ≤
          ∫ t in θ..(Real.pi / 2), deriv (fun s ↦ QVarTrig s T) t :=
        intervalIntegral.integral_mono_on hθ.2 intervalIntegrable_const
          ((continuous_deriv_QVarTrig hT0.le hT1).intervalIntegrable θ (Real.pi / 2)) hbd
      rw [intervalIntegral.integral_const, smul_eq_mul] at hint
      have htan := abs_tan_αt_le_sin_cos p hT0
      dsimp only at htan
      have hcos_le : Real.cos θ ≤ Real.pi / 2 - θ := by
        rw [← Real.sin_pi_div_two_sub]
        exact Real.sin_le (sub_nonneg.mpr hθ.2)
      have h1 : (Real.sqrt 2 / 2) * Real.sin θ * Real.cos θ / Real.sqrt (T ^ 2 - p.a ^ 2) ≤
          (4 * Real.sqrt 2 / 5) * (Real.pi / 2 - θ) / Real.sqrt (T ^ 2 - p.a ^ 2) := by
        refine div_le_div_of_nonneg_right ?_ hs_pos.le
        have hsin_le1 : Real.sin θ ≤ 1 := Real.sin_le_one θ
        have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
        have hcos_nn := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
        calc (Real.sqrt 2 / 2) * Real.sin θ * Real.cos θ
            ≤ (Real.sqrt 2 / 2) * 1 * Real.cos θ := by gcongr
          _ ≤ (4 * Real.sqrt 2 / 5) * (Real.pi / 2 - θ) := by nlinarith [Real.sqrt_nonneg 2]
      have h4 : (4 * Real.sqrt 2 / 5) * (Real.pi / 2 - θ) / Real.sqrt (T ^ 2 - p.a ^ 2) =
          4 * ((Real.pi / 2 - θ) *
            ((Real.sqrt 2 / 5) / Real.sqrt (T ^ 2 - p.a ^ 2))) := by ring
      exact htan.trans (h1.trans (by linarith))

end DerivativeAndTangentBounds

/-! ### 3. Exact `ℤ₂` Duality Complement Identity for `QVar` -/

section DualityIdentity

/-- Dual squared radial coordinate `x*(x, T) = (2 T² + T⁴ - 1 - 2 T² x) / (2 (T² - x))`
corresponding to `(a, α) ↦ (b(a, α), π / 2 - α)`. -/
def dualX (x T : ℝ) : ℝ := (2 * T ^ 2 + T ^ 4 - 1 - 2 * T ^ 2 * x) / (2 * (T ^ 2 - x))

theorem dualX_def (x T : ℝ) :
    dualX x T = (2 * T ^ 2 + T ^ 4 - 1 - 2 * T ^ 2 * x) / (2 * (T ^ 2 - x)) := by rfl

theorem dualX_eq {x T : ℝ} (hx : x ≠ T ^ 2) :
    dualX x T = T ^ 2 - (1 - T ^ 2) ^ 2 / (2 * (T ^ 2 - x)) := by
  have hden : 2 * (T ^ 2 - x) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hx.symm)
  rw [dualX_def]
  field_simp [hden]
  ring

theorem two_mul_sq_sub_mul_sq_sub_dualX {x T : ℝ} (hx : x ≠ T ^ 2) :
    2 * (T ^ 2 - x) * (T ^ 2 - dualX x T) = (1 - T ^ 2) ^ 2 := by
  have hden : 2 * (T ^ 2 - x) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hx.symm)
  rw [dualX_eq hx]; field_simp [hden]; ring

theorem two_mul_sq_sub_mul_one_sub_dualX {x T : ℝ} (hx : x ≠ T ^ 2) :
    2 * (T ^ 2 - x) * (1 - dualX x T) = (1 - T ^ 2) * (T ^ 2 - 2 * x + 1) := by
  have hden : 2 * (T ^ 2 - x) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hx.symm)
  rw [dualX_eq hx]; field_simp [hden]; ring

theorem sq_sub_mul_sq_sub_two_dualX_add_one {x T : ℝ} (hx : x ≠ T ^ 2) :
    (T ^ 2 - x) * (T ^ 2 - 2 * dualX x T + 1) = (1 - T ^ 2) * (1 - x) := by
  have hden : 2 * (T ^ 2 - x) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hx.symm)
  rw [dualX_eq hx]; field_simp [hden]; ring

theorem dualX_xMinus {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) : dualX (xMinus T) T = xPlus T := by
  have hne : xMinus T ≠ T ^ 2 := (lt_of_le_of_lt (xMinus_le_xPlus T) (xPlus_lt_sq hT0 hT1)).ne
  have h1 := two_mul_sq_sub_mul_sq_sub_dualX hne
  have h2 := two_mul_sq_sub_xPlus_mul_sq_sub_xMinus T hT0
  have hpos : 2 * (T ^ 2 - xMinus T) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hne.symm)
  have hmul : 2 * (T ^ 2 - xMinus T) * (T ^ 2 - dualX (xMinus T) T) =
      2 * (T ^ 2 - xMinus T) * (T ^ 2 - xPlus T) := by linarith
  linarith [mul_left_cancel₀ hpos hmul]

theorem dualX_xPlus {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) : dualX (xPlus T) T = xMinus T := by
  have hne : xPlus T ≠ T ^ 2 := (xPlus_lt_sq hT0 hT1).ne
  have h1 := two_mul_sq_sub_mul_sq_sub_dualX hne
  have h2 := two_mul_sq_sub_xPlus_mul_sq_sub_xMinus T hT0
  have hpos : 2 * (T ^ 2 - xPlus T) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hne.symm)
  have hmul : 2 * (T ^ 2 - xPlus T) * (T ^ 2 - dualX (xPlus T) T) =
      2 * (T ^ 2 - xPlus T) * (T ^ 2 - xMinus T) := by linarith
  linarith [mul_left_cancel₀ hpos hmul]

private lemma dualX_strictAntiOn {T : ℝ} (hT : T ^ 2 ≠ 1) :
    StrictAntiOn (fun x ↦ dualX x T) (Set.Iio (T ^ 2)) := by
  intro x hx y hy hxy
  dsimp only
  have hy_lt : y < T ^ 2 := hy
  rw [dualX_eq hx.ne, dualX_eq hy.ne, sub_lt_sub_iff_left]
  have hpos : 0 < (1 - T ^ 2) ^ 2 := sq_pos_iff.mpr (sub_ne_zero.mpr hT.symm)
  exact div_lt_div_of_pos_left hpos (by linarith) (by linarith [hxy])

theorem dualX_mem_Icc {T x : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1)
    (hx : x ∈ Set.Icc (xMinus T) (xPlus T)) : dualX x T ∈ Set.Icc (xMinus T) (xPlus T) := by
  have hT_pos := lt_of_lt_of_le TReg_pos hT0
  have hT2 : T ^ 2 ≠ 1 := by nlinarith
  have hxp : xPlus T ∈ Set.Iio (T ^ 2) := xPlus_lt_sq hT0 hT1
  have hxm : xMinus T ∈ Set.Iio (T ^ 2) := lt_of_le_of_lt (xMinus_le_xPlus T) hxp
  have hx_iio : x ∈ Set.Iio (T ^ 2) := lt_of_le_of_lt hx.2 hxp
  have hanti := (dualX_strictAntiOn hT2).antitoneOn
  refine ⟨?_, ?_⟩
  · rw [← dualX_xPlus hT0 hT1]
    exact hanti hx_iio hxp hx.2
  · rw [← dualX_xMinus hT0 hT1]
    exact hanti hxm hx_iio hx.1

theorem dualX_mem_Ioo {T x : ℝ} (hT0 : TReg < T) (hT1 : T < 1)
    (hx : x ∈ Set.Ioo (xMinus T) (xPlus T)) : dualX x T ∈ Set.Ioo (xMinus T) (xPlus T) := by
  have hT_pos := lt_trans TReg_pos hT0
  have hT2 : T ^ 2 ≠ 1 := by nlinarith
  have hxp : xPlus T ∈ Set.Iio (T ^ 2) := xPlus_lt_sq hT0.le hT1
  have hxm : xMinus T ∈ Set.Iio (T ^ 2) := lt_of_le_of_lt (xMinus_le_xPlus T) hxp
  have hx_iio : x ∈ Set.Iio (T ^ 2) := lt_trans hx.2 hxp
  have hanti := dualX_strictAntiOn hT2
  refine ⟨?_, ?_⟩
  · rw [← dualX_xPlus hT0.le hT1]
    exact hanti hx_iio hxp hx.2
  · rw [← dualX_xMinus hT0.le hT1]
    exact hanti hxm hx_iio hx.1

private lemma hasDerivAt_dualX {T x : ℝ} (hx : x ≠ T ^ 2) :
    HasDerivAt (fun y ↦ dualX y T) (-((1 - T ^ 2) ^ 2 / (2 * (T ^ 2 - x) ^ 2))) x := by
  have hden : 2 * (T ^ 2 - x) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hx.symm)
  have hd : HasDerivAt (fun y ↦ 2 * (T ^ 2 - y)) (-2) x := by
    simpa using (((hasDerivAt_const x (T ^ 2)).sub (hasDerivAt_id x)).const_mul 2).congr_deriv
      (by ring)
  have hq : HasDerivAt (fun y ↦ T ^ 2 - (1 - T ^ 2) ^ 2 / (2 * (T ^ 2 - y)))
      (-((1 - T ^ 2) ^ 2 / (2 * (T ^ 2 - x) ^ 2))) x := by
    have hinv := (hd.inv hden).const_mul ((1 - T ^ 2) ^ 2)
    have hsub := (hasDerivAt_const x (T ^ 2)).sub hinv
    refine hsub.congr_deriv ?_
    field_simp [hden]; ring
  refine hq.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  exact dualX_eq hy

private lemma two_mul_dualX_prod {T x : ℝ} (_hT0 : TReg ≤ T) (_hT1 : T < 1) (hx : x ≠ T ^ 2) :
    2 * (dualX x T - xMinus T) * (xPlus T - dualX x T) =
      ((1 - T ^ 2) ^ 2 / (2 * (T ^ 2 - x) ^ 2)) * (2 * (x - xMinus T) * (xPlus T - x)) := by
  have hden : T ^ 2 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  have ha := xMinus_add_xPlus T
  have hm := xMinus_mul_xPlus _hT0
  have hid (z : ℝ) : 2 * (z - xMinus T) * (xPlus T - z) = (2 + T ^ 2) * z - 2 * z ^ 2 - 1 := by
    linear_combination 2 * z * ha - 2 * hm
  rw [hid (dualX x T), hid x, dualX_eq hx]
  field_simp [hden]
  ring

/-- Opposite derivative `HasDerivAt (fun y ↦ QVar (dualX y T) T + QVar y T) 0 x`. -/
theorem hasDerivAt_QVar_dualX_add {T x : ℝ} (hT0 : TReg < T) (hT1 : T < 1)
    (hx : x ∈ Set.Ioo (xMinus T) (xPlus T)) :
    HasDerivAt (fun y ↦ QVar (dualX y T) T + QVar y T) 0 x := by
  have hT_pos := lt_trans TReg_pos hT0
  have hTx := sub_pos.mpr (lt_trans hx.2 (xPlus_lt_sq hT0.le hT1))
  have hx_ne : x ≠ T ^ 2 := (sub_ne_zero.mp hTx.ne').symm
  have h1T : 0 < 1 - T ^ 2 := by nlinarith
  have h1x : 0 < 1 - x := by linarith [hx.2, xPlus_lt_one hT0.le hT1]
  have hT2x : 0 < T ^ 2 - 2 * x + 1 := by linarith
  have hx1 := sub_pos.mpr hx.1
  have hx2 := sub_pos.mpr hx.2
  have hy_oo := dualX_mem_Ioo hT0 hT1 hx
  have hy1 := sub_pos.mpr hy_oo.1
  have hy2 := sub_pos.mpr hy_oo.2
  have hTy := sub_pos.mpr (lt_trans hy_oo.2 (xPlus_lt_sq hT0.le hT1))
  have h1y : 0 < 1 - dualX x T := by linarith [hy_oo.2, xPlus_lt_one hT0.le hT1]
  have hT2y : 0 < T ^ 2 - 2 * dualX x T + 1 := by linarith
  have hcomp := (hasDerivAt_QVar_x hT0 hT1 hy_oo).comp x (hasDerivAt_dualX hx_ne)
  have hsum := hcomp.add (hasDerivAt_QVar_x hT0 hT1 hx)
  change HasDerivAt (fun y ↦ QVar (dualX y T) T + QVar y T) _ x at hsum
  refine hsum.congr_deriv ?_
  have hsy_prod : Real.sqrt (2 * (dualX x T - xMinus T) * (xPlus T - dualX x T)) =
      ((1 - T ^ 2) / (Real.sqrt 2 * (T ^ 2 - x))) *
        Real.sqrt (2 * (x - xMinus T) * (xPlus T - x)) := by
    rw [two_mul_dualX_prod hT0.le hT1 hx_ne,
      show (1 - T ^ 2) ^ 2 / (2 * (T ^ 2 - x) ^ 2) =
        ((1 - T ^ 2) / (Real.sqrt 2 * (T ^ 2 - x))) ^ 2 by
        rw [div_pow, mul_pow, sqrt_two_sq],
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hsy_T : Real.sqrt (T ^ 2 - dualX x T) =
      (1 - T ^ 2) / (Real.sqrt 2 * Real.sqrt (T ^ 2 - x)) := by
    have hsq : T ^ 2 - dualX x T = ((1 - T ^ 2) / (Real.sqrt 2 * Real.sqrt (T ^ 2 - x))) ^ 2 := by
      have h2 := two_mul_sq_sub_mul_sq_sub_dualX hx_ne
      rw [div_pow, mul_pow, sqrt_two_sq, Real.sq_sqrt hTx.le]
      field_simp [hTx.ne']; linarith
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hbr : 1 / (1 - T ^ 2) - 1 / (1 - dualX x T) + 1 / (T ^ 2 - 2 * dualX x T + 1) =
      1 / (1 - T ^ 2) - 1 / (1 - x) + 1 / (T ^ 2 - 2 * x + 1) := by
    have hA := two_mul_sq_sub_mul_one_sub_dualX hx_ne
    have hB := sq_sub_mul_sq_sub_two_dualX_add_one hx_ne
    have h1_eq : (1 - dualX x T)⁻¹ = (2 * (T ^ 2 - x)) / ((1 - T ^ 2) * (T ^ 2 - 2 * x + 1)) := by
      field_simp [h1y.ne', h1T.ne', hT2x.ne']; linarith
    have h2_eq : (T ^ 2 - 2 * dualX x T + 1)⁻¹ = (T ^ 2 - x) / ((1 - T ^ 2) * (1 - x)) := by
      field_simp [hT2y.ne', h1T.ne', h1x.ne']; linarith
    rw [one_div, one_div, one_div, h1_eq, h2_eq]
    field_simp [h1T.ne', h1x.ne', hT2x.ne']; ring
  have hc0 :
      (1 - T ^ 2) / (4 * ((1 - T ^ 2) / (Real.sqrt 2 * (T ^ 2 - x)) *
        Real.sqrt (2 * (x - xMinus T) * (xPlus T - x))) *
          ((1 - T ^ 2) / (Real.sqrt 2 * Real.sqrt (T ^ 2 - x)))) *
        -((1 - T ^ 2) ^ 2 / (2 * (T ^ 2 - x) ^ 2)) +
      (1 - T ^ 2) / (4 * Real.sqrt (2 * (x - xMinus T) * (xPlus T - x)) *
        Real.sqrt (T ^ 2 - x)) = 0 := by
    have hsxx : Real.sqrt (2 * (x - xMinus T) * (xPlus T - x)) ≠ 0 := by positivity
    have hsTx : Real.sqrt (T ^ 2 - x) ≠ 0 := by positivity
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [h1T.ne', hTx.ne', hsxx, hsTx, hs2]
    rw [sqrt_two_sq, Real.sq_sqrt hTx.le]
    ring
  rw [hsy_prod, hsy_T, hbr]
  linear_combination hc0 * (1 / (1 - T ^ 2) - 1 / (1 - x) + 1 / (T ^ 2 - 2 * x + 1))

/-- Continuity of `x ↦ Q(x, T)` on `[x_-(T), x_+(T)]` for `T_reg ≤ T < 1`. -/
theorem continuousOn_QVar {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) :
    ContinuousOn (fun x ↦ QVar x T) (Set.Icc (xMinus T) (xPlus T)) := by
  have hq : (fun x ↦ QVar x T) = fun x ↦ QVarTrig (ellipticAmp x T) T := by
    funext x; rw [QVar_def, QVarTrig_def]
  rw [hq]
  have hQt : Continuous (fun θ ↦ QVarTrig θ T) :=
    continuous_iff_continuousAt.mpr fun θ ↦ (hasDerivAt_QVarTrig hT0 hT1 θ).continuousAt
  have hamp : Continuous (fun x ↦ ellipticAmp x T) := by
    simp_rw [ellipticAmp_def]; fun_prop
  exact (hQt.comp hamp).continuousOn

/-- Exact `ℤ₂` duality complement identity `Q(x*(x, T), T) + Q(x, T) = Q_+(T)`. -/
theorem QVar_dualX_add_QVar {T : ℝ} (hT0 : TReg < T) (hT1 : T < 1) {x : ℝ}
    (hx : x ∈ Set.Icc (xMinus T) (xPlus T)) :
    QVar (dualX x T) T + QVar x T = QPlus T := by
  let F : ℝ → ℝ := fun y ↦ QVar (dualX y T) T + QVar y T
  have hcont_dual : ContinuousOn (fun y ↦ dualX y T) (Set.Icc (xMinus T) (xPlus T)) := by
    simp_rw [dualX_def]
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy ↦ ?_
    have hyT := lt_of_le_of_lt hy.2 (xPlus_lt_sq hT0.le hT1)
    linarith
  have hcont : ContinuousOn F (Set.Icc (xMinus T) (xPlus T)) :=
    ((continuousOn_QVar hT0.le hT1).comp hcont_dual fun y hy ↦
      dualX_mem_Icc hT0.le hT1 hy).add (continuousOn_QVar hT0.le hT1)
  have hderiv : ∀ y ∈ interior (Set.Icc (xMinus T) (xPlus T)),
      HasDerivWithinAt F 0 (interior (Set.Icc (xMinus T) (xPlus T))) y := fun y hy ↦ by
    rw [interior_Icc] at hy
    exact (hasDerivAt_QVar_dualX_add hT0 hT1 hy).hasDerivWithinAt
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (xMinus T) (xPlus T))
    hcont hderiv fun _ _ ↦ le_rfl
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (xMinus T) (xPlus T))
    hcont hderiv fun _ _ ↦ le_rfl
  have hxm : xMinus T ∈ Set.Icc (xMinus T) (xPlus T) := ⟨le_rfl, (xMinus_lt_xPlus hT0).le⟩
  have hFeq : F x = F (xMinus T) := le_antisymm (hanti hxm hx hx.1) (hmono hxm hx hx.1)
  simpa [F, dualX_xMinus hT0.le hT1, QVar_xMinus, QPlus_def] using hFeq

/-- Exact algebraic relation `b(a, α)² = x*(a², tanh(P(a, α) / 16))` on `𝒜`. -/
theorem bParam_sq_eq_dualX (p : AdmissibleParam) :
    bParam p.a p.α ^ 2 = dualX (p.a ^ 2) (tanhPerim (perimVal p.a p.α)) := by
  set T := tanhPerim (perimVal p.a p.α)
  have hTx := sub_pos.mpr (a_sq_lt_tanhPerim_sq p)
  have hx_ne : p.a ^ 2 ≠ T ^ 2 := (sub_ne_zero.mp hTx.ne').symm
  have ha2 := sq_pos_of_pos p.a_pos
  have hb_tan : 2 * p.a ^ 2 * (1 - bParam p.a p.α ^ 2) =
      2 * p.a ^ 2 - 1 - Real.tan p.αt ^ 2 := by
    have hb2 : bParam p.a p.α ^ 2 = (1 + Real.tan p.αt ^ 2) / (2 * p.a ^ 2) := by
      rw [bParam_def, ← AdmissibleParam.αt_def, Real.tan_eq_sin_div_cos, inv_pow, mul_pow,
        mul_pow, sqrt_two_sq]
      have htrig := Real.sin_sq_add_cos_sq p.αt
      field_simp [p.cos_αt_pos.ne', p.a_pos.ne']
      rw [← htrig]; ring
    rw [hb2]; field_simp [p.a_pos.ne']; ring
  have hrel : p.a ^ 2 * (2 * (T ^ 2 - p.a ^ 2) * (1 - bParam p.a p.α ^ 2)) =
      p.a ^ 2 * ((1 - T ^ 2) * (T ^ 2 - 2 * p.a ^ 2 + 1)) := by
    have ht := tan_sq_αt_eq p
    linear_combination (T ^ 2 - p.a ^ 2) * hb_tan - ht
  have h1 : 2 * (T ^ 2 - p.a ^ 2) * (1 - bParam p.a p.α ^ 2) =
      (1 - T ^ 2) * (T ^ 2 - 2 * p.a ^ 2 + 1) := mul_left_cancel₀ ha2.ne' hrel
  have h2 := two_mul_sq_sub_mul_one_sub_dualX (T := T) hx_ne
  have hden : 2 * (T ^ 2 - p.a ^ 2) ≠ 0 := mul_ne_zero two_ne_zero hTx.ne'
  linarith [mul_left_cancel₀ hden (h1.trans h2.symm)]

/-- Exact `ℤ₂` duality complement identity on `𝒜`:
`Q(b(a, α)², T) + Q(a², T) = Q_+(T)`. -/
theorem QVar_dual_add_QVar (p : AdmissibleParam) :
    QVar (bParam p.a p.α ^ 2) (tanhPerim (perimVal p.a p.α)) +
      QVar (p.a ^ 2) (tanhPerim (perimVal p.a p.α)) =
      QPlus (tanhPerim (perimVal p.a p.α)) := by
  by_cases hp : p.a = aReg ∧ p.α = alphaReg
  · have hb : bParam aReg alphaReg = aReg := by
      have ha2 : aReg ^ 2 = (Real.sqrt 2)⁻¹ := by
        rw [aReg_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        have ha4 : (2 : ℝ) ^ (-(1 / 4 : ℝ) * 2) = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by norm_num
        have hrw : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt 2)⁻¹ := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num)]
        linarith
      have ha_pos : 0 < aReg := by rw [aReg_def]; exact Real.rpow_pos_of_pos (by norm_num) _
      rw [bParam_def, alphaReg_def, tildeAlpha_pi_div_four, Real.cos_zero, mul_one]
      have hs : Real.sqrt 2 ≠ 0 := by positivity
      have hmul : Real.sqrt 2 * aReg ^ 2 = 1 := by rw [ha2, mul_inv_cancel₀ hs]
      have h_eq : Real.sqrt 2 * aReg * aReg = 1 := by nlinarith
      exact (eq_inv_of_mul_eq_one_right h_eq).symm
    rw [hp.1, hp.2, hb, perimVal_aReg_alphaReg, tanhPerim_PReg, QPlus_def, xPlus_TReg,
      ← xMinus_TReg, QVar_xMinus, add_zero]
  · rw [bParam_sq_eq_dualX p]
    exact QVar_dualX_add_QVar ((TReg_lt_tanhPerim_iff p).mpr (not_and_or.mp hp))
      (tanhPerim_lt_one p) (a_sq_mem_Icc_xMinus_xPlus p)

/-- Action--angle duality transformation `Φ(p.dual) = Φ(p) - ε(α) π` on `𝒜`. -/
theorem anglePhi_dual (p : AdmissibleParam) :
    anglePhi p.dual.a p.dual.α = anglePhi p.a p.α - sheetSign p.α * Real.pi := by
  have hss : sheetSign p.dual.α = -sheetSign p.α := by
    have ht : tildeAlpha p.dual.α = -tildeAlpha p.α := by
      rw [AdmissibleParam.dual_α, tildeAlpha_def, tildeAlpha_def]; ring
    rcases lt_trichotomy (tildeAlpha p.α) 0 with h | h | h
    · rw [sheetSign_of_neg h, sheetSign_of_pos (by linarith [ht])]; norm_num
    · rw [sheetSign_of_zero h, sheetSign_of_zero (by linarith [ht]), neg_zero]
    · rw [sheetSign_of_pos h, sheetSign_of_neg (by linarith [ht])]
  have hP : perimVal p.dual.a p.dual.α = perimVal p.a p.α := by
    rw [AdmissibleParam.dual_a, AdmissibleParam.dual_α]
    exact perimVal_dual_pair p
  by_cases hp : p.a = aReg ∧ p.α = alphaReg
  · have hss0 : sheetSign p.α = 0 := by rw [hp.2, alphaReg_def, sheetSign_of_zero (by simp)]
    rw [anglePhi_def, anglePhi_def, hss, hss0]; simp
  · have hT0 := (TReg_lt_tanhPerim_iff p).mpr (not_and_or.mp hp)
    have hQp := QPlus_pos hT0 (tanhPerim_lt_one p)
    have hQ := QVar_dual_add_QVar p
    rw [anglePhi_def, anglePhi_def, hP, hss, AdmissibleParam.dual_a]
    have hQ' : QVar (bParam p.a p.α ^ 2) (tanhPerim (perimVal p.a p.α)) =
        QPlus (tanhPerim (perimVal p.a p.α)) -
          QVar (p.a ^ 2) (tanhPerim (perimVal p.a p.α)) := by linarith
    rw [hQ']
    field_simp [hQp.ne']; ring

end DualityIdentity

/-! ### 4. Continuity on `[P_reg, ∞)` and Linear / Quadratic Asymptotic Growth -/

section ContinuityAndGrowth

private lemma continuousOn_areaWPTrigIntegrand_Ici :
    ContinuousOn (fun q : ℝ × ℝ ↦ areaWPTrigIntegrand q.2 (tanhPerim q.1))
      (Set.Ici PReg ×ˢ Set.Icc (0 : ℝ) (Real.pi / 2)) := by
  have hT_cont : Continuous tanhPerim := by
    rw [show tanhPerim = fun P ↦ Real.tanh (P / 16) from funext tanhPerim_def]
    fun_prop
  have hxm_cont : Continuous (fun P ↦ xMinus (tanhPerim P)) := continuous_xMinus.comp hT_cont
  have hxp_cont : Continuous (fun P ↦ xPlus (tanhPerim P)) := continuous_xPlus.comp hT_cont
  have hx_cont : Continuous (fun q : ℝ × ℝ ↦ orbitXTrig q.2 (tanhPerim q.1)) := by
    rw [show (fun q : ℝ × ℝ ↦ orbitXTrig q.2 (tanhPerim q.1)) =
      fun q ↦ xMinus (tanhPerim q.1) +
        (xPlus (tanhPerim q.1) - xMinus (tanhPerim q.1)) * Real.sin q.2 ^ 2 from
      funext fun q ↦ orbitXTrig_def q.2 (tanhPerim q.1)]
    exact (hxm_cont.comp continuous_fst).add
      (((hxp_cont.comp continuous_fst).sub (hxm_cont.comp continuous_fst)).mul
        ((Real.continuous_sin.comp continuous_snd).pow 2))
  have hbd : ∀ q ∈ Set.Ici PReg ×ˢ Set.Icc (0 : ℝ) (Real.pi / 2),
      0 < 2 * orbitXTrig q.2 (tanhPerim q.1) - 1 ∧
        0 < 1 - orbitXTrig q.2 (tanhPerim q.1) ∧
        0 < (1 - tanhPerim q.1 ^ 2) * orbitXTrig q.2 (tanhPerim q.1) *
          (tanhPerim q.1 ^ 2 - 2 * orbitXTrig q.2 (tanhPerim q.1) + 1) := by
    rintro ⟨P, θ⟩ ⟨hP, _⟩
    have hT0 : TReg ≤ tanhPerim P := by
      rw [← tanhPerim_PReg, tanhPerim_def, tanhPerim_def]
      exact Real.tanh_strictMono.monotone (by linarith [Set.mem_Ici.mp hP])
    have hT1 : tanhPerim P < 1 := by rw [tanhPerim_def]; exact Real.tanh_lt_one _
    have hT_pos := lt_of_lt_of_le TReg_pos hT0
    have h1T : 0 < 1 - tanhPerim P ^ 2 := by nlinarith
    have hx := orbitXTrig_mem_Icc (T := tanhPerim P) θ
    have h2x1 : 0 < 2 * orbitXTrig θ (tanhPerim P) - 1 := by
      linarith [half_lt_xMinus hT0 hT1, hx.1]
    have h1x : 0 < 1 - orbitXTrig θ (tanhPerim P) := by
      linarith [hx.2, xPlus_lt_one hT0 hT1]
    have hx_pos : 0 < orbitXTrig θ (tanhPerim P) := by linarith
    have hTx : 0 < tanhPerim P ^ 2 - orbitXTrig θ (tanhPerim P) := by
      linarith [hx.2, xPlus_lt_sq hT0 hT1]
    have hT2x : 0 < tanhPerim P ^ 2 - 2 * orbitXTrig θ (tanhPerim P) + 1 := by linarith
    exact ⟨h2x1, h1x, by positivity⟩
  have harg : ContinuousOn (fun q : ℝ × ℝ ↦ arsinhArg q.2 (tanhPerim q.1))
      (Set.Ici PReg ×ˢ Set.Icc (0 : ℝ) (Real.pi / 2)) := by
    rw [show (fun q : ℝ × ℝ ↦ arsinhArg q.2 (tanhPerim q.1)) = fun q ↦
        (Real.sqrt 2 * tanhPerim q.1 * (xPlus (tanhPerim q.1) - xMinus (tanhPerim q.1)) *
          Real.sin q.2 * Real.cos q.2) /
          Real.sqrt ((1 - tanhPerim q.1 ^ 2) * orbitXTrig q.2 (tanhPerim q.1) *
            (tanhPerim q.1 ^ 2 - 2 * orbitXTrig q.2 (tanhPerim q.1) + 1)) from
      funext fun q ↦ arsinhArg_def q.2 (tanhPerim q.1)]
    refine ContinuousOn.div ?_ ?_ fun q hq ↦ (Real.sqrt_pos.mpr (hbd q hq).2.2).ne'
    · exact (((((continuous_const.mul (hT_cont.comp continuous_fst)).mul
        ((hxp_cont.comp continuous_fst).sub (hxm_cont.comp continuous_fst))).mul
        (Real.continuous_sin.comp continuous_snd)).mul
        (Real.continuous_cos.comp continuous_snd))).continuousOn
    · exact (((((continuous_const.sub ((hT_cont.comp continuous_fst).pow 2)).mul hx_cont).mul
        (((hT_cont.comp continuous_fst).pow 2).sub (continuous_const.mul hx_cont) |>.add
          continuous_const))).sqrt).continuousOn
  rw [show (fun q : ℝ × ℝ ↦ areaWPTrigIntegrand q.2 (tanhPerim q.1)) = fun q ↦
      (16 * (xPlus (tanhPerim q.1) - xMinus (tanhPerim q.1)) * Real.sin q.2 * Real.cos q.2 /
        ((1 - orbitXTrig q.2 (tanhPerim q.1)) *
          Real.sqrt (2 * orbitXTrig q.2 (tanhPerim q.1) - 1))) *
        Real.arsinh (arsinhArg q.2 (tanhPerim q.1)) from
    funext fun q ↦ areaWPTrigIntegrand_def q.2 (tanhPerim q.1)]
  refine ContinuousOn.mul (ContinuousOn.div ?_ ?_ fun q hq ↦ ?_)
    (Real.continuous_arsinh.continuousOn.comp harg (Set.mapsTo_univ _ _))
  · exact ((((continuous_const.mul
      ((hxp_cont.comp continuous_fst).sub (hxm_cont.comp continuous_fst))).mul
      (Real.continuous_sin.comp continuous_snd)).mul
      (Real.continuous_cos.comp continuous_snd))).continuousOn
  · exact ((continuous_const.sub hx_cont).mul
      (((continuous_const.mul hx_cont).sub continuous_const).sqrt)).continuousOn
  · exact mul_ne_zero (hbd q hq).2.1.ne' (Real.sqrt_pos.mpr (hbd q hq).1).ne'

/-- Continuity of `areaWP` on the closed ray `[P_reg, ∞)`. -/
theorem continuousOn_areaWP_Ici : ContinuousOn areaWP (Set.Ici PReg) := by
  let G : ℝ × ℝ → ℝ := fun q ↦ areaWPTrigIntegrand q.2 (tanhPerim q.1)
  have hG := continuousOn_areaWPTrigIntegrand_Ici
  have hcont_int :
      ContinuousOn (fun P ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2), G (P, θ)) (Set.Ici PReg) := by
    intro P₀ hP₀
    have hK_sub : Set.Icc PReg (P₀ + 1) ×ˢ Set.Icc (0 : ℝ) (Real.pi / 2) ⊆
        Set.Ici PReg ×ˢ Set.Icc (0 : ℝ) (Real.pi / 2) :=
      Set.prod_mono Set.Icc_subset_Ici_self Subset.rfl
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (hG.mono hK_sub)
    have hnhds : Set.Iio (P₀ + 1) ∩ Set.Ici PReg ∈ 𝓝[Set.Ici PReg] P₀ := by
      rw [Set.inter_comm]
      exact inter_mem_nhdsWithin (Set.Ici PReg) (isOpen_Iio.mem_nhds (by linarith : P₀ < P₀ + 1))
    refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ ↦ C)
      ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [self_mem_nhdsWithin] with P hP
      have hslice : ContinuousOn (fun θ ↦ G (P, θ)) (Set.Icc 0 (Real.pi / 2)) :=
        hG.comp (continuous_const.prodMk continuous_id).continuousOn fun θ hθ ↦ ⟨hP, hθ⟩
      rw [← Set.uIcc_of_le Real.pi_div_two_pos.le] at hslice
      exact (hslice.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · filter_upwards [hnhds] with P ⟨hPlt, hPge⟩
      refine Filter.Eventually.of_forall fun θ hθ ↦ ?_
      rw [Set.uIoc_of_le Real.pi_div_two_pos.le] at hθ
      exact hC (P, θ) ⟨⟨hPge, hPlt.le⟩, ⟨hθ.1.le, hθ.2⟩⟩
    · refine Filter.Eventually.of_forall fun θ hθ ↦ ?_
      rw [Set.uIoc_of_le Real.pi_div_two_pos.le] at hθ
      exact (hG.comp (continuous_id.prodMk continuous_const).continuousOn
        fun P hP ↦ ⟨hP, ⟨hθ.1.le, hθ.2⟩⟩) P₀ hP₀
  exact hcont_int.congr fun P hP ↦ areaWP_eq_trig hP

/-- Continuity of `actionJ` on the closed ray `[P_reg, ∞)`. -/
theorem continuousOn_actionJ_Ici : ContinuousOn actionJ (Set.Ici PReg) := by
  have heq : actionJ = fun P ↦ areaWP P / (4 * Real.pi) := funext actionJ_def
  rw [heq]; exact continuousOn_areaWP_Ici.div_const (4 * Real.pi)

private lemma integral_inv_sqrt_sq_add_sq {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α) :
    ∫ u in (0 : ℝ)..(Real.pi / 2), (Real.sqrt (ε ^ 2 + α ^ 2 * u ^ 2))⁻¹ =
      (1 / α) * Real.arsinh (α * (Real.pi / 2) / ε) := by
  let F : ℝ → ℝ := fun u ↦ (1 / α) * Real.arsinh (α * u / ε)
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt F (Real.sqrt (ε ^ 2 + α ^ 2 * u ^ 2))⁻¹ u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ ↦ α * t / ε) (α / ε) u := by
      simpa using ((hasDerivAt_id u).const_mul α).div_const ε
    have hd := ((Real.hasDerivAt_arsinh (α * u / ε)).comp u h1).const_mul (1 / α)
    refine hd.congr_deriv ?_
    have hrad : ε * Real.sqrt (1 + (α * u / ε) ^ 2) = Real.sqrt (ε ^ 2 + α ^ 2 * u ^ 2) := by
      calc ε * Real.sqrt (1 + (α * u / ε) ^ 2)
          = Real.sqrt (ε ^ 2) * Real.sqrt (1 + (α * u / ε) ^ 2) := by rw [Real.sqrt_sq hε.le]
        _ = Real.sqrt (ε ^ 2 * (1 + (α * u / ε) ^ 2)) :=
            (Real.sqrt_mul (sq_nonneg ε) _).symm
        _ = Real.sqrt (ε ^ 2 + α ^ 2 * u ^ 2) := by congr 1; field_simp [hε.ne']
    have hpos1 : 0 < Real.sqrt (1 + (α * u / ε) ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [← hrad]
    field_simp [hα.ne', hε.ne', hpos1.ne']
  have hcont : Continuous (fun u : ℝ ↦ (Real.sqrt (ε ^ 2 + α ^ 2 * u ^ 2))⁻¹) := by
    refine Continuous.inv₀ (by fun_prop) fun u ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 _)]
  simp [F]

private lemma neg_log_one_sub_tanhPerim_sq {P : ℝ} (hP : 0 ≤ P) :
    1 - tanhPerim P ^ 2 = (Real.cosh (P / 16) ^ 2)⁻¹ ∧
      P / 8 - 2 * Real.log 2 ≤ -Real.log (1 - tanhPerim P ^ 2) ∧
      -Real.log (1 - tanhPerim P ^ 2) ≤ P / 8 := by
  have hc : 0 < Real.cosh (P / 16) := Real.cosh_pos _
  have h1T : 1 - tanhPerim P ^ 2 = (Real.cosh (P / 16) ^ 2)⁻¹ := by
    rw [tanhPerim_def, Real.one_sub_tanh_sq, one_div]
  have hlog : -Real.log (1 - tanhPerim P ^ 2) = 2 * Real.log (Real.cosh (P / 16)) := by
    rw [h1T, Real.log_inv, neg_neg, Real.log_pow]; norm_num
  have hy : 0 ≤ P / 16 := by linarith
  have hexp_neg : Real.exp (-(P / 16)) ≤ Real.exp (P / 16) := Real.exp_le_exp.mpr (by linarith)
  have hcosh_le : Real.cosh (P / 16) ≤ Real.exp (P / 16) := by
    rw [Real.cosh_eq]; linarith
  have hcosh_ge : Real.exp (P / 16) / 2 < Real.cosh (P / 16) := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-(P / 16))]
  have hlog_le : Real.log (Real.cosh (P / 16)) ≤ P / 16 := by
    calc Real.log (Real.cosh (P / 16)) ≤ Real.log (Real.exp (P / 16)) :=
        Real.log_le_log hc hcosh_le
      _ = P / 16 := Real.log_exp _
  have hlog_ge : P / 16 - Real.log 2 ≤ Real.log (Real.cosh (P / 16)) := by
    have h1 := Real.log_le_log (by positivity) hcosh_ge.le
    rw [Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp] at h1
    exact h1
  exact ⟨h1T, by linarith, by linarith⟩

private lemma QPlus_eq_integral_sub_pi_div_two {T : ℝ} (hT0 : TReg < T) (hT1 : T < 1) :
    QPlus T = ∫ u in (0 : ℝ)..(Real.pi / 2), deriv (fun t ↦ QVarTrig t T) (Real.pi / 2 - u) := by
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun t ↦ deriv (fun s ↦ QVarTrig s T) t) (Real.pi / 2) (a := 0) (b := Real.pi / 2)
  simp only [sub_self, sub_zero] at hsub
  rw [QPlus_eq_QVarTrig hT0, show QVarTrig (Real.pi / 2) T =
      QVarTrig (Real.pi / 2) T - QVarTrig 0 T by simp [QVarTrig_zero],
    QVarTrig_eq_integral hT0.le hT1]
  exact hsub.symm

private lemma sq_sub_orbitXTrig_pi_div_two_sub (u T : ℝ) :
    T ^ 2 - orbitXTrig (Real.pi / 2 - u) T =
      (T ^ 2 - xPlus T) + (xPlus T - xMinus T) * Real.sin u ^ 2 := by
  rw [orbitXTrig_def, Real.sin_pi_div_two_sub]
  linear_combination -(xPlus T - xMinus T) * Real.sin_sq_add_cos_sq u

/-- Linear upper bound `Q_+(tanh(P / 16)) ≤ P + 15` for `P ≥ P_reg`. -/
theorem QPlus_tanhPerim_le {P : ℝ} (hP : PReg ≤ P) : QPlus (tanhPerim P) ≤ P + 15 := by
  rcases eq_or_lt_of_le hP with rfl | hP_gt
  · rw [tanhPerim_PReg, QPlus_def, xPlus_TReg, ← xMinus_TReg, QVar_xMinus]
    linarith [PReg_pos]
  · set T := tanhPerim P
    have hT0 := tanhPerim_gt_TReg_of_lt hP_gt
    have hT1 := tanhPerim_lt_one_of_real P
    have hT_pos := lt_trans TReg_pos hT0
    have hP_pos : 0 < P := lt_trans PReg_pos hP_gt
    by_cases hT : T ^ 2 ≤ 11 / 12
    · have hbd : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
          deriv (fun t ↦ QVarTrig t T) θ ≤ 6 * Real.sqrt 2 := fun θ _ ↦ by
        have hlt := deriv_QVarTrig_lt_sqrt hT0.le hT1 θ
        have h112 : (1 / 12 : ℝ) ^ 2 < T ^ 2 - orbitXTrig θ T := by
          have h1T : 1 / 12 ≤ 1 - T ^ 2 := by linarith
          have h2 : (1 / 12 : ℝ) ^ 2 ≤ (1 - T ^ 2) ^ 2 := by nlinarith
          have hx := orbitXTrig_mem_Icc (T := T) θ
          have h3 := one_sub_sq_sq_lt_sq_sub_xPlus hT0.le hT1
          linarith [hx.2]
        have hs_ge : 1 / 12 ≤ Real.sqrt (T ^ 2 - orbitXTrig θ T) := by
          nlinarith [Real.sqrt_nonneg (T ^ 2 - orbitXTrig θ T),
            Real.sq_sqrt (by positivity : 0 ≤ T ^ 2 - orbitXTrig θ T)]
        have hdiv : (Real.sqrt 2 / 2) / Real.sqrt (T ^ 2 - orbitXTrig θ T) ≤ 6 * Real.sqrt 2 := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith [Real.sqrt_nonneg 2]
        exact hlt.le.trans hdiv
      have hint : ∫ t in (0 : ℝ)..(Real.pi / 2), deriv (fun s ↦ QVarTrig s T) t ≤
          ∫ _t in (0 : ℝ)..(Real.pi / 2), (6 * Real.sqrt 2 : ℝ) :=
        intervalIntegral.integral_mono_on Real.pi_div_two_pos.le
          ((continuous_deriv_QVarTrig hT0.le hT1).intervalIntegrable 0 (Real.pi / 2))
          intervalIntegrable_const hbd
      have hQ_eq : QVarTrig (Real.pi / 2) T =
          ∫ t in (0 : ℝ)..(Real.pi / 2), deriv (fun s ↦ QVarTrig s T) t := by
        have hi := QVarTrig_eq_integral (a := 0) (b := Real.pi / 2) hT0.le hT1
        rw [QVarTrig_zero, sub_zero] at hi
        exact hi
      rw [← hQ_eq] at hint
      rw [QPlus_eq_QVarTrig hT0]
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
      have hs2 : Real.sqrt 2 < 3 / 2 := by nlinarith [sqrt_two_sq, Real.sqrt_nonneg 2]
      have h15 : (Real.pi / 2) * (6 * Real.sqrt 2) ≤ 15 := by
        nlinarith [Real.pi_lt_d2, Real.pi_pos]
      linarith
    · push Not at hT
      have hT_ge := hT.le
      set ε := 1 - T ^ 2
      set α := 2 / (Real.sqrt 3 * Real.pi)
      have hε : 0 < ε := by nlinarith
      have hα : 0 < α := by positivity
      have hε_le : ε ≤ 1 / 12 := by linarith
      have hbd : ∀ u ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
          deriv (fun t ↦ QVarTrig t T) (Real.pi / 2 - u) ≤
            (Real.sqrt 2 / 2) * (Real.sqrt (ε ^ 2 + α ^ 2 * u ^ 2))⁻¹ := fun u hu ↦ by
        have hlt := deriv_QVarTrig_lt_sqrt hT0.le hT1 (Real.pi / 2 - u)
        have hsin : (2 / Real.pi) * u ≤ Real.sin u := Real.mul_le_sin hu.1 hu.2
        have hsin_sq : (4 / Real.pi ^ 2) * u ^ 2 ≤ Real.sin u ^ 2 := by
          have hu0 : 0 ≤ u := hu.1
          have hnn : 0 ≤ (2 / Real.pi) * u := by positivity
          have h1 : ((2 / Real.pi) * u) ^ 2 ≤ Real.sin u ^ 2 := by nlinarith
          rw [mul_pow, div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at h1
          exact h1
        have hxd : 1 / 3 < xPlus T - xMinus T := xPlus_sub_xMinus_gt_one_third hT_pos hT_ge
        have hxp : ε ^ 2 < T ^ 2 - xPlus T := one_sub_sq_sq_lt_sq_sub_xPlus hT0.le hT1
        have hrad : ε ^ 2 + α ^ 2 * u ^ 2 ≤ T ^ 2 - orbitXTrig (Real.pi / 2 - u) T := by
          rw [sq_sub_orbitXTrig_pi_div_two_sub]
          have hα_sq : α ^ 2 = (1 / 3 : ℝ) * (4 / Real.pi ^ 2) := by
            dsimp [α]; rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
          have hprod : (1 / 3 : ℝ) * ((4 / Real.pi ^ 2) * u ^ 2) ≤
              (xPlus T - xMinus T) * Real.sin u ^ 2 := by
            nlinarith [sq_nonneg (Real.sin u)]
          calc ε ^ 2 + α ^ 2 * u ^ 2
              = ε ^ 2 + (1 / 3 : ℝ) * ((4 / Real.pi ^ 2) * u ^ 2) := by rw [hα_sq]; ring
            _ ≤ (T ^ 2 - xPlus T) + (xPlus T - xMinus T) * Real.sin u ^ 2 := by linarith
        have hs_le : Real.sqrt (ε ^ 2 + α ^ 2 * u ^ 2) ≤
            Real.sqrt (T ^ 2 - orbitXTrig (Real.pi / 2 - u) T) := Real.sqrt_le_sqrt hrad
        have hinv := div_le_div_of_nonneg_left (by positivity : 0 ≤ Real.sqrt 2 / 2)
          (Real.sqrt_pos.mpr (by positivity : 0 < ε ^ 2 + α ^ 2 * u ^ 2)) hs_le
        rw [div_eq_mul_inv] at hinv
        exact hlt.le.trans hinv
      have hcont_rhs : Continuous fun u : ℝ ↦
          (Real.sqrt 2 / 2) * (Real.sqrt (ε ^ 2 + α ^ 2 * u ^ 2))⁻¹ :=
        continuous_const.mul (Continuous.inv₀ (by fun_prop) fun u ↦
          (Real.sqrt_pos.mpr (by positivity)).ne')
      have hint :
          ∫ u in (0 : ℝ)..(Real.pi / 2), deriv (fun t ↦ QVarTrig t T) (Real.pi / 2 - u) ≤
          ∫ u in (0 : ℝ)..(Real.pi / 2),
            (Real.sqrt 2 / 2) * (Real.sqrt (ε ^ 2 + α ^ 2 * u ^ 2))⁻¹ :=
        intervalIntegral.integral_mono_on Real.pi_div_two_pos.le
          (((continuous_deriv_QVarTrig hT0.le hT1).comp
            (continuous_const.sub continuous_id)).intervalIntegrable 0 (Real.pi / 2))
          (hcont_rhs.intervalIntegrable 0 (Real.pi / 2)) hbd
      rw [← QPlus_eq_integral_sub_pi_div_two hT0 hT1, intervalIntegral.integral_const_mul,
        integral_inv_sqrt_sq_add_sq hε hα] at hint
      have harg_eq : α * (Real.pi / 2) / ε = (Real.sqrt 3 * ε)⁻¹ := by
        dsimp [α]; field_simp [Real.pi_ne_zero, hε.ne']
      have hy_ge : 1 ≤ (Real.sqrt 3 * ε)⁻¹ := by
        have hs3 : Real.sqrt 3 < 2 := by
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
        have hprod : Real.sqrt 3 * ε ≤ 1 := by nlinarith
        exact (one_le_inv₀ (by positivity)).mpr hprod
      have harsinh_le : Real.arsinh (Real.sqrt 3 * ε)⁻¹ ≤ Real.log 3 - Real.log ε := by
        set y := (Real.sqrt 3 * ε)⁻¹
        have hy_pos : 0 < y := by positivity
        have hrad : 1 + y ^ 2 ≤ (2 * y) ^ 2 := by nlinarith
        have hsum : y + Real.sqrt (1 + y ^ 2) ≤ 3 * y := by
          nlinarith [Real.sqrt_le_sqrt hrad, Real.sqrt_sq (by positivity : 0 ≤ 2 * y)]
        rw [Real.arsinh]
        calc Real.log (y + Real.sqrt (1 + y ^ 2)) ≤ Real.log (3 * y) :=
            Real.log_le_log (by positivity) hsum
          _ ≤ Real.log (3 * ε⁻¹) := by
            gcongr; dsimp [y]
            have hs3_ge : 1 ≤ Real.sqrt 3 := by
              nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
            exact inv_anti₀ hε (by nlinarith)
          _ = Real.log 3 - Real.log ε := by
            rw [Real.log_mul (by norm_num) (inv_ne_zero hε.ne'), Real.log_inv]; ring
      have hlog3 : Real.log 3 < 2 := by
        have h3 : (3 : ℝ) < Real.exp 2 := by
          have he : 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
        calc Real.log 3 < Real.log (Real.exp 2) := Real.log_lt_log (by norm_num) h3
          _ = 2 := Real.log_exp 2
      have hlog_ε : -Real.log ε ≤ P / 8 := (neg_log_one_sub_tanhPerim_sq hP_pos.le).2.2
      have hpref : (Real.sqrt 2 / 2) * (1 / α) < 3 := by
        dsimp [α]
        have hs2 : Real.sqrt 2 < 3 / 2 := by nlinarith [sqrt_two_sq, Real.sqrt_nonneg 2]
        have hs3 : Real.sqrt 3 < 2 := by
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
        have hs23 : Real.sqrt 2 * Real.sqrt 3 < 3 := by
          nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 3]
        have hpi : Real.pi < 3.15 := Real.pi_lt_d2
        have h1 : (Real.sqrt 2 / 2) * (1 / (2 / (Real.sqrt 3 * Real.pi))) =
            Real.sqrt 2 * Real.sqrt 3 * Real.pi / 4 := by
          field_simp [Real.pi_ne_zero]; ring
        rw [h1]
        nlinarith [Real.pi_pos, mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg 3)]
      have hrhs :
          (Real.sqrt 2 / 2) * ((1 / α) * Real.arsinh (α * (Real.pi / 2) / ε)) ≤ P + 15 := by
        rw [harg_eq]
        have hlog_nn : 0 ≤ Real.log 3 - Real.log ε := by
          have : 0 ≤ Real.arsinh (Real.sqrt 3 * ε)⁻¹ := Real.arsinh_nonneg_iff.mpr (by positivity)
          linarith
        nlinarith [mul_nonneg (by positivity : 0 ≤ Real.sqrt 2 / 2) (by positivity : 0 ≤ 1 / α)]
      exact hint.trans hrhs

/-- Linear lower bound `P / 20 - 2 ≤ Q_+(tanh(P / 16))` for `P ≥ P_reg`. -/
theorem le_QPlus_tanhPerim {P : ℝ} (hP : PReg ≤ P) :
    P / 20 - 2 ≤ QPlus (tanhPerim P) := by
  have hP_pos : 0 < P := lt_of_lt_of_le PReg_pos hP
  set T := tanhPerim P
  have hT_pos : 0 < T := by
    dsimp [T]
    rw [tanhPerim_def, Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by linarith)) (Real.cosh_pos _)
  have hT1 := tanhPerim_lt_one_of_real P
  by_cases hT : T ^ 2 < 11 / 12
  · have hP_lt32 : P < 32 := by
      have hcosh2 : 12 < Real.cosh 2 ^ 2 := by
        have he1 : 2.7 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have he2 : 7.29 < Real.exp 2 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
        have hc2 : 3.645 < Real.cosh 2 := by
          rw [Real.cosh_eq]; linarith [Real.exp_pos (-2)]
        nlinarith
      have htanh2_sq : 11 / 12 < Real.tanh 2 ^ 2 := by
        have h1 : 1 - Real.tanh 2 ^ 2 = 1 / Real.cosh 2 ^ 2 := Real.one_sub_tanh_sq (2 : ℝ)
        have h2 : 1 / Real.cosh 2 ^ 2 < 1 / 12 := one_div_lt_one_div_of_lt (by norm_num) hcosh2
        linarith
      have hT_lt_tanh2 : Real.tanh (P / 16) < Real.tanh 2 := by
        rw [← tanhPerim_def]
        have htanh_pos : 0 < Real.tanh 2 := by
          rw [Real.tanh_eq_sinh_div_cosh]
          exact div_pos (Real.sinh_pos_iff.mpr two_pos) (Real.cosh_pos 2)
        nlinarith
      linarith [Real.tanh_strictMono.lt_iff_lt.mp hT_lt_tanh2]
    have hQ_nn : 0 ≤ QPlus T := by
      rcases eq_or_lt_of_le hP with rfl | hP_gt
      · rw [show T = TReg from tanhPerim_PReg, QPlus_def, xPlus_TReg, ← xMinus_TReg, QVar_xMinus]
      · exact (QPlus_pos (tanhPerim_gt_TReg_of_lt hP_gt) hT1).le
    linarith
  · push Not at hT
    have hT0 := TReg_lt_of_eleven_div_twelve_le_sq hT_pos hT
    set ε := Real.sqrt 2 * (1 - T ^ 2)
    set α := (Real.sqrt 2)⁻¹
    have h1T : 0 < 1 - T ^ 2 := by nlinarith
    have hε : 0 < ε := by positivity
    have hα : 0 < α := by positivity
    have hbd : ∀ u ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
        (Real.sqrt 2 / 5) * (Real.sqrt (ε ^ 2 + α ^ 2 * u ^ 2))⁻¹ ≤
          deriv (fun t ↦ QVarTrig t T) (Real.pi / 2 - u) := fun u hu ↦ by
      have hgt := deriv_QVarTrig_gt_tight hT0.le hT1 (Real.pi / 2 - u)
      have hsin : Real.sin u ^ 2 ≤ u ^ 2 := by
        have hs := Real.sin_le hu.1
        have hnn := Real.sin_nonneg_of_nonneg_of_le_pi hu.1 (by linarith [hu.2, Real.pi_pos])
        nlinarith
      have hxd : xPlus T - xMinus T < 1 / 2 := by
        linarith [xPlus_lt_one hT0.le hT1, half_lt_xMinus hT0.le hT1]
      have hxp : T ^ 2 - xPlus T < ε ^ 2 := by
        have h := sq_sub_xPlus_lt_two_mul_sq hT_pos hT hT1
        have heq : ε ^ 2 = 2 * (1 - T ^ 2) ^ 2 := by dsimp [ε]; rw [mul_pow, sqrt_two_sq]
        linarith
      have hrad : T ^ 2 - orbitXTrig (Real.pi / 2 - u) T ≤ ε ^ 2 + α ^ 2 * u ^ 2 := by
        rw [sq_sub_orbitXTrig_pi_div_two_sub]
        have hα_sq : α ^ 2 = 1 / 2 := by dsimp [α]; rw [inv_pow, sqrt_two_sq, one_div]
        nlinarith [sq_nonneg (Real.sin u)]
      have hs_le : Real.sqrt (T ^ 2 - orbitXTrig (Real.pi / 2 - u) T) ≤
          Real.sqrt (ε ^ 2 + α ^ 2 * u ^ 2) := Real.sqrt_le_sqrt hrad
      have hs_pos : 0 < Real.sqrt (T ^ 2 - orbitXTrig (Real.pi / 2 - u) T) :=
        Real.sqrt_pos.mpr (orbit_uv_bounds hT0.le hT1 (Real.pi / 2 - u)).1
      have hinv := div_le_div_of_nonneg_left (by positivity : 0 ≤ Real.sqrt 2 / 5) hs_pos hs_le
      rw [div_eq_mul_inv] at hinv
      exact hinv.trans hgt.le
    have hcont_lhs : Continuous fun u : ℝ ↦
        (Real.sqrt 2 / 5) * (Real.sqrt (ε ^ 2 + α ^ 2 * u ^ 2))⁻¹ :=
      continuous_const.mul (Continuous.inv₀ (by fun_prop) fun u ↦
        (Real.sqrt_pos.mpr (by positivity)).ne')
    have hint :
        ∫ u in (0 : ℝ)..(Real.pi / 2),
          (Real.sqrt 2 / 5) * (Real.sqrt (ε ^ 2 + α ^ 2 * u ^ 2))⁻¹ ≤
        ∫ u in (0 : ℝ)..(Real.pi / 2), deriv (fun t ↦ QVarTrig t T) (Real.pi / 2 - u) :=
      intervalIntegral.integral_mono_on Real.pi_div_two_pos.le
        (hcont_lhs.intervalIntegrable 0 (Real.pi / 2))
        (((continuous_deriv_QVarTrig hT0.le hT1).comp
          (continuous_const.sub continuous_id)).intervalIntegrable 0 (Real.pi / 2)) hbd
    rw [← QPlus_eq_integral_sub_pi_div_two hT0 hT1, intervalIntegral.integral_const_mul,
      integral_inv_sqrt_sq_add_sq hε hα] at hint
    have hpref : (Real.sqrt 2 / 5) * (1 / α) = 2 / 5 := by
      dsimp [α]; rw [one_div, inv_inv]; linarith [sqrt_two_sq]
    have harg_eq : α * (Real.pi / 2) / ε = Real.pi / (4 * (1 - T ^ 2)) := by
      dsimp [α, ε]
      have hs2 : Real.sqrt 2 ≠ 0 := by positivity
      field_simp [hs2, h1T.ne']
      rw [sqrt_two_sq]; ring
    have harsinh_ge : -Real.log (1 - T ^ 2) ≤ Real.arsinh (Real.pi / (4 * (1 - T ^ 2))) := by
      set y := Real.pi / (4 * (1 - T ^ 2))
      have hy_pos : 0 < y := by positivity
      have hsum : 2 * y ≤ y + Real.sqrt (1 + y ^ 2) := by
        have h1 : y ≤ Real.sqrt (1 + y ^ 2) := by
          nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1 + y ^ 2), Real.sqrt_nonneg (1 + y ^ 2)]
        linarith
      have hpi2 : 0 ≤ Real.log (Real.pi / 2) := Real.log_nonneg (by linarith [Real.two_le_pi])
      rw [Real.arsinh]
      calc -Real.log (1 - T ^ 2) ≤ Real.log (Real.pi / 2) - Real.log (1 - T ^ 2) := by linarith
        _ = Real.log (2 * y) := by
          rw [show 2 * y = (Real.pi / 2) / (1 - T ^ 2) by dsimp [y]; field_simp [h1T.ne']; ring,
            Real.log_div (by positivity) h1T.ne']
        _ ≤ Real.log (y + Real.sqrt (1 + y ^ 2)) := Real.log_le_log (by positivity) hsum
    have hlog2_lt : Real.log 2 < 1 := by
      have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log two_pos h2
        _ = 1 := Real.log_exp 1
    have hlog_ge := (neg_log_one_sub_tanhPerim_sq hP_pos.le).2.1
    rw [show (Real.sqrt 2 / 5) * ((1 / α) * Real.arsinh (α * (Real.pi / 2) / ε)) =
        ((Real.sqrt 2 / 5) * (1 / α)) * Real.arsinh (α * (Real.pi / 2) / ε) by ring,
      hpref, harg_eq] at hint
    linarith

/-- Two-sided linear asymptotic bounds on `Q_+(tanh(P / 16))` for `P ≥ P_reg`. -/
theorem exists_linear_bounds_QPlus_tanhPerim :
    ∃ c₁ > 0, ∃ c₂ : ℝ, ∃ C₁ > 0, ∃ C₂ : ℝ, ∀ P ≥ PReg,
      c₁ * P - c₂ ≤ QPlus (tanhPerim P) ∧ QPlus (tanhPerim P) ≤ C₁ * P + C₂ :=
  ⟨1 / 20, by norm_num, 2, 1, by norm_num, 15, fun P hP ↦
    ⟨by linarith [le_QPlus_tanhPerim hP], by linarith [QPlus_tanhPerim_le hP]⟩⟩

/-- Divergence `Q_+(tanh(P / 16)) → +∞` as `P → +∞`. -/
theorem tendsto_QPlus_tanhPerim_atTop :
    Tendsto (fun P ↦ QPlus (tanhPerim P)) atTop atTop := by
  have hlin : Tendsto (fun P : ℝ ↦ P / 20 - 2) atTop atTop :=
    (tendsto_id.atTop_div_const (by norm_num)).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop PReg] with P hP
  exact le_QPlus_tanhPerim hP

/-- Quadratic lower bound `c₄ P² - c₅ ≤ J(P)` for `P ≥ P_reg` with `c₄ > 0`. -/
theorem exists_quadratic_le_actionJ :
    ∃ c₄ > 0, ∃ c₅ : ℝ, ∀ P ≥ PReg, c₄ * P ^ 2 - c₅ ≤ actionJ P := by
  let c₄ : ℝ := 1 / (160 * Real.pi)
  let c₅ : ℝ := c₄ * 80 ^ 2
  have hc₄ : 0 < c₄ := by positivity
  have hPReg_lt : PReg < 80 := by
    have h12 : 5 + 4 * Real.sqrt 2 < 12 := by
      have hs : Real.sqrt 2 < 3 / 2 := by nlinarith [sqrt_two_sq, Real.sqrt_nonneg 2]
      linarith
    have harc : Real.arcosh (5 + 4 * Real.sqrt 2) < 5 := by
      have he : 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have he5 : 32 < Real.exp 5 := by
        have he2 : 4 < Real.exp 2 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
        have he4 : 16 < Real.exp 4 := by
          rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]; nlinarith
        rw [show (5 : ℝ) = 4 + 1 by norm_num, Real.exp_add]; nlinarith
      have hc5 : 16 < Real.cosh 5 := by
        rw [Real.cosh_eq]; linarith [Real.exp_pos (-5)]
      have harg_ge : 1 ≤ 5 + 4 * Real.sqrt 2 := by linarith [Real.sqrt_nonneg 2]
      have harc_ge : 0 ≤ Real.arcosh (5 + 4 * Real.sqrt 2) := Real.arcosh_nonneg harg_ge
      by_contra hge
      push Not at hge
      have hcosh_le : Real.cosh 5 ≤ Real.cosh (Real.arcosh (5 + 4 * Real.sqrt 2)) :=
        Real.cosh_strictMonoOn.monotoneOn (by norm_num) harc_ge hge
      rw [Real.cosh_arcosh harg_ge] at hcosh_le
      linarith
    rw [PReg_def]; linarith
  let g : ℝ → ℝ := fun P ↦ actionJ P - c₄ * P ^ 2
  have hcont : ContinuousOn g (Set.Ici 80) :=
    (continuousOn_actionJ_Ici.mono (fun P hP ↦ le_trans hPReg_lt.le hP)).sub
      (continuous_const.mul (continuous_pow 2)).continuousOn
  have hderiv : ∀ P ∈ interior (Set.Ici (80 : ℝ)),
      HasDerivWithinAt g (QPlus (tanhPerim P) / (2 * Real.pi) - 2 * c₄ * P)
        (interior (Set.Ici (80 : ℝ))) P := fun P hP ↦ by
    rw [interior_Ici] at hP
    have hP_reg : PReg < P := lt_trans hPReg_lt hP
    have hJ := hasDerivAt_actionJ hP_reg
    have hq := (hasDerivAt_pow 2 P).const_mul c₄
    exact ((hJ.sub hq).congr_deriv (by ring)).hasDerivWithinAt
  have hnn : ∀ P ∈ interior (Set.Ici (80 : ℝ)),
      0 ≤ QPlus (tanhPerim P) / (2 * Real.pi) - 2 * c₄ * P := fun P hP ↦ by
    rw [interior_Ici, Set.mem_Ioi] at hP
    have hQ := le_QPlus_tanhPerim (lt_trans hPReg_lt hP).le
    have hQ40 : P / 40 ≤ QPlus (tanhPerim P) := by linarith
    have hdiv : P / (80 * Real.pi) ≤ QPlus (tanhPerim P) / (2 * Real.pi) := by
      rw [show P / (80 * Real.pi) = (P / 40) / (2 * Real.pi) by ring]
      exact div_le_div_of_nonneg_right hQ40 (by positivity)
    have h2c : 2 * c₄ * P = P / (80 * Real.pi) := by dsimp [c₄]; ring
    linarith
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 80) hcont hderiv hnn
  refine ⟨c₄, hc₄, c₅, fun P hP ↦ ?_⟩
  rcases le_or_gt 80 P with h80 | h80
  · have hg := hmono (le_rfl : (80 : ℝ) ∈ Set.Ici 80) h80 h80
    have hJ80 : 0 ≤ actionJ 80 := by
      rw [actionJ_def]; exact div_nonneg (areaWP_nonneg hPReg_lt.le) (by positivity)
    dsimp [g, c₅] at hg ⊢; linarith
  · have hJnn : 0 ≤ actionJ P := by
      rw [actionJ_def]; exact div_nonneg (areaWP_nonneg hP) (by positivity)
    have hP_sq : P ^ 2 ≤ 80 ^ 2 := by nlinarith [PReg_pos]
    have hc_le : c₄ * P ^ 2 ≤ c₅ := by dsimp [c₅]; nlinarith
    linarith

/-- Quadratic upper bound `J(P) ≤ C₄ P² + C₅` for `P ≥ P_reg` with `C₄ > 0`. -/
theorem exists_actionJ_le_quadratic :
    ∃ C₄ > 0, ∃ C₅ : ℝ, ∀ P ≥ PReg, actionJ P ≤ C₄ * P ^ 2 + C₅ := by
  let a := (1 : ℝ) / (4 * Real.pi)
  let b := (15 : ℝ) / (2 * Real.pi)
  let g : ℝ → ℝ := fun P ↦ a * P ^ 2 + b * P - actionJ P
  have hcont : ContinuousOn g (Set.Ici PReg) :=
    ((continuous_const.mul (continuous_pow 2)).add
      (continuous_const.mul continuous_id)).continuousOn.sub continuousOn_actionJ_Ici
  have hderiv : ∀ P ∈ interior (Set.Ici PReg),
      HasDerivWithinAt g ((P + 15 - QPlus (tanhPerim P)) / (2 * Real.pi))
        (interior (Set.Ici PReg)) P := fun P hP ↦ by
    rw [interior_Ici] at hP
    have h1 := ((hasDerivAt_pow 2 P).const_mul a).add ((hasDerivAt_id P).const_mul b)
    have h2 := h1.sub (hasDerivAt_actionJ hP)
    exact (h2.congr_deriv (by dsimp [a, b]; ring)).hasDerivWithinAt
  have hnn : ∀ P ∈ interior (Set.Ici PReg),
      0 ≤ (P + 15 - QPlus (tanhPerim P)) / (2 * Real.pi) := fun P hP ↦ by
    rw [interior_Ici, Set.mem_Ioi] at hP
    exact div_nonneg (sub_nonneg.mpr (QPlus_tanhPerim_le hP.le)) (by positivity)
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici PReg) hcont hderiv hnn
  refine ⟨1 / (2 * Real.pi), by positivity, 225 / (4 * Real.pi), fun P hP ↦ ?_⟩
  have hg := hmono (le_rfl : PReg ∈ Set.Ici PReg) hP hP
  have hg_reg : 0 ≤ g PReg := by
    dsimp [g, a, b]
    rw [actionJ_PReg, sub_zero]
    have := PReg_pos; positivity
  have hJ_le : actionJ P ≤ a * P ^ 2 + b * P := by dsimp [g] at hg; linarith
  have hsq : 15 * P ≤ P ^ 2 / 2 + 225 / 2 := by nlinarith [sq_nonneg (P - 15)]
  have hlin : b * P ≤ a * P ^ 2 + 225 / (4 * Real.pi) := by
    dsimp [a, b]
    rw [show (15 / (2 * Real.pi)) * P = (15 * P) / (2 * Real.pi) by ring,
      show (1 / (4 * Real.pi)) * P ^ 2 + 225 / (4 * Real.pi) =
        (P ^ 2 / 2 + 225 / 2) / (2 * Real.pi) by ring]
    exact div_le_div_of_nonneg_right hsq (by positivity)
  linarith [show (1 / (2 * Real.pi)) * P ^ 2 = a * P ^ 2 + a * P ^ 2 by dsimp [a]; ring]

/-- Divergence `J(P) → +∞` as `P → +∞`. -/
theorem tendsto_actionJ_atTop : Tendsto actionJ atTop atTop := by
  obtain ⟨c₄, hc₄, c₅, hbd⟩ := exists_quadratic_le_actionJ
  have hquad : Tendsto (fun P : ℝ ↦ c₄ * P ^ 2 - c₅) atTop atTop :=
    ((tendsto_pow_atTop two_ne_zero).const_mul_atTop hc₄).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' atTop ?_ hquad
  filter_upwards [eventually_ge_atTop PReg] with P hP
  exact hbd P hP

/-- Divergence `A_WP(P) → +∞` as `P → +∞`. -/
theorem tendsto_areaWP_atTop : Tendsto areaWP atTop atTop := by
  have heq : areaWP = fun P ↦ (4 * Real.pi) * actionJ P := funext fun P ↦ by
    rw [actionJ_def]; field_simp [Real.pi_ne_zero]
  rw [heq]
  exact tendsto_actionJ_atTop.const_mul_atTop (by positivity)

/-- Vanishing asymptotic ratio `Q_+(tanh(P / 16)) / J(P) → 0` as `P → +∞`. -/
theorem tendsto_QPlus_div_actionJ_atTop :
    Tendsto (fun P ↦ QPlus (tanhPerim P) / actionJ P) atTop (𝓝 0) := by
  obtain ⟨c₄, hc₄, c₅, hJ⟩ := exists_quadratic_le_actionJ
  have hnum_inv : Tendsto (fun P : ℝ ↦ 1 / P + 15 / P ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun P : ℝ ↦ 1 / P) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_inv_atTop_zero
    have h2 : Tendsto (fun P : ℝ ↦ 15 / P ^ 2) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)).const_mul (15 : ℝ)
    simpa using h1.add h2
  have hden_lim : Tendsto (fun P : ℝ ↦ c₄ - c₅ / P ^ 2) atTop (𝓝 c₄) := by
    have h1 : Tendsto (fun P : ℝ ↦ c₅ / P ^ 2) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)).const_mul c₅
    simpa using tendsto_const_nhds.sub h1
  have htop : Tendsto (fun P : ℝ ↦ (1 / P + 15 / P ^ 2) / (c₄ - c₅ / P ^ 2)) atTop (𝓝 0) := by
    have hdiv := hnum_inv.div hden_lim hc₄.ne'
    simpa [Pi.div_def, zero_div] using hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
  · filter_upwards [eventually_gt_atTop PReg] with P hP
    exact div_nonneg (QPlus_pos (tanhPerim_gt_TReg_of_lt hP) (tanhPerim_lt_one_of_real P)).le
      (actionJ_pos hP).le
  · have hc4_half : c₄ / 2 < c₄ := by linarith
    filter_upwards [eventually_gt_atTop (max PReg 1), eventually_gt_atTop (0 : ℝ),
        hden_lim.eventually (eventually_gt_nhds hc4_half)]
      with P hP_max hP_pos hc_pos
    have hP_reg : PReg < P := lt_of_le_of_lt (le_max_left _ _) hP_max
    have hQ_le := QPlus_tanhPerim_le hP_reg.le
    have hJ_ge := hJ P hP_reg.le
    have hden_pos : 0 < c₄ * P ^ 2 - c₅ := by
      have : c₄ * P ^ 2 - c₅ = P ^ 2 * (c₄ - c₅ / P ^ 2) := by field_simp [hP_pos.ne']
      rw [this]; exact mul_pos (sq_pos_of_pos hP_pos) (by linarith)
    have h1 : QPlus (tanhPerim P) / actionJ P ≤ (P + 15) / (c₄ * P ^ 2 - c₅) :=
      div_le_div₀ (by linarith [PReg_pos]) hQ_le hden_pos hJ_ge
    have h2 : (P + 15) / (c₄ * P ^ 2 - c₅) = (1 / P + 15 / P ^ 2) / (c₄ - c₅ / P ^ 2) := by
      field_simp [hP_pos.ne']
    linarith

end ContinuityAndGrowth

end Papers.arxiv_1608_05340
