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

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_1608_05340.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Isoperimetric Orbits and Weil–Petersson Area

Formalization of §3.2 of Nazarenko & Kulinich (`arXiv:1608.05340`), under standard Lean axioms.

## Main declarations

* Regular octagon minimum: `TReg_pos`, `TReg_lt_one`, `PReg_pos`, `tanhPerim_PReg`,
  `perimVal_aReg_alphaReg`, `perimVal_ge_PReg`, `PReg_lt_perimVal_iff`, `perimVal_dual_pair`.
* Orbit endpoints: `aMinus`, `aPlus`, `xMinus_lt_xPlus`, `half_lt_xMinus`, `xPlus_lt_sq`,
  `xMinus_mul_xPlus`.
* Corrected isoperimetric orbit parametrization & dense foliation: `orbitA`,
  `orbitTildeAlphaCorr`, `orbitAlphaCorr`, `orbit_mem_admissibleSet`, `perimVal_orbit`,
  `orbit_foliation_existsUnique`.
* Weil–Petersson area & coordinate identity: `artanh_abs_tan_div_eq_arcosh_fFunc`,
  `areaWPIntegrand`, `areaWP`, `wpDensity`, `perimSublevelSet`, `areaWP_pos`,
  `areaWP_eq_setIntegral_wpDensity`.

## Source correspondence

* `RieSurfKin.tex:306-394` (eqs. (15)–(21)).

## Formalization notes

* Eq. (19) (`RieSurfKin.tex:345-347`) omits a factor `T = tanh(P / 16)` in the numerator
  of `tildeAlpha(T, φ)`. `orbitTildeAlphaCorr` and `orbitAlphaCorr` include this factor `T`,
  which is required for perimeter invariance `perimVal (orbitA T φ) (orbitAlphaCorr T φ) = P`
  when `sin φ ≠ 0`.
-/

public section

noncomputable section

open Complex Matrix Real Set
open MeasureTheory (volume IntegrableOn)

namespace Papers.arxiv_1608_05340

open UpperHalfPlane

/-! ### 1. Regular Octagon Constants and Perimeter Minimum -/

section PerimeterMinimum

private lemma sqrt_two_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private lemma two_lt_two_mul_sqrt_two : 2 < 2 * Real.sqrt 2 := by
  have hsq : (2 : ℝ) ^ 2 < (2 * Real.sqrt 2) ^ 2 := by rw [mul_pow, sqrt_two_sq]; norm_num
  nlinarith [Real.sqrt_nonneg 2]

private lemma two_mul_sqrt_two_lt_three : 2 * Real.sqrt 2 < 3 := by
  have hsq : (2 * Real.sqrt 2) ^ 2 < (3 : ℝ) ^ 2 := by rw [mul_pow, sqrt_two_sq]; norm_num
  nlinarith [Real.sqrt_nonneg 2]

theorem TReg_pos : 0 < TReg := by
  rw [TReg_def]; exact Real.sqrt_pos.mpr (by linarith [two_lt_two_mul_sqrt_two])

theorem TReg_sq : TReg ^ 2 = 2 * Real.sqrt 2 - 2 := by
  rw [TReg_def]; exact Real.sq_sqrt (by linarith [two_lt_two_mul_sqrt_two])

theorem TReg_lt_one : TReg < 1 := by
  have hsq : TReg ^ 2 < 1 := by rw [TReg_sq]; linarith [two_mul_sqrt_two_lt_three]
  nlinarith [TReg_pos]

theorem PReg_pos : 0 < PReg := by
  rw [PReg_def]; exact mul_pos (by norm_num) (Real.arcosh_pos (by linarith [Real.sqrt_nonneg 2]))

private lemma tanh_half_sq_of_cosh (y : ℝ) :
    Real.tanh (y / 2) ^ 2 = (Real.cosh y - 1) / (Real.cosh y + 1) := by
  have hc : Real.cosh (y / 2) ≠ 0 := (Real.cosh_pos (y / 2)).ne'
  have h2 : Real.cosh y = Real.cosh (y / 2) ^ 2 + Real.sinh (y / 2) ^ 2 := by
    have h := Real.cosh_add (y / 2) (y / 2); rw [add_halves] at h; linarith
  have hid := Real.cosh_sq_sub_sinh_sq (y / 2)
  rw [Real.tanh_eq_sinh_div_cosh, show Real.cosh y - 1 = 2 * Real.sinh (y / 2) ^ 2 by linarith,
    show Real.cosh y + 1 = 2 * Real.cosh (y / 2) ^ 2 by linarith, div_pow]
  field_simp [hc]

private lemma tanhPerim_lt_one_real (P : ℝ) : tanhPerim P < 1 := by
  rw [tanhPerim_def, Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos _)]
  nlinarith [Real.cosh_sq_sub_sinh_sq (P / 16), Real.cosh_pos (P / 16)]

theorem tanhPerim_PReg : tanhPerim PReg = TReg := by
  rw [tanhPerim_def, PReg_def, show 8 * Real.arcosh (5 + 4 * Real.sqrt 2) / 16 =
    Real.arcosh (5 + 4 * Real.sqrt 2) / 2 by ring]
  have h1 : (1 : ℝ) ≤ 5 + 4 * Real.sqrt 2 := by linarith [Real.sqrt_nonneg 2]
  have hsq : Real.tanh (Real.arcosh (5 + 4 * Real.sqrt 2) / 2) ^ 2 = TReg ^ 2 := by
    rw [tanh_half_sq_of_cosh, Real.cosh_arcosh h1, TReg_sq, div_eq_iff (by positivity)]
    linear_combination -8 * sqrt_two_sq
  have hnn : 0 ≤ Real.tanh (Real.arcosh (5 + 4 * Real.sqrt 2) / 2) :=
    Real.tanh_nonneg (div_nonneg (Real.arcosh_nonneg h1) (by norm_num))
  nlinarith [TReg_pos]

private lemma aReg_sq : aReg ^ 2 = (Real.sqrt 2)⁻¹ := by
  have ha4 : aReg ^ 4 = (2 : ℝ)⁻¹ := by
    rw [aReg_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have ha_pos : 0 < aReg := by rw [aReg_def]; exact Real.rpow_pos_of_pos (by norm_num) _
  have hs2 : ((Real.sqrt 2)⁻¹) ^ 2 = (2 : ℝ)⁻¹ := by rw [inv_pow, sqrt_two_sq]
  have hsq : (aReg ^ 2) ^ 2 = ((Real.sqrt 2)⁻¹) ^ 2 := by rw [hs2, ← ha4]; ring
  nlinarith [sq_pos_of_pos ha_pos, inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]

theorem perimVal_aReg_alphaReg : perimVal aReg alphaReg = PReg := by
  rw [perimVal_def, PReg_def, alphaReg_def, bParam_def, tildeAlpha_pi_div_four, Real.cos_zero,
    mul_one]
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have ha2 : aReg ^ 2 = Real.sqrt 2 / 2 := by
    rw [aReg_sq]; field_simp [hs]; rw [sqrt_two_sq]
  have hb2 : ((Real.sqrt 2 * aReg)⁻¹) ^ 2 = Real.sqrt 2 / 2 := by
    rw [inv_pow, mul_pow, sqrt_two_sq, ha2]; field_simp [hs]; linear_combination -sqrt_two_sq
  rw [hb2, ha2]
  have hu : 0 < 1 - Real.sqrt 2 / 2 := by linarith [two_mul_sqrt_two_lt_three]
  have hsqrt : Real.sqrt ((1 - Real.sqrt 2 / 2) ^ 2 + (1 - Real.sqrt 2 / 2) ^ 2) =
      Real.sqrt 2 * (1 - Real.sqrt 2 / 2) := by
    rw [show (1 - Real.sqrt 2 / 2) ^ 2 + (1 - Real.sqrt 2 / 2) ^ 2 =
        2 * (1 - Real.sqrt 2 / 2) ^ 2 by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq hu.le]
  rw [hsqrt]; congr 2
  have hsq1 : (1 - Real.sqrt 2 / 2) ^ 2 = 3 / 2 - Real.sqrt 2 := by
    linear_combination (1 / 4 : ℝ) * sqrt_two_sq
  rw [div_eq_iff (by positivity), ← sq (1 - Real.sqrt 2 / 2), hsq1]
  ring_nf; rw [sqrt_two_sq]; ring

private lemma one_lt_perimCoshArg (p : AdmissibleParam) :
    1 < (1 - p.a ^ 2 * bParam p.a p.α ^ 2 +
      Real.sqrt ((1 - p.a ^ 2) ^ 2 + (1 - bParam p.a p.α ^ 2) ^ 2)) /
        ((1 - p.a ^ 2) * (1 - bParam p.a p.α ^ 2)) := by
  have ha1 : 0 < 1 - p.a ^ 2 := by nlinarith [p.a_pos, p.a_lt_one]
  have hb1 : 0 < 1 - bParam p.a p.α ^ 2 := by nlinarith [bParam_pos p, bParam_lt_one p]
  rw [one_lt_div (mul_pos ha1 hb1)]
  have ha0 := sq_pos_of_pos p.a_pos; have hb0 := sq_pos_of_pos (bParam_pos p)
  have hsq := Real.sqrt_pos.mpr (by positivity :
    0 < (1 - p.a ^ 2) ^ 2 + (1 - bParam p.a p.α ^ 2) ^ 2)
  nlinarith

theorem perimVal_pos (p : AdmissibleParam) : 0 < perimVal p.a p.α := by
  rw [perimVal_def]; exact mul_pos (by norm_num) (Real.arcosh_pos (one_lt_perimCoshArg p))

theorem cosh_perimVal_div_eight (p : AdmissibleParam) :
    Real.cosh (perimVal p.a p.α / 8) =
      (1 - p.a ^ 2 * bParam p.a p.α ^ 2 +
        Real.sqrt ((1 - p.a ^ 2) ^ 2 + (1 - bParam p.a p.α ^ 2) ^ 2)) /
          ((1 - p.a ^ 2) * (1 - bParam p.a p.α ^ 2)) := by
  rw [perimVal_def, show 8 * Real.arcosh _ / 8 = Real.arcosh _ by ring]
  exact Real.cosh_arcosh (one_lt_perimCoshArg p).le

theorem tanhPerim_pos (p : AdmissibleParam) : 0 < tanhPerim (perimVal p.a p.α) := by
  rw [tanhPerim_def, Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr (div_pos (perimVal_pos p) (by norm_num)))
    (Real.cosh_pos _)

theorem tanhPerim_sq_eq (p : AdmissibleParam) :
    tanhPerim (perimVal p.a p.α) ^ 2 =
      1 - (1 - p.a ^ 2) - (1 - bParam p.a p.α ^ 2) +
        Real.sqrt ((1 - p.a ^ 2) ^ 2 + (1 - bParam p.a p.α ^ 2) ^ 2) := by
  rw [tanhPerim_def, show perimVal p.a p.α / 16 = (perimVal p.a p.α / 8) / 2 by ring,
    tanh_half_sq_of_cosh, cosh_perimVal_div_eight p]
  set u := 1 - p.a ^ 2; set v := 1 - bParam p.a p.α ^ 2; set r := Real.sqrt (u ^ 2 + v ^ 2)
  have hu : 0 < u := by dsimp [u]; nlinarith [p.a_pos, p.a_lt_one]
  have hv : 0 < v := by dsimp [v]; nlinarith [bParam_pos p, bParam_lt_one p]
  have hr : r ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have h1ab : 1 - p.a ^ 2 * bParam p.a p.α ^ 2 = u + v - u * v := by dsimp [u, v]; ring
  rw [h1ab]
  have hK1 : (u + v - u * v + r) / (u * v) + 1 = (u + v + r) / (u * v) := by
    field_simp [hu.ne', hv.ne']; ring
  have hKm1 : (u + v - u * v + r) / (u * v) - 1 = (u + v + r - 2 * u * v) / (u * v) := by
    field_simp [hu.ne', hv.ne']; ring
  rw [hKm1, hK1, div_eq_iff (by positivity)]; field_simp [hu.ne', hv.ne']
  linear_combination -hr

theorem tanhPerim_lt_one (p : AdmissibleParam) : tanhPerim (perimVal p.a p.α) < 1 :=
  tanhPerim_lt_one_real (perimVal p.a p.α)

theorem a_sq_lt_tanhPerim_sq (p : AdmissibleParam) :
    p.a ^ 2 < tanhPerim (perimVal p.a p.α) ^ 2 := by
  rw [tanhPerim_sq_eq p]
  have hu : 0 < 1 - p.a ^ 2 := by nlinarith [p.a_pos, p.a_lt_one]
  have hsq : (1 - bParam p.a p.α ^ 2) ^ 2 <
      Real.sqrt ((1 - p.a ^ 2) ^ 2 + (1 - bParam p.a p.α ^ 2) ^ 2) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; nlinarith [sq_pos_of_pos hu]
  nlinarith [Real.sqrt_nonneg ((1 - p.a ^ 2) ^ 2 + (1 - bParam p.a p.α ^ 2) ^ 2)]

theorem tanhPerim_sq_sub_two_mul_a_sq_add_one_pos (p : AdmissibleParam) :
    0 < tanhPerim (perimVal p.a p.α) ^ 2 - 2 * p.a ^ 2 + 1 := by
  have ha1 : 0 < 1 - p.a ^ 2 := by nlinarith [p.a_pos, p.a_lt_one]
  linarith [a_sq_lt_tanhPerim_sq p]

private lemma bParam_sq_eq_tan (p : AdmissibleParam) :
    bParam p.a p.α ^ 2 = (1 + Real.tan p.αt ^ 2) / (2 * p.a ^ 2) := by
  rw [bParam_def, ← AdmissibleParam.αt_def, Real.tan_eq_sin_div_cos, inv_pow, mul_pow, mul_pow,
    sqrt_two_sq]
  have htrig := Real.sin_sq_add_cos_sq p.αt
  field_simp [p.cos_αt_pos.ne', p.a_pos.ne']; linear_combination -htrig

theorem tan_sq_αt_eq (p : AdmissibleParam) :
    (tanhPerim (perimVal p.a p.α) ^ 2 - p.a ^ 2) * Real.tan p.αt ^ 2 =
      tanhPerim (perimVal p.a p.α) ^ 2 *
        ((2 + tanhPerim (perimVal p.a p.α) ^ 2) * p.a ^ 2 - 2 * (p.a ^ 2) ^ 2 - 1) := by
  set T := tanhPerim (perimVal p.a p.α)
  set u := 1 - p.a ^ 2; set v := 1 - bParam p.a p.α ^ 2; set r := Real.sqrt (u ^ 2 + v ^ 2)
  have hT2 := tanhPerim_sq_eq p; have hr2 : r ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
  have hrel : 2 * (T ^ 2 - p.a ^ 2) * v = (1 - T ^ 2) * (T ^ 2 - 2 * p.a ^ 2 + 1) := by
    have hTx : T ^ 2 - p.a ^ 2 = r - v := by dsimp [u, v] at hT2 ⊢; linarith
    have h1T : 1 - T ^ 2 = u + v - r := by dsimp [u, v] at hT2 ⊢; linarith
    have hT2x : T ^ 2 - 2 * p.a ^ 2 + 1 = u - v + r := by dsimp [u, v] at hT2 ⊢; linarith
    rw [hTx, h1T, hT2x]; linear_combination hr2
  have hv_tan : 2 * p.a ^ 2 * v = 2 * p.a ^ 2 - 1 - Real.tan p.αt ^ 2 := by
    dsimp [v]; rw [bParam_sq_eq_tan p]; field_simp [p.a_pos.ne']; ring
  have hmain : (T ^ 2 - p.a ^ 2) * (2 * p.a ^ 2 - 1 - Real.tan p.αt ^ 2) =
      p.a ^ 2 * (1 - T ^ 2) * (T ^ 2 - 2 * p.a ^ 2 + 1) := by
    rw [← hv_tan]
    calc (T ^ 2 - p.a ^ 2) * (2 * p.a ^ 2 * v) = p.a ^ 2 * (2 * (T ^ 2 - p.a ^ 2) * v) := by ring
      _ = p.a ^ 2 * (1 - T ^ 2) * (T ^ 2 - 2 * p.a ^ 2 + 1) := by rw [hrel]; ring
  linear_combination -hmain

theorem tanhPerim_ge_TReg (p : AdmissibleParam) : TReg ≤ tanhPerim (perimVal p.a p.α) := by
  set T := tanhPerim (perimVal p.a p.α); set x := p.a ^ 2
  have hTx := sub_pos.mpr (a_sq_lt_tanhPerim_sq p); have hT_pos := tanhPerim_pos p
  have hcomp : 8 * ((2 + T ^ 2) * x - 2 * x ^ 2 - 1) =
      ((2 + T ^ 2) ^ 2 - 8) - (4 * x - (2 + T ^ 2)) ^ 2 := by ring
  have hlhs : 0 ≤ 8 * ((T ^ 2 - x) * Real.tan p.αt ^ 2) := by positivity
  rw [tan_sq_αt_eq p, show 8 * (T ^ 2 * ((2 + T ^ 2) * x - 2 * x ^ 2 - 1)) =
      T ^ 2 * (8 * ((2 + T ^ 2) * x - 2 * x ^ 2 - 1)) by ring, hcomp] at hlhs
  have hdisc := nonneg_of_mul_nonneg_right hlhs (sq_pos_of_pos hT_pos)
  have h8 : (2 * Real.sqrt 2) ^ 2 ≤ (2 + T ^ 2) ^ 2 := by
    rw [mul_pow, sqrt_two_sq]; linarith [sq_nonneg (4 * x - (2 + T ^ 2))]
  have h2T : 2 * Real.sqrt 2 ≤ 2 + T ^ 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hTReg_sq : TReg ^ 2 ≤ T ^ 2 := by rw [TReg_sq]; linarith
  nlinarith [TReg_pos, hT_pos]

theorem TReg_lt_tanhPerim_iff (p : AdmissibleParam) :
    TReg < tanhPerim (perimVal p.a p.α) ↔ p.a ≠ aReg ∨ p.α ≠ alphaReg := by
  set T := tanhPerim (perimVal p.a p.α); set x := p.a ^ 2
  have hTx := sub_pos.mpr (a_sq_lt_tanhPerim_sq p); have hT_pos := tanhPerim_pos p
  constructor
  · intro hlt; by_contra hreg; push Not at hreg
    have hTeq : T = TReg := by
      dsimp [T]; rw [hreg.1, hreg.2, perimVal_aReg_alphaReg, tanhPerim_PReg]
    linarith
  · intro hne; refine lt_of_le_of_ne (tanhPerim_ge_TReg p) fun hTeq ↦ ?_
    have hT_eq : T = TReg := hTeq.symm
    have hdisc0 : (2 + T ^ 2) ^ 2 - 8 = 0 := by
      rw [hT_eq, TReg_sq]; linear_combination 4 * sqrt_two_sq
    have h1 : 8 * ((T ^ 2 - x) * Real.tan p.αt ^ 2) = -(T ^ 2 * (4 * x - (2 + T ^ 2)) ^ 2) := by
      rw [tan_sq_αt_eq p]; linear_combination T ^ 2 * hdisc0
    have hx_eq : 4 * x = 2 + T ^ 2 := by
      have h2 : 0 ≤ 8 * ((T ^ 2 - x) * Real.tan p.αt ^ 2) := by positivity
      have h3 : 0 ≤ T ^ 2 * (4 * x - (2 + T ^ 2)) ^ 2 := by positivity
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp
        ((mul_eq_zero.mp (by linarith)).resolve_left (sq_pos_of_pos hT_pos).ne'))
    rw [hx_eq, sub_self, zero_pow two_ne_zero, mul_zero, neg_zero] at h1
    have ha_sq : p.a ^ 2 = aReg ^ 2 := by
      have hx' : 4 * p.a ^ 2 = 2 * Real.sqrt 2 := by
        change 4 * x = 2 + T ^ 2 at hx_eq; rw [hT_eq, TReg_sq] at hx_eq; linarith
      rw [aReg_sq]; have hs : Real.sqrt 2 ≠ 0 := by positivity
      field_simp [hs]; nlinarith [hx', sqrt_two_sq]
    have ha_pos_reg : 0 < aReg := by rw [aReg_def]; exact Real.rpow_pos_of_pos (by norm_num) _
    have ha_eq : p.a = aReg := by nlinarith [p.a_pos, ha_pos_reg]
    have htan2 : Real.tan p.αt ^ 2 = 0 :=
      (mul_eq_zero.mp (by linarith : (T ^ 2 - x) * Real.tan p.αt ^ 2 = 0)).resolve_left hTx.ne'
    have hsin : Real.sin p.αt = 0 := by
      have h := sq_eq_zero_iff.mp htan2; rw [Real.tan_eq_sin_div_cos, div_eq_zero_iff] at h
      exact h.resolve_right p.cos_αt_pos.ne'
    have hαt : p.αt = 0 := by
      by_contra hne0; rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · have hs := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hlt)
          (by linarith [p.αt_gt, Real.pi_pos])
        rw [Real.sin_neg] at hs; linarith
      · have hs := Real.sin_pos_of_pos_of_lt_pi hgt (by linarith [p.αt_lt, Real.pi_pos]); linarith
    have hα_eq : p.α = alphaReg := by
      rw [AdmissibleParam.αt_def, tildeAlpha_def] at hαt; rw [alphaReg_def]; linarith
    rcases hne with ha | hα <;> [exact ha ha_eq; exact hα hα_eq]

theorem perimVal_ge_PReg (p : AdmissibleParam) : PReg ≤ perimVal p.a p.α := by
  have h : Real.tanh (PReg / 16) ≤ Real.tanh (perimVal p.a p.α / 16) := by
    rw [← tanhPerim_def, ← tanhPerim_def, tanhPerim_PReg]; exact tanhPerim_ge_TReg p
  by_contra hgt; push Not at hgt
  linarith [Real.tanh_strictMono (by linarith : perimVal p.a p.α / 16 < PReg / 16)]

theorem PReg_lt_perimVal_iff (p : AdmissibleParam) :
    PReg < perimVal p.a p.α ↔ p.a ≠ aReg ∨ p.α ≠ alphaReg := by
  rw [← TReg_lt_tanhPerim_iff p, ← tanhPerim_PReg, tanhPerim_def, tanhPerim_def,
    Real.tanh_lt_tanh_iff]
  constructor <;> intro h <;> linarith

theorem perimVal_eq_PReg_iff (p : AdmissibleParam) :
    perimVal p.a p.α = PReg ↔ p.a = aReg ∧ p.α = alphaReg := by
  have hge := perimVal_ge_PReg p; have hlt := PReg_lt_perimVal_iff p
  constructor
  · intro heq; by_contra hne; have hne' : p.a ≠ aReg ∨ p.α ≠ alphaReg := by tauto
    linarith [hlt.mpr hne']
  · rintro ⟨ha, hα⟩; rw [ha, hα, perimVal_aReg_alphaReg]

theorem perimVal_dual_pair (p : AdmissibleParam) :
    perimVal (bParam p.a p.α) (Real.pi / 2 - p.α) = perimVal p.a p.α := by
  have hb_dual : bParam (bParam p.a p.α) (Real.pi / 2 - p.α) = p.a := by
    rw [bParam_def, bParam_def]
    have hcos_eq : Real.cos (tildeAlpha (Real.pi / 2 - p.α)) = Real.cos p.αt := by
      rw [AdmissibleParam.αt_def, tildeAlpha_def, tildeAlpha_def,
        show Real.pi / 2 - p.α - Real.pi / 4 = -(p.α - Real.pi / 4) by ring, Real.cos_neg]
    rw [hcos_eq, ← AdmissibleParam.αt_def]; field_simp [p.cos_αt_pos.ne', p.a_pos.ne']
  rw [perimVal_def, perimVal_def, hb_dual]; congr 2; ring_nf

end PerimeterMinimum

/-! ### 2. Isoperimetric Orbit Endpoints `a_±(T)` and `x_±(T)` -/

section OrbitEndpoints

/-- Minimum radial coordinate `a_-(T)` on an isoperimetric orbit (`RieSurfKin.tex`, eq. (17)). -/
def aMinus (T : ℝ) : ℝ := (1 / 2) * Real.sqrt (2 + T ^ 2 - Real.sqrt ((2 + T ^ 2) ^ 2 - 8))

/-- Maximum radial coordinate `a_+(T)` on an isoperimetric orbit (`RieSurfKin.tex`, eq. (17)). -/
def aPlus (T : ℝ) : ℝ := (1 / 2) * Real.sqrt (2 + T ^ 2 + Real.sqrt ((2 + T ^ 2) ^ 2 - 8))

theorem aMinus_def (T : ℝ) :
    aMinus T = (1 / 2) * Real.sqrt (2 + T ^ 2 - Real.sqrt ((2 + T ^ 2) ^ 2 - 8)) := by rfl

theorem aPlus_def (T : ℝ) :
    aPlus T = (1 / 2) * Real.sqrt (2 + T ^ 2 + Real.sqrt ((2 + T ^ 2) ^ 2 - 8)) := by rfl

theorem eight_le_two_add_sq_sq {T : ℝ} (hT : TReg ≤ T) : 8 ≤ (2 + T ^ 2) ^ 2 := by
  have hTsq : TReg ^ 2 ≤ T ^ 2 := by nlinarith [TReg_pos]
  rw [TReg_sq] at hTsq
  have hsq : (2 * Real.sqrt 2) ^ 2 ≤ (2 + T ^ 2) ^ 2 := by nlinarith [Real.sqrt_nonneg 2]
  rw [mul_pow, sqrt_two_sq] at hsq; linarith

theorem eight_lt_two_add_sq_sq {T : ℝ} (hT : TReg < T) : 8 < (2 + T ^ 2) ^ 2 := by
  have hTsq : TReg ^ 2 < T ^ 2 := by nlinarith [TReg_pos]
  rw [TReg_sq] at hTsq
  have hsq : (2 * Real.sqrt 2) ^ 2 < (2 + T ^ 2) ^ 2 := by nlinarith [Real.sqrt_nonneg 2]
  rw [mul_pow, sqrt_two_sq] at hsq; linarith

theorem xMinus_TReg : xMinus TReg = aReg ^ 2 := by
  rw [xMinus_def, TReg_sq, aReg_sq,
    show (2 + (2 * Real.sqrt 2 - 2)) ^ 2 - 8 = 0 by linear_combination 4 * sqrt_two_sq,
    Real.sqrt_zero, sub_zero]
  field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']; linarith [sqrt_two_sq]

theorem xPlus_TReg : xPlus TReg = aReg ^ 2 := by
  rw [xPlus_def, TReg_sq, aReg_sq,
    show (2 + (2 * Real.sqrt 2 - 2)) ^ 2 - 8 = 0 by linear_combination 4 * sqrt_two_sq,
    Real.sqrt_zero, add_zero]
  field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']; linarith [sqrt_two_sq]

theorem xMinus_lt_xPlus {T : ℝ} (hT : TReg < T) : xMinus T < xPlus T := by
  rw [xMinus_def, xPlus_def]
  linarith [Real.sqrt_pos.mpr (sub_pos.mpr (eight_lt_two_add_sq_sq hT))]

theorem xMinus_le_xPlus (T : ℝ) : xMinus T ≤ xPlus T := by
  rw [xMinus_def, xPlus_def]; linarith [Real.sqrt_nonneg ((2 + T ^ 2) ^ 2 - 8)]

theorem xMinus_add_xPlus (T : ℝ) : xMinus T + xPlus T = (2 + T ^ 2) / 2 := by
  rw [xMinus_def, xPlus_def]; ring

theorem xMinus_mul_xPlus {T : ℝ} (hT : TReg ≤ T) : xMinus T * xPlus T = 1 / 2 := by
  rw [xMinus_def, xPlus_def]
  linear_combination -(1 / 16 : ℝ) * Real.sq_sqrt (sub_nonneg.mpr (eight_le_two_add_sq_sq hT))

theorem half_lt_xMinus {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) : (1 / 2 : ℝ) < xMinus T := by
  rw [xMinus_def]
  have hT_pos := lt_of_lt_of_le TReg_pos hT0; have hT2_lt : T ^ 2 < 1 := by nlinarith
  have hd_lt : Real.sqrt ((2 + T ^ 2) ^ 2 - 8) < T ^ 2 := by
    have hsq : Real.sqrt ((2 + T ^ 2) ^ 2 - 8) ^ 2 < (T ^ 2) ^ 2 := by
      rw [Real.sq_sqrt (sub_nonneg.mpr (eight_le_two_add_sq_sq hT0))]; nlinarith
    nlinarith [Real.sqrt_nonneg ((2 + T ^ 2) ^ 2 - 8)]
  linarith

theorem xPlus_lt_sq {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) : xPlus T < T ^ 2 := by
  rw [xPlus_def]
  have hT_pos := lt_of_lt_of_le TReg_pos hT0; have hT2_lt : T ^ 2 < 1 := by nlinarith
  have hT2_ge : 2 * Real.sqrt 2 - 2 ≤ T ^ 2 := by rw [← TReg_sq]; nlinarith [TReg_pos]
  have h8 : (8 : ℝ) ^ 2 < (6 * Real.sqrt 2) ^ 2 := by rw [mul_pow, sqrt_two_sq]; norm_num
  have h3T : 0 < 3 * T ^ 2 - 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hd_lt : Real.sqrt ((2 + T ^ 2) ^ 2 - 8) < 3 * T ^ 2 - 2 := by
    have hsq : Real.sqrt ((2 + T ^ 2) ^ 2 - 8) ^ 2 < (3 * T ^ 2 - 2) ^ 2 := by
      rw [Real.sq_sqrt (sub_nonneg.mpr (eight_le_two_add_sq_sq hT0))]
      have : 0 < 8 * (1 - T ^ 2) ^ 2 := by positivity
      linarith
    nlinarith [Real.sqrt_nonneg ((2 + T ^ 2) ^ 2 - 8)]
  linarith

theorem xPlus_lt_one {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) : xPlus T < 1 := by
  have hT_pos := lt_of_lt_of_le TReg_pos hT0; exact (xPlus_lt_sq hT0 hT1).trans (by nlinarith)

theorem aMinus_sq {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) : aMinus T ^ 2 = xMinus T := by
  rw [aMinus_def, xMinus_def]; have hx : 0 < xMinus T := by linarith [half_lt_xMinus hT0 hT1]
  rw [xMinus_def] at hx; rw [mul_pow, Real.sq_sqrt (by linarith)]; ring

theorem aPlus_sq {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) : aPlus T ^ 2 = xPlus T := by
  rw [aPlus_def, xPlus_def]
  have hx : 0 < xPlus T := by linarith [half_lt_xMinus hT0 hT1, xMinus_le_xPlus T]
  rw [xPlus_def] at hx; rw [mul_pow, Real.sq_sqrt (by linarith)]; ring

theorem aMinus_pos {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) : 0 < aMinus T := by
  rw [aMinus_def]; have hx : 0 < xMinus T := by linarith [half_lt_xMinus hT0 hT1]
  rw [xMinus_def] at hx; exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith))

theorem aPlus_pos {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) : 0 < aPlus T := by
  rw [aPlus_def]
  have hx : 0 < xPlus T := by linarith [half_lt_xMinus hT0 hT1, xMinus_le_xPlus T]
  rw [xPlus_def] at hx; exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith))

theorem aMinus_lt_aPlus {T : ℝ} (hT0 : TReg < T) (hT1 : T < 1) : aMinus T < aPlus T := by
  have hsq : aMinus T ^ 2 < aPlus T ^ 2 := by
    rw [aMinus_sq hT0.le hT1, aPlus_sq hT0.le hT1]; exact xMinus_lt_xPlus hT0
  nlinarith [aMinus_pos hT0.le hT1, aPlus_pos hT0.le hT1]

theorem one_div_sqrt_two_lt_aMinus {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) :
    (Real.sqrt 2)⁻¹ < aMinus T := by
  have hsq : ((Real.sqrt 2)⁻¹) ^ 2 < aMinus T ^ 2 := by
    rw [inv_pow, sqrt_two_sq, aMinus_sq hT0 hT1]; simpa [one_div] using half_lt_xMinus hT0 hT1
  nlinarith [aMinus_pos hT0 hT1, inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]

theorem aPlus_lt_self {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) : aPlus T < T := by
  have hT_pos := lt_of_lt_of_le TReg_pos hT0
  have hsq : aPlus T ^ 2 < T ^ 2 := by rw [aPlus_sq hT0 hT1]; exact xPlus_lt_sq hT0 hT1
  nlinarith [aPlus_pos hT0 hT1]

private lemma mem_Icc_xMinus_xPlus_iff {T x : ℝ} (hT : TReg ≤ T) :
    x ∈ Set.Icc (xMinus T) (xPlus T) ↔ 0 ≤ (2 + T ^ 2) * x - 2 * x ^ 2 - 1 := by
  have hid : (2 + T ^ 2) * x - 2 * x ^ 2 - 1 = 2 * (x - xMinus T) * (xPlus T - x) := by
    calc (2 + T ^ 2) * x - 2 * x ^ 2 - 1
        = 2 * ((2 + T ^ 2) / 2 * x - x ^ 2 - 1 / 2) := by ring
      _ = 2 * ((xMinus T + xPlus T) * x - x ^ 2 - xMinus T * xPlus T) := by
          rw [xMinus_add_xPlus, xMinus_mul_xPlus hT]
      _ = 2 * (x - xMinus T) * (xPlus T - x) := by ring
  rw [hid, Set.mem_Icc]
  have hle := xMinus_le_xPlus T
  constructor
  · rintro ⟨h1, h2⟩; nlinarith
  · intro h; by_contra hnot; rw [not_and_or, not_le, not_le] at hnot
    rcases hnot with hlt | hgt <;> nlinarith

theorem a_sq_mem_Icc_xMinus_xPlus (p : AdmissibleParam) :
    p.a ^ 2 ∈ Set.Icc (xMinus (tanhPerim (perimVal p.a p.α)))
      (xPlus (tanhPerim (perimVal p.a p.α))) := by
  rw [mem_Icc_xMinus_xPlus_iff (tanhPerim_ge_TReg p)]
  have hnn : 0 ≤ (tanhPerim (perimVal p.a p.α) ^ 2 - p.a ^ 2) * Real.tan p.αt ^ 2 := by
    have := sub_pos.mpr (a_sq_lt_tanhPerim_sq p); positivity
  rw [tan_sq_αt_eq p] at hnn
  exact nonneg_of_mul_nonneg_right hnn (sq_pos_of_pos (tanhPerim_pos p))

theorem xMinus_le_a_sq (p : AdmissibleParam) :
    xMinus (tanhPerim (perimVal p.a p.α)) ≤ p.a ^ 2 := (a_sq_mem_Icc_xMinus_xPlus p).1

theorem a_sq_le_xPlus (p : AdmissibleParam) :
    p.a ^ 2 ≤ xPlus (tanhPerim (perimVal p.a p.α)) := (a_sq_mem_Icc_xMinus_xPlus p).2

end OrbitEndpoints

/-! ### 3. Corrected Isoperimetric Orbit Parametrization and Dense Foliation -/

section OrbitsAndFoliation

private lemma abs_tan_eq_tan_abs (θ : ℝ) (h1 : -(Real.pi / 2) < θ) (h2 : θ < Real.pi / 2) :
    |Real.tan θ| = Real.tan |θ| := by
  rcases le_or_gt 0 θ with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (Real.tan_nonneg_of_nonneg_of_le_pi_div_two h h2.le)]
  · have hp := Real.tan_pos_of_pos_of_lt_pi_div_two (neg_pos.mpr h) (by linarith)
    rw [Real.tan_neg] at hp
    rw [abs_of_neg h, abs_of_neg (by linarith), Real.tan_neg]

private lemma mem_admissibleSet_of_tan_sq_lt {a α : ℝ} (ha_pos : 0 < a) (ha_lt : a < 1)
    (hα1 : -(Real.pi / 4) < tildeAlpha α) (hα2 : tildeAlpha α < Real.pi / 4)
    (htan : Real.tan (tildeAlpha α) ^ 2 < 2 * a ^ 2 - 1) : (a, α) ∈ admissibleSet := by
  rw [mem_admissibleSet_iff]
  have hcos_pos : 0 < Real.cos (tildeAlpha α) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hα1, Real.pi_pos], by linarith [hα2, Real.pi_pos]⟩
  have hcos2 : 1 + Real.tan (tildeAlpha α) ^ 2 = (Real.cos (tildeAlpha α) ^ 2)⁻¹ := by
    rw [Real.tan_eq_sin_div_cos]
    have htrig := Real.sin_sq_add_cos_sq (tildeAlpha α)
    field_simp [hcos_pos.ne']; linarith
  have h2ac : 1 < 2 * a ^ 2 * Real.cos (tildeAlpha α) ^ 2 := by
    have hc2_pos := sq_pos_of_pos hcos_pos
    have hmul := mul_lt_mul_of_pos_right
      (by linarith : (Real.cos (tildeAlpha α) ^ 2)⁻¹ < 2 * a ^ 2) hc2_pos
    rwa [inv_mul_cancel₀ hc2_pos.ne'] at hmul
  have ha_gt_lower : (Real.sqrt 2 * Real.cos (tildeAlpha α))⁻¹ < a := by
    have hden_pos := mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)) hcos_pos
    have hsq : 1 < (Real.sqrt 2 * Real.cos (tildeAlpha α) * a) ^ 2 := by
      rw [mul_pow, mul_pow, sqrt_two_sq]; linarith
    have h1 : 1 < Real.sqrt 2 * Real.cos (tildeAlpha α) * a := by
      nlinarith [mul_pos hden_pos ha_pos]
    have hmul := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hden_pos)
    rwa [mul_one, ← mul_assoc, inv_mul_cancel₀ hden_pos.ne', one_mul] at hmul
  exact ⟨hα1, hα2, ha_gt_lower, ha_lt⟩

/-- Radial coordinate `a(T, φ)` on an isoperimetric orbit (`RieSurfKin.tex`, eq. (18)). -/
def orbitA (T φ : ℝ) : ℝ :=
  (1 / 2) * Real.sqrt (2 + T ^ 2 + Real.cos φ * Real.sqrt ((2 + T ^ 2) ^ 2 - 8))

theorem orbitA_def (T φ : ℝ) :
    orbitA T φ = (1 / 2) *
      Real.sqrt (2 + T ^ 2 + Real.cos φ * Real.sqrt ((2 + T ^ 2) ^ 2 - 8)) := by rfl

/-- Corrected shifted angular coordinate `α̃_corr(T, φ)` on an isoperimetric orbit, repairing the
omitted `T` factor in `RieSurfKin.tex`, eq. (19). -/
def orbitTildeAlphaCorr (T φ : ℝ) : ℝ :=
  Real.arctan ((Real.sqrt 2 * T * Real.sqrt ((2 + T ^ 2) ^ 2 - 8) * Real.sin φ) /
    (2 * Real.sqrt (3 * T ^ 2 - 2 - Real.cos φ * Real.sqrt ((2 + T ^ 2) ^ 2 - 8))))

theorem orbitTildeAlphaCorr_def (T φ : ℝ) :
    orbitTildeAlphaCorr T φ =
      Real.arctan ((Real.sqrt 2 * T * Real.sqrt ((2 + T ^ 2) ^ 2 - 8) * Real.sin φ) /
        (2 * Real.sqrt (3 * T ^ 2 - 2 - Real.cos φ * Real.sqrt ((2 + T ^ 2) ^ 2 - 8)))) := by
  rfl

/-- Corrected angular coordinate `α_corr(T, φ) = π / 4 + α̃_corr(T, φ)` on an isoperimetric
orbit (`RieSurfKin.tex`, eqs. (3), (19)). -/
def orbitAlphaCorr (T φ : ℝ) : ℝ := Real.pi / 4 + orbitTildeAlphaCorr T φ

theorem orbitAlphaCorr_def (T φ : ℝ) :
    orbitAlphaCorr T φ = Real.pi / 4 + orbitTildeAlphaCorr T φ := by rfl

@[simp]
theorem tildeAlpha_orbitAlphaCorr (T φ : ℝ) :
    tildeAlpha (orbitAlphaCorr T φ) = orbitTildeAlphaCorr T φ := by
  rw [tildeAlpha_def, orbitAlphaCorr_def]; ring

private lemma orbitA_radicand_pos {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) (φ : ℝ) :
    0 < 2 + T ^ 2 + Real.cos φ * Real.sqrt ((2 + T ^ 2) ^ 2 - 8) := by
  have hx := half_lt_xMinus hT0 hT1; rw [xMinus_def] at hx
  nlinarith [Real.sqrt_nonneg ((2 + T ^ 2) ^ 2 - 8), Real.neg_one_le_cos φ]

theorem orbitA_pos {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) (φ : ℝ) : 0 < orbitA T φ := by
  rw [orbitA_def]; exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (orbitA_radicand_pos hT0 hT1 φ))

theorem orbitA_sq {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) (φ : ℝ) :
    orbitA T φ ^ 2 = (2 + T ^ 2 + Real.cos φ * Real.sqrt ((2 + T ^ 2) ^ 2 - 8)) / 4 := by
  rw [orbitA_def, mul_pow, Real.sq_sqrt (orbitA_radicand_pos hT0 hT1 φ).le]; ring

theorem orbitA_sq_mem_Icc {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) (φ : ℝ) :
    orbitA T φ ^ 2 ∈ Set.Icc (xMinus T) (xPlus T) := by
  rw [orbitA_sq hT0 hT1 φ, xMinus_def, xPlus_def, Set.mem_Icc]
  have hd := Real.sqrt_nonneg ((2 + T ^ 2) ^ 2 - 8)
  constructor <;> nlinarith [Real.neg_one_le_cos φ, Real.cos_le_one φ]

theorem orbitA_sq_lt_sq {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) (φ : ℝ) :
    orbitA T φ ^ 2 < T ^ 2 :=
  lt_of_le_of_lt (orbitA_sq_mem_Icc hT0 hT1 φ).2 (xPlus_lt_sq hT0 hT1)

private lemma orbit_denom_radicand_eq {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) (φ : ℝ) :
    3 * T ^ 2 - 2 - Real.cos φ * Real.sqrt ((2 + T ^ 2) ^ 2 - 8) =
      4 * (T ^ 2 - orbitA T φ ^ 2) := by rw [orbitA_sq hT0 hT1 φ]; ring

theorem tan_sq_orbitTildeAlphaCorr {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) (φ : ℝ) :
    Real.tan (orbitTildeAlphaCorr T φ) ^ 2 =
      T ^ 2 * ((2 + T ^ 2) * orbitA T φ ^ 2 - 2 * (orbitA T φ ^ 2) ^ 2 - 1) /
        (T ^ 2 - orbitA T φ ^ 2) := by
  have hTx := sub_pos.mpr (orbitA_sq_lt_sq hT0 hT1 φ)
  rw [orbitTildeAlphaCorr_def, Real.tan_arctan, orbit_denom_radicand_eq hT0 hT1 φ]
  have hden_sq : Real.sqrt (4 * (T ^ 2 - orbitA T φ ^ 2)) ^ 2 = 4 * (T ^ 2 - orbitA T φ ^ 2) :=
    Real.sq_sqrt (by linarith)
  have hd_sq : Real.sqrt ((2 + T ^ 2) ^ 2 - 8) ^ 2 = (2 + T ^ 2) ^ 2 - 8 :=
    Real.sq_sqrt (sub_nonneg.mpr (eight_le_two_add_sq_sq hT0))
  have hcos_d : Real.cos φ * Real.sqrt ((2 + T ^ 2) ^ 2 - 8) =
      4 * orbitA T φ ^ 2 - (2 + T ^ 2) := by linarith [orbitA_sq hT0 hT1 φ]
  have hsin : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by linarith [Real.sin_sq_add_cos_sq φ]
  have hnum : ((2 + T ^ 2) ^ 2 - 8) * Real.sin φ ^ 2 =
      8 * ((2 + T ^ 2) * orbitA T φ ^ 2 - 2 * (orbitA T φ ^ 2) ^ 2 - 1) := by
    rw [hsin]
    calc ((2 + T ^ 2) ^ 2 - 8) * (1 - Real.cos φ ^ 2)
        = ((2 + T ^ 2) ^ 2 - 8) - (Real.cos φ * Real.sqrt ((2 + T ^ 2) ^ 2 - 8)) ^ 2 := by
          rw [mul_pow, hd_sq]; ring
      _ = ((2 + T ^ 2) ^ 2 - 8) - (4 * orbitA T φ ^ 2 - (2 + T ^ 2)) ^ 2 := by rw [hcos_d]
      _ = 8 * ((2 + T ^ 2) * orbitA T φ ^ 2 - 2 * (orbitA T φ ^ 2) ^ 2 - 1) := by ring
  rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, sqrt_two_sq, hd_sq, hden_sq,
    show 2 * T ^ 2 * ((2 + T ^ 2) ^ 2 - 8) * Real.sin φ ^ 2 =
      2 * T ^ 2 * (((2 + T ^ 2) ^ 2 - 8) * Real.sin φ ^ 2) by ring, hnum]
  field_simp [hTx.ne']; ring

theorem tan_sq_orbitTildeAlphaCorr_lt {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) (φ : ℝ) :
    Real.tan (orbitTildeAlphaCorr T φ) ^ 2 < 2 * orbitA T φ ^ 2 - 1 := by
  have hx_half := lt_of_lt_of_le (half_lt_xMinus hT0 hT1) (orbitA_sq_mem_Icc hT0 hT1 φ).1
  have hT_pos := lt_of_lt_of_le TReg_pos hT0; have h1T : 0 < 1 - T ^ 2 := by nlinarith
  have hTx := sub_pos.mpr (orbitA_sq_lt_sq hT0 hT1 φ)
  have hT2x : 0 < T ^ 2 - 2 * orbitA T φ ^ 2 + 1 := by linarith
  have heq : 2 * orbitA T φ ^ 2 - 1 - Real.tan (orbitTildeAlphaCorr T φ) ^ 2 =
      orbitA T φ ^ 2 * (1 - T ^ 2) * (T ^ 2 - 2 * orbitA T φ ^ 2 + 1) /
        (T ^ 2 - orbitA T φ ^ 2) := by
    rw [tan_sq_orbitTildeAlphaCorr hT0 hT1 φ]; field_simp [hTx.ne']; ring
  have hpos : 0 < orbitA T φ ^ 2 * (1 - T ^ 2) * (T ^ 2 - 2 * orbitA T φ ^ 2 + 1) /
      (T ^ 2 - orbitA T φ ^ 2) := by positivity
  linarith

theorem orbit_mem_admissibleSet {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) (φ : ℝ) :
    (orbitA T φ, orbitAlphaCorr T φ) ∈ admissibleSet := by
  have ha_pos := orbitA_pos hT0 hT1 φ; have hT_pos := lt_of_lt_of_le TReg_pos hT0
  have ha2_lt : orbitA T φ ^ 2 < 1 := lt_trans (orbitA_sq_lt_sq hT0 hT1 φ) (by nlinarith)
  have ha_lt_one : orbitA T φ < 1 := by nlinarith
  have htan2_lt := tan_sq_orbitTildeAlphaCorr_lt hT0 hT1 φ
  have htan_bd : -1 < Real.tan (orbitTildeAlphaCorr T φ) ∧
      Real.tan (orbitTildeAlphaCorr T φ) < 1 := by
    have : Real.tan (orbitTildeAlphaCorr T φ) ^ 2 < 1 := by linarith
    exact ⟨by nlinarith, by nlinarith⟩
  have harctan_tan :
      Real.arctan (Real.tan (orbitTildeAlphaCorr T φ)) = orbitTildeAlphaCorr T φ := by
    rw [orbitTildeAlphaCorr_def, Real.tan_arctan]
  have hα1 : -(Real.pi / 4) < tildeAlpha (orbitAlphaCorr T φ) := by
    rw [tildeAlpha_orbitAlphaCorr, ← harctan_tan, ← Real.arctan_one, ← Real.arctan_neg,
      Real.arctan_lt_arctan_iff]; exact htan_bd.1
  have hα2 : tildeAlpha (orbitAlphaCorr T φ) < Real.pi / 4 := by
    rw [tildeAlpha_orbitAlphaCorr, ← harctan_tan, ← Real.arctan_one, Real.arctan_lt_arctan_iff]
    exact htan_bd.2
  exact mem_admissibleSet_of_tan_sq_lt ha_pos ha_lt_one hα1 hα2
    (by simpa [tildeAlpha_orbitAlphaCorr] using htan2_lt)

/-- Package an orbit point `(orbitA T φ, orbitAlphaCorr T φ)` as an `AdmissibleParam`. -/
def orbitParam {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) (φ : ℝ) : AdmissibleParam :=
  ⟨orbitA T φ, orbitAlphaCorr T φ, orbit_mem_admissibleSet hT0 hT1 φ⟩

private lemma quadratic_T_sq_unique {x t2 S₁ S₂ : ℝ} (hx : 0 < x) (hS₁ : x < S₁) (hS₂ : x < S₂)
    (ht2 : t2 < 2 * x - 1)
    (h1 : (S₁ - x) * t2 = S₁ * ((2 + S₁) * x - 2 * x ^ 2 - 1))
    (h2 : (S₂ - x) * t2 = S₂ * ((2 + S₂) * x - 2 * x ^ 2 - 1)) : S₁ = S₂ := by
  by_contra hne
  have hQ1 : x * S₁ ^ 2 + (2 * x - 2 * x ^ 2 - 1 - t2) * S₁ + x * t2 = 0 := by
    linear_combination -h1
  have hQ2 : x * S₂ ^ 2 + (2 * x - 2 * x ^ 2 - 1 - t2) * S₂ + x * t2 = 0 := by
    linear_combination -h2
  have hdiff : x * (S₁ * S₂ - t2) * (S₁ - S₂) = 0 := by linear_combination S₂ * hQ1 - S₁ * hQ2
  have hprod : S₁ * S₂ = t2 := by
    have h' := (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hne)
    linarith [(mul_eq_zero.mp h').resolve_left hx.ne']
  nlinarith [sq_nonneg (1 - x)]

theorem tanhPerim_orbit {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) (φ : ℝ) :
    tanhPerim (perimVal (orbitA T φ) (orbitAlphaCorr T φ)) = T := by
  let p := orbitParam hT0 hT1 φ
  have hp_a : p.a = orbitA T φ := rfl
  have hp_αt : p.αt = orbitTildeAlphaCorr T φ := by
    rw [AdmissibleParam.αt_def]; exact tildeAlpha_orbitAlphaCorr T φ
  have hTx := sub_pos.mpr (orbitA_sq_lt_sq hT0 hT1 φ)
  have h2' : (T ^ 2 - p.a ^ 2) * Real.tan p.αt ^ 2 =
      T ^ 2 * ((2 + T ^ 2) * p.a ^ 2 - 2 * (p.a ^ 2) ^ 2 - 1) := by
    rw [hp_a, hp_αt, tan_sq_orbitTildeAlphaCorr hT0 hT1 φ]; field_simp [hTx.ne']
  have ht2 : Real.tan p.αt ^ 2 < 2 * p.a ^ 2 - 1 := by
    rw [hp_a, hp_αt]; exact tan_sq_orbitTildeAlphaCorr_lt hT0 hT1 φ
  have hsq_eq : tanhPerim (perimVal (orbitA T φ) (orbitAlphaCorr T φ)) ^ 2 = T ^ 2 :=
    quadratic_T_sq_unique (sq_pos_of_pos p.a_pos) (a_sq_lt_tanhPerim_sq p)
      (by rw [hp_a]; exact orbitA_sq_lt_sq hT0 hT1 φ) ht2 (tan_sq_αt_eq p) h2'
  have hpos : 0 < tanhPerim (perimVal (orbitA T φ) (orbitAlphaCorr T φ)) := tanhPerim_pos p
  nlinarith [lt_of_lt_of_le TReg_pos hT0]

theorem perimVal_orbit {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) (φ : ℝ) :
    perimVal (orbitA T φ) (orbitAlphaCorr T φ) = 16 * Real.artanh T := by
  have h := congrArg Real.artanh (tanhPerim_orbit hT0 hT1 φ)
  rw [tanhPerim_def, Real.artanh_tanh] at h; linarith

theorem perimVal_orbit_of_perim {P : ℝ} (hP : PReg ≤ P) (φ : ℝ) :
    perimVal (orbitA (tanhPerim P) φ) (orbitAlphaCorr (tanhPerim P) φ) = P := by
  have hT0 : TReg ≤ tanhPerim P := by
    rw [← tanhPerim_PReg, tanhPerim_def, tanhPerim_def]
    rcases eq_or_lt_of_le hP with rfl | hlt
    · exact le_rfl
    · exact (Real.tanh_strictMono (by linarith)).le
  rw [perimVal_orbit hT0 (tanhPerim_lt_one_real P) φ, tanhPerim_def, Real.artanh_tanh]; ring

private lemma unit_circle_existsUnique {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    ∃! φ : ℝ, φ ∈ Set.Ico 0 (2 * Real.pi) ∧ Real.cos φ = c ∧ Real.sin φ = s := by
  have hc_abs : -1 ≤ c ∧ c ≤ 1 := ⟨by nlinarith [sq_nonneg s], by nlinarith [sq_nonneg s]⟩
  let φ₀ : ℝ := if 0 ≤ s then Real.arccos c else 2 * Real.pi - Real.arccos c
  have hmem : φ₀ ∈ Set.Ico 0 (2 * Real.pi) := by
    dsimp [φ₀]; split_ifs with hs
    · exact ⟨Real.arccos_nonneg c, by linarith [Real.arccos_le_pi c, Real.pi_pos]⟩
    · have hs_neg : s < 0 := lt_of_not_ge hs
      have hpos : 0 < Real.arccos c := Real.arccos_pos.mpr (by nlinarith)
      exact ⟨by linarith [Real.arccos_le_pi c], by linarith⟩
  have hcos : Real.cos φ₀ = c := by
    dsimp [φ₀]; split_ifs
    · exact Real.cos_arccos hc_abs.1 hc_abs.2
    · rw [Real.cos_two_pi_sub, Real.cos_arccos hc_abs.1 hc_abs.2]
  have hsin : Real.sin φ₀ = s := by
    have hsin_arc := Real.sin_arccos c
    have hs_sq : Real.sqrt (1 - c ^ 2) = |s| := by
      rw [show 1 - c ^ 2 = s ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    dsimp [φ₀]; split_ifs with hs
    · rw [hsin_arc, hs_sq, abs_of_nonneg hs]
    · rw [Real.sin_two_pi_sub, hsin_arc, hs_sq, abs_of_neg (lt_of_not_ge hs), neg_neg]
  refine ⟨φ₀, ⟨hmem, hcos, hsin⟩, fun φ ⟨hφ_mem, hφc, hφs⟩ ↦ ?_⟩
  have hsin_sub : Real.sin (φ - φ₀) = 0 := by rw [Real.sin_sub, hφs, hφc, hcos, hsin]; ring
  have hcos_sub : Real.cos (φ - φ₀) = 1 := by rw [Real.cos_sub, hφc, hφs, hcos, hsin]; linarith
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin_sub
  have hk_bd : -(2 * Real.pi) < (k : ℝ) * Real.pi ∧ (k : ℝ) * Real.pi < 2 * Real.pi := by
    rw [hk]; exact ⟨by linarith [hφ_mem.1, hmem.2], by linarith [hφ_mem.2, hmem.1]⟩
  have hk_int : (-2 : ℤ) < k ∧ k < 2 :=
    ⟨by exact_mod_cast (by nlinarith [Real.pi_pos] : (-2 : ℝ) < k),
     by exact_mod_cast (by nlinarith [Real.pi_pos] : (k : ℝ) < 2)⟩
  have hk0 : k = 0 := by
    rcases (by omega : k = -1 ∨ k = 0 ∨ k = 1) with rfl | rfl | rfl
    · exact False.elim (by linarith [show Real.cos (φ - φ₀) = -1 from by rw [← hk]; simp])
    · rfl
    · exact False.elim (by linarith [show Real.cos (φ - φ₀) = -1 from by rw [← hk]; simp])
  rw [hk0, Int.cast_zero, zero_mul] at hk; linarith

theorem orbit_foliation_existsUnique (p : AdmissibleParam)
    (hp : p.a ≠ aReg ∨ p.α ≠ alphaReg) :
    ∃! q : ℝ × ℝ, q.1 ∈ Set.Ioo TReg 1 ∧ q.2 ∈ Set.Ico 0 (2 * Real.pi) ∧
      p.a = orbitA q.1 q.2 ∧ p.α = orbitAlphaCorr q.1 q.2 := by
  let T := tanhPerim (perimVal p.a p.α)
  have hT_gt : TReg < T := (TReg_lt_tanhPerim_iff p).mpr hp
  have hT_lt := tanhPerim_lt_one p; have hT_pos := lt_trans TReg_pos hT_gt
  let D := (2 + T ^ 2) ^ 2 - 8
  have hD_pos : 0 < D := sub_pos.mpr (eight_lt_two_add_sq_sq hT_gt)
  have hTx := sub_pos.mpr (a_sq_lt_tanhPerim_sq p)
  let c₀ := (4 * p.a ^ 2 - (2 + T ^ 2)) / Real.sqrt D
  let s₀ := (4 * Real.sqrt (T ^ 2 - p.a ^ 2) * Real.tan p.αt) / (Real.sqrt 2 * T * Real.sqrt D)
  have hcs : c₀ ^ 2 + s₀ ^ 2 = 1 := by
    have hrel := tan_sq_αt_eq p
    have hd_sq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_pos.le
    have htx_sq : Real.sqrt (T ^ 2 - p.a ^ 2) ^ 2 = T ^ 2 - p.a ^ 2 := Real.sq_sqrt hTx.le
    dsimp [c₀, s₀]
    rw [div_pow, div_pow, mul_pow, mul_pow, mul_pow, mul_pow, hd_sq, htx_sq, sqrt_two_sq]
    field_simp [hD_pos.ne', hT_pos.ne']; dsimp [D]; linear_combination 16 * hrel
  obtain ⟨φ₀, ⟨hφ₀_mem, hφ₀c, hφ₀s⟩, hφ₀_uniq⟩ := unit_circle_existsUnique hcs
  have hsd : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
  have hsqrt4 : Real.sqrt (4 * (T ^ 2 - p.a ^ 2)) = 2 * Real.sqrt (T ^ 2 - p.a ^ 2) := by
    rw [show 4 * (T ^ 2 - p.a ^ 2) = 2 ^ 2 * (T ^ 2 - p.a ^ 2) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have ha_eq : p.a = orbitA T φ₀ := by
    rw [orbitA_def]
    have hcos_d : Real.cos φ₀ * Real.sqrt D = 4 * p.a ^ 2 - (2 + T ^ 2) := by
      rw [hφ₀c]; dsimp [c₀]; field_simp [hsd]
    change p.a = 1 / 2 * Real.sqrt (2 + T ^ 2 + Real.cos φ₀ * Real.sqrt D)
    rw [hcos_d, show 2 + T ^ 2 + (4 * p.a ^ 2 - (2 + T ^ 2)) = (2 * p.a) ^ 2 by ring,
      Real.sqrt_sq (by linarith [p.a_pos])]; ring
  have hα_eq : p.α = orbitAlphaCorr T φ₀ := by
    rw [orbitAlphaCorr_def, orbitTildeAlphaCorr_def]
    have hrad : 3 * T ^ 2 - 2 - Real.cos φ₀ * Real.sqrt D = 4 * (T ^ 2 - p.a ^ 2) := by
      rw [hφ₀c]; dsimp [c₀]; field_simp [hsd]; ring
    have hsin_d : Real.sqrt 2 * T * Real.sqrt D * Real.sin φ₀ =
        4 * Real.sqrt (T ^ 2 - p.a ^ 2) * Real.tan p.αt := by
      rw [hφ₀s]; dsimp [s₀]; have hden : Real.sqrt 2 * T * Real.sqrt D ≠ 0 := by positivity
      field_simp [hden]
    change p.α = Real.pi / 4 + Real.arctan ((Real.sqrt 2 * T * Real.sqrt D * Real.sin φ₀) /
        (2 * Real.sqrt (3 * T ^ 2 - 2 - Real.cos φ₀ * Real.sqrt D)))
    rw [hrad, hsin_d, hsqrt4]
    have hne : Real.sqrt (T ^ 2 - p.a ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hTx).ne'
    have hdiv : (4 * Real.sqrt (T ^ 2 - p.a ^ 2) * Real.tan p.αt) /
        (2 * (2 * Real.sqrt (T ^ 2 - p.a ^ 2))) = Real.tan p.αt := by field_simp [hne]; ring
    rw [hdiv, Real.arctan_tan (by linarith [p.αt_gt, Real.pi_pos])
      (by linarith [p.αt_lt, Real.pi_pos]), AdmissibleParam.αt_def, tildeAlpha_def]; ring
  refine ⟨(T, φ₀), ⟨⟨hT_gt, hT_lt⟩, hφ₀_mem, ha_eq, hα_eq⟩, ?_⟩
  rintro ⟨T₁, φ₁⟩ ⟨hT₁, hφ₁, ha₁, hα₁⟩
  have hT₁_eq : T₁ = T := by
    have hp_eq : perimVal p.a p.α = 16 * Real.artanh T₁ := by
      rw [ha₁, hα₁, perimVal_orbit hT₁.1.le hT₁.2 φ₁]
    dsimp [T]; rw [hp_eq, tanhPerim_def, show 16 * Real.artanh T₁ / 16 = Real.artanh T₁ by ring,
      Real.tanh_artanh ⟨by linarith [TReg_pos, hT₁.1], hT₁.2⟩]
  subst hT₁_eq
  have hcos₁ : Real.cos φ₁ = c₀ := by
    have hsq : p.a ^ 2 = orbitA T φ₁ ^ 2 := by rw [ha₁]
    rw [orbitA_sq hT_gt.le hT_lt φ₁] at hsq
    dsimp [c₀]; rw [eq_div_iff hsd]; change Real.cos φ₁ * Real.sqrt D = _; linarith
  have hsin₁ : Real.sin φ₁ = s₀ := by
    have htan₁ : Real.tan p.αt = Real.tan (orbitTildeAlphaCorr T φ₁) := by
      rw [AdmissibleParam.αt_def, hα₁, tildeAlpha_orbitAlphaCorr]
    rw [orbitTildeAlphaCorr_def, Real.tan_arctan,
      orbit_denom_radicand_eq hT_gt.le hT_lt φ₁, ← ha₁, hsqrt4] at htan₁
    have hden1 : 2 * (2 * Real.sqrt (T ^ 2 - p.a ^ 2)) ≠ 0 := by positivity
    have hden2 : Real.sqrt 2 * T * Real.sqrt D ≠ 0 := by positivity
    dsimp [s₀]; rw [eq_div_iff hden2]
    have hcross := (eq_div_iff hden1).mp htan₁
    change Real.sin φ₁ * (Real.sqrt 2 * T * Real.sqrt D) = _; linarith
  have hφ_eq := hφ₀_uniq φ₁ ⟨hφ₁, hcos₁, hsin₁⟩
  ext <;> simp [hφ_eq]

end OrbitsAndFoliation

/-! ### 4. Coordinate Identity `artanh ↔ arcosh f`, `areaWP`, and WP Symplectic Integral -/

section WeilPeterssonArea

private lemma fFunc_sq {T x : ℝ} (hT1 : T ^ 2 < 1) (hx : 0 < x) (hx_half : 1 / 2 < x)
    (hTx : 0 < T ^ 2 - x) (hT2x : 0 < T ^ 2 - 2 * x + 1) :
    fFunc x T ^ 2 =
      ((2 * x - 1) * (T ^ 2 - x)) / ((1 - T ^ 2) * x * (T ^ 2 - 2 * x + 1)) := by
  have h1T : 1 - T ^ 2 ≠ 0 := by linarith
  rw [fFunc_def, mul_pow, mul_pow, div_pow, one_pow, Real.sq_sqrt (by linarith),
    Real.sq_sqrt (div_nonneg (by linarith) hx.le), Real.sq_sqrt (div_nonneg hTx.le hT2x.le)]
  field_simp [h1T, hx.ne', hT2x.ne']

theorem artanh_abs_tan_div_eq_arcosh_fFunc (p : AdmissibleParam) :
    Real.artanh (|Real.tan p.αt| / Real.sqrt (2 * p.a ^ 2 - 1)) =
      Real.arcosh (fFunc (p.a ^ 2) (tanhPerim (perimVal p.a p.α))) := by
  set x := p.a ^ 2; set T := tanhPerim (perimVal p.a p.α)
  have hx_half := p.half_lt_a_sq; have h2x1 : 0 < 2 * x - 1 := by linarith
  have hx_pos := sq_pos_of_pos p.a_pos; have hT_pos := tanhPerim_pos p
  have hT2_lt : T ^ 2 < 1 := by have := tanhPerim_lt_one p; nlinarith
  have h1T : 0 < 1 - T ^ 2 := by linarith
  have hTx := sub_pos.mpr (a_sq_lt_tanhPerim_sq p)
  have hT2x := tanhPerim_sq_sub_two_mul_a_sq_add_one_pos p
  have hf_pos : 0 < fFunc x T := by
    rw [fFunc_def]; exact mul_pos (mul_pos (one_div_pos.mpr (Real.sqrt_pos.mpr h1T))
      (Real.sqrt_pos.mpr (div_pos h2x1 hx_pos))) (Real.sqrt_pos.mpr (div_pos hTx hT2x))
  have hf_sq := fFunc_sq hT2_lt hx_pos hx_half hTx hT2x
  set r := |Real.tan p.αt| / Real.sqrt (2 * x - 1)
  have hr_nn : 0 ≤ r := by positivity
  have hr_sq : r ^ 2 = Real.tan p.αt ^ 2 / (2 * x - 1) := by
    dsimp [r]; rw [div_pow, sq_abs, Real.sq_sqrt h2x1.le]
  have hr_sub : 1 - r ^ 2 = (fFunc x T ^ 2)⁻¹ := by
    rw [hr_sq, hf_sq, inv_div]
    have hrel := tan_sq_αt_eq p
    rw [one_sub_div h2x1.ne', div_eq_div_iff h2x1.ne' (by positivity)]
    linear_combination -(2 * x - 1) * hrel
  have hr_lt1 : r < 1 := by
    have hpos : 0 < 1 - r ^ 2 := by rw [hr_sub]; positivity
    nlinarith
  have hcosh_eq : Real.cosh (Real.artanh r) = fFunc x T := by
    have hinv := Real.sqrt_one_sub_tanh_sq (Real.artanh r)
    rw [Real.tanh_artanh ⟨by linarith, hr_lt1⟩, hr_sub, Real.sqrt_inv,
      Real.sqrt_sq hf_pos.le] at hinv
    simpa [inv_inv] using (congrArg Inv.inv hinv).symm
  have hartanh_nn : 0 ≤ Real.artanh r := by
    rcases eq_or_lt_of_le hr_nn with h0 | hpos
    · rw [← h0, Real.artanh_zero]
    · exact (Real.artanh_pos ⟨hpos, hr_lt1⟩).le
  rw [← hcosh_eq, Real.arcosh_cosh hartanh_nn]

theorem artanh_tan_div_eq_sheetSign_mul_arcosh_fFunc (p : AdmissibleParam) :
    Real.artanh (Real.tan p.αt / Real.sqrt (2 * p.a ^ 2 - 1)) =
      sheetSign p.α * Real.arcosh (fFunc (p.a ^ 2) (tanhPerim (perimVal p.a p.α))) := by
  rw [← artanh_abs_tan_div_eq_arcosh_fFunc p]
  have hpi : p.αt ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [p.αt_gt, Real.pi_pos], by linarith [p.αt_lt, Real.pi_pos]⟩
  rcases lt_trichotomy p.αt 0 with hneg | hzero | hpos
  · have hp := Real.tan_pos_of_pos_of_lt_pi_div_two (neg_pos.mpr hneg) (by linarith [hpi.1])
    rw [Real.tan_neg] at hp
    rw [abs_of_neg (by linarith), neg_div, Real.artanh_neg_eq_neg_artanh,
      sheetSign_of_neg (by simpa [AdmissibleParam.αt_def] using hneg)]; ring
  · rw [hzero, Real.tan_zero, zero_div, abs_zero, Real.artanh_zero,
      sheetSign_of_zero (by simpa [AdmissibleParam.αt_def] using hzero), zero_mul]
  · rw [abs_of_pos (Real.tan_pos_of_pos_of_lt_pi_div_two hpos hpi.2),
      sheetSign_of_pos (by simpa [AdmissibleParam.αt_def] using hpos), one_mul]

/-- Integrand `8 / ((1 - x) √(2x - 1)) * arcosh f(x, T)` of the Weil–Petersson area
(`RieSurfKin.tex`, eq. (20)). -/
def areaWPIntegrand (x T : ℝ) : ℝ :=
  (8 / ((1 - x) * Real.sqrt (2 * x - 1))) * Real.arcosh (fFunc x T)

theorem areaWPIntegrand_def (x T : ℝ) :
    areaWPIntegrand x T =
      (8 / ((1 - x) * Real.sqrt (2 * x - 1))) * Real.arcosh (fFunc x T) := by rfl

/-- Weil–Petersson area `A_WP(P)` of the sublevel domain bounded by the isoperimetric orbit of
perimeter `P` (`RieSurfKin.tex`, eq. (20)). -/
def areaWP (P : ℝ) : ℝ :=
  ∫ x in xMinus (tanhPerim P)..xPlus (tanhPerim P), areaWPIntegrand x (tanhPerim P)

theorem areaWP_def (P : ℝ) :
    areaWP P =
      ∫ x in xMinus (tanhPerim P)..xPlus (tanhPerim P), areaWPIntegrand x (tanhPerim P) := by rfl

/-- Sublevel domain `{(a, α) ∈ 𝒜 | P(a, α) ≤ P}` bounded by the isoperimetric orbit of
perimeter `P` (`RieSurfKin.tex`, eq. (20)). -/
def perimSublevelSet (P : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ admissibleSet | perimVal p.1 p.2 ≤ P}

theorem perimSublevelSet_def (P : ℝ) :
    perimSublevelSet P = {p ∈ admissibleSet | perimVal p.1 p.2 ≤ P} := by rfl

private lemma tanhPerim_gt_TReg {P : ℝ} (hP : PReg < P) : TReg < tanhPerim P := by
  rw [← tanhPerim_PReg, tanhPerim_def, tanhPerim_def, Real.tanh_lt_tanh_iff]; linarith

private lemma Icc_xMinus_xPlus_bounds {T x : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1)
    (hx : x ∈ Set.Icc (xMinus T) (xPlus T)) :
    1 / 2 < x ∧ x < T ^ 2 ∧ T ^ 2 < 1 ∧ 0 < T ^ 2 - 2 * x + 1 := by
  have hx_half := lt_of_lt_of_le (half_lt_xMinus hT0 hT1) hx.1
  have hx_T2 := lt_of_le_of_lt hx.2 (xPlus_lt_sq hT0 hT1)
  have hT_pos := lt_of_lt_of_le TReg_pos hT0; have hT2_lt : T ^ 2 < 1 := by nlinarith
  exact ⟨hx_half, hx_T2, hT2_lt, by linarith⟩

private lemma two_mul_sq_mul_cos_sq_sub_one (x θ : ℝ) (hc : Real.cos θ ≠ 0) :
    2 * x * Real.cos θ ^ 2 - 1 = Real.cos θ ^ 2 * (2 * x - 1 - Real.tan θ ^ 2) := by
  rw [Real.tan_eq_sin_div_cos, div_pow]; field_simp [hc]
  linear_combination Real.sin_sq_add_cos_sq θ

private lemma tan_abs_le_tan {θ M : ℝ} (hθ : |θ| < Real.pi / 2)
    (hM0 : 0 ≤ M) (hM : M < Real.pi / 2) (hle : |θ| ≤ M) :
    |Real.tan θ| ≤ Real.tan M := by
  rw [abs_tan_eq_tan_abs θ (abs_lt.mp hθ).1 (abs_lt.mp hθ).2]
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rfl
  · exact (Real.strictMonoOn_tan
      ⟨by linarith [abs_nonneg θ, Real.pi_pos], lt_trans hlt hM⟩
      ⟨by linarith [Real.pi_pos], hM⟩ hlt).le

private lemma sq_mem_Ioo_of_mem_Ioo {T a : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1)
    (ha : a ∈ Set.Ioo (aMinus T) (aPlus T)) : a ^ 2 ∈ Set.Ioo (xMinus T) (xPlus T) := by
  rw [← aMinus_sq hT0 hT1, ← aPlus_sq hT0 hT1]
  exact ⟨by nlinarith [aMinus_pos hT0 hT1, ha.1],
    by nlinarith [aMinus_pos hT0 hT1, aPlus_pos hT0 hT1, ha.1, ha.2]⟩

theorem fFunc_pos_on_Icc {T x : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1)
    (hx : x ∈ Set.Icc (xMinus T) (xPlus T)) : 0 < fFunc x T := by
  obtain ⟨hx_half, hx_T2, hT2_lt, hT2x⟩ := Icc_xMinus_xPlus_bounds hT0 hT1 hx
  rw [fFunc_def]
  have h1T : 0 < 1 - T ^ 2 := by linarith
  have h2x1 : 0 < 2 * x - 1 := by linarith
  have hx_pos : 0 < x := by linarith
  have hTx : 0 < T ^ 2 - x := by linarith
  positivity

theorem fFunc_sq_sub_one {T x : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1)
    (hx : x ∈ Set.Icc (xMinus T) (xPlus T)) :
    fFunc x T ^ 2 - 1 =
      2 * T ^ 2 * (x - xMinus T) * (xPlus T - x) / ((1 - T ^ 2) * x * (T ^ 2 - 2 * x + 1)) := by
  obtain ⟨hx_half, hx_T2, hT2_lt, hT2x⟩ := Icc_xMinus_xPlus_bounds hT0 hT1 hx
  have hx_pos : 0 < x := by linarith
  have hTx : 0 < T ^ 2 - x := by linarith
  rw [fFunc_sq hT2_lt hx_pos hx_half hTx hT2x, div_sub_one (by positivity)]
  have hpoly : 2 * (x - xMinus T) * (xPlus T - x) = (2 + T ^ 2) * x - 2 * x ^ 2 - 1 := by
    have ha := xMinus_add_xPlus T; have hm := xMinus_mul_xPlus hT0
    linear_combination 2 * x * ha - 2 * hm
  rw [show 2 * T ^ 2 * (x - xMinus T) * (xPlus T - x) =
      T ^ 2 * (2 * (x - xMinus T) * (xPlus T - x)) by ring, hpoly]
  field_simp [(by linarith : 1 - T ^ 2 ≠ 0), hx_pos.ne', hT2x.ne']; ring

theorem one_le_fFunc_of_mem_Icc {T x : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1)
    (hx : x ∈ Set.Icc (xMinus T) (xPlus T)) : 1 ≤ fFunc x T := by
  obtain ⟨hx_half, hx_T2, hT2_lt, hT2x⟩ := Icc_xMinus_xPlus_bounds hT0 hT1 hx
  have hsub : 0 ≤ fFunc x T ^ 2 - 1 := by
    rw [fFunc_sq_sub_one hT0 hT1 hx]; have := sub_nonneg.mpr hx.1; have := sub_nonneg.mpr hx.2
    have : 0 < x := by linarith
    have : 0 < 1 - T ^ 2 := by linarith
    positivity
  nlinarith [fFunc_pos_on_Icc hT0 hT1 hx]

theorem one_lt_fFunc_of_mem_Ioo {T x : ℝ} (hT0 : TReg < T) (hT1 : T < 1)
    (hx : x ∈ Set.Ioo (xMinus T) (xPlus T)) : 1 < fFunc x T := by
  have hx_cc : x ∈ Set.Icc (xMinus T) (xPlus T) := ⟨hx.1.le, hx.2.le⟩
  obtain ⟨hx_half, hx_T2, hT2_lt, hT2x⟩ := Icc_xMinus_xPlus_bounds hT0.le hT1 hx_cc
  have hsub : 0 < fFunc x T ^ 2 - 1 := by
    rw [fFunc_sq_sub_one hT0.le hT1 hx_cc]; have := sub_pos.mpr hx.1; have := sub_pos.mpr hx.2
    have : 0 < x := by linarith
    have : 0 < 1 - T ^ 2 := by linarith
    have := lt_trans TReg_pos hT0; positivity
  nlinarith [fFunc_pos_on_Icc hT0.le hT1 hx_cc]

theorem fFunc_xMinus {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) : fFunc (xMinus T) T = 1 := by
  have hx : xMinus T ∈ Set.Icc (xMinus T) (xPlus T) := ⟨le_rfl, xMinus_le_xPlus T⟩
  have hsub := fFunc_sq_sub_one hT0 hT1 hx
  rw [sub_self, mul_zero, zero_mul, zero_div] at hsub
  nlinarith [fFunc_pos_on_Icc hT0 hT1 hx]

theorem fFunc_xPlus {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) : fFunc (xPlus T) T = 1 := by
  have hx : xPlus T ∈ Set.Icc (xMinus T) (xPlus T) := ⟨xMinus_le_xPlus T, le_rfl⟩
  have hsub := fFunc_sq_sub_one hT0 hT1 hx
  rw [sub_self, mul_zero, zero_div] at hsub
  nlinarith [fFunc_pos_on_Icc hT0 hT1 hx]

theorem continuousOn_areaWPIntegrand {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) :
    ContinuousOn (fun x ↦ areaWPIntegrand x T) (Set.Icc (xMinus T) (xPlus T)) := by
  have hf_cont : ContinuousOn (fun x ↦ fFunc x T) (Set.Icc (xMinus T) (xPlus T)) := by
    have h_eq : (fun x ↦ fFunc x T) = fun x ↦
        (1 / Real.sqrt (1 - T ^ 2)) * Real.sqrt ((2 * x - 1) / x) *
          Real.sqrt ((T ^ 2 - x) / (T ^ 2 - 2 * x + 1)) := by funext x; rw [fFunc_def]
    rw [h_eq]; refine (continuousOn_const.mul ?_).mul ?_
    · refine ContinuousOn.sqrt (ContinuousOn.div (by fun_prop) continuousOn_id fun x hx ↦ ?_)
      linarith [half_lt_xMinus hT0 hT1, hx.1]
    · refine ContinuousOn.sqrt (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ ?_)
      have := (Icc_xMinus_xPlus_bounds hT0 hT1 hx).2.2.2; linarith
  have harcosh_cont :=
    Real.continuousOn_arcosh.comp hf_cont fun x hx ↦ one_le_fFunc_of_mem_Icc hT0 hT1 hx
  have hpref_cont : ContinuousOn (fun x ↦ 8 / ((1 - x) * Real.sqrt (2 * x - 1)))
      (Set.Icc (xMinus T) (xPlus T)) := by
    refine ContinuousOn.div continuousOn_const
      ((continuousOn_const.sub continuousOn_id).mul (by fun_prop)) fun x hx ↦ ?_
    have hx1 := lt_of_le_of_lt hx.2 (xPlus_lt_one hT0 hT1)
    have hx_half := lt_of_lt_of_le (half_lt_xMinus hT0 hT1) hx.1
    exact mul_ne_zero (by linarith) (Real.sqrt_pos.mpr (by linarith)).ne'
  have h_eq : (fun x ↦ areaWPIntegrand x T) =
      fun x ↦ (8 / ((1 - x) * Real.sqrt (2 * x - 1))) * Real.arcosh (fFunc x T) := by
    funext x; rw [areaWPIntegrand_def]
  rw [h_eq]; exact hpref_cont.mul harcosh_cont

theorem intervalIntegrable_areaWPIntegrand {T : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1) :
    IntervalIntegrable (fun x ↦ areaWPIntegrand x T) volume (xMinus T) (xPlus T) :=
  (continuousOn_areaWPIntegrand hT0 hT1).intervalIntegrable_of_Icc (xMinus_le_xPlus T)

theorem areaWP_PReg : areaWP PReg = 0 := by
  rw [areaWP_def, tanhPerim_PReg, xMinus_TReg, xPlus_TReg, intervalIntegral.integral_same]

theorem areaWP_pos {P : ℝ} (hP : PReg < P) : 0 < areaWP P := by
  rw [areaWP_def]
  have hT0 := tanhPerim_gt_TReg hP; have hT1 := tanhPerim_lt_one_real P
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegrable_areaWPIntegrand hT0.le hT1) ?_ (xMinus_lt_xPlus hT0)
  intro x hx; rw [areaWPIntegrand_def]
  have hx1 := lt_trans hx.2 (xPlus_lt_one hT0.le hT1)
  have hx_half := lt_trans (half_lt_xMinus hT0.le hT1) hx.1
  exact mul_pos (div_pos (by norm_num) (mul_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))))
    (Real.arcosh_pos (one_lt_fFunc_of_mem_Ioo hT0 hT1 hx))

theorem areaWP_nonneg {P : ℝ} (hP : PReg ≤ P) : 0 ≤ areaWP P := by
  rcases eq_or_lt_of_le hP with rfl | hlt
  · rw [areaWP_PReg]
  · exact (areaWP_pos hlt).le

private lemma tanh_arcosh_lt_one (y : ℝ) : Real.tanh (Real.arcosh y) < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos _)]
  nlinarith [Real.cosh_sq_sub_sinh_sq (Real.arcosh y), Real.cosh_pos (Real.arcosh y)]

private def alphaMax (x T : ℝ) : ℝ :=
  Real.arctan (Real.sqrt (2 * x - 1) * Real.tanh (Real.arcosh (fFunc x T)))

private lemma alphaMax_nonneg {T x : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1)
    (hx : x ∈ Set.Icc (xMinus T) (xPlus T)) : 0 ≤ alphaMax x T := by
  rw [alphaMax, Real.arctan_nonneg]
  exact mul_nonneg (Real.sqrt_nonneg _)
    (Real.tanh_nonneg (Real.arcosh_nonneg (one_le_fFunc_of_mem_Icc hT0 hT1 hx)))

private lemma alphaMax_lt_pi_div_four {T x : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1)
    (hx : x ∈ Set.Icc (xMinus T) (xPlus T)) : alphaMax x T < Real.pi / 4 := by
  rw [alphaMax, ← Real.arctan_one, Real.arctan_lt_arctan_iff]
  have hx1 := lt_of_le_of_lt hx.2 (xPlus_lt_one hT0 hT1)
  have hx_half := lt_of_lt_of_le (half_lt_xMinus hT0 hT1) hx.1
  have hsq : Real.sqrt (2 * x - 1) < 1 := by
    have : Real.sqrt (2 * x - 1) ^ 2 < 1 := by rw [Real.sq_sqrt (by linarith)]; linarith
    nlinarith [Real.sqrt_nonneg (2 * x - 1)]
  have htanh_nn := Real.tanh_nonneg (Real.arcosh_nonneg (one_le_fFunc_of_mem_Icc hT0 hT1 hx))
  nlinarith [Real.sqrt_nonneg (2 * x - 1), tanh_arcosh_lt_one (fFunc x T)]

private lemma tan_alphaMax_sq {T x : ℝ} (hT0 : TReg ≤ T) (hT1 : T < 1)
    (hx : x ∈ Set.Icc (xMinus T) (xPlus T)) :
    Real.tan (alphaMax x T) ^ 2 =
      T ^ 2 * ((2 + T ^ 2) * x - 2 * x ^ 2 - 1) / (T ^ 2 - x) := by
  obtain ⟨hx_half, hx_T2, hT2_lt, hT2x⟩ := Icc_xMinus_xPlus_bounds hT0 hT1 hx
  have hx_pos : 0 < x := by linarith
  have hTx : 0 < T ^ 2 - x := by linarith
  rw [alphaMax, Real.tan_arctan, mul_pow, Real.sq_sqrt (by linarith),
    Real.tanh_arcosh (one_le_fFunc_of_mem_Icc hT0 hT1 hx), div_pow,
    Real.sq_sqrt (by nlinarith [one_le_fFunc_of_mem_Icc hT0 hT1 hx]),
    fFunc_sq hT2_lt hx_pos hx_half hTx hT2x]
  field_simp [hTx.ne', (by linarith : 1 - T ^ 2 ≠ 0), hx_pos.ne', hT2x.ne',
    (by linarith : 2 * x - 1 ≠ 0)]; ring

private lemma perimVal_le_iff_of_admissible {P : ℝ} (hP : PReg < P) (p : AdmissibleParam) :
    perimVal p.a p.α ≤ P ↔
      p.a ^ 2 ∈ Set.Icc (xMinus (tanhPerim P)) (xPlus (tanhPerim P)) ∧
        |p.αt| ≤ alphaMax (p.a ^ 2) (tanhPerim P) := by
  set T := tanhPerim P; set T' := tanhPerim (perimVal p.a p.α); set x := p.a ^ 2
  have hT_gt := tanhPerim_gt_TReg hP; have hT_lt := tanhPerim_lt_one_real P
  have hT_pos := lt_trans TReg_pos hT_gt; have hT'_pos := tanhPerim_pos p
  have hT'x := sub_pos.mpr (a_sq_lt_tanhPerim_sq p); have hx_pos := sq_pos_of_pos p.a_pos
  have hP_iff : perimVal p.a p.α ≤ P ↔ T' ≤ T := by
    dsimp [T', T]; rw [tanhPerim_def, tanhPerim_def]
    constructor
    · intro h; rcases eq_or_lt_of_le h with heq | hlt
      · rw [heq]
      · exact (Real.tanh_strictMono (by linarith)).le
    · intro h; by_contra hgt; push Not at hgt
      linarith [Real.tanh_strictMono (by linarith : P / 16 < perimVal p.a p.α / 16)]
  rw [hP_iff]
  let Q : ℝ → ℝ := fun S ↦ x * S ^ 2 + (2 * x - 2 * x ^ 2 - 1 - Real.tan p.αt ^ 2) * S +
    x * Real.tan p.αt ^ 2
  have hQ_T' : Q (T' ^ 2) = 0 := by dsimp [Q]; linear_combination -(tan_sq_αt_eq p)
  have hQ_sign : ∀ S : ℝ, x < S → (T' ^ 2 ≤ S ↔ 0 ≤ Q S) := by
    intro S hSx
    have hid : T' ^ 2 * Q S = x * (S - T' ^ 2) * (S * T' ^ 2 - Real.tan p.αt ^ 2) := by
      dsimp [Q] at hQ_T' ⊢; linear_combination S * hQ_T'
    have htan_lt : Real.tan p.αt ^ 2 < 2 * x - 1 := by
      rw [Real.tan_eq_sin_div_cos, div_pow, div_lt_iff₀ (sq_pos_of_pos p.cos_αt_pos)]
      have htrig := Real.sin_sq_add_cos_sq p.αt
      have hpos := p.two_mul_a_sq_mul_cos_sq_sub_one_pos
      change Real.sin p.αt ^ 2 < (2 * x - 1) * Real.cos p.αt ^ 2; linarith
    have hlt_x2 : Real.tan p.αt ^ 2 < x ^ 2 := by nlinarith [sq_nonneg (1 - x), p.half_lt_a_sq]
    have hST : 0 < S * T' ^ 2 - Real.tan p.αt ^ 2 := by nlinarith [hT'x]
    constructor
    · intro hle
      have hnn : 0 ≤ x * (S - T' ^ 2) * (S * T' ^ 2 - Real.tan p.αt ^ 2) := by
        have := sub_nonneg.mpr hle; positivity
      rw [← hid] at hnn; exact nonneg_of_mul_nonneg_right hnn (sq_pos_of_pos hT'_pos)
    · intro hQ
      have hnn : 0 ≤ T' ^ 2 * Q S := mul_nonneg (sq_nonneg T') hQ
      rw [hid] at hnn
      linarith [nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left hnn hST) hx_pos]
  have hQ_alt : Q (T ^ 2) = T ^ 2 * ((2 + T ^ 2) * x - 2 * x ^ 2 - 1) -
      (T ^ 2 - x) * Real.tan p.αt ^ 2 := by dsimp [Q]; ring
  have hαt_bd : |p.αt| < Real.pi / 2 := abs_lt.mpr
    ⟨by linarith [p.αt_gt, Real.pi_pos], by linarith [p.αt_lt, Real.pi_pos]⟩
  have htan_abs := abs_tan_eq_tan_abs p.αt (abs_lt.mp hαt_bd).1 (abs_lt.mp hαt_bd).2
  constructor
  · intro hle
    have hT'2_le : T' ^ 2 ≤ T ^ 2 := by nlinarith
    have hx_T2 := lt_of_lt_of_le (a_sq_lt_tanhPerim_sq p) hT'2_le
    have hQ := (hQ_sign (T ^ 2) hx_T2).mp hT'2_le; have hTx := sub_pos.mpr hx_T2
    have hx_mem : x ∈ Set.Icc (xMinus T) (xPlus T) := by
      rw [mem_Icc_xMinus_xPlus_iff hT_gt.le]
      have : 0 ≤ (T ^ 2 - x) * Real.tan p.αt ^ 2 := by positivity
      exact nonneg_of_mul_nonneg_left (by linarith [hQ_alt]) (sq_pos_of_pos hT_pos)
    refine ⟨hx_mem, ?_⟩
    have htan_le_sq : Real.tan |p.αt| ^ 2 ≤ Real.tan (alphaMax x T) ^ 2 := by
      rw [← htan_abs, sq_abs, tan_alphaMax_sq hT_gt.le hT_lt hx_mem, le_div_iff₀ hTx]
      linarith [hQ_alt]
    have htan_nn := Real.tan_nonneg_of_nonneg_of_le_pi_div_two
      (alphaMax_nonneg hT_gt.le hT_lt hx_mem)
      (by linarith [alphaMax_lt_pi_div_four hT_gt.le hT_lt hx_mem, Real.pi_pos])
    have htan_le : Real.tan |p.αt| ≤ Real.tan (alphaMax x T) := by
      nlinarith [show 0 ≤ Real.tan |p.αt| from by rw [← htan_abs]; exact abs_nonneg _]
    by_contra hgt; push Not at hgt
    have hstrict := Real.strictMonoOn_tan
      ⟨by linarith [alphaMax_nonneg hT_gt.le hT_lt hx_mem, Real.pi_pos],
        by linarith [alphaMax_lt_pi_div_four hT_gt.le hT_lt hx_mem, Real.pi_pos]⟩
      ⟨by linarith [abs_nonneg p.αt, Real.pi_pos], hαt_bd⟩ hgt
    linarith
  · rintro ⟨hx_mem, hα_le⟩
    have hx_T2 := lt_of_le_of_lt hx_mem.2 (xPlus_lt_sq hT_gt.le hT_lt)
    have hTx := sub_pos.mpr hx_T2; have hM_nn := alphaMax_nonneg hT_gt.le hT_lt hx_mem
    have hM_lt : alphaMax x T < Real.pi / 2 :=
      lt_trans (alphaMax_lt_pi_div_four hT_gt.le hT_lt hx_mem) (by linarith [Real.pi_pos])
    have htan_le := tan_abs_le_tan hαt_bd hM_nn hM_lt hα_le
    have htan_sq_le : Real.tan p.αt ^ 2 ≤ Real.tan (alphaMax x T) ^ 2 := by
      rw [← sq_abs (Real.tan p.αt)]; nlinarith [abs_nonneg (Real.tan p.αt)]
    rw [tan_alphaMax_sq hT_gt.le hT_lt hx_mem, le_div_iff₀ hTx] at htan_sq_le
    have hT'2_le := (hQ_sign (T ^ 2) hx_T2).mpr (by linarith [hQ_alt])
    nlinarith [hT'_pos, hT_pos]

private lemma measurableSet_perimSublevelSet (P : ℝ) : MeasurableSet (perimSublevelSet P) := by
  have hm_ta : Measurable (fun q : ℝ × ℝ ↦ tildeAlpha q.2) := by
    rw [show (fun q : ℝ × ℝ ↦ tildeAlpha q.2) = fun q ↦ q.2 - Real.pi / 4 from
      funext fun q ↦ tildeAlpha_def q.2]
    exact measurable_snd.sub measurable_const
  have hm_cos := Real.measurable_cos.comp hm_ta
  have hm_adm : MeasurableSet admissibleSet := by
    have heq : admissibleSet =
        {q : ℝ × ℝ | -(Real.pi / 4) < tildeAlpha q.2} ∩
          {q : ℝ × ℝ | tildeAlpha q.2 < Real.pi / 4} ∩
          {q : ℝ × ℝ | (Real.sqrt 2 * Real.cos (tildeAlpha q.2))⁻¹ < q.1} ∩
          {q : ℝ × ℝ | q.1 < 1} := by
      ext ⟨a, α⟩; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_admissibleSet_iff]; tauto
    rw [heq]
    exact (((measurableSet_lt measurable_const hm_ta).inter
      (measurableSet_lt hm_ta measurable_const)).inter
      (measurableSet_lt ((measurable_const.mul hm_cos).inv) measurable_fst)).inter
      (measurableSet_lt measurable_fst measurable_const)
  have hm_b : Measurable (fun q : ℝ × ℝ ↦ bParam q.1 q.2) := by
    rw [show (fun q : ℝ × ℝ ↦ bParam q.1 q.2) =
        fun q ↦ (Real.sqrt 2 * q.1 * Real.cos (tildeAlpha q.2))⁻¹ from
      funext fun q ↦ bParam_def q.1 q.2]
    exact ((measurable_const.mul measurable_fst).mul hm_cos).inv
  have hm_arcosh : Measurable Real.arcosh := by
    rw [show Real.arcosh = fun x : ℝ ↦ Real.log (x + Real.sqrt (x ^ 2 - 1)) from
      funext fun _ ↦ rfl]
    exact Real.measurable_log.comp
      (measurable_id.add ((measurable_id.pow_const 2).sub measurable_const).sqrt)
  have hm_perim : Measurable (fun q : ℝ × ℝ ↦ perimVal q.1 q.2) := by
    rw [show (fun q : ℝ × ℝ ↦ perimVal q.1 q.2) = fun q ↦
        8 * Real.arcosh ((1 - q.1 ^ 2 * bParam q.1 q.2 ^ 2 +
          Real.sqrt ((1 - q.1 ^ 2) ^ 2 + (1 - bParam q.1 q.2 ^ 2) ^ 2)) /
            ((1 - q.1 ^ 2) * (1 - bParam q.1 q.2 ^ 2))) from
      funext fun q ↦ perimVal_def q.1 q.2]
    refine measurable_const.mul (hm_arcosh.comp (Measurable.div ?_ ?_))
    · exact ((measurable_const.sub ((measurable_fst.pow_const 2).mul (hm_b.pow_const 2))).add
        (((measurable_const.sub (measurable_fst.pow_const 2)).pow_const 2).add
          ((measurable_const.sub (hm_b.pow_const 2)).pow_const 2)).sqrt)
    · exact (measurable_const.sub (measurable_fst.pow_const 2)).mul
        (measurable_const.sub (hm_b.pow_const 2))
  exact hm_adm.inter (measurableSet_le hm_perim measurable_const)

private lemma measurable_wpDensity_prod : Measurable (fun q : ℝ × ℝ ↦ wpDensity q.1 q.2) := by
  rw [show (fun q : ℝ × ℝ ↦ wpDensity q.1 q.2) = fun q ↦
      8 * q.1 / ((1 - q.1 ^ 2) * (2 * q.1 ^ 2 * Real.cos (q.2 - Real.pi / 4) ^ 2 - 1)) from
    funext fun q ↦ by rw [wpDensity_def, tildeAlpha_def]]
  exact (measurable_const.mul measurable_fst).div ((measurable_const.sub
    (measurable_fst.pow_const 2)).mul (((measurable_const.mul (measurable_fst.pow_const 2)).mul
      ((Real.measurable_cos.comp (measurable_snd.sub measurable_const)).pow_const 2)).sub
        measurable_const))

private lemma perimSublevelSet_PReg_measure_zero :
    (volume.prod volume) (perimSublevelSet PReg) = 0 := by
  have hsub : perimSublevelSet PReg ⊆ ({aReg} ×ˢ {alphaReg}) := by
    rintro ⟨a, α⟩ ⟨ha_adm, hle⟩
    let q : AdmissibleParam := ⟨a, α, ha_adm⟩
    obtain ⟨rfl, rfl⟩ := (perimVal_eq_PReg_iff q).mp (le_antisymm hle (perimVal_ge_PReg q))
    exact ⟨rfl, rfl⟩
  exact MeasureTheory.measure_mono_null hsub (by simp)

private lemma perimSublevelSet_subset_box {P : ℝ} (hP : PReg < P) :
    perimSublevelSet P ⊆
      Set.Icc (aMinus (tanhPerim P)) (aPlus (tanhPerim P)) ×ˢ Set.Icc 0 (Real.pi / 2) := by
  rintro ⟨a, α⟩ ⟨ha_adm, hle⟩
  set T := tanhPerim P
  have hT_gt := tanhPerim_gt_TReg hP; have hT_lt := tanhPerim_lt_one_real P
  let q : AdmissibleParam := ⟨a, α, ha_adm⟩
  have hmem := (perimVal_le_iff_of_admissible hP q).mp hle
  refine ⟨⟨?_, ?_⟩, ⟨q.α_pos.le, q.α_lt_pi_div_two.le⟩⟩
  · have hsq : aMinus T ^ 2 ≤ a ^ 2 := by rw [aMinus_sq hT_gt.le hT_lt]; exact hmem.1.1
    nlinarith [aMinus_pos hT_gt.le hT_lt, q.a_pos]
  · have hsq : a ^ 2 ≤ aPlus T ^ 2 := by rw [aPlus_sq hT_gt.le hT_lt]; exact hmem.1.2
    nlinarith [aPlus_pos hT_gt.le hT_lt, q.a_pos]

theorem integrableOn_wpDensity_perimSublevelSet {P : ℝ} (hP : PReg ≤ P) :
    IntegrableOn (fun p : ℝ × ℝ ↦ wpDensity p.1 p.2) (perimSublevelSet P)
      (volume.prod volume) := by
  rcases eq_or_lt_of_le hP with rfl | hP_gt
  · rw [IntegrableOn,
      MeasureTheory.Measure.restrict_eq_zero.mpr perimSublevelSet_PReg_measure_zero]
    exact MeasureTheory.integrable_zero_measure
  · set T := tanhPerim P
    have hT_gt := tanhPerim_gt_TReg hP_gt; have hT_lt := tanhPerim_lt_one_real P
    have hT_pos := lt_trans TReg_pos hT_gt; have hT2_lt : T ^ 2 < 1 := by nlinarith
    have hx_lt1 := xPlus_lt_one hT_gt.le hT_lt
    have hbox_lt : (volume.prod volume)
        (Set.Icc (aMinus T) (aPlus T) ×ˢ Set.Icc 0 (Real.pi / 2)) < ⊤ := by
      rw [MeasureTheory.Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have hs_fin : (volume.prod volume) (perimSublevelSet P) ≠ ⊤ :=
      (lt_of_le_of_lt (MeasureTheory.measure_mono (perimSublevelSet_subset_box hP_gt)) hbox_lt).ne
    refine MeasureTheory.Measure.integrableOn_of_bounded
      (M := 8 / ((1 - xPlus T) * ((1 - T ^ 2) ^ 2 / 4))) hs_fin
      measurable_wpDensity_prod.aestronglyMeasurable ?_
    refine MeasureTheory.ae_restrict_of_forall_mem (measurableSet_perimSublevelSet P) ?_
    rintro ⟨a, α⟩ ⟨ha_adm, hle⟩
    let q : AdmissibleParam := ⟨a, α, ha_adm⟩
    obtain ⟨hx_mem, hα_le⟩ := (perimVal_le_iff_of_admissible hP_gt q).mp hle
    have hcos_sq : (1 / 2 : ℝ) < Real.cos q.αt ^ 2 := by
      have hsq : ((Real.sqrt 2)⁻¹) ^ 2 < Real.cos q.αt ^ 2 := by
        nlinarith [q.one_div_sqrt_two_lt_cos_αt, inv_nonneg.mpr (Real.sqrt_nonneg 2)]
      rw [inv_pow, sqrt_two_sq] at hsq; linarith
    have hαt_bd : |q.αt| < Real.pi / 2 := abs_lt.mpr
      ⟨by linarith [q.αt_gt, Real.pi_pos], by linarith [q.αt_lt, Real.pi_pos]⟩
    have hM_lt : alphaMax (a ^ 2) T < Real.pi / 2 :=
      lt_trans (alphaMax_lt_pi_div_four hT_gt.le hT_lt hx_mem) (by linarith [Real.pi_pos])
    have htan_le := tan_abs_le_tan hαt_bd (alphaMax_nonneg hT_gt.le hT_lt hx_mem) hM_lt hα_le
    have htan_sq_le : Real.tan q.αt ^ 2 ≤ Real.tan (alphaMax (a ^ 2) T) ^ 2 := by
      rw [← sq_abs (Real.tan q.αt)]; nlinarith [abs_nonneg (Real.tan q.αt)]
    have hx_T2 : a ^ 2 < T ^ 2 := lt_of_le_of_lt hx_mem.2 (xPlus_lt_sq hT_gt.le hT_lt)
    have hTx : 0 < T ^ 2 - a ^ 2 := sub_pos.mpr hx_T2
    have hsub_ge : (1 - T ^ 2) ^ 2 / 2 ≤ 2 * a ^ 2 - 1 - Real.tan q.αt ^ 2 := by
      rw [tan_alphaMax_sq hT_gt.le hT_lt hx_mem] at htan_sq_le
      have hid : 2 * a ^ 2 - 1 -
          T ^ 2 * ((2 + T ^ 2) * a ^ 2 - 2 * (a ^ 2) ^ 2 - 1) / (T ^ 2 - a ^ 2) =
          a ^ 2 * (1 - T ^ 2) * (T ^ 2 - 2 * a ^ 2 + 1) / (T ^ 2 - a ^ 2) := by
        field_simp [hTx.ne']; ring
      have ha2_half : 1 / 2 < a ^ 2 := q.half_lt_a_sq
      have h1T : 0 < 1 - T ^ 2 := by linarith
      have h2 : (1 - T ^ 2) ^ 2 ≤ (1 - T ^ 2) * (T ^ 2 - 2 * a ^ 2 + 1) := by nlinarith
      have hnum_ge : (1 / 2 : ℝ) * (1 - T ^ 2) ^ 2 ≤
          a ^ 2 * (1 - T ^ 2) * (T ^ 2 - 2 * a ^ 2 + 1) := by nlinarith
      have hdiv_ge : (1 / 2 : ℝ) * (1 - T ^ 2) ^ 2 ≤
          a ^ 2 * (1 - T ^ 2) * (T ^ 2 - 2 * a ^ 2 + 1) / (T ^ 2 - a ^ 2) := by
        rw [le_div_iff₀ hTx]; have : T ^ 2 - a ^ 2 ≤ 1 := by linarith [sq_pos_of_pos q.a_pos]
        nlinarith [sq_nonneg (1 - T ^ 2)]
      linarith
    have hden2_ge : (1 - T ^ 2) ^ 2 / 4 ≤ 2 * a ^ 2 * Real.cos q.αt ^ 2 - 1 := by
      rw [two_mul_sq_mul_cos_sq_sub_one (a ^ 2) q.αt q.cos_αt_pos.ne']
      nlinarith [sq_nonneg (1 - T ^ 2)]
    have ha2_le : a ^ 2 ≤ xPlus T := hx_mem.2
    have h1 : 0 < 1 - a ^ 2 := by linarith
    have h2 : 0 < 2 * a ^ 2 * Real.cos (tildeAlpha α) ^ 2 - 1 := by
      rw [← AdmissibleParam.αt_def q]; exact q.two_mul_a_sq_mul_cos_sq_sub_one_pos
    have ha_pos : 0 < a := q.a_pos; have ha_le : a ≤ 1 := q.a_lt_one.le
    have hden1_pos : 0 < 1 - xPlus T := sub_pos.mpr hx_lt1
    have hden2_pos : 0 < (1 - T ^ 2) ^ 2 / 4 := by positivity
    have hden_pos : 0 < (1 - a ^ 2) * (2 * a ^ 2 * Real.cos (tildeAlpha α) ^ 2 - 1) :=
      mul_pos h1 h2
    have hden_ge : (1 - xPlus T) * ((1 - T ^ 2) ^ 2 / 4) ≤
        (1 - a ^ 2) * (2 * a ^ 2 * Real.cos (tildeAlpha α) ^ 2 - 1) := by
      rw [← AdmissibleParam.αt_def q]
      exact mul_le_mul (by linarith) hden2_ge hden2_pos.le h1.le
    have hwp_pos : 0 ≤ wpDensity a α := by rw [wpDensity_def]; positivity
    rw [Real.norm_of_nonneg hwp_pos, wpDensity_def]
    calc 8 * a / ((1 - a ^ 2) * (2 * a ^ 2 * Real.cos (tildeAlpha α) ^ 2 - 1))
        ≤ 8 * 1 / ((1 - a ^ 2) * (2 * a ^ 2 * Real.cos (tildeAlpha α) ^ 2 - 1)) := by gcongr
      _ ≤ 8 / ((1 - xPlus T) * ((1 - T ^ 2) ^ 2 / 4)) := by rw [mul_one]; gcongr

private lemma slice_perimSublevelSet_eq {P a : ℝ} (hP : PReg < P)
    (ha : a ∈ Set.Ioo (aMinus (tanhPerim P)) (aPlus (tanhPerim P))) (α : ℝ) :
    (a, α) ∈ perimSublevelSet P ↔
      α ∈ Set.Icc (Real.pi / 4 - alphaMax (a ^ 2) (tanhPerim P))
        (Real.pi / 4 + alphaMax (a ^ 2) (tanhPerim P)) := by
  set T := tanhPerim P
  have hT_gt := tanhPerim_gt_TReg hP; have hT_lt := tanhPerim_lt_one_real P
  have ha_pos := lt_trans (aMinus_pos hT_gt.le hT_lt) ha.1
  have ha_sq_mem := sq_mem_Ioo_of_mem_Ioo hT_gt.le hT_lt ha
  have ha_sq_cc : a ^ 2 ∈ Set.Icc (xMinus T) (xPlus T) := ⟨ha_sq_mem.1.le, ha_sq_mem.2.le⟩
  constructor
  · rintro ⟨ha_adm, hle⟩
    have hα_le := (perimVal_le_iff_of_admissible hP ⟨a, α, ha_adm⟩).mp hle |>.2
    have habs : |tildeAlpha α| ≤ alphaMax (a ^ 2) T := by
      simpa [AdmissibleParam.αt_def] using hα_le
    rw [abs_le, tildeAlpha_def] at habs; exact ⟨by linarith, by linarith⟩
  · intro hα
    have hαt_bd : |tildeAlpha α| ≤ alphaMax (a ^ 2) T := by
      rw [abs_le, tildeAlpha_def]; exact ⟨by linarith [hα.1], by linarith [hα.2]⟩
    have hM_lt := alphaMax_lt_pi_div_four hT_gt.le hT_lt ha_sq_cc
    have hαt_pi4 := abs_lt.mp (lt_of_le_of_lt hαt_bd hM_lt)
    have hM_lt2 : alphaMax (a ^ 2) T < Real.pi / 2 := lt_trans hM_lt (by linarith [Real.pi_pos])
    have htan_le := tan_abs_le_tan (lt_of_le_of_lt hαt_bd hM_lt2)
      (alphaMax_nonneg hT_gt.le hT_lt ha_sq_cc) hM_lt2 hαt_bd
    have htanM_lt : Real.tan (alphaMax (a ^ 2) T) < Real.sqrt (2 * a ^ 2 - 1) := by
      have hx_half := lt_trans (half_lt_xMinus hT_gt.le hT_lt) ha_sq_mem.1
      have hsq_pos := Real.sqrt_pos.mpr (by linarith : 0 < 2 * a ^ 2 - 1)
      rw [alphaMax, Real.tan_arctan]; nlinarith [tanh_arcosh_lt_one (fFunc (a ^ 2) T)]
    have htan_sq_lt : Real.tan (tildeAlpha α) ^ 2 < 2 * a ^ 2 - 1 := by
      have hx_half := lt_trans (half_lt_xMinus hT_gt.le hT_lt) ha_sq_mem.1
      have hlt := lt_of_le_of_lt htan_le htanM_lt
      have h3 : |Real.tan (tildeAlpha α)| ^ 2 < Real.sqrt (2 * a ^ 2 - 1) ^ 2 := by
        nlinarith [abs_nonneg (Real.tan (tildeAlpha α))]
      rwa [sq_abs, Real.sq_sqrt (by linarith)] at h3
    have ha_lt_one : a < 1 := by
      have : a ^ 2 < 1 := lt_trans ha_sq_mem.2 (xPlus_lt_one hT_gt.le hT_lt); nlinarith
    have ha_adm := mem_admissibleSet_of_tan_sq_lt ha_pos ha_lt_one hαt_pi4.1 hαt_pi4.2 htan_sq_lt
    refine ⟨ha_adm, (perimVal_le_iff_of_admissible hP ⟨a, α, ha_adm⟩).mpr ⟨ha_sq_cc, ?_⟩⟩
    simpa [AdmissibleParam.αt_def] using hαt_bd

private lemma inner_wp_integral_eq {T a : ℝ} (hT0 : TReg < T) (hT1 : T < 1)
    (ha : a ∈ Set.Ioo (aMinus T) (aPlus T)) :
    (∫ α in (Real.pi / 4 - alphaMax (a ^ 2) T)..(Real.pi / 4 + alphaMax (a ^ 2) T),
        wpDensity a α) =
      areaWPIntegrand (a ^ 2) T * (2 * a) := by
  set x := a ^ 2; set M := alphaMax x T; set c := Real.sqrt (2 * x - 1)
  have ha_pos := lt_trans (aMinus_pos hT0.le hT1) ha.1
  have hx_mem := sq_mem_Ioo_of_mem_Ioo hT0.le hT1 ha
  have hx_cc : x ∈ Set.Icc (xMinus T) (xPlus T) := ⟨hx_mem.1.le, hx_mem.2.le⟩
  have hx_half := lt_trans (half_lt_xMinus hT0.le hT1) hx_mem.1
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by linarith)
  have hc_sq : c ^ 2 = 2 * x - 1 := Real.sq_sqrt (by linarith)
  have hx_lt1 := lt_trans hx_mem.2 (xPlus_lt_one hT0.le hT1)
  have hM_nn := alphaMax_nonneg hT0.le hT1 hx_cc
  have hM_lt := alphaMax_lt_pi_div_four hT0.le hT1 hx_cc
  have hshift : (∫ α in (Real.pi / 4 - M)..(Real.pi / 4 + M), wpDensity a α) =
      ∫ t in (-M)..M, 8 * a / ((1 - x) * (2 * x * Real.cos t ^ 2 - 1)) := by
    have hcomp := intervalIntegral.integral_comp_add_right (fun α ↦ wpDensity a α) (Real.pi / 4)
      (a := -M) (b := M)
    rw [show -M + Real.pi / 4 = Real.pi / 4 - M by ring,
      show M + Real.pi / 4 = Real.pi / 4 + M by ring] at hcomp
    rw [← hcomp]; refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [wpDensity_def, tildeAlpha_def, show t + Real.pi / 4 - Real.pi / 4 = t by ring]
  rw [hshift]
  have htanM_lt : Real.tan M < c := by
    dsimp [M]; rw [alphaMax, Real.tan_arctan]; nlinarith [tanh_arcosh_lt_one (fFunc x T)]
  have ht_prop : ∀ t ∈ Set.uIcc (-M) M,
      Real.cos t ≠ 0 ∧ Real.tan t / c ∈ Set.Ioo (-1 : ℝ) 1 ∧
        0 < 2 * x * Real.cos t ^ 2 - 1 := by
    intro t ht; rw [Set.uIcc_of_le (by linarith)] at ht
    have ht_bd : |t| ≤ M := abs_le.mpr ⟨ht.1, ht.2⟩
    have ht_pi4 := abs_lt.mp (lt_of_le_of_lt ht_bd hM_lt)
    have hcos_pos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [ht_pi4.1, Real.pi_pos], by linarith [ht_pi4.2, Real.pi_pos]⟩
    have hM_lt2 : M < Real.pi / 2 := lt_trans hM_lt (by linarith [Real.pi_pos])
    have htan_bd := tan_abs_le_tan (lt_of_le_of_lt ht_bd hM_lt2) hM_nn hM_lt2 ht_bd
    have htan_c : |Real.tan t / c| < 1 := by
      rw [abs_div, abs_of_pos hc_pos, div_lt_one hc_pos]; exact lt_of_le_of_lt htan_bd htanM_lt
    have hden_pos : 0 < 2 * x * Real.cos t ^ 2 - 1 := by
      have h1 := lt_of_le_of_lt htan_bd htanM_lt
      have h2 : |Real.tan t| ^ 2 < c ^ 2 := by nlinarith [abs_nonneg (Real.tan t)]
      rw [sq_abs, hc_sq] at h2
      rw [two_mul_sq_mul_cos_sq_sub_one x t hcos_pos.ne']
      exact mul_pos (sq_pos_of_pos hcos_pos) (by linarith)
    exact ⟨hcos_pos.ne', abs_lt.mp htan_c, hden_pos⟩
  let G : ℝ → ℝ := fun t ↦ (8 * a / ((1 - x) * c)) * Real.artanh (Real.tan t / c)
  have hderiv : ∀ t ∈ Set.uIcc (-M) M,
      HasDerivAt G (8 * a / ((1 - x) * (2 * x * Real.cos t ^ 2 - 1))) t := by
    intro t ht; obtain ⟨hcos_ne, hmem_Ioo, _⟩ := ht_prop t ht
    have h2 := (((Real.hasDerivAt_tan hcos_ne).div_const c).artanh hmem_Ioo).const_mul
      (8 * a / ((1 - x) * c))
    convert h2 using 1
    have h1mx : 1 - x ≠ 0 := by linarith
    have hid : (1 - (Real.tan t / c) ^ 2) * (Real.cos t ^ 2 * c ^ 2) =
        2 * x * Real.cos t ^ 2 - 1 := by
      rw [two_mul_sq_mul_cos_sq_sub_one x t hcos_ne, ← hc_sq, div_pow]; field_simp [hc_pos.ne']
    have h1u : 1 - (Real.tan t / c) ^ 2 ≠ 0 := by
      have := hmem_Ioo.1; have := hmem_Ioo.2; nlinarith
    rw [← hid]; field_simp [h1mx, hc_pos.ne', hcos_ne, h1u]
  have hcont : ContinuousOn (fun t ↦ 8 * a / ((1 - x) * (2 * x * Real.cos t ^ 2 - 1)))
      (Set.uIcc (-M) M) :=
    ContinuousOn.div continuousOn_const (continuousOn_const.mul (by fun_prop)) fun t ht ↦
      mul_ne_zero (by linarith) (ht_prop t ht).2.2.ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hG_neg : G (-M) = -G M := by
    dsimp [G]; rw [Real.tan_neg, neg_div, Real.artanh_neg_eq_neg_artanh]; ring
  have htan_div : Real.tan M / c = Real.tanh (Real.arcosh (fFunc x T)) := by
    dsimp [M]; rw [alphaMax, Real.tan_arctan, show Real.sqrt (2 * x - 1) = c from rfl]
    field_simp [hc_pos.ne']
  rw [hG_neg, sub_neg_eq_add, ← two_mul, show 2 * G M =
      (16 * a / ((1 - x) * c)) * Real.artanh (Real.tan M / c) by dsimp [G]; ring,
    htan_div, Real.artanh_tanh, areaWPIntegrand_def, show Real.sqrt (2 * x - 1) = c from rfl]
  field_simp [(by linarith : 1 - x ≠ 0), hc_pos.ne']; ring

theorem areaWP_eq_setIntegral_wpDensity {P : ℝ} (hP : PReg ≤ P) :
    areaWP P = ∫ p in perimSublevelSet P, wpDensity p.1 p.2 ∂(volume.prod volume) := by
  rcases eq_or_lt_of_le hP with rfl | hP_gt
  · rw [areaWP_PReg,
      MeasureTheory.Measure.restrict_eq_zero.mpr perimSublevelSet_PReg_measure_zero,
      MeasureTheory.integral_zero_measure]
  · set T := tanhPerim P
    have hT_gt := tanhPerim_gt_TReg hP_gt; have hT_lt := tanhPerim_lt_one_real P
    have hint := (integrableOn_wpDensity_perimSublevelSet hP_gt.le).integrable_indicator
      (measurableSet_perimSublevelSet P)
    rw [← MeasureTheory.integral_indicator (measurableSet_perimSublevelSet P),
      MeasureTheory.integral_prod _ hint]
    have houter_supp : ∀ a : ℝ, a ∉ Set.Icc (aMinus T) (aPlus T) →
        (∫ α, (perimSublevelSet P).indicator (fun p : ℝ × ℝ ↦ wpDensity p.1 p.2) (a, α)) =
          0 := fun a ha ↦ by
      have h0 : ∀ α : ℝ,
          (perimSublevelSet P).indicator (fun p : ℝ × ℝ ↦ wpDensity p.1 p.2) (a, α) = 0 :=
        fun α ↦ Set.indicator_of_notMem
          (fun hm ↦ ha (perimSublevelSet_subset_box hP_gt hm).1) _
      simp [h0]
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero houter_supp,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (aMinus_lt_aPlus hT_gt hT_lt).le]
    have hcongr : ∫ a in aMinus T..aPlus T,
        (∫ α, (perimSublevelSet P).indicator (fun p : ℝ × ℝ ↦ wpDensity p.1 p.2) (a, α)) =
        ∫ a in aMinus T..aPlus T, areaWPIntegrand (a ^ 2) T * (2 * a) := by
      refine intervalIntegral.integral_congr_Ioo_of_le (aMinus_lt_aPlus hT_gt hT_lt).le
        fun a ha ↦ ?_
      have hx_mem := sq_mem_Ioo_of_mem_Ioo hT_gt.le hT_lt ha
      have hM_le : Real.pi / 4 - alphaMax (a ^ 2) T ≤ Real.pi / 4 + alphaMax (a ^ 2) T := by
        linarith [alphaMax_nonneg hT_gt.le hT_lt ⟨hx_mem.1.le, hx_mem.2.le⟩]
      have hind_eq : (fun α ↦ (perimSublevelSet P).indicator
            (fun p : ℝ × ℝ ↦ wpDensity p.1 p.2) (a, α)) =
          (Set.Icc (Real.pi / 4 - alphaMax (a ^ 2) T)
            (Real.pi / 4 + alphaMax (a ^ 2) T)).indicator (wpDensity a) := by
        funext α; by_cases hmem : (a, α) ∈ perimSublevelSet P
        · rw [Set.indicator_of_mem hmem,
            Set.indicator_of_mem ((slice_perimSublevelSet_eq hP_gt ha α).mp hmem)]
        · rw [Set.indicator_of_notMem hmem,
            Set.indicator_of_notMem (fun h ↦ hmem ((slice_perimSublevelSet_eq hP_gt ha α).mpr h))]
      rw [hind_eq, MeasureTheory.integral_indicator measurableSet_Icc,
        MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hM_le]
      exact inner_wp_integral_eq hT_gt hT_lt ha
    rw [hcongr]
    have hsub := intervalIntegral.integral_comp_mul_deriv' (a := aMinus T) (b := aPlus T)
      (f := fun a ↦ a ^ 2) (f' := fun a ↦ 2 * a) (g := fun x ↦ areaWPIntegrand x T)
      (fun a _ ↦ by simpa using hasDerivAt_pow 2 a) (by fun_prop) ?_
    · rw [aMinus_sq hT_gt.le hT_lt, aPlus_sq hT_gt.le hT_lt] at hsub
      dsimp only [Function.comp_def] at hsub; exact (hsub.trans (areaWP_def P).symm).symm
    · refine (continuousOn_areaWPIntegrand hT_gt.le hT_lt).mono ?_
      rintro x ⟨a, ha, rfl⟩; rw [Set.uIcc_of_le (aMinus_lt_aPlus hT_gt hT_lt).le] at ha
      have ha_pos := lt_of_lt_of_le (aMinus_pos hT_gt.le hT_lt) ha.1
      rw [← aMinus_sq hT_gt.le hT_lt, ← aPlus_sq hT_gt.le hT_lt]
      exact ⟨by nlinarith [aMinus_pos hT_gt.le hT_lt, ha.1],
        by nlinarith [aPlus_pos hT_gt.le hT_lt, ha.2]⟩

end WeilPeterssonArea

end Papers.arxiv_1608_05340
