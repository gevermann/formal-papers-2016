module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laszlo Bela Kish, Claes Goran Granqvist,
   "Comments On "A New Transient Attack On The Kish Key Distribution System"", arXiv:1606.02697,
   https://arxiv.org/abs/1606.02697, DOI: https://doi.org/10.1515/mms-2016-0039. Original paper
   copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Card
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# KLJN Equilibrium, RC Transient Scaling, and XOR Privacy Amplification

This module formalizes Section 1 and Figure 1 of Laszlo B. Kish and Claes G. Granqvist,
*Comments On "A New Transient Attack On The Kish Key Distribution System"* (`arXiv:1606.02697`,
`paper.md`, lines 21–29).

## Main definitions

- `Papers.arxiv_1606_02697.johnsonNoisePSD` and `johnsonRMSVoltage`: Johnson–Nyquist thermal
  noise voltage power spectral density `S(f) = 4 k T R` and RMS voltage `√(4 k T R Δf)`.
- `Papers.arxiv_1606_02697.rcStepVoltage` and `rcLinearRampVoltage`: exact solutions of the RC
  cable-charging ODEs under abrupt switching and symmetric linear ramping.
- `Papers.arxiv_1606_02697.KLJNLoop`: the classical Kirchhoff-law-Johnson-noise (KLJN) loop with
  current PSD `S_i`, voltage PSD `S_u`, cross-spectral density, one-way power flows, and joint
  stationary wire Gaussian law.
- `Papers.arxiv_1606_02697.xorPAProb` and `binaryInfoLeak`: iterated 2-bit XOR privacy
  amplification and binary symmetric Shannon mutual-information leakage `1 - H₂(p)`.

## Main results

- `johnson_rc_initial_rate_scaling` and `johnson_rc_linearRamp_initial_accel`: both abrupt
  switching (`v'(0)`) and symmetric linear ramping (`v''(0)`) scale as `1 / √R`, strictly
  distinguishing `R_L < R_H` (`paper.md:21`).
- `KLJNLoop.currentPSD_eq`, `KLJNLoop.loopResistance_eq_of_currentPSD`, `KLJNLoop.voltagePSD_eq`,
  `KLJNLoop.crossPSD_eq_zero`, `KLJNLoop.netPowerFlow_eq_zero`, and `KLJNLoop.swap_wireGaussianLaw`:
  equilibrium laws and `LH`/`HL` observational symmetry of Figure 1 (`paper.md:26`).
- `xorPA_bernoulli_step`, `xorPAProb_eq`, `xorPAProb_four_stages_bounds`, and
  `xorPAProb_three_stages_at_08_gt`: exact Bernoulli product-measure derivation and 4-stage range
  verification for `p ∈ [0.7, 0.8]` (`paper.md:29`).
- `xorPAProb_four_stages_infoLeak_le_075`, `binaryInfoLeak_05006_gt_ten_pow_neg_eight`,
  `binaryInfoLeak_xorPA4_08_gt_ten_pow_neg_eight`, and `xorPAProb_five_stages_infoLeak_08`:
  quadratic Shannon information-leakage bounds and quantitative note on the `10⁻⁸` threshold
  (`paper.md:29`).
-/

public section

namespace Papers.arxiv_1606_02697

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal unitInterval

/-! ### Section 1.1: Johnson–Nyquist Noise and RC Transient Charging (`paper.md:21`) -/

/-- Johnson–Nyquist thermal voltage noise power spectral density `S(f) = 4 k T R` (`paper.md:21`).
-/
noncomputable def johnsonNoisePSD (k T R : ℝ) : ℝ := 4 * k * T * R

/-- Explicit Johnson–Nyquist formula `S(f) = 4 k T R`. -/
theorem johnsonNoisePSD_eq_four_mul (k T R : ℝ) : johnsonNoisePSD k T R = 4 * k * T * R := by
  unfold johnsonNoisePSD
  rfl

/-- Root-mean-square Johnson–Nyquist voltage `U₀ = √(4 k T R Δf)` over bandwidth `Δf`
(`paper.md:21`). -/
noncomputable def johnsonRMSVoltage (k T R Δf : ℝ) : ℝ := √(johnsonNoisePSD k T R * Δf)

/-- Cable voltage `v(t) = U₀ (1 - exp(-t / (R C)))` when a capacitance `C` is charged from `0` by a
DC voltage `U₀` through resistance `R` (`paper.md:21`). -/
noncomputable def rcStepVoltage (U₀ R C t : ℝ) : ℝ := U₀ * (1 - Real.exp (-t / (R * C)))

/-- Initial condition `v(0) = 0` for the RC step-charging voltage. -/
theorem rcStepVoltage_zero (U₀ R C : ℝ) : rcStepVoltage U₀ R C 0 = 0 := by
  simp [rcStepVoltage]

/-- Derivative of the RC step-charging voltage:
`v'(t) = (U₀ / (R C)) exp(-t / (R C))`. -/
theorem hasDerivAt_rcStepVoltage (U₀ R C t : ℝ) :
    HasDerivAt (rcStepVoltage U₀ R C) (U₀ / (R * C) * Real.exp (-t / (R * C))) t := by
  unfold rcStepVoltage
  have h1 : HasDerivAt (fun s : ℝ ↦ -s / (R * C)) (-(1 : ℝ) / (R * C)) t := by
    simpa using (hasDerivAt_id t).neg.div_const (R * C)
  have h2 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s / (R * C)))
      (-(Real.exp (-t / (R * C)) * (-(1 : ℝ) / (R * C)))) t :=
    (h1.exp.const_sub 1)
  have h3 := h2.const_mul U₀
  convert h3 using 1
  ring

/-- The RC step-charging voltage satisfies the first-order RC circuit ODE
`R C v'(t) + v(t) = U₀`. -/
theorem rcStepVoltage_ode (U₀ R C t : ℝ) (hR : R ≠ 0) (hC : C ≠ 0) :
    R * C * deriv (rcStepVoltage U₀ R C) t + rcStepVoltage U₀ R C t = U₀ := by
  rw [(hasDerivAt_rcStepVoltage U₀ R C t).deriv]
  unfold rcStepVoltage
  have hRC : R * C ≠ 0 := mul_ne_zero hR hC
  field_simp [hRC]
  ring

/-- Initial rate of change at the entry point `t = 0`: `v'(0) = U₀ / (R C)`. -/
theorem rcStepVoltage_initial_rate (U₀ R C : ℝ) :
    deriv (rcStepVoltage U₀ R C) 0 = U₀ / (R * C) := by
  rw [(hasDerivAt_rcStepVoltage U₀ R C 0).deriv]
  simp

/-- Under Johnson–Nyquist scaling `U₀ = √(4 k T R Δf)`, the initial cable-voltage charging rate
scales inversely with `√R`: `v'(0) = √(4 k T Δf) / (C √R)` (`paper.md:21`). -/
theorem johnson_rc_initial_rate_scaling {k T Δf R C : ℝ}
    (hk : 0 ≤ k) (hT : 0 ≤ T) (hΔf : 0 ≤ Δf) (hR : 0 < R) :
    deriv (rcStepVoltage (johnsonRMSVoltage k T R Δf) R C) 0 =
      √(4 * k * T * Δf) / (C * √R) := by
  rw [rcStepVoltage_initial_rate, johnsonRMSVoltage, johnsonNoisePSD]
  have hmul : 4 * k * T * R * Δf = (4 * k * T * Δf) * R := by ring
  rw [hmul, Real.sqrt_mul (by positivity)]
  have hsq : R = √R * √R := (Real.mul_self_sqrt hR.le).symm
  have hsqrt_ne : √R ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hR)
  nth_rw 2 [hsq]
  field_simp [hsqrt_ne]

/-- For abrupt switching with Johnson–Nyquist sources, a larger resistance `R_H > R_L > 0` yields a
strictly larger RMS source voltage `√R_H > √R_L` yet a strictly smaller initial charging rate
`v'_H(0) < v'_L(0)` (`paper.md:21`). -/
theorem johnson_rc_initial_rate_strictAnti {k T Δf C R_L R_H : ℝ}
    (hk : 0 < k) (hT : 0 < T) (hΔf : 0 < Δf) (hC : 0 < C) (hRL : 0 < R_L) (hR : R_L < R_H) :
    deriv (rcStepVoltage (johnsonRMSVoltage k T R_H Δf) R_H C) 0 <
      deriv (rcStepVoltage (johnsonRMSVoltage k T R_L Δf) R_L C) 0 := by
  have hRH : 0 < R_H := lt_trans hRL hR
  rw [johnson_rc_initial_rate_scaling hk.le hT.le hΔf.le hRH,
    johnson_rc_initial_rate_scaling hk.le hT.le hΔf.le hRL]
  have hnum : 0 < √(4 * k * T * Δf) := Real.sqrt_pos.mpr (by positivity)
  have hden : C * √R_L < C * √R_H := mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hRL.le hR) hC
  exact div_lt_div_of_pos_left hnum (by positivity) hden

/-- Cable voltage `v(t) = α U₀ (t - R C (1 - exp(-t / (R C))))` under a symmetrically ramped
source voltage `α t U₀` starting from `v(0) = 0` (`paper.md:21`). -/
noncomputable def rcLinearRampVoltage (α U₀ R C t : ℝ) : ℝ :=
  α * U₀ * (t - R * C * (1 - Real.exp (-t / (R * C))))

/-- Initial condition `v(0) = 0` for the linearly ramped RC voltage. -/
theorem rcLinearRampVoltage_zero (α U₀ R C : ℝ) :
    rcLinearRampVoltage α U₀ R C 0 = 0 := by
  simp [rcLinearRampVoltage]

/-- First derivative of the linearly ramped RC voltage:
`v'(t) = α U₀ (1 - exp(-t / (R C)))`. -/
theorem hasDerivAt_rcLinearRampVoltage (α U₀ R C t : ℝ) (hR : R ≠ 0) (hC : C ≠ 0) :
    HasDerivAt (rcLinearRampVoltage α U₀ R C) (α * U₀ * (1 - Real.exp (-t / (R * C)))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -s / (R * C)) (-(1 : ℝ) / (R * C)) t := by
    simpa using (hasDerivAt_id t).neg.div_const (R * C)
  have h2 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s / (R * C)))
      (-(Real.exp (-t / (R * C)) * (-(1 : ℝ) / (R * C)))) t :=
    h1.exp.const_sub 1
  have h3 : HasDerivAt (rcLinearRampVoltage α U₀ R C)
      (α * U₀ * (1 - R * C * -(Real.exp (-t / (R * C)) * (-(1 : ℝ) / (R * C))))) t := by
    unfold rcLinearRampVoltage
    exact ((hasDerivAt_id t).sub (h2.const_mul (R * C))).const_mul (α * U₀)
  refine h3.congr_deriv ?_
  have hRC : R * C ≠ 0 := mul_ne_zero hR hC
  field_simp [hRC]

/-- The linearly ramped RC voltage satisfies `R C v'(t) + v(t) = α t U₀`. -/
theorem rcLinearRampVoltage_ode (α U₀ R C t : ℝ) (hR : R ≠ 0) (hC : C ≠ 0) :
    R * C * deriv (rcLinearRampVoltage α U₀ R C) t + rcLinearRampVoltage α U₀ R C t =
      α * t * U₀ := by
  rw [(hasDerivAt_rcLinearRampVoltage α U₀ R C t hR hC).deriv]
  unfold rcLinearRampVoltage
  ring

/-- Second derivative of the linearly ramped RC voltage at `t = 0`:
`v''(0) = α U₀ / (R C)`. -/
theorem rcLinearRampVoltage_initial_accel (α U₀ R C : ℝ) (hR : R ≠ 0) (hC : C ≠ 0) :
    deriv (deriv (rcLinearRampVoltage α U₀ R C)) 0 = α * U₀ / (R * C) := by
  have hfun : deriv (rcLinearRampVoltage α U₀ R C) = rcStepVoltage (α * U₀) R C := by
    funext s
    exact (hasDerivAt_rcLinearRampVoltage α U₀ R C s hR hC).deriv
  rw [hfun, rcStepVoltage_initial_rate]

/-- Symmetric linear ramping of the Johnson–Nyquist source amplitude does not eliminate the
`1 / √R` transient resistance signature: the initial voltage acceleration `v''(0)` still scales
inversely with `√R` (`paper.md:21`). -/
theorem johnson_rc_linearRamp_initial_accel {α k T Δf R C : ℝ}
    (hk : 0 ≤ k) (hT : 0 ≤ T) (hΔf : 0 ≤ Δf) (hR : 0 < R) (hC : C ≠ 0) :
    deriv (deriv (rcLinearRampVoltage α (johnsonRMSVoltage k T R Δf) R C)) 0 =
      α * √(4 * k * T * Δf) / (C * √R) := by
  rw [rcLinearRampVoltage_initial_accel α _ R C hR.ne' hC, johnsonRMSVoltage, johnsonNoisePSD]
  have hmul : 4 * k * T * R * Δf = (4 * k * T * Δf) * R := by ring
  rw [hmul, Real.sqrt_mul (by positivity)]
  have hsq : R = √R * √R := (Real.mul_self_sqrt hR.le).symm
  have hsqrt_ne : √R ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hR)
  nth_rw 2 [hsq]
  field_simp [hsqrt_ne]

/-- Under symmetric linear ramping (`α > 0`), `R_H > R_L > 0` still produces strictly distinct
initial voltage accelerations `v''_H(0) < v''_L(0)` (`paper.md:21`). -/
theorem johnson_rc_linearRamp_strictAnti {α k T Δf C R_L R_H : ℝ}
    (hα : 0 < α) (hk : 0 < k) (hT : 0 < T) (hΔf : 0 < Δf) (hC : 0 < C)
    (hRL : 0 < R_L) (hR : R_L < R_H) :
    deriv (deriv (rcLinearRampVoltage α (johnsonRMSVoltage k T R_H Δf) R_H C)) 0 <
      deriv (deriv (rcLinearRampVoltage α (johnsonRMSVoltage k T R_L Δf) R_L C)) 0 := by
  have hRH : 0 < R_H := lt_trans hRL hR
  rw [johnson_rc_linearRamp_initial_accel hk.le hT.le hΔf.le hRH hC.ne',
    johnson_rc_linearRamp_initial_accel hk.le hT.le hΔf.le hRL hC.ne']
  have hnum : 0 < α * √(4 * k * T * Δf) := mul_pos hα (Real.sqrt_pos.mpr (by positivity))
  have hden : C * √R_L < C * √R_H := mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hRL.le hR) hC
  exact div_lt_div_of_pos_left hnum (by positivity) hden

/-! ### Section 1.2: Classical KLJN Loop Equilibrium & Symmetry (Figure 1, `paper.md:26`) -/

/-- A classical Kirchhoff-law-Johnson-noise (KLJN) loop at common effective temperature `T > 0`
with Alice's resistance `rA > 0` and Bob's resistance `rB > 0` (Figure 1, `paper.md:26`). -/
@[ext]
structure KLJNLoop where
  /-- Boltzmann's constant `k > 0`. -/
  k : ℝ
  /-- Common effective temperature `T > 0`. -/
  T : ℝ
  /-- Alice's resistor value `R_A > 0`. -/
  rA : ℝ
  /-- Bob's resistor value `R_B > 0`. -/
  rB : ℝ
  /-- Positivity of Boltzmann's constant. -/
  hk : 0 < k
  /-- Positivity of temperature. -/
  hT : 0 < T
  /-- Positivity of Alice's resistance. -/
  hrA : 0 < rA
  /-- Positivity of Bob's resistance. -/
  hrB : 0 < rB

/-- Non-degenerate physical KLJN loop instance (`rA = 1000 Ω`, `rB = 9000 Ω`, `T = 300 K`). -/
theorem kljnLoop_nonvacuity : ∃ c : KLJNLoop, c.rA < c.rB :=
  ⟨⟨1, 300, 1000, 9000, by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩

/-- Total loop resistance `R_loop = R_A + R_B` (`paper.md:26`). -/
noncomputable def KLJNLoop.loopResistance (c : KLJNLoop) : ℝ := c.rA + c.rB

/-- Positivity of the total loop resistance `R_A + R_B > 0`. -/
theorem KLJNLoop.loopResistance_pos (c : KLJNLoop) : 0 < c.loopResistance :=
  add_pos c.hrA c.hrB

/-- Wire current noise power spectral density `S_i = (S_A + S_B) / (R_A + R_B)^2` from Kirchhoff's
laws for independent Johnson–Nyquist sources (`paper.md:26`). -/
noncomputable def KLJNLoop.currentPSD (c : KLJNLoop) : ℝ :=
  (johnsonNoisePSD c.k c.T c.rA + johnsonNoisePSD c.k c.T c.rB) / (c.rA + c.rB) ^ 2

/-- Wire voltage noise power spectral density `S_u = (R_B^2 S_A + R_A^2 S_B) / (R_A + R_B)^2`
from the voltage divider rule (`paper.md:26`). -/
noncomputable def KLJNLoop.voltagePSD (c : KLJNLoop) : ℝ :=
  (c.rB ^ 2 * johnsonNoisePSD c.k c.T c.rA + c.rA ^ 2 * johnsonNoisePSD c.k c.T c.rB) /
    (c.rA + c.rB) ^ 2

/-- Cross-spectral density between wire voltage `(R_B U_A + R_A U_B) / (R_A + R_B)` and loop
current `(U_A - U_B) / (R_A + R_B)`. -/
noncomputable def KLJNLoop.crossPSD (c : KLJNLoop) : ℝ :=
  (c.rB * johnsonNoisePSD c.k c.T c.rA - c.rA * johnsonNoisePSD c.k c.T c.rB) /
    (c.rA + c.rB) ^ 2

/-- Power spectral density delivered by Alice's noise source into Bob's resistor `R_B`. -/
noncomputable def KLJNLoop.powerFlowAtoB (c : KLJNLoop) : ℝ :=
  johnsonNoisePSD c.k c.T c.rA / (c.rA + c.rB) ^ 2 * c.rB

/-- Power spectral density delivered by Bob's noise source into Alice's resistor `R_A`. -/
noncomputable def KLJNLoop.powerFlowBtoA (c : KLJNLoop) : ℝ :=
  johnsonNoisePSD c.k c.T c.rB / (c.rA + c.rB) ^ 2 * c.rA

/-- Swapping Alice's and Bob's resistors (`LH ↔ HL`). -/
def KLJNLoop.swap (c : KLJNLoop) : KLJNLoop where
  k := c.k
  T := c.T
  rA := c.rB
  rB := c.rA
  hk := c.hk
  hT := c.hT
  hrA := c.hrB
  hrB := c.hrA

/-- Current noise spectrum simplifies to `S_i = 4 k T / R_loop` (`paper.md:26`). -/
theorem KLJNLoop.currentPSD_eq (c : KLJNLoop) :
    c.currentPSD = 4 * c.k * c.T / c.loopResistance := by
  unfold KLJNLoop.currentPSD KLJNLoop.loopResistance johnsonNoisePSD
  have hne : c.rA + c.rB ≠ 0 := ne_of_gt (add_pos c.hrA c.hrB)
  field_simp [hne]

/-- Positivity of the current noise spectrum `S_i > 0`. -/
theorem KLJNLoop.currentPSD_pos (c : KLJNLoop) : 0 < c.currentPSD := by
  rw [c.currentPSD_eq]
  exact div_pos (by have := c.hk; have := c.hT; positivity) c.loopResistance_pos

/-- Figure 1 formula: total loop resistance is recovered from the current noise spectrum by
`R_loop = 4 k T / S_i` (`paper.md:26`). -/
theorem KLJNLoop.loopResistance_eq_of_currentPSD (c : KLJNLoop) :
    c.loopResistance = 4 * c.k * c.T / c.currentPSD := by
  rw [c.currentPSD_eq]
  have hk : c.k ≠ 0 := c.hk.ne'
  have hT : c.T ≠ 0 := c.hT.ne'
  have hR : c.loopResistance ≠ 0 := ne_of_gt c.loopResistance_pos
  field_simp [hk, hT, hR]

/-- Voltage noise spectrum simplifies to `S_u = 4 k T R_A R_B / (R_A + R_B)` (`paper.md:26`). -/
theorem KLJNLoop.voltagePSD_eq (c : KLJNLoop) :
    c.voltagePSD = 4 * c.k * c.T * c.rA * c.rB / c.loopResistance := by
  unfold KLJNLoop.voltagePSD KLJNLoop.loopResistance johnsonNoisePSD
  have hne : c.rA + c.rB ≠ 0 := ne_of_gt (add_pos c.hrA c.hrB)
  field_simp [hne]
  ring

/-- Positivity of the wire voltage noise spectrum `S_u > 0`. -/
theorem KLJNLoop.voltagePSD_pos (c : KLJNLoop) : 0 < c.voltagePSD := by
  rw [c.voltagePSD_eq]
  exact div_pos (by have := c.hk; have := c.hT; have := c.hrA; have := c.hrB; positivity)
    c.loopResistance_pos

/-- Wire voltage and loop current are uncorrelated (`crossPSD = 0`) at equal temperature. -/
theorem KLJNLoop.crossPSD_eq_zero (c : KLJNLoop) : c.crossPSD = 0 := by
  unfold KLJNLoop.crossPSD johnsonNoisePSD
  ring

/-- Thermal equilibrium (Figure 1): at equal temperature, the net power flow between Alice and Bob
is zero (`paper.md:26`). -/
theorem KLJNLoop.netPowerFlow_eq_zero (c : KLJNLoop) :
    c.powerFlowAtoB - c.powerFlowBtoA = 0 := by
  unfold KLJNLoop.powerFlowAtoB KLJNLoop.powerFlowBtoA johnsonNoisePSD
  ring

/-- `LH` and `HL` produce identical wire current noise spectra `S_i` (`paper.md:26`). -/
theorem KLJNLoop.swap_currentPSD (c : KLJNLoop) : c.swap.currentPSD = c.currentPSD := by
  rw [c.swap.currentPSD_eq, c.currentPSD_eq]
  simp [KLJNLoop.swap, KLJNLoop.loopResistance, add_comm]

/-- `LH` and `HL` produce identical wire voltage noise spectra `S_u` (`paper.md:26`). -/
theorem KLJNLoop.swap_voltagePSD (c : KLJNLoop) : c.swap.voltagePSD = c.voltagePSD := by
  rw [c.swap.voltagePSD_eq, c.voltagePSD_eq]
  simp only [KLJNLoop.swap, KLJNLoop.loopResistance]
  ring

/-- Joint stationary Gaussian probability distribution of wire voltage and current `(U_w, I_w)` over
bandwidth `Δf`, which factorizes by zero cross-correlation (`crossPSD_eq_zero`). -/
noncomputable def KLJNLoop.wireGaussianLaw (c : KLJNLoop) (Δf : ℝ) : Measure (ℝ × ℝ) :=
  (gaussianReal 0 (c.voltagePSD * Δf).toNNReal).prod
    (gaussianReal 0 (c.currentPSD * Δf).toNNReal)

/-- Figure 1 observational symmetry: `LH` and `HL` induce the exact same joint Gaussian probability
distribution of wire voltage and current (`paper.md:26`). -/
theorem KLJNLoop.swap_wireGaussianLaw (c : KLJNLoop) (Δf : ℝ) :
    c.swap.wireGaussianLaw Δf = c.wireGaussianLaw Δf := by
  simp [KLJNLoop.wireGaussianLaw, c.swap_voltagePSD, c.swap_currentPSD]

/-- Alice recovers Bob's resistance uniquely by subtracting `R_A` from `R_loop` (`paper.md:26`). -/
theorem KLJNLoop.recover_rB (c : KLJNLoop) : c.loopResistance - c.rA = c.rB := by
  simp [KLJNLoop.loopResistance]

/-- Bob recovers Alice's resistance uniquely by subtracting `R_B` from `R_loop` (`paper.md:26`). -/
theorem KLJNLoop.recover_rA (c : KLJNLoop) : c.loopResistance - c.rB = c.rA := by
  simp [KLJNLoop.loopResistance]

/-- Among the four bit arrangements `(LL, LH, HL, HH)` with `R_L < R_H`, the two insecure cases
`LL` and `HH` have strictly separated loop resistances `2 R_L < R_L + R_H < 2 R_H`, accounting for
exactly `2 / 4 = 50%` of bit exchanges (`paper.md:26`). -/
theorem kljn_sifting_fraction {R_L R_H : ℝ} (hR : R_L < R_H) :
    R_L + R_L < R_L + R_H ∧ R_L + R_H < R_H + R_H ∧
      ((Finset.univ.filter (fun p : Bool × Bool ↦ p.1 = p.2)).card : ℝ) /
        (Finset.univ : Finset (Bool × Bool)).card = 1 / 2 := by
  refine ⟨by linarith, by linarith, ?_⟩
  have hnum : (Finset.univ.filter (fun p : Bool × Bool ↦ p.1 = p.2)).card = 2 := by decide
  have hden : (Finset.univ : Finset (Bool × Bool)).card = 4 := by decide
  rw [hnum, hden]
  norm_num

/-! ### Section 1.3: XOR-Based Privacy Amplification & Information Leak (`paper.md:29`) -/

/-- One stage of 2-bit XOR privacy amplification: when Eve independently guesses each raw bit
correctly with probability `p`, she guesses their XOR correctly iff both guesses are correct or
both are wrong, giving probability `p^2 + (1 - p)^2` (`paper.md:29`). -/
noncomputable def xorPAStep (p : ℝ) : ℝ := p ^ 2 + (1 - p) ^ 2

/-- Eve's guessing probability after `k` stages of iterated 2-bit XOR privacy amplification
(consuming `2^k` raw bits per output bit, a `2^k`-fold rate slowdown; `paper.md:29`). -/
noncomputable def xorPAProb (k : ℕ) (p : ℝ) : ℝ := xorPAStep^[k] p

/-- Probabilistic derivation of `xorPAStep` on `ProbabilityTheory.bernoulliMeasure`: if two
independent Bernoulli(`p`) variables indicate Eve's correctness on two raw bits, then Eve guesses
their XOR correctly (`x.1 = x.2`) with probability `xorPAStep p`. -/
theorem xorPA_bernoulli_step (p : I) :
    ((bernoulliMeasure true false p).prod (bernoulliMeasure true false p)).real
      {x : Bool × Bool | x.1 = x.2} = xorPAStep (p : ℝ) := by
  set μ : Measure Bool := bernoulliMeasure true false p
  have hset : {x : Bool × Bool | x.1 = x.2} =
      ({true} ×ˢ {true}) ∪ ({false} ×ˢ {false}) := by
    ext ⟨a, b⟩
    cases a <;> cases b <;> simp
  have hdisj : Disjoint ({true} ×ˢ ({true} : Set Bool)) ({false} ×ˢ ({false} : Set Bool)) := by
    rw [Set.disjoint_left]
    rintro ⟨a, b⟩ ⟨ha, _⟩ ⟨ha', _⟩
    simp only [Set.mem_singleton_iff] at ha ha'
    rw [ha] at ha'
    exact Bool.noConfusion ha'
  have hmeas2 : MeasurableSet (({false} : Set Bool) ×ˢ ({false} : Set Bool)) :=
    (measurableSet_singleton false).prod (measurableSet_singleton false)
  have ht : μ.real {true} = (p : ℝ) :=
    bernoulliMeasure_real_apply_of_mem_of_notMem (x := true) (y := false) p
      (measurableSet_singleton true) rfl (by simp)
  have hf : μ.real {false} = 1 - (p : ℝ) :=
    bernoulliMeasure_real_apply_of_notMem_of_mem (x := true) (y := false) p
      (measurableSet_singleton false) (by simp) rfl
  rw [hset, measureReal_union hdisj hmeas2]
  have hprod_t : (μ.prod μ).real ({true} ×ˢ {true}) = μ.real {true} * μ.real {true} := by
    rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
    rfl
  have hprod_f : (μ.prod μ).real ({false} ×ˢ {false}) = μ.real {false} * μ.real {false} := by
    rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
    rfl
  rw [hprod_t, hprod_f, ht, hf, xorPAStep]
  ring

/-- Algebraic bias-squaring identity: `2 * xorPAStep p - 1 = (2 * p - 1)^2`. -/
theorem two_mul_xorPAStep_sub_one (p : ℝ) :
    2 * xorPAStep p - 1 = (2 * p - 1) ^ 2 := by
  unfold xorPAStep
  ring

/-- Closed form for `k` stages of iterated 2-bit XOR privacy amplification:
`xorPAProb k p = (1 + (2 p - 1)^(2^k)) / 2` (`paper.md:29`). -/
theorem xorPAProb_eq (k : ℕ) (p : ℝ) :
    xorPAProb k p = (1 + (2 * p - 1) ^ (2 ^ k)) / 2 := by
  unfold xorPAProb
  induction k with
  | zero =>
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, xorPAStep]
    have hpow : (2 * p - 1) ^ (2 ^ (n + 1)) = ((2 * p - 1) ^ (2 ^ n)) ^ 2 := by
      rw [pow_succ, pow_mul]
    rw [hpow]
    ring

/-- Monotonicity of `xorPAProb k` for `p ∈ [1/2, 1]`. -/
theorem xorPAProb_mono {k : ℕ} {p₁ p₂ : ℝ} (hp1 : 1 / 2 ≤ p₁) (h : p₁ ≤ p₂) :
    xorPAProb k p₁ ≤ xorPAProb k p₂ := by
  rw [xorPAProb_eq, xorPAProb_eq]
  have h0 : 0 ≤ 2 * p₁ - 1 := by linarith
  have hle : 2 * p₁ - 1 ≤ 2 * p₂ - 1 := by linarith
  have hpow : (2 * p₁ - 1) ^ (2 ^ k) ≤ (2 * p₂ - 1) ^ (2 ^ k) :=
    pow_le_pow_left₀ h0 hle (2 ^ k)
  linarith

/-- For `p ∈ [0.7, 0.8]`, four stages of XOR privacy amplification (a `2^4 = 16`-fold slowdown)
reduce Eve's guessing probability into `(0.5, 0.5006)` (`paper.md:29`). -/
theorem xorPAProb_four_stages_bounds {p : ℝ} (hp1 : (7 : ℝ) / 10 ≤ p) (hp2 : p ≤ 8 / 10) :
    1 / 2 < xorPAProb 4 p ∧ xorPAProb 4 p < 5006 / 10000 := by
  constructor
  · rw [xorPAProb_eq]
    have h2 : (2 : ℕ) ^ 4 = 16 := by norm_num
    rw [h2]
    have hpos : (0 : ℝ) < (2 * p - 1) ^ 16 := pow_pos (by linarith) 16
    linarith
  · calc
      xorPAProb 4 p ≤ xorPAProb 4 (8 / 10) := xorPAProb_mono (by linarith) hp2
      _ < 5006 / 10000 := by
        rw [xorPAProb_eq]
        norm_num

/-- Three stages of XOR privacy amplification (`2^3 = 8`-fold slowdown) are insufficient at
`p = 0.8`: `xorPAProb 3 0.8 > 0.5006` (`paper.md:29`). -/
theorem xorPAProb_three_stages_at_08_gt :
    (5006 : ℝ) / 10000 < xorPAProb 3 (8 / 10) := by
  rw [xorPAProb_eq]
  norm_num

/-- Relative Shannon information leak (in bits) of a binary symmetric channel with guessing
probability `p`: `I(p) = 1 - H₂(p) = 1 - Real.binEntropy p / Real.log 2` (`paper.md:29`). -/
noncomputable def binaryInfoLeak (p : ℝ) : ℝ := 1 - Real.binEntropy p / Real.log 2

/-- Zero information leak at `p = 1/2`. -/
theorem binaryInfoLeak_half : binaryInfoLeak (1 / 2) = 0 := by
  unfold binaryInfoLeak
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [one_div, Real.binEntropy_two_inv, div_self hlog, sub_self]

/-- Non-negativity of binary Shannon information leak for all `p ∈ ℝ`. -/
theorem binaryInfoLeak_nonneg (p : ℝ) : 0 ≤ binaryInfoLeak p := by
  unfold binaryInfoLeak
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : Real.binEntropy p / Real.log 2 ≤ 1 :=
    (div_le_one hlog).mpr Real.binEntropy_le_log_two
  linarith

private lemma log_two_sub_binEntropy_eq_sym (x : ℝ) (hx1 : -1 < x) (hx2 : x < 1) :
    Real.log 2 - Real.binEntropy ((1 + x) / 2) =
      (1 + x) / 2 * Real.log (1 + x) + (1 - x) / 2 * Real.log (1 - x) := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  have h1 : 1 - (1 + x) / 2 = (1 - x) / 2 := by ring
  rw [h1]
  have hp1 : (1 + x) / 2 ≠ 0 := by linarith
  have hp2 : (1 - x) / 2 ≠ 0 := by linarith
  rw [Real.log_div (by linarith) (by norm_num), Real.log_div (by linarith) (by norm_num)]
  ring

/-- Quadratic lower bound on the KL divergence / nat information leak:
`(2 p - 1)^2 / 2 ≤ log 2 - binEntropy p` for all `p ∈ (0, 1)`. -/
theorem log_two_sub_binEntropy_ge {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (2 * p - 1) ^ 2 / 2 ≤ Real.log 2 - Real.binEntropy p := by
  -- Reduce by symmetry `p ↔ 1 - p` to `x = |2p - 1| ∈ [0, 1)`.
  suffices h : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      x ^ 2 / 2 ≤ (1 + x) / 2 * Real.log (1 + x) + (1 - x) / 2 * Real.log (1 - x) by
    by_cases hp : 1 / 2 ≤ p
    · have hx : 2 * p - 1 ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hpeq : (1 + (2 * p - 1)) / 2 = p := by ring
      have hsym := log_two_sub_binEntropy_eq_sym (2 * p - 1) (by linarith) (by linarith)
      nth_rw 1 [hpeq] at hsym
      rw [hsym]
      exact h (2 * p - 1) hx
    · have hx : 1 - 2 * p ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hpeq : (1 + (1 - 2 * p)) / 2 = 1 - p := by ring
      have hsym := log_two_sub_binEntropy_eq_sym (1 - 2 * p) (by linarith) (by linarith)
      nth_rw 1 [hpeq] at hsym
      rw [Real.binEntropy_one_sub] at hsym
      rw [hsym]
      have hsq : (2 * p - 1) ^ 2 = (1 - 2 * p) ^ 2 := by ring
      rw [hsq]
      exact h (1 - 2 * p) hx
  intro x hx
  set f : ℝ → ℝ := fun t ↦
    (1 + t) / 2 * Real.log (1 + t) + (1 - t) / 2 * Real.log (1 - t) - t ^ 2 / 2
  set f' : ℝ → ℝ := fun t ↦
    Real.log (1 + t) / 2 - Real.log (1 - t) / 2 - t
  have hf_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt f (f' t) t := by
    intro t ht
    have h1p : (1 + t : ℝ) ≠ 0 := by linarith [ht.1]
    have h1m : (1 - t : ℝ) ≠ 0 := by linarith [ht.2]
    have ha : HasDerivAt (fun s ↦ (1 + s) / 2) (1 / 2) t := by
      simpa using ((hasDerivAt_id t).const_add 1).div_const 2
    have hb : HasDerivAt (fun s ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log h1p
    have hc : HasDerivAt (fun s ↦ (1 - s) / 2) (-1 / 2) t := by
      simpa using ((hasDerivAt_id t).const_sub 1).div_const 2
    have hd : HasDerivAt (fun s ↦ Real.log (1 - s)) (-1 / (1 - t)) t := by
      simpa using ((hasDerivAt_id t).const_sub 1).log h1m
    have he : HasDerivAt (fun s ↦ s ^ 2 / 2) t t := by
      have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) (2 * t ^ (2 - 1) / 2) t :=
        (hasDerivAt_pow 2 t).div_const 2
      exact hpow.congr_deriv (by ring)
    have hall : HasDerivAt f
        ((1 / 2 * Real.log (1 + t) + (1 + t) / 2 * (1 / (1 + t))) +
          (-1 / 2 * Real.log (1 - t) + (1 - t) / 2 * (-1 / (1 - t))) - t) t :=
      ((ha.mul hb).add (hc.mul hd)).sub he
    refine hall.congr_deriv ?_
    dsimp only [f']
    field_simp [h1p, h1m]
    ring
  have hf'_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt f' (t ^ 2 / (1 - t ^ 2)) t := by
    intro t ht
    have h1p : (1 + t : ℝ) ≠ 0 := by linarith [ht.1]
    have h1m : (1 - t : ℝ) ≠ 0 := by linarith [ht.2]
    have hb : HasDerivAt (fun s ↦ Real.log (1 + s) / 2) (1 / (1 + t) / 2) t := by
      simpa using (((hasDerivAt_id t).const_add 1).log h1p).div_const 2
    have hd : HasDerivAt (fun s ↦ Real.log (1 - s) / 2) (-1 / (1 - t) / 2) t := by
      simpa using (((hasDerivAt_id t).const_sub 1).log h1m).div_const 2
    have hall : HasDerivAt f' (1 / (1 + t) / 2 - (-1 / (1 - t) / 2) - 1) t :=
      (hb.sub hd).sub (hasDerivAt_id t)
    refine hall.congr_deriv ?_
    have h1sq : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    field_simp [h1p, h1m, h1sq]
    ring
  have hf'_mono : MonotoneOn f' (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · exact fun t ht ↦ (hf'_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hf'_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Ico (0 : ℝ) 1 := interior_subset ht
      rw [(hf'_deriv t ht').deriv]
      have hden : 0 < 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2]
      exact div_nonneg (sq_nonneg t) hden.le
  have hf'_nonneg : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 ≤ f' t := by
    intro t ht
    have h0 : f' 0 = 0 := by simp [f']
    rw [← h0]
    exact hf'_mono ⟨le_refl 0, by norm_num⟩ ht ht.1
  have hf_mono : MonotoneOn f (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · exact fun t ht ↦ (hf_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hf_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Ico (0 : ℝ) 1 := interior_subset ht
      rw [(hf_deriv t ht').deriv]
      exact hf'_nonneg t ht'
  have hf0 : f 0 = 0 := by simp [f]
  have hfx : 0 ≤ f x := by
    rw [← hf0]
    exact hf_mono ⟨le_refl 0, by norm_num⟩ hx hx.1
  dsimp only [f] at hfx
  linarith

/-- Elementary quadratic upper bound on nat information leak:
`log 2 - binEntropy p ≤ (2 p - 1)^2` for all `p ∈ (0, 1)`. -/
theorem log_two_sub_binEntropy_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Real.log 2 - Real.binEntropy p ≤ (2 * p - 1) ^ 2 := by
  set x : ℝ := 2 * p - 1
  have hx1 : -1 < x := by linarith
  have hx2 : x < 1 := by linarith
  have hpeq : (1 + x) / 2 = p := by ring
  have hsym := log_two_sub_binEntropy_eq_sym x hx1 hx2
  rw [hpeq] at hsym
  rw [hsym]
  have hlog1 : Real.log (1 + x) ≤ x := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + x by linarith)
    linarith
  have hlog2 : Real.log (1 - x) ≤ -x := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 - x by linarith)
    linarith
  have hm1 : (1 + x) / 2 * Real.log (1 + x) ≤ (1 + x) / 2 * x :=
    mul_le_mul_of_nonneg_left hlog1 (by linarith)
  have hm2 : (1 - x) / 2 * Real.log (1 - x) ≤ (1 - x) / 2 * (-x) :=
    mul_le_mul_of_nonneg_left hlog2 (by linarith)
  nlinarith

/-- For `p ∈ [0.7, 0.75]`, four stages of XOR privacy amplification achieve relative Shannon
information leak strictly below `10⁻⁸` bits (`paper.md:29`). -/
theorem xorPAProb_four_stages_infoLeak_le_075 {p : ℝ}
    (hp1 : (7 : ℝ) / 10 ≤ p) (hp2 : p ≤ 3 / 4) :
    binaryInfoLeak (xorPAProb 4 p) < 10 ^ (-8 : ℤ) := by
  unfold binaryInfoLeak
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_gt : (69 / 100 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hpa_lo : 1 / 2 < xorPAProb 4 p := (xorPAProb_four_stages_bounds hp1 (by linarith)).1
  have hpa_hi : xorPAProb 4 p < 1 := lt_trans (xorPAProb_four_stages_bounds hp1 (by linarith)).2
    (by norm_num)
  have hle := log_two_sub_binEntropy_le (by linarith) hpa_hi
  have hbias : 2 * xorPAProb 4 p - 1 = (2 * p - 1) ^ 16 := by
    rw [xorPAProb_eq]
    ring
  have hbias_le : (2 * p - 1) ^ 16 ≤ (1 / 2 : ℝ) ^ 16 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 16
  have hsq_le : (2 * xorPAProb 4 p - 1) ^ 2 ≤ ((1 / 2 : ℝ) ^ 16) ^ 2 := by
    rw [hbias]
    exact pow_le_pow_left₀ (pow_nonneg (by linarith) 16) hbias_le 2
  have hdiff : 1 - Real.binEntropy (xorPAProb 4 p) / Real.log 2 =
      (Real.log 2 - Real.binEntropy (xorPAProb 4 p)) / Real.log 2 := by
    field_simp [hlog.ne']
  rw [hdiff]
  calc
    (Real.log 2 - Real.binEntropy (xorPAProb 4 p)) / Real.log 2
        ≤ (2 * xorPAProb 4 p - 1) ^ 2 / Real.log 2 :=
          div_le_div_of_nonneg_right hle hlog.le
    _ ≤ ((1 / 2 : ℝ) ^ 16) ^ 2 / Real.log 2 :=
          div_le_div_of_nonneg_right hsq_le hlog.le
    _ < ((1 / 2 : ℝ) ^ 16) ^ 2 / (69 / 100) :=
          div_lt_div_of_pos_left (by positivity) (by norm_num) hlog_gt
    _ < 10 ^ (-8 : ℤ) := by norm_num

/-- Formalization Note (`paper.md:29`): at the upper endpoint `p = 0.5006` of the paper's stated
range, the Shannon binary information leak `1 - H₂(0.5006)` exceeds `10⁻⁶` bits (and hence exceeds
`10⁻⁸` bits). -/
theorem binaryInfoLeak_05006_gt_ten_pow_neg_eight :
    (10 : ℝ) ^ (-8 : ℤ) < binaryInfoLeak (5006 / 10000) := by
  unfold binaryInfoLeak
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_lt : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hge := log_two_sub_binEntropy_ge (p := 5006 / 10000) (by norm_num) (by norm_num)
  have hdiff : 1 - Real.binEntropy (5006 / 10000) / Real.log 2 =
      (Real.log 2 - Real.binEntropy (5006 / 10000)) / Real.log 2 := by
    field_simp [hlog.ne']
  rw [hdiff]
  calc
    (10 : ℝ) ^ (-8 : ℤ) < ((2 * (5006 / 10000 : ℝ) - 1) ^ 2 / 2) / (7 / 10) := by norm_num
    _ < ((2 * (5006 / 10000 : ℝ) - 1) ^ 2 / 2) / Real.log 2 :=
        div_lt_div_of_pos_left (by norm_num) hlog hlog_lt
    _ ≤ (Real.log 2 - Real.binEntropy (5006 / 10000)) / Real.log 2 :=
        div_le_div_of_nonneg_right hge hlog.le

/-- Formalization Note (`paper.md:29`): at `p = 0.8`, four stages of XOR privacy amplification give
`p₄ = 0.5 + 0.6¹⁶ / 2 ≈ 0.500141 < 0.5006`, whose Shannon binary information leak still exceeds
`10⁻⁸` bits (`1 - H₂(p₄) > 5 × 10⁻⁸`). -/
theorem binaryInfoLeak_xorPA4_08_gt_ten_pow_neg_eight :
    (10 : ℝ) ^ (-8 : ℤ) < binaryInfoLeak (xorPAProb 4 (8 / 10)) := by
  unfold binaryInfoLeak
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_lt : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hpa := xorPAProb_four_stages_bounds (p := 8 / 10) (by norm_num) (le_refl _)
  have hge := log_two_sub_binEntropy_ge (p := xorPAProb 4 (8 / 10))
    (by linarith [hpa.1]) (by linarith [hpa.2])
  have hbias : 2 * xorPAProb 4 (8 / 10) - 1 = (3 / 5 : ℝ) ^ 16 := by
    rw [xorPAProb_eq]
    norm_num
  have hdiff : 1 - Real.binEntropy (xorPAProb 4 (8 / 10)) / Real.log 2 =
      (Real.log 2 - Real.binEntropy (xorPAProb 4 (8 / 10))) / Real.log 2 := by
    field_simp [hlog.ne']
  rw [hdiff]
  calc
    (10 : ℝ) ^ (-8 : ℤ) < (((3 / 5 : ℝ) ^ 16) ^ 2 / 2) / (7 / 10) := by norm_num
    _ < (((3 / 5 : ℝ) ^ 16) ^ 2 / 2) / Real.log 2 :=
        div_lt_div_of_pos_left (by positivity) hlog hlog_lt
    _ = ((2 * xorPAProb 4 (8 / 10) - 1) ^ 2 / 2) / Real.log 2 := by rw [hbias]
    _ ≤ (Real.log 2 - Real.binEntropy (xorPAProb 4 (8 / 10))) / Real.log 2 :=
        div_le_div_of_nonneg_right hge hlog.le

/-- Sharp repair (`paper.md:29`): five stages of XOR privacy amplification (`2^5 = 32`-fold
slowdown) at `p = 0.8` reduce the Shannon binary information leak well below `10⁻⁸` bits. -/
theorem xorPAProb_five_stages_infoLeak_08 :
    binaryInfoLeak (xorPAProb 5 (8 / 10)) < 10 ^ (-8 : ℤ) := by
  unfold binaryInfoLeak
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_gt : (69 / 100 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hp0 : 0 < xorPAProb 5 (8 / 10) := by
    rw [xorPAProb_eq]
    positivity
  have hp1 : xorPAProb 5 (8 / 10) < 1 := by
    rw [xorPAProb_eq]
    norm_num
  have hle := log_two_sub_binEntropy_le hp0 hp1
  have hbias : 2 * xorPAProb 5 (8 / 10) - 1 = (3 / 5 : ℝ) ^ 32 := by
    rw [xorPAProb_eq]
    norm_num
  have hdiff : 1 - Real.binEntropy (xorPAProb 5 (8 / 10)) / Real.log 2 =
      (Real.log 2 - Real.binEntropy (xorPAProb 5 (8 / 10))) / Real.log 2 := by
    field_simp [hlog.ne']
  rw [hdiff]
  calc
    (Real.log 2 - Real.binEntropy (xorPAProb 5 (8 / 10))) / Real.log 2
        ≤ (2 * xorPAProb 5 (8 / 10) - 1) ^ 2 / Real.log 2 :=
          div_le_div_of_nonneg_right hle hlog.le
    _ = ((3 / 5 : ℝ) ^ 32) ^ 2 / Real.log 2 := by rw [hbias]
    _ < ((3 / 5 : ℝ) ^ 32) ^ 2 / (69 / 100) :=
          div_lt_div_of_pos_left (by positivity) (by norm_num) hlog_gt
    _ < 10 ^ (-8 : ℤ) := by norm_num

end Papers.arxiv_1606_02697
