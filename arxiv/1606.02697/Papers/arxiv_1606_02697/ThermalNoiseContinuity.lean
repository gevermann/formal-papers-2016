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

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Moments.Covariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Physical Johnson-Noise Circuit, Bayes-Optimal Eavesdropping, and Continuity

This module formalizes Section 4 (Questions (ii) and (iii)) and Figure 5 of Laszlo B. Kish and
Claes G. Granqvist, *Comments On "A New Transient Attack On The Kish Key Distribution System"*
(`arXiv:1606.02697`, `paper.md`, lines 103–111).

## Main definitions

- `Papers.arxiv_1606_02697.noisyCurrent`, `noisyVoltageAE`, `noisyVoltageBE`,
  `noisyVoltageDrop`, `noisyMidpointVoltage`: Kirchhoff observables of GAA's `1 Ω` circuit
  augmented with independent Johnson thermal noise generators `U_An, U_Bn, U_En` (Figure 5,
  `paper.md:105`).
- `Papers.arxiv_1606_02697.dcVoltageDrop`, `noiseStdDrop`, `relativeInaccuracy`,
  `voltageDropSNR`: DC signal, Johnson-noise standard deviation, relative measurement inaccuracy,
  and SNR across `R_E` (`paper.md:105`).
- `Papers.arxiv_1606_02697.physGuessProb`: Bayes-optimal guessing probability
  `Φ((ΔU / σ₀) √(R_E / (2 (2 + R_E))))` of a voltage-only Eve at positive temperature and finite
  averaging time, expressed via `ProbabilityTheory.cdf (gaussianReal 0 1)`.
- `Papers.arxiv_1606_02697.physCurrentGuessProb`: Bayes-optimal guessing probability from a
  noisy current measurement `I`.

## Main results

- `hasLaw_noisyVoltageDrop`, `hasLaw_noisyMidpointVoltage`, `hasLaw_noisyCurrent`, and
  `indepFun_noisyMidpoint_noisyDrop`: exact Gaussian laws
  `V_E ~ N((R_E/(2+R_E))(U_B - U_A), (2 R_E/(2+R_E)) σ₀²)`,
  `U_+ ~ N((U_A + U_B)/2, σ₀²/2)`, and statistical independence `U_+ ⟂ V_E` (making `V_E` a
  sufficient statistic for `LH` vs. `HL` from `(U_AE, U_BE)`).
- `dcVoltageDrop_asymptotic`, `noiseStdDrop_asymptotic`, `relativeInaccuracy_asymptotic`, and
  `tendsto_relativeInaccuracy_atTop`: as `R_E → 0⁺`, the DC drop scales as `R_E`, thermal noise
  scales as `√R_E`, and relative inaccuracy scales as `1 / √R_E → +∞` continuously (`paper.md:105`).
- `bayes_optimal_gaussian_classifier`, `bayes_optimal_2d_voltage_classifier`, and
  `bayes_optimal_2d_voltage_classifier_zero`: Neyman–Pearson proof that EVERY measurable decision
  rule on `(U_AE, U_BE)` has guessing probability bounded above by `physGuessProb ΔU σ₀ rE`,
  achieved with equality by `0 ≤ U_BE - U_AE`.
- `physGuessProb_lt_one`, `continuousOn_physGuessProb`, `tendsto_physGuessProb_sigma_zero`,
  `tendsto_physGuessProb_averaging_time`, and `gaa_discontinuity_is_limit_interchange`: strict
  imperfection (`p < 1`), continuity on `[0, ∞)` at finite averaging time and `T > 0`, convergence
  to `1` only in the unphysical `τ → ∞` / `T → 0⁺` limit, and characterization of GAA's jump as a
  non-commuting double limit (`paper.md:105–110`).
- `noisyCircuit_nonvacuity`: explicit product-measure witness inhabiting all Gaussian circuit
  hypotheses simultaneously.
-/

public section

namespace Papers.arxiv_1606_02697

open Filter MeasureTheory ProbabilityTheory Topology
open scoped NNReal ENNReal

/-! ### Section 4(iii).1: Kirchhoff Equations of the Physical Noisy Circuit (Figure 5) -/

/-- Total loop current `I = ((U_B + U_Bn) - (U_A + U_An) + U_En) / (2 + R_E)` in GAA's `1 Ω`
circuit with Johnson noise generators `U_An, U_Bn, U_En` (Figure 5, `paper.md:105`). -/
noncomputable def noisyCurrent {Ω : Type*} (rE uA uB : ℝ) (uAn uBn uEn : Ω → ℝ) (ω : Ω) : ℝ :=
  ((uB + uBn ω) - (uA + uAn ω) + uEn ω) / (2 + rE)

/-- Measured voltage on Alice's side of `R_E`: `U_AE = U_A + U_An + I` (Figure 5). -/
noncomputable def noisyVoltageAE {Ω : Type*} (rE uA uB : ℝ) (uAn uBn uEn : Ω → ℝ) (ω : Ω) : ℝ :=
  uA + uAn ω + noisyCurrent rE uA uB uAn uBn uEn ω

/-- Measured voltage on Bob's side of `R_E`: `U_BE = U_B + U_Bn - I` (Figure 5). -/
noncomputable def noisyVoltageBE {Ω : Type*} (rE uA uB : ℝ) (uAn uBn uEn : Ω → ℝ) (ω : Ω) : ℝ :=
  uB + uBn ω - noisyCurrent rE uA uB uAn uBn uEn ω

/-- Voltage drop across `R_E`: `V_E = U_BE - U_AE` (Figure 5, `paper.md:105`). -/
noncomputable def noisyVoltageDrop {Ω : Type*} (rE uA uB : ℝ) (uAn uBn uEn : Ω → ℝ) (ω : Ω) : ℝ :=
  noisyVoltageBE rE uA uB uAn uBn uEn ω - noisyVoltageAE rE uA uB uAn uBn uEn ω

/-- Midpoint voltage `U_+ = (U_AE + U_BE) / 2` in the noisy circuit. -/
noncomputable def noisyMidpointVoltage {Ω : Type*} (rE uA uB : ℝ) (uAn uBn uEn : Ω → ℝ) (ω : Ω) :
    ℝ :=
  (noisyVoltageAE rE uA uB uAn uBn uEn ω + noisyVoltageBE rE uA uB uAn uBn uEn ω) / 2

/-- Linear decomposition of the voltage drop across `R_E`:
`V_E = (R_E / (2 + R_E)) (U_B - U_A) + (R_E / (2 + R_E)) U_Bn - (R_E / (2 + R_E)) U_An
  - (2 / (2 + R_E)) U_En`. -/
theorem noisyVoltageDrop_eq {Ω : Type*} (rE uA uB : ℝ) (hsum : 2 + rE ≠ 0)
    (uAn uBn uEn : Ω → ℝ) (ω : Ω) :
    noisyVoltageDrop rE uA uB uAn uBn uEn ω =
      rE / (2 + rE) * (uB - uA) +
        (rE / (2 + rE) * uBn ω + (-(rE / (2 + rE))) * uAn ω + (-(2 / (2 + rE))) * uEn ω) := by
  unfold noisyVoltageDrop noisyVoltageBE noisyVoltageAE noisyCurrent
  field_simp [hsum]
  ring

/-- Linear decomposition of the midpoint voltage: `U_+ = (U_A + U_B) / 2 + U_An / 2 + U_Bn / 2`,
independent of `R_E`, `U_En`, and the swap `(U_A, U_B) ↔ (U_B, U_A)`. -/
theorem noisyMidpointVoltage_eq {Ω : Type*} (rE uA uB : ℝ)
    (uAn uBn uEn : Ω → ℝ) (ω : Ω) :
    noisyMidpointVoltage rE uA uB uAn uBn uEn ω =
      (uA + uB) / 2 + ((1 / 2 : ℝ) * uAn ω + (1 / 2 : ℝ) * uBn ω) := by
  unfold noisyMidpointVoltage noisyVoltageAE noisyVoltageBE
  ring

/-- Linear decomposition of the noisy loop current. -/
theorem noisyCurrent_eq {Ω : Type*} (rE uA uB : ℝ) (hsum : 2 + rE ≠ 0)
    (uAn uBn uEn : Ω → ℝ) (ω : Ω) :
    noisyCurrent rE uA uB uAn uBn uEn ω =
      (uB - uA) / (2 + rE) +
        (1 / (2 + rE) * uBn ω + (-(1 / (2 + rE))) * uAn ω + 1 / (2 + rE) * uEn ω) := by
  unfold noisyCurrent
  field_simp [hsum]
  ring

/-- Invertible change of variables between `(U_AE, U_BE)` and `(U_+, V_E)`. -/
theorem noisyVoltage_of_midpoint_drop {Ω : Type*} (rE uA uB : ℝ)
    (uAn uBn uEn : Ω → ℝ) (ω : Ω) :
    noisyVoltageAE rE uA uB uAn uBn uEn ω =
        noisyMidpointVoltage rE uA uB uAn uBn uEn ω -
          noisyVoltageDrop rE uA uB uAn uBn uEn ω / 2 ∧
      noisyVoltageBE rE uA uB uAn uBn uEn ω =
        noisyMidpointVoltage rE uA uB uAn uBn uEn ω +
          noisyVoltageDrop rE uA uB uAn uBn uEn ω / 2 := by
  unfold noisyMidpointVoltage noisyVoltageDrop
  constructor <;> ring

/-! ### Section 4(iii).2: Exact Gaussian Laws and Independence of `U_+` and `V_E` -/

private lemma hasLaw_affine_three_gaussians {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {vA vB vE : ℝ≥0} {a b c d : ℝ} {vOut : ℝ≥0}
    {uAn uBn uEn : Ω → ℝ}
    (hAn : HasLaw uAn (gaussianReal 0 vA) P)
    (hBn : HasLaw uBn (gaussianReal 0 vB) P)
    (hEn : HasLaw uEn (gaussianReal 0 vE) P)
    (hAB : IndepFun uAn uBn P)
    (hABE : IndepFun (fun ω ↦ (uAn ω, uBn ω)) uEn P)
    (hv : (vOut : ℝ) = b ^ 2 * (vB : ℝ) + a ^ 2 * (vA : ℝ) + c ^ 2 * (vE : ℝ)) :
    HasLaw (fun ω ↦ d + (b * uBn ω + a * uAn ω + c * uEn ω)) (gaussianReal d vOut) P := by
  have h1 := gaussianReal_const_mul hBn b
  have h2 := gaussianReal_const_mul hAn a
  have h12_ind : IndepFun (fun ω ↦ b * uBn ω) (fun ω ↦ a * uAn ω) P :=
    hAB.symm.comp (measurable_const_mul b) (measurable_const_mul a)
  have h12_map := gaussianReal_add_gaussianReal_of_indepFun h12_ind h1 h2
  have h12 : HasLaw (fun ω ↦ b * uBn ω + a * uAn ω)
      (gaussianReal (b * 0 + a * 0)
        (NNReal.mk (b ^ 2) (sq_nonneg b) * vB + NNReal.mk (a ^ 2) (sq_nonneg a) * vA)) P :=
    ⟨h1.aemeasurable.add h2.aemeasurable, by
      change P.map ((fun ω ↦ b * uBn ω) + (fun ω ↦ a * uAn ω)) = _
      exact h12_map⟩
  have h3 := gaussianReal_const_mul hEn c
  have h123_ind : IndepFun (fun ω ↦ b * uBn ω + a * uAn ω) (fun ω ↦ c * uEn ω) P := by
    have hf : Measurable (fun p : ℝ × ℝ ↦ b * p.2 + a * p.1) :=
      (measurable_const_mul b |>.comp measurable_snd).add
        (measurable_const_mul a |>.comp measurable_fst)
    exact hABE.comp hf (measurable_const_mul c)
  have h123_map := gaussianReal_add_gaussianReal_of_indepFun h123_ind h12 h3
  have hvar :
      (NNReal.mk (b ^ 2) (sq_nonneg b) * vB + NNReal.mk (a ^ 2) (sq_nonneg a) * vA) +
        NNReal.mk (c ^ 2) (sq_nonneg c) * vE = vOut := by
    apply NNReal.eq
    push_cast
    exact hv.symm
  have hmean : b * 0 + a * 0 + c * 0 = 0 := by ring
  have h123 : HasLaw (fun ω ↦ b * uBn ω + a * uAn ω + c * uEn ω) (gaussianReal 0 vOut) P :=
    ⟨h12.aemeasurable.add h3.aemeasurable, by
      change P.map ((fun ω ↦ b * uBn ω + a * uAn ω) + (fun ω ↦ c * uEn ω)) = _
      rw [h123_map, hvar, hmean]⟩
  simpa using gaussianReal_const_add h123 d

/-- Exact Gaussian distribution of the voltage drop `V_E = U_BE - U_AE` across `R_E`:
`V_E ~ N((R_E / (2 + R_E)) (U_B - U_A), (2 R_E / (2 + R_E)) σ₀²)` (Johnson–Nyquist / Thevenin
variance `σ₀² (R_E ∥ 2)`). -/
theorem hasLaw_noisyVoltageDrop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {rE σ₀ uA uB : ℝ} (hrE : 0 ≤ rE)
    {uAn uBn uEn : Ω → ℝ}
    (hAn : HasLaw uAn (gaussianReal 0 (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀))) P)
    (hBn : HasLaw uBn (gaussianReal 0 (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀))) P)
    (hEn : HasLaw uEn (gaussianReal 0 (NNReal.mk (σ₀ ^ 2 * rE) (mul_nonneg (sq_nonneg σ₀) hrE))) P)
    (hAB : IndepFun uAn uBn P)
    (hABE : IndepFun (fun ω ↦ (uAn ω, uBn ω)) uEn P) :
    HasLaw (noisyVoltageDrop rE uA uB uAn uBn uEn)
      (gaussianReal (rE / (2 + rE) * (uB - uA))
        (NNReal.mk (2 * rE / (2 + rE) * σ₀ ^ 2) (by positivity))) P := by
  have hsum : 2 + rE ≠ 0 := by linarith
  have hfun : noisyVoltageDrop rE uA uB uAn uBn uEn =
      fun ω ↦ rE / (2 + rE) * (uB - uA) +
        (rE / (2 + rE) * uBn ω + (-(rE / (2 + rE))) * uAn ω +
          (-(2 / (2 + rE))) * uEn ω) :=
    funext fun ω ↦ noisyVoltageDrop_eq rE uA uB hsum uAn uBn uEn ω
  rw [hfun]
  exact hasLaw_affine_three_gaussians hAn hBn hEn hAB hABE (by
    simp only [NNReal.coe_mk]
    field_simp [hsum]
    ring)

/-- Exact Gaussian distribution of the midpoint voltage `U_+ = (U_AE + U_BE) / 2`:
`U_+ ~ N((U_A + U_B) / 2, σ₀² / 2)`, identical for `(U_L, U_H)` and `(U_H, U_L)`. -/
theorem hasLaw_noisyMidpointVoltage {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {rE σ₀ uA uB : ℝ} {uAn uBn uEn : Ω → ℝ}
    (hAn : HasLaw uAn (gaussianReal 0 (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀))) P)
    (hBn : HasLaw uBn (gaussianReal 0 (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀))) P)
    (hAB : IndepFun uAn uBn P) :
    HasLaw (noisyMidpointVoltage rE uA uB uAn uBn uEn)
      (gaussianReal ((uA + uB) / 2) (NNReal.mk (σ₀ ^ 2 / 2) (by positivity))) P := by
  have h1 := gaussianReal_const_mul hAn (1 / 2 : ℝ)
  have h2 := gaussianReal_const_mul hBn (1 / 2 : ℝ)
  have hind : IndepFun (fun ω ↦ (1 / 2 : ℝ) * uAn ω) (fun ω ↦ (1 / 2 : ℝ) * uBn ω) P :=
    hAB.comp (measurable_const_mul (1 / 2 : ℝ)) (measurable_const_mul (1 / 2 : ℝ))
  have h12_map := gaussianReal_add_gaussianReal_of_indepFun hind h1 h2
  have hvar :
      NNReal.mk ((1 / 2 : ℝ) ^ 2) (sq_nonneg _) * NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀) +
        NNReal.mk ((1 / 2 : ℝ) ^ 2) (sq_nonneg _) * NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀) =
      NNReal.mk (σ₀ ^ 2 / 2) (by positivity) := by
    apply NNReal.eq
    push_cast
    ring
  have hmean : (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 0 = 0 := by ring
  have h12 : HasLaw (fun ω ↦ (1 / 2 : ℝ) * uAn ω + (1 / 2 : ℝ) * uBn ω)
      (gaussianReal 0 (NNReal.mk (σ₀ ^ 2 / 2) (by positivity))) P :=
    ⟨h1.aemeasurable.add h2.aemeasurable, by
      change P.map ((fun ω ↦ (1 / 2 : ℝ) * uAn ω) + (fun ω ↦ (1 / 2 : ℝ) * uBn ω)) = _
      rw [h12_map, hvar, hmean]⟩
  have hfun : noisyMidpointVoltage rE uA uB uAn uBn uEn =
      fun ω ↦ (uA + uB) / 2 + ((1 / 2 : ℝ) * uAn ω + (1 / 2 : ℝ) * uBn ω) :=
    funext fun ω ↦ noisyMidpointVoltage_eq rE uA uB uAn uBn uEn ω
  rw [hfun]
  simpa using gaussianReal_const_add h12 ((uA + uB) / 2)

/-- Exact Gaussian distribution of the noisy loop current:
`I ~ N((U_B - U_A) / (2 + R_E), σ₀² / (2 + R_E))`. -/
theorem hasLaw_noisyCurrent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {rE σ₀ uA uB : ℝ} (hrE : 0 ≤ rE)
    {uAn uBn uEn : Ω → ℝ}
    (hAn : HasLaw uAn (gaussianReal 0 (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀))) P)
    (hBn : HasLaw uBn (gaussianReal 0 (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀))) P)
    (hEn : HasLaw uEn (gaussianReal 0 (NNReal.mk (σ₀ ^ 2 * rE) (mul_nonneg (sq_nonneg σ₀) hrE))) P)
    (hAB : IndepFun uAn uBn P)
    (hABE : IndepFun (fun ω ↦ (uAn ω, uBn ω)) uEn P) :
    HasLaw (noisyCurrent rE uA uB uAn uBn uEn)
      (gaussianReal ((uB - uA) / (2 + rE)) (NNReal.mk (σ₀ ^ 2 / (2 + rE)) (by positivity))) P := by
  have hsum : 2 + rE ≠ 0 := by linarith
  have hfun : noisyCurrent rE uA uB uAn uBn uEn =
      fun ω ↦ (uB - uA) / (2 + rE) +
        (1 / (2 + rE) * uBn ω + (-(1 / (2 + rE))) * uAn ω + 1 / (2 + rE) * uEn ω) :=
    funext fun ω ↦ noisyCurrent_eq rE uA uB hsum uAn uBn uEn ω
  rw [hfun]
  exact hasLaw_affine_three_gaussians hAn hBn hEn hAB hABE (by
    simp only [NNReal.coe_mk]
    field_simp [hsum]
    ring)

/-- The midpoint voltage `U_+` and the voltage drop `V_E = U_BE - U_AE` are statistically
independent Gaussian random variables (their covariance vanishes because `Var(U_An) = Var(U_Bn)`),
making `V_E` a sufficient statistic for distinguishing `LH` from `HL` given `(U_AE, U_BE)`. -/
theorem indepFun_noisyMidpoint_noisyDrop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {rE σ₀ uA uB : ℝ} (hrE : 0 ≤ rE)
    {uAn uBn uEn : Ω → ℝ}
    (hAn : HasLaw uAn (gaussianReal 0 (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀))) P)
    (hBn : HasLaw uBn (gaussianReal 0 (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀))) P)
    (hEn : HasLaw uEn (gaussianReal 0 (NNReal.mk (σ₀ ^ 2 * rE) (mul_nonneg (sq_nonneg σ₀) hrE))) P)
    (hAB : IndepFun uAn uBn P)
    (hABE : IndepFun (fun ω ↦ (uAn ω, uBn ω)) uEn P) :
    IndepFun (noisyMidpointVoltage rE uA uB uAn uBn uEn)
      (noisyVoltageDrop rE uA uB uAn uBn uEn) P := by
  have hsum : 2 + rE ≠ 0 := by linarith
  -- First show `(uAn, uBn)` has Gaussian law, hence `((uAn, uBn), uEn)` has Gaussian law.
  have hgAn : HasGaussianLaw uAn P :=
    ⟨hAn.aemeasurable, by rw [hAn.map_eq]; exact isGaussian_gaussianReal _ _⟩
  have hgBn : HasGaussianLaw uBn P :=
    ⟨hBn.aemeasurable, by rw [hBn.map_eq]; exact isGaussian_gaussianReal _ _⟩
  have hgEn : HasGaussianLaw uEn P :=
    ⟨hEn.aemeasurable, by rw [hEn.map_eq]; exact isGaussian_gaussianReal _ _⟩
  have hgAB : HasGaussianLaw (fun ω ↦ (uAn ω, uBn ω)) P := hAB.hasGaussianLaw hgAn hgBn
  have hgABE : HasGaussianLaw (fun ω ↦ ((uAn ω, uBn ω), uEn ω)) P :=
    hABE.hasGaussianLaw hgAB hgEn
  -- Express `(U_+, V_E)` as an affine image of `((uAn, uBn), uEn)`.
  set c₁ : ℝ := rE / (2 + rE)
  set c₂ : ℝ := -(2 / (2 + rE))
  let L : (ℝ × ℝ) × ℝ →L[ℝ] ℝ × ℝ :=
    ((1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) |>.prod
      (((c₁ • ContinuousLinearMap.snd ℝ ℝ ℝ + (-c₁) • ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)) +
        c₂ • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)
  have hpair_eq :
      (fun ω ↦ (noisyMidpointVoltage rE uA uB uAn uBn uEn ω,
        noisyVoltageDrop rE uA uB uAn uBn uEn ω)) =
      (fun x : ℝ × ℝ ↦ x + ((uA + uB) / 2, c₁ * (uB - uA))) ∘
        (L ∘ fun ω ↦ ((uAn ω, uBn ω), uEn ω)) := by
    funext ω
    ext
    · simp only [Function.comp_apply, Prod.fst_add, L, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', add_apply, smul_apply, smul_eq_mul]
      rw [noisyMidpointVoltage_eq]
      ring
    · simp only [Function.comp_apply, Prod.snd_add, L, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', add_apply, smul_apply, smul_eq_mul]
      rw [noisyVoltageDrop_eq rE uA uB hsum]
      ring
  have hshift_meas : Measurable (fun x : ℝ × ℝ ↦ x + ((uA + uB) / 2, c₁ * (uB - uA))) :=
    (continuous_id.add continuous_const).measurable
  have hae_base : AEMeasurable (fun ω ↦ ((uAn ω, uBn ω), uEn ω)) P :=
    hgAB.aemeasurable.prodMk hgEn.aemeasurable
  have hae_pair : AEMeasurable
      (fun ω ↦ (noisyMidpointVoltage rE uA uB uAn uBn uEn ω,
        noisyVoltageDrop rE uA uB uAn uBn uEn ω)) P := by
    rw [hpair_eq]
    exact (hshift_meas.comp L.continuous.measurable).comp_aemeasurable hae_base
  have hgPair : HasGaussianLaw
      (fun ω ↦ (noisyMidpointVoltage rE uA uB uAn uBn uEn ω,
        noisyVoltageDrop rE uA uB uAn uBn uEn ω)) P := by
    refine ⟨hae_pair, ?_⟩
    rw [hpair_eq,
      ← AEMeasurable.map_map_of_aemeasurable hshift_meas.aemeasurable
        (L.continuous.measurable.comp_aemeasurable hae_base),
      ← AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hae_base]
    have : IsGaussian (P.map (fun ω ↦ ((uAn ω, uBn ω), uEn ω))) := hgABE.isGaussian_map
    infer_instance
  apply hgPair.indepFun_of_covariance_eq_zero
  -- Compute `cov[U_+, V_E; P] = 0` via bilinearity and independence.
  have hMemAn : MemLp uAn 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id hAn.aemeasurable).mp
      (by rw [hAn.map_eq]; exact memLp_id_gaussianReal (2 : ℝ≥0))
  have hMemBn : MemLp uBn 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id hBn.aemeasurable).mp
      (by rw [hBn.map_eq]; exact memLp_id_gaussianReal (2 : ℝ≥0))
  have hMemEn : MemLp uEn 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id hEn.aemeasurable).mp
      (by rw [hEn.map_eq]; exact memLp_id_gaussianReal (2 : ℝ≥0))
  have hAE : IndepFun uAn uEn P := hABE.comp measurable_fst measurable_id
  have hBE : IndepFun uBn uEn P := hABE.comp measurable_snd measurable_id
  have hcovAB : cov[uAn, uBn; P] = 0 := hAB.covariance_eq_zero hMemAn hMemBn
  have hcovBA : cov[uBn, uAn; P] = 0 := hAB.symm.covariance_eq_zero hMemBn hMemAn
  have hcovAE : cov[uAn, uEn; P] = 0 := hAE.covariance_eq_zero hMemAn hMemEn
  have hcovBE : cov[uBn, uEn; P] = 0 := hBE.covariance_eq_zero hMemBn hMemEn
  have hvarEq : cov[uAn, uAn; P] = cov[uBn, uBn; P] := by
    have h1 : cov[id, id; P.map uAn] = cov[uAn, uAn; P] :=
      covariance_map aestronglyMeasurable_id aestronglyMeasurable_id hAn.aemeasurable
    have h2 : cov[id, id; P.map uBn] = cov[uBn, uBn; P] :=
      covariance_map aestronglyMeasurable_id aestronglyMeasurable_id hBn.aemeasurable
    rw [← h1, ← h2, hAn.map_eq, hBn.map_eq]
  have hfunMid : noisyMidpointVoltage rE uA uB uAn uBn uEn =
      fun ω ↦ (uA + uB) / 2 + (((1 / 2 : ℝ) • uAn + (1 / 2 : ℝ) • uBn) ω) := by
    funext ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact noisyMidpointVoltage_eq rE uA uB uAn uBn uEn ω
  have hfunDrop : noisyVoltageDrop rE uA uB uAn uBn uEn =
      fun ω ↦ c₁ * (uB - uA) + ((c₁ • uBn + (-c₁) • uAn + c₂ • uEn) ω) := by
    funext ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact noisyVoltageDrop_eq rE uA uB hsum uAn uBn uEn ω
  have hMemMid : MemLp ((1 / 2 : ℝ) • uAn + (1 / 2 : ℝ) • uBn) 2 P :=
    (hMemAn.const_smul _).add (hMemBn.const_smul _)
  have hMemDrop : MemLp (c₁ • uBn + (-c₁) • uAn + c₂ • uEn) 2 P :=
    ((hMemBn.const_smul _).add (hMemAn.const_smul _)).add (hMemEn.const_smul _)
  rw [hfunMid, hfunDrop,
    covariance_const_add_left (hMemMid.integrable (by norm_num)),
    covariance_const_add_right (hMemDrop.integrable (by norm_num))]
  rw [covariance_add_left (hMemAn.const_smul _) (hMemBn.const_smul _) hMemDrop]
  rw [covariance_add_right (hMemAn.const_smul _) ((hMemBn.const_smul _).add (hMemAn.const_smul _))
        (hMemEn.const_smul _),
      covariance_add_right (hMemAn.const_smul _) (hMemBn.const_smul _) (hMemAn.const_smul _),
      covariance_add_right (hMemBn.const_smul _) ((hMemBn.const_smul _).add (hMemAn.const_smul _))
        (hMemEn.const_smul _),
      covariance_add_right (hMemBn.const_smul _) (hMemBn.const_smul _) (hMemAn.const_smul _)]
  simp only [covariance_smul_left, covariance_smul_right, hcovAB, hcovBA, hcovAE, hcovBE, hvarEq]
  ring

/-! ### Section 4(iii).3: Signal, Noise, and `1 / √R_E` Relative Inaccuracy (`paper.md:105`) -/

/-- DC signal voltage drop across `R_E`: `μ(R_E) = (R_E / (2 + R_E)) ΔU` (`paper.md:105`). -/
noncomputable def dcVoltageDrop (ΔU rE : ℝ) : ℝ := rE / (2 + rE) * ΔU

/-- Thermal noise standard deviation across `R_E`: `σ(R_E) = σ₀ √(2 R_E / (2 + R_E))`
(`paper.md:105`). -/
noncomputable def noiseStdDrop (σ₀ rE : ℝ) : ℝ := σ₀ * √(2 * rE / (2 + rE))

/-- Relative inaccuracy (noise-to-signal ratio) of the measured voltage drop on `R_E`
(`paper.md:105`). -/
noncomputable def relativeInaccuracy (ΔU σ₀ rE : ℝ) : ℝ :=
  noiseStdDrop σ₀ rE / dcVoltageDrop ΔU rE

/-- Signal-to-noise ratio `SNR(R_E) = (ΔU / σ₀) √(R_E / (2 (2 + R_E)))` of `V_E`. -/
noncomputable def voltageDropSNR (ΔU σ₀ rE : ℝ) : ℝ :=
  ΔU / σ₀ * √(rE / (2 * (2 + rE)))

/-- As `R_E → 0⁺`, the DC voltage drop scales linearly with `R_E`: `μ(R_E) / R_E → ΔU / 2`
(`paper.md:105`). -/
theorem dcVoltageDrop_asymptotic (ΔU : ℝ) :
    Tendsto (fun rE ↦ dcVoltageDrop ΔU rE / rE) (𝓝[>] 0) (𝓝 (ΔU / 2)) := by
  have hcont : ContinuousAt (fun rE : ℝ ↦ ΔU / (2 + rE)) 0 :=
    continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num)
  have htend : Tendsto (fun rE : ℝ ↦ ΔU / (2 + rE)) (𝓝[>] 0) (𝓝 (ΔU / 2)) := by
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with rE (hrE : 0 < rE)
  unfold dcVoltageDrop
  have hsum : 2 + rE ≠ 0 := by linarith
  field_simp [hrE.ne', hsum]

/-- As `R_E → 0⁺`, the Johnson-noise voltage standard deviation on `R_E` scales with `√R_E`:
`σ(R_E) / √R_E → σ₀` (`paper.md:105`). -/
theorem noiseStdDrop_asymptotic (σ₀ : ℝ) :
    Tendsto (fun rE ↦ noiseStdDrop σ₀ rE / √rE) (𝓝[>] 0) (𝓝 σ₀) := by
  have hcont : ContinuousAt (fun rE : ℝ ↦ σ₀ * √(2 / (2 + rE))) 0 :=
    continuousAt_const.mul
      ((continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num)).sqrt)
  have htend : Tendsto (fun rE : ℝ ↦ σ₀ * √(2 / (2 + rE))) (𝓝[>] 0) (𝓝 σ₀) := by
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with rE (hrE : 0 < rE)
  unfold noiseStdDrop
  have h1 : 2 * rE / (2 + rE) = 2 / (2 + rE) * rE := by ring
  rw [h1, Real.sqrt_mul (by positivity)]
  have hsqne : √rE ≠ 0 := (Real.sqrt_pos.mpr hrE).ne'
  field_simp [hsqne]

/-- Exact closed form of the relative inaccuracy for `rE > 0`:
`relativeInaccuracy ΔU σ₀ rE = (σ₀ / ΔU) √(2 (2 + rE) / rE)`. -/
theorem relativeInaccuracy_eq {ΔU σ₀ rE : ℝ} (hΔU : ΔU ≠ 0) (hrE : 0 < rE) :
    relativeInaccuracy ΔU σ₀ rE = (σ₀ / ΔU) * √(2 * (2 + rE) / rE) := by
  unfold relativeInaccuracy noiseStdDrop dcVoltageDrop
  have hsum : 0 < 2 + rE := by linarith
  have h1 : √(2 * rE / (2 + rE)) = √2 * √rE / √(2 + rE) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num)]
  have h2 : √(2 * (2 + rE) / rE) = √2 * √(2 + rE) / √rE := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num)]
  rw [h1, h2]
  have hneR : √rE ≠ 0 := (Real.sqrt_pos.mpr hrE).ne'
  have hneS : √(2 + rE) ≠ 0 := (Real.sqrt_pos.mpr hsum).ne'
  field_simp [hΔU, hneR, hneS, hrE.ne', hsum.ne']
  have hsqR : √rE ^ 2 = rE := Real.sq_sqrt hrE.le
  have hsqS : √(2 + rE) ^ 2 = 2 + rE := Real.sq_sqrt hsum.le
  rw [hsqR, hsqS]

/-- Exact equality `dcVoltageDrop / noiseStdDrop = voltageDropSNR` for `rE > 0`, `σ₀ > 0`. -/
theorem dcVoltageDrop_div_noiseStdDrop {ΔU σ₀ rE : ℝ} (hσ : 0 < σ₀) (hrE : 0 < rE) :
    dcVoltageDrop ΔU rE / noiseStdDrop σ₀ rE = voltageDropSNR ΔU σ₀ rE := by
  unfold dcVoltageDrop noiseStdDrop voltageDropSNR
  have hsum : 0 < 2 + rE := by linarith
  have h1 : √(2 * rE / (2 + rE)) = √2 * √rE / √(2 + rE) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num)]
  have h2 : √(rE / (2 * (2 + rE))) = √rE / (√2 * √(2 + rE)) := by
    rw [Real.sqrt_div hrE.le, Real.sqrt_mul (by norm_num)]
  rw [h1, h2]
  have hsqR : rE = √rE * √rE := (Real.mul_self_sqrt hrE.le).symm
  have hsqS : 2 + rE = √(2 + rE) * √(2 + rE) := (Real.mul_self_sqrt hsum.le).symm
  have hneR : √rE ≠ 0 := (Real.sqrt_pos.mpr hrE).ne'
  have hneS : √(2 + rE) ≠ 0 := (Real.sqrt_pos.mpr hsum).ne'
  have hne2 : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  nth_rw 1 [hsqR]
  nth_rw 1 [hsqS]
  field_simp [hσ.ne', hneR, hneS, hne2]

/-- As `R_E → 0⁺`, the relative inaccuracy scales as `1 / √R_E`:
`relativeInaccuracy ΔU σ₀ rE * √rE → 2 σ₀ / ΔU` (`paper.md:105`). -/
theorem relativeInaccuracy_asymptotic {ΔU σ₀ : ℝ} (hΔU : ΔU ≠ 0) :
    Tendsto (fun rE ↦ relativeInaccuracy ΔU σ₀ rE * √rE) (𝓝[>] 0) (𝓝 (2 * σ₀ / ΔU)) := by
  have hcont : ContinuousAt (fun rE : ℝ ↦ (σ₀ / ΔU) * √(2 * (2 + rE))) 0 :=
    continuousAt_const.mul
      ((continuousAt_const.mul (continuousAt_const.add continuousAt_id)).sqrt)
  have htend : Tendsto (fun rE : ℝ ↦ (σ₀ / ΔU) * √(2 * (2 + rE))) (𝓝[>] 0) (𝓝 (2 * σ₀ / ΔU)) := by
    have hval : (σ₀ / ΔU) * √(2 * (2 + (0 : ℝ))) = 2 * σ₀ / ΔU := by
      have h4 : √(4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have h22 : (2 : ℝ) * (2 + 0) = 4 := by norm_num
      rw [h22, h4]
      ring
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with rE (hrE : 0 < rE)
  rw [relativeInaccuracy_eq hΔU hrE, Real.sqrt_div (by positivity)]
  have hne : √rE ≠ 0 := (Real.sqrt_pos.mpr hrE).ne'
  field_simp [hne]

/-- The relative inaccuracy of the voltage drop across `R_E` diverges to `+∞` continuously as
`R_E → 0⁺` (`paper.md:105`). -/
theorem tendsto_relativeInaccuracy_atTop {ΔU σ₀ : ℝ} (hΔU : 0 < ΔU) (hσ : 0 < σ₀) :
    Tendsto (relativeInaccuracy ΔU σ₀) (𝓝[>] 0) atTop := by
  have hinv_sqrt : Tendsto (fun rE : ℝ ↦ (√rE)⁻¹) (𝓝[>] 0) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp ?_
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (Real.continuous_sqrt.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with rE (hrE : 0 < rE)
      exact Real.sqrt_pos.mpr hrE
  have hprod := (relativeInaccuracy_asymptotic (σ₀ := σ₀) hΔU.ne').pos_mul_atTop
    (div_pos (by positivity) hΔU) hinv_sqrt
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with rE (hrE : 0 < rE)
  have hne : √rE ≠ 0 := (Real.sqrt_pos.mpr hrE).ne'
  simp [mul_assoc, mul_inv_cancel₀ hne]

/-! ### Section 4(iii).4: Neyman–Pearson Bayes-Optimal Classifier on Gaussian Measures -/

/-- Exact Neyman–Pearson optimality for distinguishing `N(+μ, v)` from `N(-μ, v)` (`μ ≥ 0`, `v > 0`)
with equal priors `1/2, 1/2`: EVERY measurable decision region `A ⊆ ℝ` achieves guessing success
probability at most `Φ(μ / √v)`, with equality achieved by the sign threshold `A = [0, ∞)`. -/
theorem bayes_optimal_gaussian_classifier {μ : ℝ} (hμ : 0 ≤ μ) {v : ℝ≥0} (hv : v ≠ 0)
    {A : Set ℝ} (hA : MeasurableSet A) :
    ((gaussianReal μ v).real A + (gaussianReal (-μ) v).real Aᶜ) / 2 ≤
      cdf (gaussianReal 0 1) (μ / √(v : ℝ)) := by
  have hcompl : (gaussianReal (-μ) v).real Aᶜ = 1 - (gaussianReal (-μ) v).real A :=
    probReal_compl_eq_one_sub hA
  have hreal_eq : ∀ (m : ℝ) (s : Set ℝ),
      (gaussianReal m v).real s = ∫ x in s, gaussianPDFReal m v x := by
    intro m s
    rw [Measure.real, gaussianReal_apply_eq_integral m hv s,
      ENNReal.toReal_ofReal (setIntegral_nonneg_of_ae
        (Filter.Eventually.of_forall fun x ↦ gaussianPDFReal_nonneg m v x))]
  have hdiff_sign : ∀ x : ℝ,
      (0 ≤ x → 0 ≤ gaussianPDFReal μ v x - gaussianPDFReal (-μ) v x) ∧
      (x < 0 → gaussianPDFReal μ v x - gaussianPDFReal (-μ) v x ≤ 0) := by
    intro x
    have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    have hcoeff : 0 < (√(2 * Real.pi * (v : ℝ)))⁻¹ := by
      have hpi : 0 < Real.pi := Real.pi_pos
      positivity
    constructor
    · intro hx
      rw [sub_nonneg, gaussianPDFReal_def, gaussianPDFReal_def]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hcoeff.le
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith
    · intro hx
      rw [sub_nonpos, gaussianPDFReal_def, gaussianPDFReal_def]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hcoeff.le
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith
  have hind_le :
      ∀ x : ℝ,
        A.indicator (fun x ↦ gaussianPDFReal μ v x - gaussianPDFReal (-μ) v x) x ≤
        (Set.Ici (0 : ℝ)).indicator
          (fun x ↦ gaussianPDFReal μ v x - gaussianPDFReal (-μ) v x) x := by
    intro x
    by_cases hxA : x ∈ A <;> by_cases hx0 : (0 : ℝ) ≤ x
    · simp [hxA, hx0]
    · simp only [hxA, hx0, Set.indicator_of_mem, Set.indicator_of_notMem, Set.mem_Ici,
        not_false_eq_true]
      exact (hdiff_sign x).2 (lt_of_not_ge hx0)
    · simp only [hxA, hx0, Set.indicator_of_notMem, Set.indicator_of_mem, Set.mem_Ici,
        not_false_eq_true]
      exact (hdiff_sign x).1 hx0
    · simp [hxA, hx0]
  have hint : Integrable (fun x ↦ gaussianPDFReal μ v x - gaussianPDFReal (-μ) v x) volume :=
    (integrable_gaussianPDFReal μ v).sub (integrable_gaussianPDFReal (-μ) v)
  have hint_mono :
      ∫ x in A, (gaussianPDFReal μ v x - gaussianPDFReal (-μ) v x) ≤
      ∫ x in Set.Ici (0 : ℝ), (gaussianPDFReal μ v x - gaussianPDFReal (-μ) v x) := by
    rw [← integral_indicator hA, ← integral_indicator measurableSet_Ici]
    exact integral_mono (hint.indicator hA) (hint.indicator measurableSet_Ici) hind_le
  have hA_sub :
      (gaussianReal μ v).real A - (gaussianReal (-μ) v).real A =
      ∫ x in A, (gaussianPDFReal μ v x - gaussianPDFReal (-μ) v x) := by
    rw [hreal_eq, hreal_eq, integral_sub
      (integrable_gaussianPDFReal μ v).integrableOn
      (integrable_gaussianPDFReal (-μ) v).integrableOn]
  have hIci_sub :
      (gaussianReal μ v).real (Set.Ici 0) - (gaussianReal (-μ) v).real (Set.Ici 0) =
      ∫ x in Set.Ici (0 : ℝ), (gaussianPDFReal μ v x - gaussianPDFReal (-μ) v x) := by
    rw [hreal_eq, hreal_eq, integral_sub
      (integrable_gaussianPDFReal μ v).integrableOn
      (integrable_gaussianPDFReal (-μ) v).integrableOn]
  have hIci_pos : (gaussianReal μ v).real (Set.Ici 0) = cdf (gaussianReal 0 1) (μ / √(v : ℝ)) := by
    simpa using TauCeti.Probability.measureReal_Ici_gaussianReal_eq_cdf μ hv 0
  have hIci_neg :
      (gaussianReal (-μ) v).real (Set.Ici 0) = 1 - cdf (gaussianReal 0 1) (μ / √(v : ℝ)) := by
    have h1 := TauCeti.Probability.measureReal_Ici_gaussianReal_eq_cdf (-μ) hv 0
    simp only [sub_zero, neg_div] at h1
    rw [h1, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  rw [hcompl]
  linarith

/-- The threshold decision region `A = [0, ∞)` achieves equality in
`bayes_optimal_gaussian_classifier`. -/
theorem bayes_optimal_gaussian_classifier_eq (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ((gaussianReal μ v).real (Set.Ici 0) + (gaussianReal (-μ) v).real (Set.Ici 0)ᶜ) / 2 =
      cdf (gaussianReal 0 1) (μ / √(v : ℝ)) := by
  have hcompl :
      (gaussianReal (-μ) v).real (Set.Ici 0)ᶜ = 1 - (gaussianReal (-μ) v).real (Set.Ici 0) :=
    probReal_compl_eq_one_sub measurableSet_Ici
  have hIci_pos : (gaussianReal μ v).real (Set.Ici 0) = cdf (gaussianReal 0 1) (μ / √(v : ℝ)) := by
    simpa using TauCeti.Probability.measureReal_Ici_gaussianReal_eq_cdf μ hv 0
  have hIci_neg :
      (gaussianReal (-μ) v).real (Set.Ici 0) = 1 - cdf (gaussianReal 0 1) (μ / √(v : ℝ)) := by
    have h1 := TauCeti.Probability.measureReal_Ici_gaussianReal_eq_cdf (-μ) hv 0
    simp only [sub_zero, neg_div] at h1
    rw [h1, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  rw [hcompl, hIci_pos, hIci_neg]
  ring

/-- 2D sufficiency & Bayes optimality: for ANY probability measure `ν` on the independent midpoint
voltage `U_+`, EVERY measurable decision region `B ⊆ ℝ × ℝ` on `(U_+, V_E)` (hence on
`(U_AE, U_BE)`) achieves guessing probability at most `Φ(μ / √v)`, achieved by `B = ℝ × [0, ∞)`. -/
theorem bayes_optimal_2d_voltage_classifier (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {μ : ℝ} (hμ : 0 ≤ μ) {v : ℝ≥0} (hv : v ≠ 0) {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    ((ν.prod (gaussianReal μ v)).real B + (ν.prod (gaussianReal (-μ) v)).real Bᶜ) / 2 ≤
      cdf (gaussianReal 0 1) (μ / √(v : ℝ)) := by
  set p : ℝ := cdf (gaussianReal 0 1) (μ / √(v : ℝ))
  have hp_nonneg : 0 ≤ p := cdf_nonneg (gaussianReal 0 1) _
  have hslice_le : ∀ u : ℝ,
      gaussianReal μ v (Prod.mk u ⁻¹' B) + gaussianReal (-μ) v (Prod.mk u ⁻¹' Bᶜ) ≤
        ENNReal.ofReal (2 * p) := by
    intro u
    have hBu : MeasurableSet (Prod.mk u ⁻¹' B) := measurable_prodMk_left hB
    have h1d := bayes_optimal_gaussian_classifier hμ hv hBu
    have hsum_real :
        (gaussianReal μ v).real (Prod.mk u ⁻¹' B) +
          (gaussianReal (-μ) v).real (Prod.mk u ⁻¹' B)ᶜ ≤ 2 * p := by
      linarith
    have h1 : gaussianReal μ v (Prod.mk u ⁻¹' B) =
        ENNReal.ofReal ((gaussianReal μ v).real (Prod.mk u ⁻¹' B)) := by
      rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have h2 : gaussianReal (-μ) v (Prod.mk u ⁻¹' Bᶜ) =
        ENNReal.ofReal ((gaussianReal (-μ) v).real (Prod.mk u ⁻¹' B)ᶜ) := by
      rw [Set.preimage_compl, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [h1, h2, ← ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg]
    exact ENNReal.ofReal_le_ofReal hsum_real
  have hprod_le :
      (ν.prod (gaussianReal μ v)) B + (ν.prod (gaussianReal (-μ) v)) Bᶜ ≤
        ENNReal.ofReal (2 * p) := by
    rw [Measure.prod_apply hB, Measure.prod_apply hB.compl,
      ← lintegral_add_left (measurable_measure_prodMk_left hB)]
    calc
      ∫⁻ u, (gaussianReal μ v (Prod.mk u ⁻¹' B) + gaussianReal (-μ) v (Prod.mk u ⁻¹' Bᶜ)) ∂ν
          ≤ ∫⁻ _, ENNReal.ofReal (2 * p) ∂ν := lintegral_mono hslice_le
      _ = ENNReal.ofReal (2 * p) := by simp
  have htoReal :
      (ν.prod (gaussianReal μ v)).real B + (ν.prod (gaussianReal (-μ) v)).real Bᶜ ≤ 2 * p := by
    have hfin1 : (ν.prod (gaussianReal μ v)) B ≠ ∞ := measure_ne_top _ _
    have hfin2 : (ν.prod (gaussianReal (-μ) v)) Bᶜ ≠ ∞ := measure_ne_top _ _
    have hsum_toReal :
        ((ν.prod (gaussianReal μ v)) B + (ν.prod (gaussianReal (-μ) v)) Bᶜ).toReal ≤
          (ENNReal.ofReal (2 * p)).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod_le
    rw [ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_ofReal (by linarith)] at hsum_toReal
    exact hsum_toReal
  linarith

/-- At `R_E = 0` (`μ = 0, v = 0`), `V_E ≡ 0` under both `LH` and `HL`, so EVERY measurable 2D
decision region `B ⊆ ℝ × ℝ` on `(U_+, V_E)` achieves guessing probability exactly `1 / 2`. -/
theorem bayes_optimal_2d_voltage_classifier_zero (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    ((ν.prod (gaussianReal 0 0)).real B + (ν.prod (gaussianReal 0 0)).real Bᶜ) / 2 = 1 / 2 := by
  have hcompl : (ν.prod (gaussianReal 0 0)).real Bᶜ = 1 - (ν.prod (gaussianReal 0 0)).real B :=
    probReal_compl_eq_one_sub hB
  rw [hcompl]
  ring

/-! ### Section 4(iii).5: Continuity, Strict Imperfection, and Double-Limit Analysis -/

/-- Bayes-optimal voltage-only eavesdropping probability in the physical Johnson-noise circuit
(Figure 5, `paper.md:105`):
`p_phys(ΔU, σ₀, R_E) = Φ((ΔU / σ₀) √(R_E / (2 (2 + R_E))))`. -/
noncomputable def physGuessProb (ΔU σ₀ rE : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) (voltageDropSNR ΔU σ₀ rE)

/-- Exact connection between `physGuessProb` and the Bayes-optimal 2D classifier on the noisy
circuit's `(U_+, V_E)` law for `σ₀ > 0`, `rE > 0`. -/
theorem physGuessProb_eq_bayes_optimal {ΔU σ₀ rE : ℝ}
    (hσ : 0 < σ₀) (hrE : 0 < rE) :
    physGuessProb ΔU σ₀ rE =
      cdf (gaussianReal 0 1)
        (dcVoltageDrop ΔU rE / √((⟨2 * rE / (2 + rE) * σ₀ ^ 2, by positivity⟩ : ℝ≥0) : ℝ)) := by
  unfold physGuessProb
  congr 1
  have hsqrt : √(2 * rE / (2 + rE) * σ₀ ^ 2) = noiseStdDrop σ₀ rE := by
    unfold noiseStdDrop
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le, mul_comm]
  change voltageDropSNR ΔU σ₀ rE = dcVoltageDrop ΔU rE / √(2 * rE / (2 + rE) * σ₀ ^ 2)
  rw [hsqrt, dcVoltageDrop_div_noiseStdDrop hσ hrE]

/-- At `R_E = 0`, the physical voltage-only guessing probability equals `1 / 2` (`paper.md:105`). -/
theorem physGuessProb_zero (ΔU σ₀ : ℝ) : physGuessProb ΔU σ₀ 0 = 1 / 2 := by
  unfold physGuessProb voltageDropSNR
  simp only [zero_div, Real.sqrt_zero, mul_zero]
  exact TauCeti.Probability.cdf_gaussianReal_self 0 (by norm_num)

/-- Strict imperfection at finite temperature and finite averaging time (`paper.md:105`): because
the Gaussian density never vanishes, bit-flips occur with positive probability at any finite
`ΔU, σ₀, R_E`, so `p_phys < 1` strictly. -/
theorem physGuessProb_lt_one (ΔU σ₀ rE : ℝ) : physGuessProb ΔU σ₀ rE < 1 :=
  TauCeti.Probability.cdf_gaussianReal_lt_one 0 (by norm_num) _

/-- Bounds `1/2 ≤ p_phys < 1` for `ΔU ≥ 0`, `σ₀ > 0`, `R_E ≥ 0`, with `1/2 < p_phys` whenever
`ΔU > 0` and `R_E > 0`. -/
theorem physGuessProb_bounds {ΔU σ₀ rE : ℝ} (hΔU : 0 < ΔU) (hσ : 0 < σ₀) (hrE : 0 < rE) :
    1 / 2 < physGuessProb ΔU σ₀ rE ∧ physGuessProb ΔU σ₀ rE < 1 := by
  refine ⟨?_, physGuessProb_lt_one ΔU σ₀ rE⟩
  rw [← TauCeti.Probability.cdf_gaussianReal_self 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
  apply TauCeti.Probability.strictMono_cdf_gaussianReal 0 (by norm_num : (1 : ℝ≥0) ≠ 0)
  unfold voltageDropSNR
  have harg : 0 < rE / (2 * (2 + rE)) := div_pos hrE (by linarith)
  exact mul_pos (div_pos hΔU hσ) (Real.sqrt_pos.mpr harg)

/-- Main continuity theorem of Section 4(iii) (`paper.md:105`, Figure 5): at any positive
temperature and finite averaging time (`σ₀ > 0`), Eve's Bayes-optimal guessing probability
`R_E ↦ physGuessProb ΔU σ₀ R_E` is continuous on `[0, ∞)`, transitioning continuously to `1 / 2`
as `R_E → 0⁺`. -/
theorem continuousOn_physGuessProb (ΔU σ₀ : ℝ) :
    ContinuousOn (physGuessProb ΔU σ₀) (Set.Ici 0) := by
  have hcdf : Continuous (cdf (gaussianReal 0 1)) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 (by norm_num) x).continuousAt
  have hinner : ContinuousOn (voltageDropSNR ΔU σ₀) (Set.Ici 0) := by
    unfold voltageDropSNR
    refine continuousOn_const.mul ?_
    refine ContinuousOn.sqrt ?_
    refine continuousOn_id.div (continuousOn_const.mul (continuousOn_const.add continuousOn_id)) ?_
    intro rE (hrE : 0 ≤ rE)
    linarith
  exact hcdf.comp_continuousOn hinner

/-- Right-continuity at `R_E = 0`: `physGuessProb ΔU σ₀ R_E → 1 / 2` as `R_E → 0⁺`
(`paper.md:105`). -/
theorem tendsto_physGuessProb_zero (ΔU σ₀ : ℝ) :
    Tendsto (physGuessProb ΔU σ₀) (𝓝[≥] 0) (𝓝 (1 / 2)) := by
  rw [← physGuessProb_zero ΔU σ₀]
  exact (continuousOn_physGuessProb ΔU σ₀ 0 (le_refl 0))

/-- Unphysical limit (`paper.md:105`, Figure 5): for fixed `R_E > 0` and `ΔU > 0`, perfect
eavesdropping `p → 1` is approached as `σ₀ → 0⁺` (zero absolute temperature `T → 0⁺` or
infinitely long time-averaging `τ → ∞`). -/
theorem tendsto_physGuessProb_sigma_zero {ΔU rE : ℝ} (hΔU : 0 < ΔU) (hrE : 0 < rE) :
    Tendsto (fun σ₀ ↦ physGuessProb ΔU σ₀ rE) (𝓝[>] 0) (𝓝 1) := by
  have hfactor : 0 < ΔU * √(rE / (2 * (2 + rE))) :=
    mul_pos hΔU (Real.sqrt_pos.mpr (div_pos hrE (by linarith)))
  have hsnr : Tendsto (fun σ₀ ↦ voltageDropSNR ΔU σ₀ rE) (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun σ₀ : ℝ ↦ (ΔU * √(rE / (2 * (2 + rE)))) * σ₀⁻¹) (𝓝[>] 0) atTop :=
      Filter.Tendsto.const_mul_atTop hfactor tendsto_inv_nhdsGT_zero
    refine h1.congr fun σ₀ ↦ ?_
    unfold voltageDropSNR
    ring
  exact (tendsto_cdf_atTop (μ := gaussianReal 0 1)).comp hsnr

/-- Explicit averaging-time parameterization `σ₀(τ) = √(2 k T / τ)`: for `k, T, ΔU, R_E > 0`,
perfect eavesdropping `p → 1` is reached in the infinite-averaging-time limit `τ → +∞`
(`paper.md:105`, Figure 5). -/
theorem tendsto_physGuessProb_averaging_time {k T ΔU rE : ℝ}
    (hk : 0 < k) (hT : 0 < T) (hΔU : 0 < ΔU) (hrE : 0 < rE) :
    Tendsto (fun τ ↦ physGuessProb ΔU √(2 * k * T / τ) rE) atTop (𝓝 1) := by
  have hσ_tend : Tendsto (fun τ : ℝ ↦ √(2 * k * T / τ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hdiv : Tendsto (fun τ : ℝ ↦ 2 * k * T / τ) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hsq : Tendsto (fun τ : ℝ ↦ √(2 * k * T / τ)) atTop (𝓝 √0) :=
        (Real.continuous_sqrt.tendsto 0).comp hdiv
      rwa [Real.sqrt_zero] at hsq
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
      exact Real.sqrt_pos.mpr (div_pos (by positivity) hτ)
  exact (tendsto_physGuessProb_sigma_zero hΔU hrE).comp hσ_tend

/-- GAA's discontinuity at `R_E = 0` is a non-commuting double limit (`paper.md:105`):
sending `σ₀ → 0⁺` first (unphysical zero-noise idealization) yields `1` for every `R_E > 0`,
whereas sending `R_E → 0⁺` first at any fixed physical noise level `σ₀ > 0` yields `1 / 2`. -/
theorem gaa_discontinuity_is_limit_interchange {ΔU : ℝ} (hΔU : 0 < ΔU) :
    (∀ rE : ℝ, 0 < rE → Tendsto (fun σ₀ ↦ physGuessProb ΔU σ₀ rE) (𝓝[>] 0) (𝓝 1)) ∧
    (∀ σ₀ : ℝ, 0 < σ₀ → Tendsto (fun rE ↦ physGuessProb ΔU σ₀ rE) (𝓝[>] 0) (𝓝 (1 / 2))) := by
  refine ⟨fun rE hrE ↦ tendsto_physGuessProb_sigma_zero hΔU hrE, fun σ₀ _ ↦ ?_⟩
  exact (tendsto_physGuessProb_zero ΔU σ₀).mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)

/-! ### Section 4(iii).6: Physical Noisy Current Measurement -/

/-- Bayes-optimal guessing probability from measuring the noisy loop current `I`
(`I ~ N(±ΔU / (2 + R_E), σ₀² / (2 + R_E))`): `p_I = Φ(ΔU / (σ₀ √(2 + R_E)))`. -/
noncomputable def physCurrentGuessProb (ΔU σ₀ rE : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) (ΔU / (σ₀ * √(2 + rE)))

/-- Even with current measurement, finite temperature and finite averaging time prevent perfect
eavesdropping (`p_I < 1`), `p_I` is continuous on `[0, ∞)` (including `R_E = 0`), and `p_I → 1`
as `σ₀ → 0⁺` for ALL `R_E ≥ 0` (including `R_E = 0`). -/
theorem physCurrentGuessProb_properties {ΔU : ℝ} (hΔU : 0 < ΔU) :
    (∀ σ₀ rE : ℝ, physCurrentGuessProb ΔU σ₀ rE < 1) ∧
    (∀ σ₀ : ℝ, 0 < σ₀ → ContinuousOn (physCurrentGuessProb ΔU σ₀) (Set.Ici 0)) ∧
    (∀ rE : ℝ, 0 ≤ rE → Tendsto (fun σ₀ ↦ physCurrentGuessProb ΔU σ₀ rE) (𝓝[>] 0) (𝓝 1)) := by
  refine ⟨fun σ₀ rE ↦ TauCeti.Probability.cdf_gaussianReal_lt_one 0 (by norm_num) _, ?_, ?_⟩
  · intro σ₀ hσ
    have hcdf : Continuous (cdf (gaussianReal 0 1)) :=
      continuous_iff_continuousAt.mpr fun x ↦
        (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 (by norm_num) x).continuousAt
    have hinner : ContinuousOn (fun rE : ℝ ↦ ΔU / (σ₀ * √(2 + rE))) (Set.Ici 0) := by
      refine continuousOn_const.div
        (continuousOn_const.mul (continuousOn_const.add continuousOn_id).sqrt) ?_
      intro rE (hrE : 0 ≤ rE)
      have hsq : 0 < √(2 + rE) := Real.sqrt_pos.mpr (by linarith)
      exact (mul_pos hσ hsq).ne'
    exact hcdf.comp_continuousOn hinner
  · intro rE hrE
    have hfactor : 0 < ΔU / √(2 + rE) := div_pos hΔU (Real.sqrt_pos.mpr (by linarith))
    have hsnr : Tendsto (fun σ₀ : ℝ ↦ ΔU / (σ₀ * √(2 + rE))) (𝓝[>] 0) atTop := by
      have h1 := Filter.Tendsto.const_mul_atTop hfactor tendsto_inv_nhdsGT_zero
      refine h1.congr fun σ₀ ↦ ?_
      ring
    exact (tendsto_cdf_atTop (μ := gaussianReal 0 1)).comp hsnr

/-! ### Section 4(iii).7: Joint Non-Vacuity Witness for the Noisy Circuit -/

/-- Joint non-vacuity witness: an explicit product probability space carrying three independent
Johnson-noise Gaussian sources `U_An, U_Bn, U_En` satisfying all hypotheses of
`hasLaw_noisyVoltageDrop`, `hasLaw_noisyMidpointVoltage`, `hasLaw_noisyCurrent`, and
`indepFun_noisyMidpoint_noisyDrop` on non-degenerate parameters `rE = 1, σ₀ = 1`. -/
theorem noisyCircuit_nonvacuity :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (uAn uBn uEn : Ω → ℝ),
      HasLaw uAn (gaussianReal 0 (NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg 1))) P ∧
      HasLaw uBn (gaussianReal 0 (NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg 1))) P ∧
      HasLaw uEn (gaussianReal 0 (NNReal.mk ((1 : ℝ) ^ 2 * 1) (by positivity))) P ∧
      IndepFun uAn uBn P ∧
      IndepFun (fun ω ↦ (uAn ω, uBn ω)) uEn P := by
  let μ : Measure ℝ := gaussianReal 0 (NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg 1))
  have : IsProbabilityMeasure μ := instIsProbabilityMeasureGaussianReal _ _
  let P : Measure ((ℝ × ℝ) × ℝ) := (μ.prod μ).prod μ
  have hP : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  let uAn : (ℝ × ℝ) × ℝ → ℝ := fun ω ↦ ω.1.1
  let uBn : (ℝ × ℝ) × ℝ → ℝ := fun ω ↦ ω.1.2
  let uEn : (ℝ × ℝ) × ℝ → ℝ := fun ω ↦ ω.2
  have hmap_fst : P.map (fun ω ↦ (uAn ω, uBn ω)) = μ.prod μ := by
    simp [P, uAn, uBn]
  have hmap_snd : P.map uEn = μ := by
    simp [P, uEn]
  have hAn : HasLaw uAn μ P := by
    refine ⟨(measurable_fst.comp measurable_fst).aemeasurable, ?_⟩
    have h1 : P.map uAn = (P.map (fun ω ↦ (uAn ω, uBn ω))).map Prod.fst :=
      (Measure.map_map measurable_fst measurable_fst).symm
    rw [h1, hmap_fst]
    simp
  have hBn : HasLaw uBn μ P := by
    refine ⟨(measurable_snd.comp measurable_fst).aemeasurable, ?_⟩
    have h1 : P.map uBn = (P.map (fun ω ↦ (uAn ω, uBn ω))).map Prod.snd :=
      (Measure.map_map measurable_snd measurable_fst).symm
    rw [h1, hmap_fst]
    simp
  have hEn : HasLaw uEn (gaussianReal 0 (NNReal.mk ((1 : ℝ) ^ 2 * 1) (by positivity))) P := by
    have hμeq : gaussianReal 0 (NNReal.mk ((1 : ℝ) ^ 2 * 1) (by positivity)) = μ := by
      congr 1
      apply NNReal.eq
      simp
    rw [hμeq]
    exact ⟨measurable_snd.aemeasurable, hmap_snd⟩
  have hABE : IndepFun (fun ω ↦ (uAn ω, uBn ω)) uEn P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    have hid : (fun ω : (ℝ × ℝ) × ℝ ↦ ((uAn ω, uBn ω), uEn ω)) = id := rfl
    rw [hid, Measure.map_id, hmap_fst, hmap_snd]
  have hAB : IndepFun uAn uBn P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hAn.aemeasurable hBn.aemeasurable]
    rw [hmap_fst, hAn.map_eq, hBn.map_eq]
  exact ⟨(ℝ × ℝ) × ℝ, inferInstance, P, hP, uAn, uBn, uEn, hAn, hBn, hEn, hAB, hABE⟩

end Papers.arxiv_1606_02697
