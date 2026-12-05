module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Kyrion, "Reconstruction of
   Refractive Indices from Spectral Measurements of Monodisperse Aerosols", arXiv:1612.05834,
   https://arxiv.org/abs/1612.05834. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CylinderFunction.Hankel
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Shared Definitions for Refractive Index Reconstruction from Monodisperse Aerosols

This module defines the shared mathematical objects used across the formalization of
Tobias Kyrion, *"Reconstruction of Refractive Indices from Spectral Measurements of
Monodisperse Aerosols"* (`arXiv:1612.05834v1`), proved under standard Lean axioms:

1. **Experimental setup and Mie theory in an absorbing medium**: spectral extinction,
   extinction kernel, size parameter, complex Riccati–Bessel functions `mieXi` and `miePsi`
   built from `Complex.besselJ` and `Complex.besselY`, Mie scattering coefficients
   `mieA`, `mieB`, `mieC`, `mieD`, mode amplitudes `mieAmpA` and `mieAmpB`, average incident
   intensity `incidentIntensity`, truncated and infinite Mie extinction efficiency series, and
   Wiscombe's truncation index `wiscombeTruncationIndex`.
2. **Continuous-truncation nonlinear regression and Bayesian MAP densities**: diagonal
   covariance matrix and inverse square-root scaling, continuous-truncation partial-sum
   forward model `truncModel`, untruncated forward model `fullModel`, truncation remainder
   `remModel`, regression objectives `regObj`, `untruncObj`, and perturbation `pertObj`, and
   Gaussian likelihood, uniform prior, and posterior densities.
3. **Reconstruction grid, Tikhonov regularization, coupled smoothness, and Twomey penalty**:
   Mie multi-radius forward map `mieForwardVec`, rectangular search box `searchRect` and grid
   points, nonlinear Tikhonov objective `tikhonovObj`, Scherzer–Engl–Kunisch matrix
   `sekMatrix`, coupled second-difference smoothness `coupledSmoothness`, bidirectional greedy
   selection `greedySeedCandidate` and `greedySmoothest`, and coupled Phillips–Twomey–Tikhonov
   penalty `twomeyPenalty` and joint posterior densities.

## Main declarations

* `Papers.arxiv_1612_05834.spectralExtinction`, `mieKernel`, `sizeParameter`, `mieXi`,
  `miePsi`, `mieA`, `mieB`, `mieC`, `mieD`, `mieAmpA`, `mieAmpB`, `incidentIntensity`,
  `mieModeTerm`, `mieExtinctionTrunc`, `mieExtinction`, `wiscombeTruncationIndex`.
* `Papers.arxiv_1612_05834.covMatrix`, `scaledCovMatrix`, `covInvSqrt`, `truncModel`,
  `fullModel`, `remModel`, `regObj`, `untruncObj`, `pertObj`, `obsDensity`, `priorDensity`,
  `postDensity`.
* `Papers.arxiv_1612_05834.mieForwardVec`, `searchRect`, `tikhonovObj`, `sekMatrix`,
  `coupledSmoothness`, `greedySeedCandidate`, `greedySmoothest`, `twomeyPenalty`,
  `uncoupledJointPostDensity`, `twomeyJointPostKernel`, `twomeyRegObj`,
  `dynamicMorozovResidual`.

## Source correspondence

* `ReconRefrac.tex:84-112` (`\label{experiment}`, `\eqref{operator_equation}`,
  `\eqref{nonlinregprob}`): `spectralExtinction`, `mieKernel`.
* `ReconRefrac.tex:120-177` (`\label{Mie_theory}`, `\eqref{funcXi}`, `\eqref{funcPsi}`,
  `\eqref{MieCoeff}`, `\eqref{CoeffA}`, `\eqref{CoeffB}`, `\eqref{ExSeries}`,
  `\eqref{Intensity}`, `\eqref{truncation_index}`): `sizeParameter`, `mieXi`, `miePsi`,
  `mieA`, `mieB`, `mieC`, `mieD`, `mieAmpA`, `mieAmpB`, `incidentIntensity`, `mieModeTerm`,
  `mieExtinctionTrunc`, `mieExtinction`, `wiscombeTruncationIndex`.
* `ReconRefrac.tex:329-381` (`\label{regression_with_truncated_series}`, `\eqref{nonlinreg}`,
  `\eqref{MAP_estimator}`, `\label{covariance}`, `\eqref{nonlinreg_continuous}`,
  `\eqref{nonlinreg_untruncated}`): `covMatrix`, `scaledCovMatrix`, `covInvSqrt`,
  `truncModel`, `fullModel`, `remModel`, `regObj`, `untruncObj`, `pertObj`, `obsDensity`,
  `priorDensity`, `postDensity`.
* `ReconRefrac.tex:673-744` (`\label{recon_alg}`, `\label{reconstruction_algorithm}`):
  `realPairToComplex`, `mieForwardVec`, `searchRect`, `searchGridPoint`,
  `acceptsNewCandidate`.
* `ReconRefrac.tex:860-1040` (`\eqref{nonlinreg_continuous_regularized}`,
  `\label{smoothest_reconstructions}`, `\label{greedy_algorithm}`, `\label{FurtherReg}`,
  `\eqref{joint_density}`, `\eqref{Twomey_regularization}`): `tikhonovObj`, `sekMatrix`,
  `secondDiffSq`, `coupledSmoothness`, `greedySeedCandidate`, `greedySmoothest`,
  `twomeyPenalty`, `uncoupledJointPostDensity`, `twomeyJointPostKernel`, `twomeyRegObj`,
  `dynamicMorozovResidual`.

## Formalization notes

None in definitions; see `README.md` (`## Formalization Notes`) for statement clarifications and
counterexamples.
-/

public section

noncomputable section

namespace Papers.arxiv_1612_05834

open Complex Filter MeasureTheory Matrix Set
open scoped BigOperators Real Topology InnerProductSpace

/-! ### 1. Experimental Setup and Mie Scattering Series -/

/-- Spectral extinction `e(l) = -(log I_long - log I_short) / (L_long - L_short)` measured by
two-path-length light transmission. -/
def spectralExtinction (iLong iShort lLong lShort : ℝ) : ℝ :=
  -(Real.log iLong - Real.log iShort) / (lLong - lShort)

theorem spectralExtinction_def :
    spectralExtinction = fun iLong iShort lLong lShort ↦
      -(Real.log iLong - Real.log iShort) / (lLong - lShort) := by rfl

@[simp, grind =]
theorem spectralExtinction_apply (iLong iShort lLong lShort : ℝ) :
    spectralExtinction iLong iShort lLong lShort =
      -(Real.log iLong - Real.log iShort) / (lLong - lShort) := by rfl

/-- Scattering extinction kernel `k(r, l) = π r^2 Q_ext(r)` for spherical particles of radius
`r` given radial extinction efficiency `qExt`. -/
def mieKernel (qExt : ℝ → ℝ) (r : ℝ) : ℝ :=
  Real.pi * r ^ 2 * qExt r

theorem mieKernel_def (qExt : ℝ → ℝ) :
    mieKernel qExt = fun r ↦ Real.pi * r ^ 2 * qExt r := by rfl

@[simp, grind =]
theorem mieKernel_apply (qExt : ℝ → ℝ) (r : ℝ) :
    mieKernel qExt r = Real.pi * r ^ 2 * qExt r := by rfl

/-- Dimensionless Mie size parameter `ρ = 2 π (r / l)` for particle radius `r` and incident
wavelength `l`. -/
def sizeParameter (r l : ℝ) : ℝ :=
  2 * Real.pi * (r / l)

theorem sizeParameter_def :
    sizeParameter = fun r l ↦ 2 * Real.pi * (r / l) := by rfl

@[simp, grind =]
theorem sizeParameter_apply (r l : ℝ) :
    sizeParameter r l = 2 * Real.pi * (r / l) := by rfl

/-- Complex Riccati–Bessel function of the first kind
`ξ_n(z) = √(π / 2) z^(1/2) J_{n + 1/2}(z)`. -/
def mieXi (n : ℕ) (z : ℂ) : ℂ :=
  (Real.sqrt (Real.pi / 2) : ℂ) * z ^ (1 / 2 : ℂ) * besselJ ((n : ℂ) + 1 / 2) z

theorem mieXi_def (n : ℕ) :
    mieXi n = fun z ↦
      (Real.sqrt (Real.pi / 2) : ℂ) * z ^ (1 / 2 : ℂ) * besselJ ((n : ℂ) + 1 / 2) z := by rfl

@[simp, grind =]
theorem mieXi_apply (n : ℕ) (z : ℂ) :
    mieXi n z =
      (Real.sqrt (Real.pi / 2) : ℂ) * z ^ (1 / 2 : ℂ) * besselJ ((n : ℂ) + 1 / 2) z := by rfl

/-- Complex Riccati–Bessel function of the third kind
`ψ_n(z) = √(π / 2) z^(1/2) J_{n + 1/2}(z) + i √(π / 2) z^(1/2) Y_{n + 1/2}(z)`. -/
def miePsi (n : ℕ) (z : ℂ) : ℂ :=
  (Real.sqrt (Real.pi / 2) : ℂ) * z ^ (1 / 2 : ℂ) * besselJ ((n : ℂ) + 1 / 2) z +
    I * (Real.sqrt (Real.pi / 2) : ℂ) * z ^ (1 / 2 : ℂ) * besselY ((n : ℂ) + 1 / 2) z

theorem miePsi_def (n : ℕ) :
    miePsi n = fun z ↦
      (Real.sqrt (Real.pi / 2) : ℂ) * z ^ (1 / 2 : ℂ) * besselJ ((n : ℂ) + 1 / 2) z +
        I * (Real.sqrt (Real.pi / 2) : ℂ) * z ^ (1 / 2 : ℂ) *
          besselY ((n : ℂ) + 1 / 2) z := by rfl

@[simp, grind =]
theorem miePsi_apply (n : ℕ) (z : ℂ) :
    miePsi n z =
      (Real.sqrt (Real.pi / 2) : ℂ) * z ^ (1 / 2 : ℂ) * besselJ ((n : ℂ) + 1 / 2) z +
        I * (Real.sqrt (Real.pi / 2) : ℂ) * z ^ (1 / 2 : ℂ) *
          besselY ((n : ℂ) + 1 / 2) z := by rfl

/-- Numerator `E_n` of the Mie coefficient `a_n`. -/
def mieNumA (n : ℕ) (ρ : ℝ) (mMed mPart : ℂ) : ℂ :=
  mPart * deriv (mieXi n) ((ρ : ℂ) * mMed) * mieXi n ((ρ : ℂ) * mPart) -
    mMed * mieXi n ((ρ : ℂ) * mMed) * deriv (mieXi n) ((ρ : ℂ) * mPart)

theorem mieNumA_def (n : ℕ) (ρ : ℝ) (mMed : ℂ) :
    mieNumA n ρ mMed = fun mPart ↦
      mPart * deriv (mieXi n) ((ρ : ℂ) * mMed) * mieXi n ((ρ : ℂ) * mPart) -
        mMed * mieXi n ((ρ : ℂ) * mMed) * deriv (mieXi n) ((ρ : ℂ) * mPart) := by rfl

@[simp, grind =]
theorem mieNumA_apply (n : ℕ) (ρ : ℝ) (mMed mPart : ℂ) :
    mieNumA n ρ mMed mPart =
      mPart * deriv (mieXi n) ((ρ : ℂ) * mMed) * mieXi n ((ρ : ℂ) * mPart) -
        mMed * mieXi n ((ρ : ℂ) * mMed) * deriv (mieXi n) ((ρ : ℂ) * mPart) := by rfl

/-- Shared denominator `D_n` of the Mie coefficients `a_n` and `d_n`. -/
def mieDenomAD (n : ℕ) (ρ : ℝ) (mMed mPart : ℂ) : ℂ :=
  mPart * deriv (miePsi n) ((ρ : ℂ) * mMed) * mieXi n ((ρ : ℂ) * mPart) -
    mMed * miePsi n ((ρ : ℂ) * mMed) * deriv (mieXi n) ((ρ : ℂ) * mPart)

theorem mieDenomAD_def (n : ℕ) (ρ : ℝ) (mMed : ℂ) :
    mieDenomAD n ρ mMed = fun mPart ↦
      mPart * deriv (miePsi n) ((ρ : ℂ) * mMed) * mieXi n ((ρ : ℂ) * mPart) -
        mMed * miePsi n ((ρ : ℂ) * mMed) * deriv (mieXi n) ((ρ : ℂ) * mPart) := by rfl

@[simp, grind =]
theorem mieDenomAD_apply (n : ℕ) (ρ : ℝ) (mMed mPart : ℂ) :
    mieDenomAD n ρ mMed mPart =
      mPart * deriv (miePsi n) ((ρ : ℂ) * mMed) * mieXi n ((ρ : ℂ) * mPart) -
        mMed * miePsi n ((ρ : ℂ) * mMed) * deriv (mieXi n) ((ρ : ℂ) * mPart) := by rfl

/-- Shared denominator of the Mie coefficients `b_n` and `c_n`. -/
def mieDenomBC (n : ℕ) (ρ : ℝ) (mMed mPart : ℂ) : ℂ :=
  mPart * miePsi n ((ρ : ℂ) * mMed) * deriv (mieXi n) ((ρ : ℂ) * mPart) -
    mMed * deriv (miePsi n) ((ρ : ℂ) * mMed) * mieXi n ((ρ : ℂ) * mPart)

theorem mieDenomBC_def (n : ℕ) (ρ : ℝ) (mMed : ℂ) :
    mieDenomBC n ρ mMed = fun mPart ↦
      mPart * miePsi n ((ρ : ℂ) * mMed) * deriv (mieXi n) ((ρ : ℂ) * mPart) -
        mMed * deriv (miePsi n) ((ρ : ℂ) * mMed) * mieXi n ((ρ : ℂ) * mPart) := by rfl

@[simp, grind =]
theorem mieDenomBC_apply (n : ℕ) (ρ : ℝ) (mMed mPart : ℂ) :
    mieDenomBC n ρ mMed mPart =
      mPart * miePsi n ((ρ : ℂ) * mMed) * deriv (mieXi n) ((ρ : ℂ) * mPart) -
        mMed * deriv (miePsi n) ((ρ : ℂ) * mMed) * mieXi n ((ρ : ℂ) * mPart) := by rfl

/-- Scattered electric-mode Mie coefficient `a_n`. -/
def mieA (n : ℕ) (ρ : ℝ) (mMed mPart : ℂ) : ℂ :=
  mieNumA n ρ mMed mPart / mieDenomAD n ρ mMed mPart

theorem mieA_def (n : ℕ) (ρ : ℝ) (mMed : ℂ) :
    mieA n ρ mMed = fun mPart ↦ mieNumA n ρ mMed mPart / mieDenomAD n ρ mMed mPart := by rfl

@[simp, grind =]
theorem mieA_apply (n : ℕ) (ρ : ℝ) (mMed mPart : ℂ) :
    mieA n ρ mMed mPart = mieNumA n ρ mMed mPart / mieDenomAD n ρ mMed mPart := by rfl

/-- Scattered magnetic-mode Mie coefficient `b_n`. -/
def mieB (n : ℕ) (ρ : ℝ) (mMed mPart : ℂ) : ℂ :=
  (mPart * mieXi n ((ρ : ℂ) * mMed) * deriv (mieXi n) ((ρ : ℂ) * mPart) -
      mMed * deriv (mieXi n) ((ρ : ℂ) * mMed) * mieXi n ((ρ : ℂ) * mPart)) /
    mieDenomBC n ρ mMed mPart

theorem mieB_def (n : ℕ) (ρ : ℝ) (mMed : ℂ) :
    mieB n ρ mMed = fun mPart ↦
      (mPart * mieXi n ((ρ : ℂ) * mMed) * deriv (mieXi n) ((ρ : ℂ) * mPart) -
          mMed * deriv (mieXi n) ((ρ : ℂ) * mMed) * mieXi n ((ρ : ℂ) * mPart)) /
        mieDenomBC n ρ mMed mPart := by rfl

@[simp, grind =]
theorem mieB_apply (n : ℕ) (ρ : ℝ) (mMed mPart : ℂ) :
    mieB n ρ mMed mPart =
      (mPart * mieXi n ((ρ : ℂ) * mMed) * deriv (mieXi n) ((ρ : ℂ) * mPart) -
          mMed * deriv (mieXi n) ((ρ : ℂ) * mMed) * mieXi n ((ρ : ℂ) * mPart)) /
        mieDenomBC n ρ mMed mPart := by rfl

/-- Internal magnetic-mode Mie coefficient `c_n`. -/
def mieC (n : ℕ) (ρ : ℝ) (mMed mPart : ℂ) : ℂ :=
  (mPart * miePsi n ((ρ : ℂ) * mMed) * deriv (mieXi n) ((ρ : ℂ) * mMed) -
      mPart * deriv (miePsi n) ((ρ : ℂ) * mMed) * mieXi n ((ρ : ℂ) * mMed)) /
    mieDenomBC n ρ mMed mPart

theorem mieC_def (n : ℕ) (ρ : ℝ) (mMed : ℂ) :
    mieC n ρ mMed = fun mPart ↦
      (mPart * miePsi n ((ρ : ℂ) * mMed) * deriv (mieXi n) ((ρ : ℂ) * mMed) -
          mPart * deriv (miePsi n) ((ρ : ℂ) * mMed) * mieXi n ((ρ : ℂ) * mMed)) /
        mieDenomBC n ρ mMed mPart := by rfl

@[simp, grind =]
theorem mieC_apply (n : ℕ) (ρ : ℝ) (mMed mPart : ℂ) :
    mieC n ρ mMed mPart =
      (mPart * miePsi n ((ρ : ℂ) * mMed) * deriv (mieXi n) ((ρ : ℂ) * mMed) -
          mPart * deriv (miePsi n) ((ρ : ℂ) * mMed) * mieXi n ((ρ : ℂ) * mMed)) /
        mieDenomBC n ρ mMed mPart := by rfl

/-- Internal electric-mode Mie coefficient `d_n`. -/
def mieD (n : ℕ) (ρ : ℝ) (mMed mPart : ℂ) : ℂ :=
  (mPart * deriv (miePsi n) ((ρ : ℂ) * mMed) * mieXi n ((ρ : ℂ) * mMed) -
      mPart * miePsi n ((ρ : ℂ) * mMed) * deriv (mieXi n) ((ρ : ℂ) * mMed)) /
    mieDenomAD n ρ mMed mPart

theorem mieD_def (n : ℕ) (ρ : ℝ) (mMed : ℂ) :
    mieD n ρ mMed = fun mPart ↦
      (mPart * deriv (miePsi n) ((ρ : ℂ) * mMed) * mieXi n ((ρ : ℂ) * mMed) -
          mPart * miePsi n ((ρ : ℂ) * mMed) * deriv (mieXi n) ((ρ : ℂ) * mMed)) /
        mieDenomAD n ρ mMed mPart := by rfl

@[simp, grind =]
theorem mieD_apply (n : ℕ) (ρ : ℝ) (mMed mPart : ℂ) :
    mieD n ρ mMed mPart =
      (mPart * deriv (miePsi n) ((ρ : ℂ) * mMed) * mieXi n ((ρ : ℂ) * mMed) -
          mPart * miePsi n ((ρ : ℂ) * mMed) * deriv (mieXi n) ((ρ : ℂ) * mMed)) /
        mieDenomAD n ρ mMed mPart := by rfl

/-- Internal-field Mie series factor `A_n(ρ, m_med, m_part)`. -/
def mieAmpA (n : ℕ) (l ρ : ℝ) (mMed mPart : ℂ) : ℂ :=
  (l : ℂ) / (2 * Real.pi * mPart) *
    (((‖mieC n ρ mMed mPart‖ ^ 2 : ℝ) : ℂ) * mieXi n ((ρ : ℂ) * mPart) *
        star (deriv (mieXi n) ((ρ : ℂ) * mPart)) -
      ((‖mieD n ρ mMed mPart‖ ^ 2 : ℝ) : ℂ) * deriv (mieXi n) ((ρ : ℂ) * mPart) *
        star (mieXi n ((ρ : ℂ) * mPart)))

theorem mieAmpA_def (n : ℕ) (l ρ : ℝ) (mMed : ℂ) :
    mieAmpA n l ρ mMed = fun mPart ↦
      (l : ℂ) / (2 * Real.pi * mPart) *
        (((‖mieC n ρ mMed mPart‖ ^ 2 : ℝ) : ℂ) * mieXi n ((ρ : ℂ) * mPart) *
            star (deriv (mieXi n) ((ρ : ℂ) * mPart)) -
          ((‖mieD n ρ mMed mPart‖ ^ 2 : ℝ) : ℂ) * deriv (mieXi n) ((ρ : ℂ) * mPart) *
            star (mieXi n ((ρ : ℂ) * mPart))) := by rfl

@[simp, grind =]
theorem mieAmpA_apply (n : ℕ) (l ρ : ℝ) (mMed mPart : ℂ) :
    mieAmpA n l ρ mMed mPart =
      (l : ℂ) / (2 * Real.pi * mPart) *
        (((‖mieC n ρ mMed mPart‖ ^ 2 : ℝ) : ℂ) * mieXi n ((ρ : ℂ) * mPart) *
            star (deriv (mieXi n) ((ρ : ℂ) * mPart)) -
          ((‖mieD n ρ mMed mPart‖ ^ 2 : ℝ) : ℂ) * deriv (mieXi n) ((ρ : ℂ) * mPart) *
            star (mieXi n ((ρ : ℂ) * mPart))) := by rfl

/-- Scattered-field Mie series factor `B_n(ρ, m_med, m_part)`. -/
def mieAmpB (n : ℕ) (l ρ : ℝ) (mMed mPart : ℂ) : ℂ :=
  (l : ℂ) / (2 * Real.pi * mMed) *
    (((‖mieA n ρ mMed mPart‖ ^ 2 : ℝ) : ℂ) * deriv (miePsi n) ((ρ : ℂ) * mMed) *
        star (miePsi n ((ρ : ℂ) * mMed)) -
      ((‖mieB n ρ mMed mPart‖ ^ 2 : ℝ) : ℂ) * miePsi n ((ρ : ℂ) * mMed) *
        star (deriv (miePsi n) ((ρ : ℂ) * mMed)))

theorem mieAmpB_def (n : ℕ) (l ρ : ℝ) (mMed : ℂ) :
    mieAmpB n l ρ mMed = fun mPart ↦
      (l : ℂ) / (2 * Real.pi * mMed) *
        (((‖mieA n ρ mMed mPart‖ ^ 2 : ℝ) : ℂ) * deriv (miePsi n) ((ρ : ℂ) * mMed) *
            star (miePsi n ((ρ : ℂ) * mMed)) -
          ((‖mieB n ρ mMed mPart‖ ^ 2 : ℝ) : ℂ) * miePsi n ((ρ : ℂ) * mMed) *
            star (deriv (miePsi n) ((ρ : ℂ) * mMed))) := by rfl

@[simp, grind =]
theorem mieAmpB_apply (n : ℕ) (l ρ : ℝ) (mMed mPart : ℂ) :
    mieAmpB n l ρ mMed mPart =
      (l : ℂ) / (2 * Real.pi * mMed) *
        (((‖mieA n ρ mMed mPart‖ ^ 2 : ℝ) : ℂ) * deriv (miePsi n) ((ρ : ℂ) * mMed) *
            star (miePsi n ((ρ : ℂ) * mMed)) -
          ((‖mieB n ρ mMed mPart‖ ^ 2 : ℝ) : ℂ) * miePsi n ((ρ : ℂ) * mMed) *
            star (deriv (miePsi n) ((ρ : ℂ) * mMed))) := by rfl

/-- Average incident intensity `I(r, l)` of light of wavelength `l` on a spherical particle of
radius `r` in a medium of complex refractive index `mMed = n_med + i k_med`. -/
def incidentIntensity (c r l : ℝ) (mMed : ℂ) : ℝ :=
  if mMed.im = 0 then
    Real.pi * r ^ 2 * (mMed.re / (2 * c))
  else
    l ^ 2 / (8 * Real.pi * mMed.im ^ 2) * (mMed.re / (2 * c)) *
      (1 + (4 * Real.pi * mMed.im * (r / l) - 1) *
        Real.exp (4 * Real.pi * mMed.im * (r / l)))

theorem incidentIntensity_def (c r l : ℝ) :
    incidentIntensity c r l = fun mMed ↦
      if mMed.im = 0 then
        Real.pi * r ^ 2 * (mMed.re / (2 * c))
      else
        l ^ 2 / (8 * Real.pi * mMed.im ^ 2) * (mMed.re / (2 * c)) *
          (1 + (4 * Real.pi * mMed.im * (r / l) - 1) *
            Real.exp (4 * Real.pi * mMed.im * (r / l))) := by rfl

@[simp]
theorem incidentIntensity_of_im_eq_zero (c r l : ℝ) {mMed : ℂ} (h : mMed.im = 0) :
    incidentIntensity c r l mMed = Real.pi * r ^ 2 * (mMed.re / (2 * c)) := by
  simp [incidentIntensity, h]

theorem incidentIntensity_of_im_ne_zero (c r l : ℝ) {mMed : ℂ} (h : mMed.im ≠ 0) :
    incidentIntensity c r l mMed =
      l ^ 2 / (8 * Real.pi * mMed.im ^ 2) * (mMed.re / (2 * c)) *
        (1 + (4 * Real.pi * mMed.im * (r / l) - 1) *
          Real.exp (4 * Real.pi * mMed.im * (r / l))) := by
  simp [incidentIntensity, h]

/-- Single `n`-th multipole summand `q_n` of the Mie extinction efficiency `Q_ext`. -/
def mieModeTerm (n : ℕ) (c r l : ℝ) (mMed mPart : ℂ) : ℝ :=
  l / (2 * c * incidentIntensity c r l mMed) *
    ((2 * (n : ℝ) + 1) *
      (mieAmpA n l (sizeParameter r l) mMed mPart +
        mieAmpB n l (sizeParameter r l) mMed mPart).im)

theorem mieModeTerm_def (n : ℕ) (c r l : ℝ) (mMed : ℂ) :
    mieModeTerm n c r l mMed = fun mPart ↦
      l / (2 * c * incidentIntensity c r l mMed) *
        ((2 * (n : ℝ) + 1) *
          (mieAmpA n l (sizeParameter r l) mMed mPart +
            mieAmpB n l (sizeParameter r l) mMed mPart).im) := by rfl

@[simp, grind =]
theorem mieModeTerm_apply (n : ℕ) (c r l : ℝ) (mMed mPart : ℂ) :
    mieModeTerm n c r l mMed mPart =
      l / (2 * c * incidentIntensity c r l mMed) *
        ((2 * (n : ℝ) + 1) *
          (mieAmpA n l (sizeParameter r l) mMed mPart +
            mieAmpB n l (sizeParameter r l) mMed mPart).im) := by rfl

/-- Integer-truncated Mie extinction efficiency `∑_{n=1}^{nTr} q_n`. -/
def mieExtinctionTrunc (nTr : ℕ) (c r l : ℝ) (mMed mPart : ℂ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 nTr, mieModeTerm n c r l mMed mPart

theorem mieExtinctionTrunc_def (nTr : ℕ) (c r l : ℝ) (mMed : ℂ) :
    mieExtinctionTrunc nTr c r l mMed = fun mPart ↦
      ∑ n ∈ Finset.Icc 1 nTr, mieModeTerm n c r l mMed mPart := by rfl

@[simp, grind =]
theorem mieExtinctionTrunc_apply (nTr : ℕ) (c r l : ℝ) (mMed mPart : ℂ) :
    mieExtinctionTrunc nTr c r l mMed mPart =
      ∑ n ∈ Finset.Icc 1 nTr, mieModeTerm n c r l mMed mPart := by rfl

/-- Untruncated Mie extinction efficiency series `Q_ext = ∑_{n=1}^∞ q_n`. -/
def mieExtinction (c r l : ℝ) (mMed mPart : ℂ) : ℝ :=
  ∑' k : ℕ, mieModeTerm (k + 1) c r l mMed mPart

theorem mieExtinction_def (c r l : ℝ) (mMed : ℂ) :
    mieExtinction c r l mMed = fun mPart ↦
      ∑' k : ℕ, mieModeTerm (k + 1) c r l mMed mPart := by rfl

@[simp, grind =]
theorem mieExtinction_apply (c r l : ℝ) (mMed mPart : ℂ) :
    mieExtinction c r l mMed mPart = ∑' k : ℕ, mieModeTerm (k + 1) c r l mMed mPart := by rfl

/-- Maximal scaled size parameter `M = max(|ρ|, |ρ m_med|, |ρ m_part|)` in Wiscombe's rule. -/
def wiscombeMaxParam (r l : ℝ) (mMed mPart : ℂ) : ℝ :=
  max |sizeParameter r l|
    (max ‖(sizeParameter r l : ℂ) * mMed‖ ‖(sizeParameter r l : ℂ) * mPart‖)

theorem wiscombeMaxParam_def (r l : ℝ) (mMed : ℂ) :
    wiscombeMaxParam r l mMed = fun mPart ↦
      max |sizeParameter r l|
        (max ‖(sizeParameter r l : ℂ) * mMed‖ ‖(sizeParameter r l : ℂ) * mPart‖) := by rfl

@[simp, grind =]
theorem wiscombeMaxParam_apply (r l : ℝ) (mMed mPart : ℂ) :
    wiscombeMaxParam r l mMed mPart =
      max |sizeParameter r l|
        (max ‖(sizeParameter r l : ℂ) * mMed‖ ‖(sizeParameter r l : ℂ) * mPart‖) := by rfl

/-- Wiscombe's heuristic Mie truncation index `⌈|M + 4.05 M^(1/3) + 2|⌉`. -/
def wiscombeTruncationIndex (r l : ℝ) (mMed mPart : ℂ) : ℕ :=
  ⌈|wiscombeMaxParam r l mMed mPart +
      (405 / 100 : ℝ) * (wiscombeMaxParam r l mMed mPart) ^ (1 / 3 : ℝ) + 2|⌉₊

theorem wiscombeTruncationIndex_def (r l : ℝ) (mMed : ℂ) :
    wiscombeTruncationIndex r l mMed = fun mPart ↦
      ⌈|wiscombeMaxParam r l mMed mPart +
          (405 / 100 : ℝ) * (wiscombeMaxParam r l mMed mPart) ^ (1 / 3 : ℝ) + 2|⌉₊ := by rfl

@[simp, grind =]
theorem wiscombeTruncationIndex_apply (r l : ℝ) (mMed mPart : ℂ) :
    wiscombeTruncationIndex r l mMed mPart =
      ⌈|wiscombeMaxParam r l mMed mPart +
          (405 / 100 : ℝ) * (wiscombeMaxParam r l mMed mPart) ^ (1 / 3 : ℝ) + 2|⌉₊ := by rfl

/-! ### 2. Continuous-Truncation Nonlinear Regression & Bayesian MAP Models -/

/-- Unscaled diagonal covariance matrix `Σ = diag(σ_1^2, ..., σ_N^2)`. -/
def covMatrix {N : ℕ} (σ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i ↦ (σ i) ^ 2

theorem covMatrix_def {N : ℕ} (σ : Fin N → ℝ) :
    covMatrix σ = Matrix.diagonal fun i ↦ (σ i) ^ 2 := by rfl

@[simp, grind =]
theorem covMatrix_apply_same {N : ℕ} (σ : Fin N → ℝ) (i : Fin N) :
    covMatrix σ i i = (σ i) ^ 2 := by
  simp [covMatrix]

/-- Noise-scaled diagonal covariance matrix `Σ_σ = δ^2 Σ = δ^2 diag(σ_1^2, ..., σ_N^2)`. -/
def scaledCovMatrix {N : ℕ} (δ : ℝ) (σ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (δ ^ 2) • covMatrix σ

theorem scaledCovMatrix_def {N : ℕ} (δ : ℝ) (σ : Fin N → ℝ) :
    scaledCovMatrix δ σ = (δ ^ 2) • covMatrix σ := by rfl

@[simp, grind =]
theorem scaledCovMatrix_apply_same {N : ℕ} (δ : ℝ) (σ : Fin N → ℝ) (i : Fin N) :
    scaledCovMatrix δ σ i i = δ ^ 2 * (σ i) ^ 2 := by
  simp [scaledCovMatrix, covMatrix]

/-- Continuous linear operator `Σ^(-1/2)` acting on `EuclideanSpace ℝ (Fin N)` via diagonal
entries `σ_i⁻¹`. -/
def covInvSqrt {N : ℕ} (σ : Fin N → ℝ) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  (Matrix.toEuclideanLin (Matrix.diagonal fun i ↦ (σ i)⁻¹)).toContinuousLinearMap

theorem covInvSqrt_def {N : ℕ} (σ : Fin N → ℝ) :
    covInvSqrt σ =
      (Matrix.toEuclideanLin (Matrix.diagonal fun i ↦ (σ i)⁻¹)).toContinuousLinearMap := by rfl

@[simp, grind =]
theorem covInvSqrt_apply_ofLp {N : ℕ} (σ : Fin N → ℝ)
    (v : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    (covInvSqrt σ v).ofLp i = (σ i)⁻¹ * v.ofLp i := by
  simp [covInvSqrt, Matrix.toEuclideanLin, Matrix.mulVec_diagonal]

/-- Continuous-truncation series forward model
`f_t(x) = ∑_{n=1}^{⌊t⌋} a_n(x) + (t - ⌊t⌋) a_{⌊t⌋ + 1}(x)` for `t ≥ 0`. -/
def truncModel {D N : ℕ}
    (a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin N) :=
  ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, a n x + (t - (⌊t⌋₊ : ℝ)) • a (⌊t⌋₊ + 1) x

theorem truncModel_def {D N : ℕ}
    (a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    truncModel a t = fun x ↦
      ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, a n x + (t - (⌊t⌋₊ : ℝ)) • a (⌊t⌋₊ + 1) x := by rfl

@[simp, grind =]
theorem truncModel_apply {D N : ℕ}
    (a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    truncModel a t x =
      ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, a n x + (t - (⌊t⌋₊ : ℝ)) • a (⌊t⌋₊ + 1) x := by rfl

/-- Untruncated infinite-series forward model `f(x) = ∑_{n=1}^∞ a_n(x)`. -/
def fullModel {D N : ℕ}
    (a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin N) :=
  ∑' k : ℕ, a (k + 1) x

theorem fullModel_def {D N : ℕ}
    (a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N)) :
    fullModel a = fun x ↦ ∑' k : ℕ, a (k + 1) x := by rfl

@[simp, grind =]
theorem fullModel_apply {D N : ℕ}
    (a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin D)) :
    fullModel a x = ∑' k : ℕ, a (k + 1) x := by rfl

/-- Series truncation remainder `g_t(x) = f(x) - f_t(x)`. -/
def remModel {D N : ℕ}
    (a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin N) :=
  fullModel a x - truncModel a t x

theorem remModel_def {D N : ℕ}
    (a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    remModel a t = fun x ↦ fullModel a x - truncModel a t x := by rfl

@[simp, grind =]
theorem remModel_apply {D N : ℕ}
    (a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    remModel a t x = fullModel a x - truncModel a t x := by rfl

/-- Continuous-truncation weighted nonlinear regression objective
`F_{t, δ}(x) = ‖Σ^(-1/2) (f_t(x) - f(x_true) - δVec)‖_2^2`. -/
def regObj {D N : ℕ} (σ : Fin N → ℝ)
    (a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (xTrue : EuclideanSpace ℝ (Fin D)) (t : ℝ) (δVec : EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ‖covInvSqrt σ (truncModel a t x - fullModel a xTrue - δVec)‖ ^ 2

theorem regObj_def {D N : ℕ} (σ : Fin N → ℝ)
    (a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (xTrue : EuclideanSpace ℝ (Fin D)) (t : ℝ) (δVec : EuclideanSpace ℝ (Fin N)) :
    regObj σ a xTrue t δVec = fun x ↦
      ‖covInvSqrt σ (truncModel a t x - fullModel a xTrue - δVec)‖ ^ 2 := by rfl

@[simp, grind =]
theorem regObj_apply {D N : ℕ} (σ : Fin N → ℝ)
    (a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (xTrue : EuclideanSpace ℝ (Fin D)) (t : ℝ) (δVec : EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin D)) :
    regObj σ a xTrue t δVec x =
      ‖covInvSqrt σ (truncModel a t x - fullModel a xTrue - δVec)‖ ^ 2 := by rfl

/-- Noise-free untruncated weighted nonlinear regression objective
`F_{∞, 0}(x) = ‖Σ^(-1/2) (f(x) - f(x_true))‖_2^2`. -/
def untruncObj {D N : ℕ} (σ : Fin N → ℝ)
    (a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (xTrue : EuclideanSpace ℝ (Fin D)) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ‖covInvSqrt σ (fullModel a x - fullModel a xTrue)‖ ^ 2

theorem untruncObj_def {D N : ℕ} (σ : Fin N → ℝ)
    (a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (xTrue : EuclideanSpace ℝ (Fin D)) :
    untruncObj σ a xTrue = fun x ↦
      ‖covInvSqrt σ (fullModel a x - fullModel a xTrue)‖ ^ 2 := by rfl

@[simp, grind =]
theorem untruncObj_apply {D N : ℕ} (σ : Fin N → ℝ)
    (a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (xTrue : EuclideanSpace ℝ (Fin D)) (x : EuclideanSpace ℝ (Fin D)) :
    untruncObj σ a xTrue x =
      ‖covInvSqrt σ (fullModel a x - fullModel a xTrue)‖ ^ 2 := by rfl

/-- Objective perturbation `H_{t, δ}(x) = F_{t, δ}(x) - F_{∞, 0}(x)`. -/
def pertObj {D N : ℕ} (σ : Fin N → ℝ)
    (a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (xTrue : EuclideanSpace ℝ (Fin D)) (t : ℝ) (δVec : EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  regObj σ a xTrue t δVec x - untruncObj σ a xTrue x

theorem pertObj_def {D N : ℕ} (σ : Fin N → ℝ)
    (a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (xTrue : EuclideanSpace ℝ (Fin D)) (t : ℝ) (δVec : EuclideanSpace ℝ (Fin N)) :
    pertObj σ a xTrue t δVec = fun x ↦
      regObj σ a xTrue t δVec x - untruncObj σ a xTrue x := by rfl

@[simp, grind =]
theorem pertObj_apply {D N : ℕ} (σ : Fin N → ℝ)
    (a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (xTrue : EuclideanSpace ℝ (Fin D)) (t : ℝ) (δVec : EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin D)) :
    pertObj σ a xTrue t δVec x = regObj σ a xTrue t δVec x - untruncObj σ a xTrue x := by rfl

/-- Gaussian observation likelihood density
`p_observed(e | x) = (2π)^(-N/2) |det Σ_σ|^(-1/2) exp(-(1/2) ‖Σ_σ^(-1/2) (f_t(x) - e)‖_2^2)`. -/
def obsDensity {D N : ℕ} (δ : ℝ) (σ : Fin N → ℝ)
    (fModel : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (eVec : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  (2 * Real.pi) ^ (-(N : ℝ) / 2) *
    |(scaledCovMatrix δ σ).det| ^ (-(1 / 2 : ℝ)) *
    Real.exp (-(1 / 2 : ℝ) * (δ⁻¹ ^ 2) * ‖covInvSqrt σ (fModel x - eVec)‖ ^ 2)

theorem obsDensity_def {D N : ℕ} (δ : ℝ) (σ : Fin N → ℝ)
    (fModel : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (eVec : EuclideanSpace ℝ (Fin N)) :
    obsDensity δ σ fModel eVec = fun x ↦
      (2 * Real.pi) ^ (-(N : ℝ) / 2) *
        |(scaledCovMatrix δ σ).det| ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(1 / 2 : ℝ) * (δ⁻¹ ^ 2) * ‖covInvSqrt σ (fModel x - eVec)‖ ^ 2) := by rfl

@[simp, grind =]
theorem obsDensity_apply {D N : ℕ} (δ : ℝ) (σ : Fin N → ℝ)
    (fModel : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (eVec : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin D)) :
    obsDensity δ σ fModel eVec x =
      (2 * Real.pi) ^ (-(N : ℝ) / 2) *
        |(scaledCovMatrix δ σ).det| ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(1 / 2 : ℝ) * (δ⁻¹ ^ 2) * ‖covInvSqrt σ (fModel x - eVec)‖ ^ 2) := by rfl

/-- Uniform prior probability density `p_prior(x) = (vol Ω)⁻¹ I_Ω(x)` on a feasible region `Ω`. -/
def priorDensity {D : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin D)))
    (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  Set.indicator Ω (fun _ ↦ (volume.real Ω)⁻¹) x

theorem priorDensity_def {D : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin D))) :
    priorDensity Ω = Set.indicator Ω (fun _ ↦ (volume.real Ω)⁻¹) := by rfl

@[simp, grind =]
theorem priorDensity_apply {D : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin D)))
    (x : EuclideanSpace ℝ (Fin D)) :
    priorDensity Ω x = Set.indicator Ω (fun _ ↦ (volume.real Ω)⁻¹) x := by rfl

/-- Unnormalized Bayesian posterior product `p_observed(e | x) * p_prior(x)`. -/
def postDensity {D N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin D))) (δ : ℝ) (σ : Fin N → ℝ)
    (fModel : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (eVec : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  obsDensity δ σ fModel eVec x * priorDensity Ω x

theorem postDensity_def {D N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin D))) (δ : ℝ) (σ : Fin N → ℝ)
    (fModel : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (eVec : EuclideanSpace ℝ (Fin N)) :
    postDensity Ω δ σ fModel eVec = fun x ↦
      obsDensity δ σ fModel eVec x * priorDensity Ω x := by rfl

@[simp, grind =]
theorem postDensity_apply {D N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin D))) (δ : ℝ) (σ : Fin N → ℝ)
    (fModel : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (eVec : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin D)) :
    postDensity Ω δ σ fModel eVec x =
      obsDensity δ σ fModel eVec x * priorDensity Ω x := by rfl

/-! ### 3. Reconstruction Grid, Tikhonov Regularization & Coupled Smoothness -/

/-- Identification of `(n_part, k_part) ∈ ℝ^2` (`EuclideanSpace ℝ (Fin 2)`) with the complex
refractive index `n_part + i k_part ∈ ℂ`. -/
def realPairToComplex (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (x.ofLp 0 : ℂ) + I * (x.ofLp 1 : ℂ)

theorem realPairToComplex_def :
    realPairToComplex = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (x.ofLp 0 : ℂ) + I * (x.ofLp 1 : ℂ) := by rfl

@[simp, grind =]
theorem realPairToComplex_apply (x : EuclideanSpace ℝ (Fin 2)) :
    realPairToComplex x = (x.ofLp 0 : ℂ) + I * (x.ofLp 1 : ℂ) := by rfl

/-- Multi-radius Mie coefficient map `n ↦ (π r_1^2 q_n(x, r_1, l), ..., π r_N^2 q_n(x, r_N, l))`
for continuous-truncation forward evaluation. -/
def mieRadiusModeVec {N : ℕ} (c l : ℝ) (mMed : ℂ) (rGrid : Fin N → ℝ)
    (n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i ↦
    Real.pi * (rGrid i) ^ 2 * mieModeTerm n c (rGrid i) l mMed (realPairToComplex x)

theorem mieRadiusModeVec_def {N : ℕ} (c l : ℝ) (mMed : ℂ) (rGrid : Fin N → ℝ) (n : ℕ) :
    mieRadiusModeVec c l mMed rGrid n = fun x ↦
      WithLp.toLp 2 fun i ↦
        Real.pi * (rGrid i) ^ 2 * mieModeTerm n c (rGrid i) l mMed (realPairToComplex x) := by rfl

@[simp, grind =]
theorem mieRadiusModeVec_apply_ofLp {N : ℕ} (c l : ℝ) (mMed : ℂ) (rGrid : Fin N → ℝ)
    (n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin N) :
    (mieRadiusModeVec c l mMed rGrid n x).ofLp i =
      Real.pi * (rGrid i) ^ 2 * mieModeTerm n c (rGrid i) l mMed (realPairToComplex x) := by rfl

/-- Continuous-truncation Mie extinction vector `q_{nTr}(x)` across radii `r_1, ..., r_N`. -/
def mieForwardVec {N : ℕ} (c l : ℝ) (mMed : ℂ) (rGrid : Fin N → ℝ)
    (nTr : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin N) :=
  truncModel (mieRadiusModeVec c l mMed rGrid) nTr x

theorem mieForwardVec_def {N : ℕ} (c l : ℝ) (mMed : ℂ) (rGrid : Fin N → ℝ) (nTr : ℝ) :
    mieForwardVec c l mMed rGrid nTr =
      truncModel (mieRadiusModeVec c l mMed rGrid) nTr := by rfl

@[simp, grind =]
theorem mieForwardVec_apply {N : ℕ} (c l : ℝ) (mMed : ℂ) (rGrid : Fin N → ℝ)
    (nTr : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    mieForwardVec c l mMed rGrid nTr x =
      truncModel (mieRadiusModeVec c l mMed rGrid) nTr x := by rfl

/-- Rectangular refractive-index search region `[0, bReal] × [0, bImag]` in `ℝ^2`. -/
def searchRect (bReal bImag : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x.ofLp 0 ∈ Set.Icc 0 bReal ∧ x.ofLp 1 ∈ Set.Icc 0 bImag}

theorem searchRect_def (bReal bImag : ℝ) :
    searchRect bReal bImag =
      {x | x.ofLp 0 ∈ Set.Icc 0 bReal ∧ x.ofLp 1 ∈ Set.Icc 0 bImag} := by rfl

@[simp, grind =]
theorem mem_searchRect_iff (bReal bImag : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ searchRect bReal bImag ↔
      x.ofLp 0 ∈ Set.Icc 0 bReal ∧ x.ofLp 1 ∈ Set.Icc 0 bImag := by rfl

/-- Uniform Cartesian grid point `(c_i, d_j)` on `[0, bReal] × [0, bImag]` (`0`-indexed for
`i < nReal`, `j < nImag`). -/
def searchGridPoint (bReal bImag : ℝ) (nReal nImag i j : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![i * (bReal / (nReal - 1 : ℕ)), j * (bImag / (nImag - 1 : ℕ))]

theorem searchGridPoint_def (bReal bImag : ℝ) (nReal nImag i j : ℕ) :
    searchGridPoint bReal bImag nReal nImag i j =
      WithLp.toLp 2 ![i * (bReal / (nReal - 1 : ℕ)), j * (bImag / (nImag - 1 : ℕ))] := by rfl

/-- Relative-distance deduplication predicate used in Algorithm 1 to accept a new candidate
minimizer `xNew` into an existing list `S`. -/
def acceptsNewCandidate {D : ℕ} (tol : ℝ) (S : List (EuclideanSpace ℝ (Fin D)))
    (xNew : EuclideanSpace ℝ (Fin D)) : Prop :=
  S = [] ∨ ∀ x ∈ S, tol ≤ ‖x - xNew‖ / ‖x‖

theorem acceptsNewCandidate_def {D : ℕ} (tol : ℝ) (S : List (EuclideanSpace ℝ (Fin D)))
    (xNew : EuclideanSpace ℝ (Fin D)) :
    acceptsNewCandidate tol S xNew = (S = [] ∨ ∀ x ∈ S, tol ≤ ‖x - xNew‖ / ‖x‖) := by rfl

@[simp, grind =]
theorem acceptsNewCandidate_iff {D : ℕ} (tol : ℝ) (S : List (EuclideanSpace ℝ (Fin D)))
    (xNew : EuclideanSpace ℝ (Fin D)) :
    acceptsNewCandidate tol S xNew ↔ (S = [] ∨ ∀ x ∈ S, tol ≤ ‖x - xNew‖ / ‖x‖) := by rfl

/-- Nonlinear Tikhonov objective
`‖Σ^(-1/2) (f_t(x) - f(x_true) - δVec)‖_2^2 + γ ‖x - xStar‖_2^2`. -/
def tikhonovObj {D N : ℕ} (σ : Fin N → ℝ)
    (a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (xTrue : EuclideanSpace ℝ (Fin D)) (t : ℝ) (δVec : EuclideanSpace ℝ (Fin N))
    (γ : ℝ) (xStar x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  regObj σ a xTrue t δVec x + γ * ‖x - xStar‖ ^ 2

theorem tikhonovObj_def {D N : ℕ} (σ : Fin N → ℝ)
    (a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (xTrue : EuclideanSpace ℝ (Fin D)) (t : ℝ) (δVec : EuclideanSpace ℝ (Fin N))
    (γ : ℝ) (xStar : EuclideanSpace ℝ (Fin D)) :
    tikhonovObj σ a xTrue t δVec γ xStar = fun x ↦
      regObj σ a xTrue t δVec x + γ * ‖x - xStar‖ ^ 2 := by rfl

@[simp, grind =]
theorem tikhonovObj_apply {D N : ℕ} (σ : Fin N → ℝ)
    (a : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (xTrue : EuclideanSpace ℝ (Fin D)) (t : ℝ) (δVec : EuclideanSpace ℝ (Fin N))
    (γ : ℝ) (xStar x : EuclideanSpace ℝ (Fin D)) :
    tikhonovObj σ a xTrue t δVec γ xStar x =
      regObj σ a xTrue t δVec x + γ * ‖x - xStar‖ ^ 2 := by rfl

/-- Scherzer–Engl–Kunisch damped normal matrix
`J_γ = γ I + Σ^(-1/2) Jac_{f_t}(x) Jac_{f_t}(x)^T Σ^(-1/2)`. -/
def sekMatrix {D N : ℕ} (σ : Fin N → ℝ) (jacMat : Matrix (Fin N) (Fin D) ℝ) (γ : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  let sInv := Matrix.diagonal fun i ↦ (σ i)⁻¹
  γ • (1 : Matrix (Fin N) (Fin N) ℝ) + sInv * jacMat * jacMatᵀ * sInv

theorem sekMatrix_def {D N : ℕ} (σ : Fin N → ℝ) (jacMat : Matrix (Fin N) (Fin D) ℝ) (γ : ℝ) :
    sekMatrix σ jacMat γ =
      γ • (1 : Matrix (Fin N) (Fin N) ℝ) +
        (Matrix.diagonal fun i ↦ (σ i)⁻¹) * jacMat * jacMatᵀ *
          (Matrix.diagonal fun i ↦ (σ i)⁻¹) := by rfl

/-- Squared Euclidean norm of a discrete second finite difference `‖u - 2 v + w‖_2^2`. -/
def secondDiffSq {D : ℕ} (u v w : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ‖u - (2 : ℝ) • v + w‖ ^ 2

theorem secondDiffSq_def {D : ℕ} (u v w : EuclideanSpace ℝ (Fin D)) :
    secondDiffSq u v w = ‖u - (2 : ℝ) • v + w‖ ^ 2 := by rfl

@[simp, grind =]
theorem secondDiffSq_apply {D : ℕ} (u v w : EuclideanSpace ℝ (Fin D)) :
    secondDiffSq u v w = ‖u - (2 : ℝ) • v + w‖ ^ 2 := by rfl

/-- Sum of squared second finite differences
`S(x^0, ..., x^(s-1)) = ∑_{i=1}^{s-2} ‖x^(i-1) - 2 x^i + x^(i+1)‖_2^2`
across `s` wavelengths in an optical window. -/
def coupledSmoothness {D s : ℕ} (x : Fin s → EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (s - 2),
    if h : i + 1 < s then
      secondDiffSq (x ⟨i - 1, by omega⟩) (x ⟨i, by omega⟩) (x ⟨i + 1, h⟩)
    else 0

theorem coupledSmoothness_def {D s : ℕ} (x : Fin s → EuclideanSpace ℝ (Fin D)) :
    coupledSmoothness x =
      ∑ i ∈ Finset.Icc 1 (s - 2),
        if h : i + 1 < s then
          secondDiffSq (x ⟨i - 1, by omega⟩) (x ⟨i, by omega⟩) (x ⟨i + 1, h⟩)
        else 0 := by rfl

/-- First-argmin helper picking the first element of a nonempty list `cands` minimizing `cost`
(with strict `<` update, matching lines 928 and 944 of Algorithm 2). -/
def firstArgmin {α : Type*} (cost : α → ℝ) : List α → Option α
  | [] => none
  | a :: as =>
    some
      (as.foldl
        (fun best cur ↦ if cost cur < best.2 then (cur, cost cur) else best)
        (a, cost a)).1

@[simp, grind =]
theorem firstArgmin_nil {α : Type*} (cost : α → ℝ) :
    firstArgmin cost ([] : List α) = none := by rfl

theorem firstArgmin_cons {α : Type*} (cost : α → ℝ) (a : α) (as : List α) :
    firstArgmin cost (a :: as) =
      some
        (as.foldl
          (fun best cur ↦ if cost cur < best.2 then (cur, cost cur) else best)
          (a, cost a)).1 := by rfl

/-- Leftward greedy step extending `(xMid, xRight)` to the candidate in `cands` minimizing
`secondDiffSq x xMid xRight`. -/
def greedyChooseLeft {D : ℕ} (cands : List (EuclideanSpace ℝ (Fin D)))
    (xMid xRight : EuclideanSpace ℝ (Fin D)) : Option (EuclideanSpace ℝ (Fin D)) :=
  firstArgmin (fun x ↦ secondDiffSq x xMid xRight) cands

theorem greedyChooseLeft_def {D : ℕ} (cands : List (EuclideanSpace ℝ (Fin D)))
    (xMid xRight : EuclideanSpace ℝ (Fin D)) :
    greedyChooseLeft cands xMid xRight =
      firstArgmin (fun x ↦ secondDiffSq x xMid xRight) cands := by rfl

/-- Rightward greedy step extending `(xLeft, xMid)` to the candidate in `cands` minimizing
`secondDiffSq xLeft xMid x`. -/
def greedyChooseRight {D : ℕ} (cands : List (EuclideanSpace ℝ (Fin D)))
    (xLeft xMid : EuclideanSpace ℝ (Fin D)) : Option (EuclideanSpace ℝ (Fin D)) :=
  firstArgmin (fun x ↦ secondDiffSq xLeft xMid x) cands

theorem greedyChooseRight_def {D : ℕ} (cands : List (EuclideanSpace ℝ (Fin D)))
    (xLeft xMid : EuclideanSpace ℝ (Fin D)) :
    greedyChooseRight cands xLeft xMid =
      firstArgmin (fun x ↦ secondDiffSq xLeft xMid x) cands := by rfl

/-- Recursive leftward greedy fill of positions `m - 1, m - 2, ..., 0` starting from adjacent pair
`(xMid, xRight)` at `(m, m + 1)`, returning `(filledValues, accumulatedLeftCost)`. -/
def greedyFillLeft {D s : ℕ}
    (cands : Fin s → List (EuclideanSpace ℝ (Fin D))) :
    ∀ (m : ℕ) (_hm : m < s),
      EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) →
        (ℕ → EuclideanSpace ℝ (Fin D)) × ℝ
  | 0, _, _, _ => (fun _ ↦ 0, 0)
  | m + 1, hm, xMid, xRight =>
    let idx : Fin s := ⟨m, by omega⟩
    let chosen := (greedyChooseLeft (cands idx) xMid xRight).getD 0
    let dMin := secondDiffSq chosen xMid xRight
    let (rest, restCost) := greedyFillLeft cands m (by omega) chosen xMid
    (Function.update rest m chosen, dMin + restCost)

/-- Recursive rightward greedy fill of `n` positions starting at index `k` from adjacent pair
`(xLeft, xMid)`, returning `(filledValues, accumulatedRightCost)`. -/
def greedyFillRight {D s : ℕ}
    (cands : Fin s → List (EuclideanSpace ℝ (Fin D))) :
    ∀ (n k : ℕ) (_hk : k + n ≤ s),
      EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) →
        (ℕ → EuclideanSpace ℝ (Fin D)) × ℝ
  | 0, _, _, _, _ => (fun _ ↦ 0, 0)
  | n + 1, k, hk, xLeft, xMid =>
    let idx : Fin s := ⟨k, by omega⟩
    let chosen := (greedyChooseRight (cands idx) xLeft xMid).getD 0
    let dMin := secondDiffSq xLeft xMid chosen
    let (rest, restCost) := greedyFillRight cands n (k + 1) (by omega) xMid chosen
    (Function.update rest k chosen, dMin + restCost)

/-- Candidate combination and accumulated score `(Comb, S_cur)` built by Algorithm 2 from seed
position `z` (`1 ≤ z` and `z + 1 < s`) and seed triple `(xLeft, xMid, xRight)`. -/
def greedySeedCandidate {D s : ℕ}
    (cands : Fin s → List (EuclideanSpace ℝ (Fin D)))
    (z : ℕ) (hz1 : 1 ≤ z) (hz2 : z + 1 < s)
    (xLeft xMid xRight : EuclideanSpace ℝ (Fin D)) :
    (Fin s → EuclideanSpace ℝ (Fin D)) × ℝ :=
  let (leftMap, leftCost) := greedyFillLeft cands (z - 1) (by omega) xLeft xMid
  let (rightMap, rightCost) :=
    greedyFillRight cands (s - (z + 2)) (z + 2) (by omega) xMid xRight
  let initCost := secondDiffSq xLeft xMid xRight
  let comb : Fin s → EuclideanSpace ℝ (Fin D) := fun i ↦
    if i.1 < z - 1 then leftMap i.1
    else if i.1 = z - 1 then xLeft
    else if i.1 = z then xMid
    else if i.1 = z + 1 then xRight
    else rightMap i.1
  (comb, initCost + leftCost + rightCost)

theorem greedySeedCandidate_def {D s : ℕ}
    (cands : Fin s → List (EuclideanSpace ℝ (Fin D)))
    (z : ℕ) (hz1 : 1 ≤ z) (hz2 : z + 1 < s)
    (xLeft xMid xRight : EuclideanSpace ℝ (Fin D)) :
    greedySeedCandidate cands z hz1 hz2 xLeft xMid xRight =
      let (leftMap, leftCost) := greedyFillLeft cands (z - 1) (by omega) xLeft xMid
      let (rightMap, rightCost) :=
        greedyFillRight cands (s - (z + 2)) (z + 2) (by omega) xMid xRight
      let initCost := secondDiffSq xLeft xMid xRight
      (fun i ↦
        if i.1 < z - 1 then leftMap i.1
        else if i.1 = z - 1 then xLeft
        else if i.1 = z then xMid
        else if i.1 = z + 1 then xRight
        else rightMap i.1,
        initCost + leftCost + rightCost) := by rfl

/-- All greedy candidate combinations enumerated over middle indices `1 ≤ z ≤ s - 2` and triples in
`cands (z - 1) × cands z × cands (z + 1)`, together with Algorithm 2's selection `greedySmoothest`
minimizing `S_cur`. -/
def greedyAllSeedPairs {D s : ℕ}
    (cands : Fin s → List (EuclideanSpace ℝ (Fin D))) :
    List ((Fin s → EuclideanSpace ℝ (Fin D)) × ℝ) :=
  ((List.range s).attach.flatMap fun ⟨z, hz⟩ ↦
    if h1 : 1 ≤ z then
      if h2 : z + 1 < s then
        (cands ⟨z - 1, by omega⟩).flatMap fun x1 ↦
          (cands ⟨z, by omega⟩).flatMap fun x2 ↦
            (cands ⟨z + 1, h2⟩).map fun x3 ↦
              greedySeedCandidate cands z h1 h2 x1 x2 x3
      else []
    else [])

/-- Output combination `SmoothestCombination` of Algorithm 2 (`\label{greedy_algorithm}`). -/
def greedySmoothest {D s : ℕ}
    (cands : Fin s → List (EuclideanSpace ℝ (Fin D))) :
    Option (Fin s → EuclideanSpace ℝ (Fin D)) :=
  (firstArgmin Prod.snd (greedyAllSeedPairs cands)).map Prod.fst

theorem greedySmoothest_def {D s : ℕ}
    (cands : Fin s → List (EuclideanSpace ℝ (Fin D))) :
    greedySmoothest cands =
      (firstArgmin Prod.snd (greedyAllSeedPairs cands)).map Prod.fst := by rfl

/-- Coupled Phillips–Twomey–Tikhonov penalty functional
`S_ρ(x^1, ..., x^s) = S(x^1, ..., x^s) + ρ ∑_{i=1}^s ‖x^i‖_2^2`. -/
def twomeyPenalty {D s : ℕ} (ρ : ℝ) (x : Fin s → EuclideanSpace ℝ (Fin D)) : ℝ :=
  coupledSmoothness x + ρ * ∑ i : Fin s, ‖x i‖ ^ 2

theorem twomeyPenalty_def {D s : ℕ} (ρ : ℝ) :
    twomeyPenalty ρ = fun x : Fin s → EuclideanSpace ℝ (Fin D) ↦
      coupledSmoothness x + ρ * ∑ i : Fin s, ‖x i‖ ^ 2 := by rfl

@[simp, grind =]
theorem twomeyPenalty_apply {D s : ℕ} (ρ : ℝ) (x : Fin s → EuclideanSpace ℝ (Fin D)) :
    twomeyPenalty ρ x = coupledSmoothness x + ρ * ∑ i : Fin s, ‖x i‖ ^ 2 := by rfl

/-- Uncoupled joint posterior density `∏_{j=1}^s p(x^j | e^j)` across `s` wavelengths. -/
def uncoupledJointPostDensity {D N s : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin D)))
    (δ : Fin s → ℝ) (σ : Fin s → Fin N → ℝ)
    (fModel : Fin s → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (eVec : Fin s → EuclideanSpace ℝ (Fin N))
    (x : Fin s → EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∏ j : Fin s, postDensity Ω (δ j) (σ j) (fModel j) (eVec j) (x j)

theorem uncoupledJointPostDensity_def {D N s : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin D)))
    (δ : Fin s → ℝ) (σ : Fin s → Fin N → ℝ)
    (fModel : Fin s → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (eVec : Fin s → EuclideanSpace ℝ (Fin N)) :
    uncoupledJointPostDensity Ω δ σ fModel eVec = fun x ↦
      ∏ j : Fin s, postDensity Ω (δ j) (σ j) (fModel j) (eVec j) (x j) := by rfl

@[simp, grind =]
theorem uncoupledJointPostDensity_apply {D N s : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin D)))
    (δ : Fin s → ℝ) (σ : Fin s → Fin N → ℝ)
    (fModel : Fin s → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (eVec : Fin s → EuclideanSpace ℝ (Fin N))
    (x : Fin s → EuclideanSpace ℝ (Fin D)) :
    uncoupledJointPostDensity Ω δ σ fModel eVec x =
      ∏ j : Fin s, postDensity Ω (δ j) (σ j) (fModel j) (eVec j) (x j) := by rfl

/-- Coupled Phillips–Twomey–Tikhonov unnormalized posterior kernel
`exp(-(1/2) ∑_j ‖Σ_j^(-1/2)(f_t^j(x^j) - e^j)‖_2^2 - (1/2) γ S_ρ(x)) ∏_j I_Ω(x^j)`. -/
def twomeyJointPostKernel {D N s : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin D)))
    (σ : Fin s → Fin N → ℝ)
    (fModel : Fin s → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (eVec : Fin s → EuclideanSpace ℝ (Fin N))
    (γ ρ : ℝ) (x : Fin s → EuclideanSpace ℝ (Fin D)) : ℝ :=
  Real.exp
      (-(1 / 2 : ℝ) * ∑ j : Fin s, ‖covInvSqrt (σ j) (fModel j (x j) - eVec j)‖ ^ 2 -
        (1 / 2 : ℝ) * γ * twomeyPenalty ρ x) *
    ∏ j : Fin s, Set.indicator Ω (fun _ ↦ (1 : ℝ)) (x j)

theorem twomeyJointPostKernel_def {D N s : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin D)))
    (σ : Fin s → Fin N → ℝ)
    (fModel : Fin s → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (eVec : Fin s → EuclideanSpace ℝ (Fin N)) (γ ρ : ℝ) :
    twomeyJointPostKernel Ω σ fModel eVec γ ρ = fun x ↦
      Real.exp
          (-(1 / 2 : ℝ) * ∑ j : Fin s, ‖covInvSqrt (σ j) (fModel j (x j) - eVec j)‖ ^ 2 -
            (1 / 2 : ℝ) * γ * twomeyPenalty ρ x) *
        ∏ j : Fin s, Set.indicator Ω (fun _ ↦ (1 : ℝ)) (x j) := by rfl

@[simp, grind =]
theorem twomeyJointPostKernel_apply {D N s : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin D)))
    (σ : Fin s → Fin N → ℝ)
    (fModel : Fin s → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (eVec : Fin s → EuclideanSpace ℝ (Fin N)) (γ ρ : ℝ)
    (x : Fin s → EuclideanSpace ℝ (Fin D)) :
    twomeyJointPostKernel Ω σ fModel eVec γ ρ x =
      Real.exp
          (-(1 / 2 : ℝ) * ∑ j : Fin s, ‖covInvSqrt (σ j) (fModel j (x j) - eVec j)‖ ^ 2 -
            (1 / 2 : ℝ) * γ * twomeyPenalty ρ x) *
        ∏ j : Fin s, Set.indicator Ω (fun _ ↦ (1 : ℝ)) (x j) := by rfl

/-- Coupled Phillips–Twomey–Tikhonov regression objective
`∑_{j=1}^s ‖Σ_j^(-1/2)(f_t^j(x^j) - e^j)‖_2^2 + γ S_ρ(x)`. -/
def twomeyRegObj {D N s : ℕ} (σ : Fin s → Fin N → ℝ)
    (fModel : Fin s → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (eVec : Fin s → EuclideanSpace ℝ (Fin N))
    (γ ρ : ℝ) (x : Fin s → EuclideanSpace ℝ (Fin D)) : ℝ :=
  (∑ j : Fin s, ‖covInvSqrt (σ j) (fModel j (x j) - eVec j)‖ ^ 2) + γ * twomeyPenalty ρ x

theorem twomeyRegObj_def {D N s : ℕ} (σ : Fin s → Fin N → ℝ)
    (fModel : Fin s → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (eVec : Fin s → EuclideanSpace ℝ (Fin N)) (γ ρ : ℝ) :
    twomeyRegObj σ fModel eVec γ ρ = fun x ↦
      (∑ j : Fin s, ‖covInvSqrt (σ j) (fModel j (x j) - eVec j)‖ ^ 2) +
        γ * twomeyPenalty ρ x := by rfl

@[simp, grind =]
theorem twomeyRegObj_apply {D N s : ℕ} (σ : Fin s → Fin N → ℝ)
    (fModel : Fin s → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin N))
    (eVec : Fin s → EuclideanSpace ℝ (Fin N))
    (γ ρ : ℝ) (x : Fin s → EuclideanSpace ℝ (Fin D)) :
    twomeyRegObj σ fModel eVec γ ρ x =
      (∑ j : Fin s, ‖covInvSqrt (σ j) (fModel j (x j) - eVec j)‖ ^ 2) +
        γ * twomeyPenalty ρ x := by rfl

/-- Dynamic discrepancy-principle target residual `R(δ)` from Section 9
(`ReconRefrac.tex:1032-1039`). -/
def dynamicMorozovResidual (s : ℕ) (τ τ₁ τ₂ θ r₀ : ℝ) : ℝ :=
  let rInit := max (2 * τ₁ * (s : ℝ)) (τ * r₀)
  if rInit / r₀ > θ then max (2 * τ₂ * (s : ℝ)) (θ * r₀) else rInit

theorem dynamicMorozovResidual_def (s : ℕ) (τ τ₁ τ₂ θ r₀ : ℝ) :
    dynamicMorozovResidual s τ τ₁ τ₂ θ r₀ =
      let rInit := max (2 * τ₁ * (s : ℝ)) (τ * r₀)
      if rInit / r₀ > θ then max (2 * τ₂ * (s : ℝ)) (θ * r₀) else rInit := by rfl

end Papers.arxiv_1612_05834
