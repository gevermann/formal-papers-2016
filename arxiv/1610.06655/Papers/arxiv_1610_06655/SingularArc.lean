module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ouassim Bara, Seddik Djouadi, Judy Day,
   Suzanne Lenhart, "Immune Therapeutic Strategies Using Optimal Controls with $L^1$ and $L^2$
   Type Objectives", arXiv:1610.06655, https://arxiv.org/abs/1610.06655. Original paper
   copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1610_06655.L1OptimalControl
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Singular Control Arc Analysis and Generalized Legendre–Clebsch Condition

Formalization of the higher-order switching-function differentiation and singular-arc optimality
analysis for the anti-inflammatory control `u_a` under the `L¹`-type objective functional.

## Main declarations

- `Papers.«arxiv-1610.06655».switchingPhi2Deriv1`: first total time derivative `φ̇₂(x, λ)` along
  the state-costate dynamics, agreeing with `l1AdjointRhs θ w x lam 3`.
- `Papers.«arxiv-1610.06655».singularThetaP`, `Papers.«arxiv-1610.06655».singularTheta1`,
  `Papers.«arxiv-1610.06655».singularThetaD`, `Papers.«arxiv-1610.06655».singularTheta2`:
  state partial derivatives `∂φ̇₂/∂P`, `∂φ̇₂/∂N`, `∂φ̇₂/∂D`, and `∂φ̇₂/∂C_a` in `φ̈₂`.
- `Papers.«arxiv-1610.06655».switchingPhi2Deriv2Drift`,
  `Papers.«arxiv-1610.06655».switchingPhi2Deriv2`: second total time derivative `φ̈₂(x, λ, u)`
  decomposed into control-independent drift plus `θ₁ u_p + θ₂ u_a`.
- `Papers.«arxiv-1610.06655».singularControlUa`: closed-form feedback formula for the singular
  anti-inflammatory control `u_a` when `θ₂ ≠ 0`.
- `Papers.«arxiv-1610.06655».hasDerivAt_switchingPhi2`,
  `Papers.«arxiv-1610.06655».hasDerivAt_switchingPhi2Deriv1`: exact first and second time
  derivatives of `φ₂` along trajectories of the state-costate system.
- `Papers.«arxiv-1610.06655».singularControlUa_eq_of_switchingPhi2Deriv2_eq_zero`,
  `Papers.«arxiv-1610.06655».legendreClebsch_iff_nonpos_theta2`,
  `Papers.«arxiv-1610.06655».singularArc_characterization`,
  `Papers.«arxiv-1610.06655».singularArc_of_optimalControl`: singular feedback formula, generalized
  Legendre–Clebsch condition, trajectory-level singular-arc characterization, and Theorem 1
  corollary.

## Source correspondence

Compiled source `baraOClenhart_041017_JD.tex` (`arXiv:1610.06655`):

- Section 4.1, **Theorem 1** (`(11)`–`(22)` / `\label{Eq:adj1}`–`\label{Eq:adj4}`,
  `\label{eq:switchfunc1}`, `\label{eq:switchfunc2}`, lines 389–462): `l1AdjointRhs`,
  `switchingFunction2` (imported from `L1Objective`).
- Section 4.1.1 (`\label{sec:L1dosing}`, `(23)`–`(27)` / `\label{eq:phi2}`, `\label{eq:pphi1}`,
  `\label{Eq:theta1}`, `\label{Eq:theta2}`, `\label{eq:LC}`, lines 480–516):
  `switchingPhi2Deriv1`, `singularThetaP`, `singularTheta1`, `singularThetaD`, `singularTheta2`,
  `switchingPhi2Deriv2Drift`, `switchingPhi2Deriv2`, `singularControlUa`,
  `hasDerivAt_switchingPhi2`, `hasDerivAt_switchingPhi2Deriv1`,
  `singularControlUa_eq_of_switchingPhi2Deriv2_eq_zero`, `legendreClebsch_iff_nonpos_theta2`,
  `singularArc_characterization`, `singularArc_of_optimalControl`.

## Formalization notes

In Section 4.1.1, equation `(23)` (line 484) omits `C_a` in the `λ₃` numerator; equation `(24)`
(lines 490–494) substitutes `-b₁` for `λ₂` and `+b₂` (flipped sign) for `λ₄` while omitting
`λ̇₃, λ̇₄` terms; equation `(25)` (lines 498–500) omits `C_a` in the `λ₃` terms and substitutes
`-b₁` and `+b₂`; and equation `(26)` (lines 505–507) writes `f` for `z` and `C_a` for `C_a²` in
the `λ₃` numerators. Here exact rational derivatives are used throughout; see `README.md`
(`## Formalization Notes`).
-/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_1610_06655

/-! ### First and second derivatives of the switching function `φ₂ = b₂ + λ₄` -/

/-- First rational denominator `Δ₁ = g + C_a²` in the rearranged immune system. -/
def reducedDelta1 (ρ : ReducedParams) (x : Fin 4 → ℝ) : ℝ :=
  ρ.g + x 3 ^ 2

@[simp, grind =]
lemma reducedDelta1_apply (ρ : ReducedParams) (x : Fin 4 → ℝ) :
    reducedDelta1 ρ x = ρ.g + x 3 ^ 2 := by rfl

/-- Second rational denominator `Δ₂ = n C_a² + k P + l N + m D + o`. -/
def reducedDelta2 (ρ : ReducedParams) (x : Fin 4 → ℝ) : ℝ :=
  ρ.n * x 3 ^ 2 + ρ.k * x 0 + ρ.l * x 1 + ρ.m * x 2 + ρ.o

@[simp, grind =]
lemma reducedDelta2_apply (ρ : ReducedParams) (x : Fin 4 → ℝ) :
    reducedDelta2 ρ x = ρ.n * x 3 ^ 2 + ρ.k * x 0 + ρ.l * x 1 + ρ.m * x 2 + ρ.o := by rfl

/-- Third rational denominator `Δ₃ = (s C_a² + r)⁶ + t N⁶`. -/
def reducedDelta3 (ρ : ReducedParams) (x : Fin 4 → ℝ) : ℝ :=
  (ρ.s * x 3 ^ 2 + ρ.r) ^ 6 + ρ.t * x 1 ^ 6

@[simp, grind =]
lemma reducedDelta3_apply (ρ : ReducedParams) (x : Fin 4 → ℝ) :
    reducedDelta3 ρ x = (ρ.s * x 3 ^ 2 + ρ.r) ^ 6 + ρ.t * x 1 ^ 6 := by rfl

/-- Fourth rational denominator `Δ₄ = g N + w D + C_a² + g`. -/
def reducedDelta4 (ρ : ReducedParams) (x : Fin 4 → ℝ) : ℝ :=
  ρ.g * x 1 + ρ.w * x 2 + x 3 ^ 2 + ρ.g

@[simp, grind =]
lemma reducedDelta4_apply (ρ : ReducedParams) (x : Fin 4 → ℝ) :
    reducedDelta4 ρ x = ρ.g * x 1 + ρ.w * x 2 + x 3 ^ 2 + ρ.g := by rfl

/-- First total time derivative `φ̇₂(x, λ) = λ̇₄(x, λ)` along the state-costate dynamics (`(23)`).
-/
def switchingPhi2Deriv1 (θ : ImmuneParams) (w : L1ObjectiveWeights)
    (x lam : Fin 4 → ℝ) : ℝ :=
  l1AdjointRhs θ w x lam 3

lemma switchingPhi2Deriv1_eq_l1AdjointRhs_three (θ : ImmuneParams) (w : L1ObjectiveWeights)
    (x lam : Fin 4 → ℝ) :
    switchingPhi2Deriv1 θ w x lam = l1AdjointRhs θ w x lam 3 := by rfl

lemma switchingPhi2Deriv1_apply (θ : ImmuneParams) (w : L1ObjectiveWeights)
    (x lam : Fin 4 → ℝ) :
    switchingPhi2Deriv1 θ w x lam =
      let ρ := θ.toReducedParams;
      -w.a₄ - 2 * lam 0 * (ρ.z * x 0 * x 1 * x 3 / reducedDelta1 ρ x ^ 2) +
        lam 1 * (2 * ρ.n * x 3 * (ρ.h * x 0 + ρ.i * x 1 + ρ.j * x 2) /
          reducedDelta2 ρ x ^ 2) +
        lam 2 * (12 * ρ.q * ρ.s * x 1 ^ 6 * (ρ.s * x 3 ^ 2 + ρ.r) ^ 5 * x 3 /
          reducedDelta3 ρ x ^ 2) -
        lam 3 * (-2 * (ρ.u * x 1 + ρ.v * x 2) * x 3 / reducedDelta4 ρ x ^ 2 - ρ.mu_c) :=
  l1AdjointRhs_three θ w x lam

/-- Partial derivative `θ_P = ∂φ̇₂ / ∂P`. -/
def singularThetaP (θ : ImmuneParams) (x lam : Fin 4 → ℝ) : ℝ :=
  let ρ := θ.toReducedParams;
  (-2) * lam 0 * (ρ.z * x 1 * x 3 / reducedDelta1 ρ x ^ 2) +
    lam 1 * (2 * ρ.n * ρ.h * x 3 / reducedDelta2 ρ x ^ 2 -
      4 * ρ.n * ρ.k * x 3 * (ρ.h * x 0 + ρ.i * x 1 + ρ.j * x 2) / reducedDelta2 ρ x ^ 3)

lemma singularThetaP_apply (θ : ImmuneParams) (x lam : Fin 4 → ℝ) :
    singularThetaP θ x lam =
      let ρ := θ.toReducedParams;
      (-2) * lam 0 * (ρ.z * x 1 * x 3 / reducedDelta1 ρ x ^ 2) +
        lam 1 * (2 * ρ.n * ρ.h * x 3 / reducedDelta2 ρ x ^ 2 -
          4 * ρ.n * ρ.k * x 3 * (ρ.h * x 0 + ρ.i * x 1 + ρ.j * x 2) /
            reducedDelta2 ρ x ^ 3) := by rfl

/-- Partial derivative `θ₁ = ∂φ̇₂ / ∂N`, multiplying `u_p` in `φ̈₂` (`(25)`). -/
def singularTheta1 (θ : ImmuneParams) (x lam : Fin 4 → ℝ) : ℝ :=
  let ρ := θ.toReducedParams;
  (-2) * lam 0 * (ρ.z * x 0 * x 3 / reducedDelta1 ρ x ^ 2) +
    lam 1 * (2 * ρ.n * ρ.i * x 3 / reducedDelta2 ρ x ^ 2 -
      4 * ρ.n * ρ.l * x 3 * (ρ.h * x 0 + ρ.i * x 1 + ρ.j * x 2) / reducedDelta2 ρ x ^ 3) +
    lam 2 * (72 * ρ.q * ρ.s * x 1 ^ 5 * (ρ.s * x 3 ^ 2 + ρ.r) ^ 5 * x 3 /
      reducedDelta3 ρ x ^ 2 -
      144 * ρ.q * ρ.s * ρ.t * x 1 ^ 11 * (ρ.s * x 3 ^ 2 + ρ.r) ^ 5 * x 3 /
        reducedDelta3 ρ x ^ 3) +
    lam 3 * (2 * ρ.u * x 3 / reducedDelta4 ρ x ^ 2 -
      4 * ρ.g * (ρ.u * x 1 + ρ.v * x 2) * x 3 / reducedDelta4 ρ x ^ 3)

lemma singularTheta1_apply (θ : ImmuneParams) (x lam : Fin 4 → ℝ) :
    singularTheta1 θ x lam =
      let ρ := θ.toReducedParams;
      (-2) * lam 0 * (ρ.z * x 0 * x 3 / reducedDelta1 ρ x ^ 2) +
        lam 1 * (2 * ρ.n * ρ.i * x 3 / reducedDelta2 ρ x ^ 2 -
          4 * ρ.n * ρ.l * x 3 * (ρ.h * x 0 + ρ.i * x 1 + ρ.j * x 2) /
            reducedDelta2 ρ x ^ 3) +
        lam 2 * (72 * ρ.q * ρ.s * x 1 ^ 5 * (ρ.s * x 3 ^ 2 + ρ.r) ^ 5 * x 3 /
          reducedDelta3 ρ x ^ 2 -
          144 * ρ.q * ρ.s * ρ.t * x 1 ^ 11 * (ρ.s * x 3 ^ 2 + ρ.r) ^ 5 * x 3 /
            reducedDelta3 ρ x ^ 3) +
        lam 3 * (2 * ρ.u * x 3 / reducedDelta4 ρ x ^ 2 -
          4 * ρ.g * (ρ.u * x 1 + ρ.v * x 2) * x 3 / reducedDelta4 ρ x ^ 3) := by rfl

/-- Partial derivative `θ_D = ∂φ̇₂ / ∂D`. -/
def singularThetaD (θ : ImmuneParams) (x lam : Fin 4 → ℝ) : ℝ :=
  let ρ := θ.toReducedParams;
  lam 1 * (2 * ρ.n * ρ.j * x 3 / reducedDelta2 ρ x ^ 2 -
      4 * ρ.n * ρ.m * x 3 * (ρ.h * x 0 + ρ.i * x 1 + ρ.j * x 2) / reducedDelta2 ρ x ^ 3) +
    lam 3 * (2 * ρ.v * x 3 / reducedDelta4 ρ x ^ 2 -
      4 * ρ.w * (ρ.u * x 1 + ρ.v * x 2) * x 3 / reducedDelta4 ρ x ^ 3)

lemma singularThetaD_apply (θ : ImmuneParams) (x lam : Fin 4 → ℝ) :
    singularThetaD θ x lam =
      let ρ := θ.toReducedParams;
      lam 1 * (2 * ρ.n * ρ.j * x 3 / reducedDelta2 ρ x ^ 2 -
          4 * ρ.n * ρ.m * x 3 * (ρ.h * x 0 + ρ.i * x 1 + ρ.j * x 2) /
            reducedDelta2 ρ x ^ 3) +
        lam 3 * (2 * ρ.v * x 3 / reducedDelta4 ρ x ^ 2 -
          4 * ρ.w * (ρ.u * x 1 + ρ.v * x 2) * x 3 / reducedDelta4 ρ x ^ 3) := by rfl

/-- Partial derivative `θ₂ = ∂φ̇₂ / ∂C_a`, multiplying `u_a` in `φ̈₂` and governing the
generalized Legendre–Clebsch condition `(-1) θ₂ ≥ 0` (`(26)`–`(27)`). -/
def singularTheta2 (θ : ImmuneParams) (x lam : Fin 4 → ℝ) : ℝ :=
  let ρ := θ.toReducedParams;
  8 * lam 0 * (ρ.z * x 0 * x 1 * x 3 ^ 2 / reducedDelta1 ρ x ^ 3) -
    2 * lam 0 * (ρ.z * x 0 * x 1 / reducedDelta1 ρ x ^ 2) -
    8 * lam 1 * ((ρ.h * x 0 + ρ.i * x 1 + ρ.j * x 2) * ρ.n ^ 2 * x 3 ^ 2 /
      reducedDelta2 ρ x ^ 3) +
    2 * lam 1 * ((ρ.h * x 0 + ρ.i * x 1 + ρ.j * x 2) * ρ.n / reducedDelta2 ρ x ^ 2) +
    120 * lam 2 * (ρ.q * ρ.s ^ 2 * x 1 ^ 6 * (ρ.s * x 3 ^ 2 + ρ.r) ^ 4 * x 3 ^ 2 /
      reducedDelta3 ρ x ^ 2) +
    12 * lam 2 * (ρ.q * ρ.s * x 1 ^ 6 * (ρ.s * x 3 ^ 2 + ρ.r) ^ 5 / reducedDelta3 ρ x ^ 2) -
    288 * lam 2 * (ρ.q * ρ.s ^ 2 * x 1 ^ 6 * (ρ.s * x 3 ^ 2 + ρ.r) ^ 10 * x 3 ^ 2 /
      reducedDelta3 ρ x ^ 3) -
    lam 3 * (-(2 * (ρ.u * x 1 + ρ.v * x 2)) / reducedDelta4 ρ x ^ 2 +
      8 * (ρ.u * x 1 + ρ.v * x 2) * x 3 ^ 2 / reducedDelta4 ρ x ^ 3)

lemma singularTheta2_apply (θ : ImmuneParams) (x lam : Fin 4 → ℝ) :
    singularTheta2 θ x lam =
      let ρ := θ.toReducedParams;
      8 * lam 0 * (ρ.z * x 0 * x 1 * x 3 ^ 2 / reducedDelta1 ρ x ^ 3) -
        2 * lam 0 * (ρ.z * x 0 * x 1 / reducedDelta1 ρ x ^ 2) -
        8 * lam 1 * ((ρ.h * x 0 + ρ.i * x 1 + ρ.j * x 2) * ρ.n ^ 2 * x 3 ^ 2 /
          reducedDelta2 ρ x ^ 3) +
        2 * lam 1 * ((ρ.h * x 0 + ρ.i * x 1 + ρ.j * x 2) * ρ.n / reducedDelta2 ρ x ^ 2) +
        120 * lam 2 * (ρ.q * ρ.s ^ 2 * x 1 ^ 6 * (ρ.s * x 3 ^ 2 + ρ.r) ^ 4 * x 3 ^ 2 /
          reducedDelta3 ρ x ^ 2) +
        12 * lam 2 * (ρ.q * ρ.s * x 1 ^ 6 * (ρ.s * x 3 ^ 2 + ρ.r) ^ 5 /
          reducedDelta3 ρ x ^ 2) -
        288 * lam 2 * (ρ.q * ρ.s ^ 2 * x 1 ^ 6 * (ρ.s * x 3 ^ 2 + ρ.r) ^ 10 * x 3 ^ 2 /
          reducedDelta3 ρ x ^ 3) -
        lam 3 * (-(2 * (ρ.u * x 1 + ρ.v * x 2)) / reducedDelta4 ρ x ^ 2 +
          8 * (ρ.u * x 1 + ρ.v * x 2) * x 3 ^ 2 / reducedDelta4 ρ x ^ 3) := by rfl

/-- Control-independent drift part of the second switching derivative `φ̈₂` (`(24)`). -/
def switchingPhi2Deriv2Drift (θ : ImmuneParams) (w : L1ObjectiveWeights)
    (x lam : Fin 4 → ℝ) : ℝ :=
  let ρ := θ.toReducedParams;
  let f := reducedImmuneDrift ρ x;
  let dlam := l1AdjointRhs θ w x lam;
  singularThetaP θ x lam * f 0 + singularTheta1 θ x lam * f 1 +
    singularThetaD θ x lam * f 2 + singularTheta2 θ x lam * f 3 +
    (switchingPhi2Deriv1 θ w x dlam + w.a₄)

lemma switchingPhi2Deriv2Drift_apply (θ : ImmuneParams) (w : L1ObjectiveWeights)
    (x lam : Fin 4 → ℝ) :
    switchingPhi2Deriv2Drift θ w x lam =
      let ρ := θ.toReducedParams;
      let f := reducedImmuneDrift ρ x;
      let dlam := l1AdjointRhs θ w x lam;
      singularThetaP θ x lam * f 0 + singularTheta1 θ x lam * f 1 +
        singularThetaD θ x lam * f 2 + singularTheta2 θ x lam * f 3 -
        2 * dlam 0 * (ρ.z * x 0 * x 1 * x 3 / reducedDelta1 ρ x ^ 2) +
        dlam 1 * (2 * ρ.n * x 3 * (ρ.h * x 0 + ρ.i * x 1 + ρ.j * x 2) /
          reducedDelta2 ρ x ^ 2) +
        dlam 2 * (12 * ρ.q * ρ.s * x 1 ^ 6 * (ρ.s * x 3 ^ 2 + ρ.r) ^ 5 * x 3 /
          reducedDelta3 ρ x ^ 2) -
        dlam 3 * (-2 * (ρ.u * x 1 + ρ.v * x 2) * x 3 / reducedDelta4 ρ x ^ 2 -
          ρ.mu_c) := by
  dsimp only [switchingPhi2Deriv2Drift]
  rw [switchingPhi2Deriv1_apply]
  dsimp only
  ring

/-- Second total time derivative `φ̈₂(x, λ, u) = drift(x, λ) + θ₁(x, λ) u_p + θ₂(x, λ) u_a`
along the controlled state-costate dynamics (`(24)`). -/
def switchingPhi2Deriv2 (θ : ImmuneParams) (w : L1ObjectiveWeights)
    (x lam : Fin 4 → ℝ) (u : Fin 2 → ℝ) : ℝ :=
  switchingPhi2Deriv2Drift θ w x lam +
    singularTheta1 θ x lam * u 0 + singularTheta2 θ x lam * u 1

lemma switchingPhi2Deriv2_apply (θ : ImmuneParams) (w : L1ObjectiveWeights)
    (x lam : Fin 4 → ℝ) (u : Fin 2 → ℝ) :
    switchingPhi2Deriv2 θ w x lam u =
      switchingPhi2Deriv2Drift θ w x lam +
        singularTheta1 θ x lam * u 0 + singularTheta2 θ x lam * u 1 := by rfl

/-- Singular feedback control `u_a` obtained by solving `φ̈₂(x, λ, (u_p, u_a)) = 0` when
`θ₂(x, λ) ≠ 0`. -/
def singularControlUa (θ : ImmuneParams) (w : L1ObjectiveWeights)
    (x lam : Fin 4 → ℝ) (u_p : ℝ) : ℝ :=
  -(switchingPhi2Deriv2Drift θ w x lam + singularTheta1 θ x lam * u_p) / singularTheta2 θ x lam

lemma singularControlUa_apply (θ : ImmuneParams) (w : L1ObjectiveWeights)
    (x lam : Fin 4 → ℝ) (u_p : ℝ) :
    singularControlUa θ w x lam u_p =
      -(switchingPhi2Deriv2Drift θ w x lam + singularTheta1 θ x lam * u_p) /
        singularTheta2 θ x lam := by rfl

/-! ### Factored rational derivatives and second derivative of `φ₂` -/

/-- First total time derivative of `φ₂(t) = b₂ + λ₄(t)` along a costate trajectory solving
`λ̇(t) = l1AdjointRhs θ w (x t) (lam t)` (`(23)`). -/
theorem hasDerivAt_switchingPhi2 (θ : ImmuneParams) (w : L1ObjectiveWeights)
    {x lam : ℝ → Fin 4 → ℝ} {t : ℝ}
    (hlam3 : HasDerivAt (fun s ↦ lam s 3) (l1AdjointRhs θ w (x t) (lam t) 3) t) :
    HasDerivAt (fun s ↦ switchingFunction2 w (lam s))
      (switchingPhi2Deriv1 θ w (x t) (lam t)) t := by
  convert hlam3.const_add w.b₂ using 1
  · ext s; rw [switchingFunction2_apply]
  · exact (switchingPhi2Deriv1_eq_l1AdjointRhs_three θ w (x t) (lam t)).symm

private lemma phi2_term1_hasDerivAt (ρ : ReducedParams)
    {x lam : ℝ → Fin 4 → ℝ} {u : ℝ → Fin 2 → ℝ} {dlam₀ t : ℝ}
    (hP : HasDerivAt (fun s ↦ x s 0) (reducedImmuneDrift ρ (x t) 0) t)
    (hN : HasDerivAt (fun s ↦ x s 1) (reducedImmuneDrift ρ (x t) 1 + u t 0) t)
    (hCa : HasDerivAt (fun s ↦ x s 3) (reducedImmuneDrift ρ (x t) 3 + u t 1) t)
    (hL0 : HasDerivAt (fun s ↦ lam s 0) dlam₀ t)
    (hΔ₁ : ρ.g + x t 3 ^ 2 ≠ 0) :
    let Δ₁ := ρ.g + x t 3 ^ 2;
    let f := reducedImmuneDrift ρ (x t);
    HasDerivAt
      (fun s ↦ 2 * lam s 0 * (ρ.z * x s 0 * x s 1 * x s 3 / (ρ.g + x s 3 ^ 2) ^ 2))
      (2 * dlam₀ * (ρ.z * x t 0 * x t 1 * x t 3 / Δ₁ ^ 2) -
        ((-2) * lam t 0 * (ρ.z * x t 1 * x t 3 / Δ₁ ^ 2)) * f 0 -
        ((-2) * lam t 0 * (ρ.z * x t 0 * x t 3 / Δ₁ ^ 2)) * (f 1 + u t 0) -
        (8 * lam t 0 * (ρ.z * x t 0 * x t 1 * x t 3 ^ 2 / Δ₁ ^ 3) -
          2 * lam t 0 * (ρ.z * x t 0 * x t 1 / Δ₁ ^ 2)) * (f 3 + u t 1)) t := by
  have hCa2 : HasDerivAt (fun s ↦ x s 3 ^ 2)
      (2 * x t 3 * (reducedImmuneDrift ρ (x t) 3 + u t 1)) t := by
    convert hCa.pow 2 using 1; ring
  have hnum := ((hP.const_mul ρ.z).mul hN).mul hCa
  have hden := (hCa2.const_add ρ.g).pow 2
  have htot := (hL0.const_mul 2).mul (hnum.div hden (pow_ne_zero 2 hΔ₁))
  convert htot using 1
  dsimp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply]
  generalize hd₁ : ρ.g + x t 3 ^ 2 = d₁
  have hd₁_ne : d₁ ≠ 0 := hd₁ ▸ hΔ₁
  field_simp [hd₁_ne]
  ring

private lemma phi2_term2_hasDerivAt (ρ : ReducedParams)
    {x lam : ℝ → Fin 4 → ℝ} {u : ℝ → Fin 2 → ℝ} {dlam₁ t : ℝ}
    (hP : HasDerivAt (fun s ↦ x s 0) (reducedImmuneDrift ρ (x t) 0) t)
    (hN : HasDerivAt (fun s ↦ x s 1) (reducedImmuneDrift ρ (x t) 1 + u t 0) t)
    (hD : HasDerivAt (fun s ↦ x s 2) (reducedImmuneDrift ρ (x t) 2) t)
    (hCa : HasDerivAt (fun s ↦ x s 3) (reducedImmuneDrift ρ (x t) 3 + u t 1) t)
    (hL1 : HasDerivAt (fun s ↦ lam s 1) dlam₁ t)
    (hΔ₂ : ρ.n * x t 3 ^ 2 + ρ.k * x t 0 + ρ.l * x t 1 + ρ.m * x t 2 + ρ.o ≠ 0) :
    let Δ₂ := ρ.n * x t 3 ^ 2 + ρ.k * x t 0 + ρ.l * x t 1 + ρ.m * x t 2 + ρ.o;
    let f := reducedImmuneDrift ρ (x t);
    let S := ρ.h * x t 0 + ρ.i * x t 1 + ρ.j * x t 2;
    HasDerivAt
      (fun s ↦ lam s 1 * (2 * ρ.n * x s 3 * (ρ.h * x s 0 + ρ.i * x s 1 + ρ.j * x s 2) /
        (ρ.n * x s 3 ^ 2 + ρ.k * x s 0 + ρ.l * x s 1 + ρ.m * x s 2 + ρ.o) ^ 2))
      (dlam₁ * (2 * ρ.n * x t 3 * S / Δ₂ ^ 2) +
        lam t 1 * (2 * ρ.n * ρ.h * x t 3 / Δ₂ ^ 2 - 4 * ρ.n * ρ.k * x t 3 * S / Δ₂ ^ 3) * f 0 +
        lam t 1 * (2 * ρ.n * ρ.i * x t 3 / Δ₂ ^ 2 - 4 * ρ.n * ρ.l * x t 3 * S / Δ₂ ^ 3) *
          (f 1 + u t 0) +
        lam t 1 * (2 * ρ.n * ρ.j * x t 3 / Δ₂ ^ 2 - 4 * ρ.n * ρ.m * x t 3 * S / Δ₂ ^ 3) * f 2 +
        (-8 * lam t 1 * (S * ρ.n ^ 2 * x t 3 ^ 2 / Δ₂ ^ 3) +
          2 * lam t 1 * (S * ρ.n / Δ₂ ^ 2)) * (f 3 + u t 1)) t := by
  have hCa2 : HasDerivAt (fun s ↦ x s 3 ^ 2)
      (2 * x t 3 * (reducedImmuneDrift ρ (x t) 3 + u t 1)) t := by
    convert hCa.pow 2 using 1; ring
  have hnum := (hCa.const_mul (2 * ρ.n)).mul
    (((hP.const_mul ρ.h).add (hN.const_mul ρ.i)).add (hD.const_mul ρ.j))
  have hden := (((((hCa2.const_mul ρ.n).add (hP.const_mul ρ.k)).add
    (hN.const_mul ρ.l)).add (hD.const_mul ρ.m)).add_const ρ.o).pow 2
  have htot := hL1.mul (hnum.div hden (pow_ne_zero 2 hΔ₂))
  convert htot using 1
  dsimp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply]
  generalize hd₂ : ρ.n * x t 3 ^ 2 + ρ.k * x t 0 + ρ.l * x t 1 + ρ.m * x t 2 + ρ.o = d₂
  have hd₂_ne : d₂ ≠ 0 := hd₂ ▸ hΔ₂
  generalize ρ.h * x t 0 + ρ.i * x t 1 + ρ.j * x t 2 = s₂
  field_simp [hd₂_ne]
  ring

private lemma phi2_term3_hasDerivAt (ρ : ReducedParams)
    {x lam : ℝ → Fin 4 → ℝ} {u : ℝ → Fin 2 → ℝ} {dlam₂ t : ℝ}
    (hN : HasDerivAt (fun s ↦ x s 1) (reducedImmuneDrift ρ (x t) 1 + u t 0) t)
    (hCa : HasDerivAt (fun s ↦ x s 3) (reducedImmuneDrift ρ (x t) 3 + u t 1) t)
    (hL2 : HasDerivAt (fun s ↦ lam s 2) dlam₂ t)
    (hΔ₃ : (ρ.s * x t 3 ^ 2 + ρ.r) ^ 6 + ρ.t * x t 1 ^ 6 ≠ 0) :
    let B := ρ.s * x t 3 ^ 2 + ρ.r;
    let Δ₃ := B ^ 6 + ρ.t * x t 1 ^ 6;
    let f := reducedImmuneDrift ρ (x t);
    HasDerivAt
      (fun s ↦ lam s 2 * (12 * ρ.q * ρ.s * x s 1 ^ 6 * (ρ.s * x s 3 ^ 2 + ρ.r) ^ 5 * x s 3 /
        ((ρ.s * x s 3 ^ 2 + ρ.r) ^ 6 + ρ.t * x s 1 ^ 6) ^ 2))
      (dlam₂ * (12 * ρ.q * ρ.s * x t 1 ^ 6 * B ^ 5 * x t 3 / Δ₃ ^ 2) +
        lam t 2 * (72 * ρ.q * ρ.s * x t 1 ^ 5 * B ^ 5 * x t 3 / Δ₃ ^ 2 -
          144 * ρ.q * ρ.s * ρ.t * x t 1 ^ 11 * B ^ 5 * x t 3 / Δ₃ ^ 3) * (f 1 + u t 0) +
        (120 * lam t 2 * (ρ.q * ρ.s ^ 2 * x t 1 ^ 6 * B ^ 4 * x t 3 ^ 2 / Δ₃ ^ 2) +
          12 * lam t 2 * (ρ.q * ρ.s * x t 1 ^ 6 * B ^ 5 / Δ₃ ^ 2) -
          288 * lam t 2 * (ρ.q * ρ.s ^ 2 * x t 1 ^ 6 * B ^ 10 * x t 3 ^ 2 / Δ₃ ^ 3)) *
          (f 3 + u t 1)) t := by
  have hCa2 : HasDerivAt (fun s ↦ x s 3 ^ 2)
      (2 * x t 3 * (reducedImmuneDrift ρ (x t) 3 + u t 1)) t := by
    convert hCa.pow 2 using 1; ring
  have hnum := (((hN.pow 6).const_mul (12 * ρ.q * ρ.s)).mul
    (((hCa2.const_mul ρ.s).add_const ρ.r).pow 5)).mul hCa
  have hden := (((((hCa2.const_mul ρ.s).add_const ρ.r).pow 6).add
    ((hN.pow 6).const_mul ρ.t)).pow 2)
  have htot := hL2.mul (hnum.div hden (pow_ne_zero 2 hΔ₃))
  convert htot using 1
  dsimp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply]
  generalize hd₃ : (ρ.s * x t 3 ^ 2 + ρ.r) ^ 6 + ρ.t * x t 1 ^ 6 = d₃
  have hd₃_ne : d₃ ≠ 0 := hd₃ ▸ hΔ₃
  generalize ρ.s * x t 3 ^ 2 + ρ.r = b₃
  field_simp [hd₃_ne]
  ring

private lemma phi2_term4_hasDerivAt (ρ : ReducedParams)
    {x lam : ℝ → Fin 4 → ℝ} {u : ℝ → Fin 2 → ℝ} {dlam₃ t : ℝ}
    (hN : HasDerivAt (fun s ↦ x s 1) (reducedImmuneDrift ρ (x t) 1 + u t 0) t)
    (hD : HasDerivAt (fun s ↦ x s 2) (reducedImmuneDrift ρ (x t) 2) t)
    (hCa : HasDerivAt (fun s ↦ x s 3) (reducedImmuneDrift ρ (x t) 3 + u t 1) t)
    (hL3 : HasDerivAt (fun s ↦ lam s 3) dlam₃ t)
    (hΔ₄ : ρ.g * x t 1 + ρ.w * x t 2 + x t 3 ^ 2 + ρ.g ≠ 0) :
    let Δ₄ := ρ.g * x t 1 + ρ.w * x t 2 + x t 3 ^ 2 + ρ.g;
    let f := reducedImmuneDrift ρ (x t);
    let T := ρ.u * x t 1 + ρ.v * x t 2;
    HasDerivAt
      (fun s ↦ lam s 3 * (-2 * (ρ.u * x s 1 + ρ.v * x s 2) * x s 3 /
        (ρ.g * x s 1 + ρ.w * x s 2 + x s 3 ^ 2 + ρ.g) ^ 2 - ρ.mu_c))
      (dlam₃ * (-2 * T * x t 3 / Δ₄ ^ 2 - ρ.mu_c) -
        lam t 3 * (2 * ρ.u * x t 3 / Δ₄ ^ 2 - 4 * ρ.g * T * x t 3 / Δ₄ ^ 3) * (f 1 + u t 0) -
        lam t 3 * (2 * ρ.v * x t 3 / Δ₄ ^ 2 - 4 * ρ.w * T * x t 3 / Δ₄ ^ 3) * f 2 -
        (-(lam t 3 * (-(2 * T) / Δ₄ ^ 2 + 8 * T * x t 3 ^ 2 / Δ₄ ^ 3))) * (f 3 + u t 1)) t := by
  have hCa2 : HasDerivAt (fun s ↦ x s 3 ^ 2)
      (2 * x t 3 * (reducedImmuneDrift ρ (x t) 3 + u t 1)) t := by
    convert hCa.pow 2 using 1; ring
  have hnum := (((hN.const_mul ρ.u).add (hD.const_mul ρ.v)).const_mul (-2)).mul hCa
  have hden := (((((hN.const_mul ρ.g).add (hD.const_mul ρ.w)).add hCa2).add_const ρ.g).pow 2)
  have htot := hL3.mul ((hnum.div hden (pow_ne_zero 2 hΔ₄)).sub_const ρ.mu_c)
  convert htot using 1
  dsimp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply]
  generalize hd₄ : ρ.g * x t 1 + ρ.w * x t 2 + x t 3 ^ 2 + ρ.g = d₄
  have hd₄_ne : d₄ ≠ 0 := hd₄ ▸ hΔ₄
  generalize ρ.u * x t 1 + ρ.v * x t 2 = t₄
  field_simp [hd₄_ne]
  ring

/-- Second total time derivative of `φ₂(t)` along a non-negative state trajectory solving the
controlled ODE system and a costate trajectory solving `λ̇ = l1AdjointRhs`, isolating the linear
control terms `θ₁(x, λ) u_p + θ₂(x, λ) u_a` (`(24)`). -/
theorem hasDerivAt_switchingPhi2Deriv1 (θ : ImmuneParams) (w : L1ObjectiveWeights)
    {x lam : ℝ → Fin 4 → ℝ} {u : ℝ → Fin 2 → ℝ} {t : ℝ}
    (hx_nonneg : ∀ i : Fin 4, 0 ≤ x t i)
    (hx_deriv : ∀ i : Fin 4, HasDerivAt (fun s ↦ x s i) (immuneVectorField θ (x t) (u t) i) t)
    (hlam_deriv : ∀ i : Fin 4,
      HasDerivAt (fun s ↦ lam s i) (l1AdjointRhs θ w (x t) (lam t) i) t) :
    HasDerivAt (fun s ↦ switchingPhi2Deriv1 θ w (x s) (lam s))
      (switchingPhi2Deriv2 θ w (x t) (lam t) (u t)) t := by
  set ρ := θ.toReducedParams
  have hP : HasDerivAt (fun s ↦ x s 0) (reducedImmuneDrift ρ (x t) 0) t := by
    convert hx_deriv 0 using 1
    rw [immuneVectorField_eq_reduced θ hx_nonneg (u t) 0, immuneControlMatrix_zero, add_zero]
  have hN : HasDerivAt (fun s ↦ x s 1) (reducedImmuneDrift ρ (x t) 1 + u t 0) t := by
    convert hx_deriv 1 using 1
    rw [immuneVectorField_eq_reduced θ hx_nonneg (u t) 1, immuneControlMatrix_one]
  have hD : HasDerivAt (fun s ↦ x s 2) (reducedImmuneDrift ρ (x t) 2) t := by
    convert hx_deriv 2 using 1
    rw [immuneVectorField_eq_reduced θ hx_nonneg (u t) 2, immuneControlMatrix_two, add_zero]
  have hCa : HasDerivAt (fun s ↦ x s 3) (reducedImmuneDrift ρ (x t) 3 + u t 1) t := by
    convert hx_deriv 3 using 1
    rw [immuneVectorField_eq_reduced θ hx_nonneg (u t) 3, immuneControlMatrix_three]
  have hsafe := (isSafeImmuneState_iff θ (x t)).mp (isSafeImmuneState_of_nonneg θ hx_nonneg)
  have hg_pos : 0 < ρ.g := by rw [θ.toReducedParams_g]; positivity [θ.c_inf_pos]
  have hr_pos : 0 < ρ.r := by rw [θ.toReducedParams_r]; positivity [θ.c_inf_pos, θ.x_dn_pos]
  have hs_pos : 0 < ρ.s := by rw [θ.toReducedParams_s]; exact θ.x_dn_pos
  have ht_nn : 0 ≤ ρ.t := by rw [θ.toReducedParams_t]; positivity [θ.c_inf_pos.le]
  have hx1 := hx_nonneg 1
  have hΔ₁ : ρ.g + x t 3 ^ 2 ≠ 0 := by positivity
  have hΔ₃ : (ρ.s * x t 3 ^ 2 + ρ.r) ^ 6 + ρ.t * x t 1 ^ 6 ≠ 0 := by
    have : 0 < ρ.s * x t 3 ^ 2 + ρ.r := by positivity
    positivity
  have hT1 := phi2_term1_hasDerivAt ρ hP hN hCa (hlam_deriv 0) hΔ₁
  have hT2 := phi2_term2_hasDerivAt ρ hP hN hD hCa (hlam_deriv 1) (by
    intro h0; apply hsafe.2.1; dsimp only [ρ] at h0; linarith)
  have hT3 := phi2_term3_hasDerivAt ρ hN hCa (hlam_deriv 2) hΔ₃
  have hT4 := phi2_term4_hasDerivAt ρ hN hD hCa (hlam_deriv 3) hsafe.2.2
  have hsum := (((hasDerivAt_const t (-w.a₄)).sub hT1).add hT2).add hT3 |>.sub hT4
  convert hsum using 1
  · ext s; rw [switchingPhi2Deriv1_eq_l1AdjointRhs_three, l1AdjointRhs_three]; rfl
  · rw [switchingPhi2Deriv2_apply, switchingPhi2Deriv2Drift_apply, singularThetaP_apply,
      singularTheta1_apply, singularThetaD_apply, singularTheta2_apply]
    simp only [reducedDelta1_apply, reducedDelta2_apply, reducedDelta3_apply, reducedDelta4_apply]
    generalize (ρ.s * x t 3 ^ 2 + ρ.r) ^ 6 + ρ.t * x t 1 ^ 6 = d₃
    generalize ρ.s * x t 3 ^ 2 + ρ.r = b₃
    generalize ρ.g + x t 3 ^ 2 = d₁
    generalize ρ.n * x t 3 ^ 2 + ρ.k * x t 0 + ρ.l * x t 1 + ρ.m * x t 2 + ρ.o = d₂
    generalize ρ.g * x t 1 + ρ.w * x t 2 + x t 3 ^ 2 + ρ.g = d₄
    generalize reducedImmuneDrift ρ (x t) 0 = f0
    generalize reducedImmuneDrift ρ (x t) 1 = f1
    generalize reducedImmuneDrift ρ (x t) 2 = f2
    generalize reducedImmuneDrift ρ (x t) 3 = f3
    generalize l1AdjointRhs θ w (x t) (lam t) 0 = dl0
    generalize l1AdjointRhs θ w (x t) (lam t) 1 = dl1
    generalize l1AdjointRhs θ w (x t) (lam t) 2 = dl2
    generalize l1AdjointRhs θ w (x t) (lam t) 3 = dl3
    ring

/-! ### Singular control feedback, Legendre–Clebsch, and trajectory characterization -/

/-- Along any singular arc where `φ̈₂(x, λ, u) = 0` and `θ₂(x, λ) ≠ 0`, the anti-inflammatory
control `u_a = u 1` is uniquely determined by `singularControlUa`. -/
theorem singularControlUa_eq_of_switchingPhi2Deriv2_eq_zero
    (θ : ImmuneParams) (w : L1ObjectiveWeights) {x lam : Fin 4 → ℝ} {u : Fin 2 → ℝ}
    (hθ₂ : singularTheta2 θ x lam ≠ 0)
    (hφ₂'' : switchingPhi2Deriv2 θ w x lam u = 0) :
    u 1 = singularControlUa θ w x lam (u 0) := by
  rw [switchingPhi2Deriv2_apply] at hφ₂''
  rw [singularControlUa_apply, eq_div_iff hθ₂]
  linarith

/-- **Generalized Legendre–Clebsch condition (`(27)`).**
The second-order singular optimality condition `(-1) (∂/∂u_a) φ̈₂(x, λ, (u_p, u_a)) ≥ 0` holds if
and only if `-θ₂(x, λ) ≥ 0` (equivalently, `θ₂(x, λ) ≤ 0`). -/
theorem legendreClebsch_iff_nonpos_theta2
    (θ : ImmuneParams) (w : L1ObjectiveWeights) (x lam : Fin 4 → ℝ) (u_p : ℝ) :
    (0 ≤ -(deriv (fun u_a ↦ switchingPhi2Deriv2 θ w x lam
      (fun j : Fin 2 ↦ if j = 0 then u_p else u_a)) 0)) ↔
      singularTheta2 θ x lam ≤ 0 := by
  have hfn : (fun u_a ↦ switchingPhi2Deriv2 θ w x lam
      (fun j : Fin 2 ↦ if j = 0 then u_p else u_a)) =
      fun u_a ↦ (switchingPhi2Deriv2Drift θ w x lam + singularTheta1 θ x lam * u_p) +
        singularTheta2 θ x lam * u_a := by
    ext u_a
    rw [switchingPhi2Deriv2_apply]
    simp only [↓reduceIte, one_ne_zero]
  rw [hfn, deriv_const_add, deriv_const_mul_field, deriv_id'', mul_one]
  constructor <;> intro h <;> linarith

/-- **Trajectory-level singular-arc characterization (`Section 4.1.1`, `(23)`–`(27)`).**
If `(x, u, λ)` solves the non-negative controlled state-costate ODEs on `(t₁, t₂)` and the
anti-inflammatory switching function `φ₂(λ(s))` vanishes identically on `(t₁, t₂)`, then
`φ̇₂ = 0`, `φ̈₂ = 0`, `u_a` satisfies the singular feedback law whenever `θ₂ ≠ 0`, and the
generalized Legendre–Clebsch condition reduces to `θ₂(x(t), λ(t)) ≤ 0`. -/
theorem singularArc_characterization (θ : ImmuneParams) (w : L1ObjectiveWeights)
    {x lam : ℝ → Fin 4 → ℝ} {u : ℝ → Fin 2 → ℝ} {t₁ t₂ t : ℝ} (ht : t ∈ Ioo t₁ t₂)
    (hx_nonneg : ∀ s ∈ Ioo t₁ t₂, ∀ i : Fin 4, 0 ≤ x s i)
    (hx_deriv : ∀ s ∈ Ioo t₁ t₂, ∀ i : Fin 4,
      HasDerivAt (fun τ ↦ x τ i) (immuneVectorField θ (x s) (u s) i) s)
    (hlam_deriv : ∀ s ∈ Ioo t₁ t₂, ∀ i : Fin 4,
      HasDerivAt (fun τ ↦ lam τ i) (l1AdjointRhs θ w (x s) (lam s) i) s)
    (h_singular : ∀ s ∈ Ioo t₁ t₂, switchingFunction2 w (lam s) = 0) :
    switchingPhi2Deriv1 θ w (x t) (lam t) = 0 ∧
    switchingPhi2Deriv2 θ w (x t) (lam t) (u t) = 0 ∧
    (singularTheta2 θ (x t) (lam t) ≠ 0 →
      u t 1 = singularControlUa θ w (x t) (lam t) (u t 0)) ∧
    ((0 ≤ -(deriv (fun u_a ↦ switchingPhi2Deriv2 θ w (x t) (lam t)
      (fun j : Fin 2 ↦ if j = 0 then u t 0 else u_a)) 0)) ↔
      singularTheta2 θ (x t) (lam t) ≤ 0) := by
  have hphi2_d1_zero : ∀ s ∈ Ioo t₁ t₂, switchingPhi2Deriv1 θ w (x s) (lam s) = 0 := by
    intro s hs
    have hd_phi2 := hasDerivAt_switchingPhi2 θ w (hlam_deriv s hs 3)
    have hd_zero : HasDerivAt (fun τ ↦ switchingFunction2 w (lam τ)) 0 s :=
      (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.mono (Ioo_mem_nhds hs.1 hs.2) h_singular)
    exact hd_phi2.unique hd_zero
  have hd_phi2' := hasDerivAt_switchingPhi2Deriv1 θ w (hx_nonneg t ht) (hx_deriv t ht)
    (hlam_deriv t ht)
  have hd_phi2'_zero : HasDerivAt (fun τ ↦ switchingPhi2Deriv1 θ w (x τ) (lam τ)) 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioo_mem_nhds ht.1 ht.2) hphi2_d1_zero)
  have hphi2_d2_zero : switchingPhi2Deriv2 θ w (x t) (lam t) (u t) = 0 :=
    hd_phi2'.unique hd_phi2'_zero
  exact ⟨hphi2_d1_zero t ht, hphi2_d2_zero,
    fun hθ₂ ↦ singularControlUa_eq_of_switchingPhi2Deriv2_eq_zero θ w hθ₂ hphi2_d2_zero,
    legendreClebsch_iff_nonpos_theta2 θ w (x t) (lam t) (u t 0)⟩

/-- **Singular-arc corollary of Theorem 1 (`optimalControl_characterization`).**
Along a singular subarc `(t₁, t₂) ⊆ (0, t_f)` of a Carathéodory state trajectory `xStar` from
`x₀ ≥ 0` paired with a costate trajectory `λ` from Theorem 1, whenever the optimal control `uStar`
agrees almost everywhere on `(t₁, t₂)` with a continuous representative `u_rep : ℝ → Fin 2 → ℝ`,
`caratheodory_positiveOctant_mem_bounds` supplies non-negativity and denominator safety, and FTC
yields classical derivatives `ẋ* = f(x*) + g(x*) u_rep` on `(t₁, t₂)`, establishing `φ̇₂ = 0`,
`φ̈₂ = 0`, and the closed-form singular feedback formula for `u_rep · 1`. -/
theorem singularArc_of_optimalControl (θ : ImmuneParams) (w : L1ObjectiveWeights)
    {t_f N_max C_a_max : ℝ} (htf : 0 < t_f) (hN : 0 < N_max) (hCa : 0 < C_a_max)
    {x₀ : Fin 4 → ℝ} (hx₀ : ∀ i : Fin 4, 0 ≤ x₀ i)
    (uStar : Dynamics.EkelandControl 0 t_f (Icc (0 : ℝ) N_max × Icc (0 : ℝ) C_a_max))
    {xStar lam : ℝ → Fin 4 → ℝ}
    (hxStar_cont : ContinuousOn xStar (Icc 0 t_f))
    (hxStar_sol : ∀ t ∈ Icc 0 t_f, ∀ i : Fin 4,
      xStar t i = x₀ i +
        ∫ s in (0 : ℝ)..t, immuneVectorField θ (xStar s) (controlOfPair (uStar.rep s)) i)
    (hlam_deriv : ∀ t ∈ Ioo 0 t_f, HasDerivAt lam (l1AdjointRhs θ w (xStar t) (lam t)) t)
    {t₁ t₂ t : ℝ} (hsub : Ioo t₁ t₂ ⊆ Ioo 0 t_f) (ht : t ∈ Ioo t₁ t₂)
    {u_rep : ℝ → Fin 2 → ℝ} (hu_cont : ContinuousOn u_rep (Ioo t₁ t₂))
    (hu_ae : (fun s ↦ controlOfPair (uStar.rep s)) =ᵐ[volume.restrict (Ioo t₁ t₂)] u_rep)
    (h_singular : ∀ s ∈ Ioo t₁ t₂, switchingFunction2 w (lam s) = 0) :
    switchingPhi2Deriv1 θ w (xStar t) (lam t) = 0 ∧
    switchingPhi2Deriv2 θ w (xStar t) (lam t) (u_rep t) = 0 ∧
    (singularTheta2 θ (xStar t) (lam t) ≠ 0 →
      u_rep t 1 = singularControlUa θ w (xStar t) (lam t) (u_rep t 0)) := by
  classical
  have hx_bounds :=
    caratheodory_positiveOctant_mem_bounds θ htf hN hCa hx₀ uStar hxStar_cont hxStar_sol
  have hx_nonneg : ∀ s ∈ Ioo t₁ t₂, ∀ i : Fin 4, 0 ≤ xStar s i := fun s hs i ↦
    (hx_bounds s (Ioo_subset_Icc_self (hsub hs)) i).1
  have hx_safe : ∀ s ∈ Icc 0 t_f, IsSafeImmuneState θ (xStar s) := fun s hs ↦
    isSafeImmuneState_of_nonneg θ fun i ↦ (hx_bounds s hs i).1
  have hdrift_cont : ∀ i : Fin 4,
      ContinuousOn (fun s ↦ reducedImmuneDrift θ.toReducedParams (xStar s) i) (Icc 0 t_f) :=
    fun i ↦ (continuousOn_reducedDrift_safe θ i).comp hxStar_cont hx_safe
  have hctrl_int : ∀ i : Fin 4,
      IntegrableOn (fun s ↦ immuneControlMatrix (controlOfPair (uStar.rep s)) i)
        (Icc 0 t_f) := by
    intro i
    fin_cases i
    · simp [immuneControlMatrix_zero]
    · have hu0 := integrableOn_mul_bdd_ae (continuousOn_const (c := (1 : ℝ)))
        ((continuous_subtype_val.comp continuous_fst).comp_aestronglyMeasurable
          uStar.aestronglyMeasurable_rep) fun s _ ↦ by
        change ‖(uStar.rep s).1.1‖ ≤ N_max
        rw [Real.norm_of_nonneg (uStar.rep s).1.2.1]; exact (uStar.rep s).1.2.2
      simpa [immuneControlMatrix_one, controlOfPair_zero, one_mul] using hu0
    · simp [immuneControlMatrix_two]
    · have hu1 := integrableOn_mul_bdd_ae (continuousOn_const (c := (1 : ℝ)))
        ((continuous_subtype_val.comp continuous_snd).comp_aestronglyMeasurable
          uStar.aestronglyMeasurable_rep) fun s _ ↦ by
        change ‖(uStar.rep s).2.1‖ ≤ C_a_max
        rw [Real.norm_of_nonneg (uStar.rep s).2.2.1]; exact (uStar.rep s).2.2.2
      simpa [immuneControlMatrix_three, controlOfPair_one, one_mul] using hu1
  have hvf_int : ∀ i : Fin 4,
      IntegrableOn (fun s ↦ immuneVectorField θ (xStar s) (controlOfPair (uStar.rep s)) i)
        (Icc 0 t_f) := by
    intro i
    have heq : EqOn
        (fun s ↦ immuneVectorField θ (xStar s) (controlOfPair (uStar.rep s)) i)
        (fun s ↦ reducedImmuneDrift θ.toReducedParams (xStar s) i +
          immuneControlMatrix (controlOfPair (uStar.rep s)) i) (Icc 0 t_f) :=
      fun s hs ↦ immuneVectorField_eq_reduced_of_safe θ (hx_safe s hs) _ i
    exact ((hdrift_cont i).integrableOn_Icc.add (hctrl_int i)).congr_fun
      (fun s hs ↦ (heq hs).symm) measurableSet_Icc
  let G : Fin 4 → ℝ → ℝ := fun i τ ↦
    if τ ∈ Ioo t₁ t₂ then immuneVectorField θ (xStar τ) (u_rep τ) i
    else immuneVectorField θ (xStar τ) (controlOfPair (uStar.rep τ)) i
  have hG_ae : ∀ i : Fin 4,
      (fun τ ↦ immuneVectorField θ (xStar τ) (controlOfPair (uStar.rep τ)) i) =ᵐ[
        volume.restrict (Icc 0 t_f)] G i := by
    intro i
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    have hu_ae' := (ae_restrict_iff' measurableSet_Ioo).mp hu_ae
    filter_upwards [hu_ae'] with τ hτ _
    dsimp only [G]
    split_ifs with hmem
    · rw [hτ hmem]
    · rfl
  have hG_int : ∀ i : Fin 4, IntegrableOn (G i) (Icc 0 t_f) :=
    fun i ↦ (hvf_int i).congr_fun_ae (hG_ae i)
  have hxStar_sol_G : ∀ τ ∈ Icc 0 t_f, ∀ i : Fin 4,
      xStar τ i = x₀ i + ∫ r in (0 : ℝ)..τ, G i r := by
    intro τ hτ i
    rw [hxStar_sol τ hτ i, intervalIntegral.integral_of_le hτ.1,
      intervalIntegral.integral_of_le hτ.1]
    congr 1
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hτ.2)) (hG_ae i))
  have hx_deriv : ∀ s ∈ Ioo t₁ t₂, ∀ i : Fin 4,
      HasDerivAt (fun τ ↦ xStar τ i) (immuneVectorField θ (xStar s) (u_rep s) i) s := by
    intro s hs i
    have hs0 := hsub hs
    have hs_Icc : s ∈ Icc 0 t_f := Ioo_subset_Icc_self hs0
    have hii : IntervalIntegrable (G i) volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs_Icc.1).mpr
        ((hG_int i).mono_set (Icc_subset_Icc_right hs_Icc.2))
    have hdrift_at :
        ContinuousAt (fun τ ↦ reducedImmuneDrift θ.toReducedParams (xStar τ) i) s :=
      (hdrift_cont i).continuousAt (Icc_mem_nhds hs0.1 hs0.2)
    have hctrl_at : ContinuousAt (fun τ ↦ immuneControlMatrix (u_rep τ) i) s := by
      have hu_at := hu_cont.continuousAt (Ioo_mem_nhds hs.1 hs.2)
      fin_cases i
      · change ContinuousAt (fun τ ↦ immuneControlMatrix (u_rep τ) 0) s
        simp only [immuneControlMatrix_zero]; exact continuousAt_const
      · change ContinuousAt (fun τ ↦ immuneControlMatrix (u_rep τ) 1) s
        simp only [immuneControlMatrix_one]
        exact (continuous_apply 0).continuousAt.comp hu_at
      · change ContinuousAt (fun τ ↦ immuneControlMatrix (u_rep τ) 2) s
        simp only [immuneControlMatrix_two]; exact continuousAt_const
      · change ContinuousAt (fun τ ↦ immuneControlMatrix (u_rep τ) 3) s
        simp only [immuneControlMatrix_three]
        exact (continuous_apply 1).continuousAt.comp hu_at
    have hsum_at : ContinuousAt
        (fun τ ↦ reducedImmuneDrift θ.toReducedParams (xStar τ) i +
          immuneControlMatrix (u_rep τ) i) s :=
      hdrift_at.add hctrl_at
    have hev_eq : G i =ᶠ[𝓝 s]
        fun τ ↦ reducedImmuneDrift θ.toReducedParams (xStar τ) i +
          immuneControlMatrix (u_rep τ) i :=
      Filter.Eventually.mono (Ioo_mem_nhds hs.1 hs.2) fun τ hτ ↦ by
        dsimp only [G]
        split_ifs with hmem
        · exact immuneVectorField_eq_reduced_of_safe θ
            (hx_safe τ (Ioo_subset_Icc_self (hsub hmem))) (u_rep τ) i
        · exact absurd hτ hmem
    have hG_at : ContinuousAt (G i) s := hsum_at.congr hev_eq.symm
    have hsm : StronglyMeasurableAtFilter (G i) (𝓝 s) volume :=
      ⟨Icc 0 t_f, Icc_mem_nhds hs0.1 hs0.2, (hG_int i).aestronglyMeasurable⟩
    have hftc := (intervalIntegral.integral_hasDerivAt_right hii hsm hG_at).const_add (x₀ i)
    have hGs : G i s = immuneVectorField θ (xStar s) (u_rep s) i := by
      dsimp only [G]; split_ifs; rfl
    rw [hGs] at hftc
    refine hftc.congr_of_eventuallyEq ?_
    exact Filter.Eventually.mono (Icc_mem_nhds hs0.1 hs0.2) fun τ hτ ↦ hxStar_sol_G τ hτ i
  have hlam_comp : ∀ s ∈ Ioo t₁ t₂, ∀ i : Fin 4,
      HasDerivAt (fun τ ↦ lam τ i) (l1AdjointRhs θ w (xStar s) (lam s) i) s := by
    intro s hs i
    convert (hasFDerivAt_coord4 i (lam s)).comp_hasDerivAt s (hlam_deriv s (hsub hs)) using 1
    · rfl
    · exact (proj4_apply i _).symm
  obtain ⟨hd1, hd2, hctrl, -⟩ :=
    singularArc_characterization θ w ht hx_nonneg hx_deriv hlam_comp h_singular
  exact ⟨hd1, hd2, hctrl⟩

end Papers.arxiv_1610_06655
