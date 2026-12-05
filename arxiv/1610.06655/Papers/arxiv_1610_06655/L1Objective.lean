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

public import Papers.arxiv_1610_06655.StateCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# `L¹` Optimal Control Objective, Hamiltonian, Switching Functions, and Costate Gradient

Formalization of the linear (`L¹`-type) Bolza objective functional, the control-affine Pontryagin
Hamiltonian, its control derivatives (`∂H/∂u_p = φ₁`, `∂H/∂u_a = φ₂`), exact state differentiation
(`-∇_x H`), and pointwise bang-bang Hamiltonian minimization on `[0, N_max] × [0, C_a_max]`.

## Main declarations

- `Papers.«arxiv-1610.06655».L1ObjectiveWeights`, `Papers.«arxiv-1610.06655».paperL1Weights`:
  state and control cost weights `(a₁, a₂, a₃, a₄, b₁, b₂)` and paper values
  `(100, 5, 30, 10, 1, 50)`.
- `Papers.«arxiv-1610.06655».l1RunningCost`, `Papers.«arxiv-1610.06655».l1TerminalCost`,
  `Papers.«arxiv-1610.06655».l1BolzaCost`, `Papers.«arxiv-1610.06655».l1Hamiltonian`:
  linear Bolza objective `J_{L¹}` and control-affine Hamiltonian `H(x, u, λ)`.
- `Papers.«arxiv-1610.06655».switchingFunction1`, `Papers.«arxiv-1610.06655».switchingFunction2`,
  `Papers.«arxiv-1610.06655».hasDerivAt_l1Hamiltonian_u`: switching functions `φ₁ = b₁ + λ₂` and
  `φ₂ = b₂ + λ₄` as exact control partial derivatives of `H`.
- `Papers.«arxiv-1610.06655».l1AdjointRhs`,
  `Papers.«arxiv-1610.06655».l1AdjointRhs_eq_neg_fderiv_hamiltonian`: exact costate right-hand side
  `-∇_x H(x, u, λ)` matching corrected adjoint equations.
- `Papers.«arxiv-1610.06655».l1Hamiltonian_min_iff_bangBang`: pointwise Hamiltonian minimization
  equivalence on the admissible control box `[0, N_max] × [0, C_a_max]`.

## Source correspondence

Compiled source `baraOClenhart_041017_JD.tex` (`arXiv:1610.06655`):

- Section 3 (`\label{sec:optproblem}`, equations `(7)`–`(8)` / `\label{Eq:Objlinear}`,
  `\label{eq:cost}`, lines 242–255) and Section 4.1 (`\label{OC_L1}`, equations `(9)`–`(10)` /
  `\label{Eq:costL1}`, lines 371–387): `L1ObjectiveWeights`, `paperL1Weights`, `l1RunningCost`,
  `l1TerminalCost`, `l1BolzaCost`, `l1Hamiltonian`.
- Section 4.1, **Theorem 1** (`\label{Eq:adj1}`–`\label{Eq:adj4}`, `(11)`–`(22)` /
  `\label{eq:switchfunc1}`, `\label{eq:switchfunc2}`, lines 389–462): `switchingFunction1`,
  `switchingFunction2`, `l1AdjointRhs`, `hasDerivAt_l1Hamiltonian_u`, `hasFDerivAt_l1TerminalCost`,
  `l1AdjointRhs_eq_neg_fderiv_hamiltonian`, `l1Hamiltonian_min_iff_bangBang`.

## Formalization notes

In Section 4.1, the unnumbered `λ̇₂` display between equations `(11)` and `(12)` (lines 394–397),
equation `(12)` (lines 400–404), and equation `(13)` (lines 406–409) contain minor sign and factor
slips when differentiating rational terms by hand; `l1AdjointRhs` uses the exact partial
derivatives verified by `l1AdjointRhs_eq_neg_fderiv_hamiltonian`. See `README.md`
(`## Formalization Notes`).
-/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_1610_06655

/-! ### `L¹` Bolza objective, Hamiltonian, switching functions, and costate field -/

/-- State weights `(a₁, a₂, a₃, a₄)` and control weights `(b₁, b₂)` for the `L¹`-type linear
objective functional. -/
@[ext]
structure L1ObjectiveWeights where
  /-- State weight `a₁` on pathogen `P`. -/
  a₁ : ℝ
  /-- State weight `a₂` on activated phagocytes `N`. -/
  a₂ : ℝ
  /-- State weight `a₃` on tissue damage `D`. -/
  a₃ : ℝ
  /-- State weight `a₄` on anti-inflammatory mediator `C_a`. -/
  a₄ : ℝ
  /-- Control weight `b₁` on pro-inflammatory input `u_p`. -/
  b₁ : ℝ
  /-- Control weight `b₂` on anti-inflammatory input `u_a`. -/
  b₂ : ℝ

/-- Paper parameter choice `(a₁, a₂, a₃, a₄) = (100, 5, 30, 10)` and `(b₁, b₂) = (1, 50)` for the
`L¹` optimal control experiments. -/
def paperL1Weights : L1ObjectiveWeights where
  a₁ := 100
  a₂ := 5
  a₃ := 30
  a₄ := 10
  b₁ := 1
  b₂ := 50

lemma paperL1Weights_fields :
    paperL1Weights.a₁ = 100 ∧ paperL1Weights.a₂ = 5 ∧ paperL1Weights.a₃ = 30 ∧
      paperL1Weights.a₄ = 10 ∧ paperL1Weights.b₁ = 1 ∧ paperL1Weights.b₂ = 50 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma paperL1Weights_pos :
    0 < paperL1Weights.a₁ ∧ 0 < paperL1Weights.a₂ ∧ 0 < paperL1Weights.a₃ ∧
      0 < paperL1Weights.a₄ ∧ 0 < paperL1Weights.b₁ ∧ 0 < paperL1Weights.b₂ := by
  rw [paperL1Weights_fields.1, paperL1Weights_fields.2.1, paperL1Weights_fields.2.2.1,
    paperL1Weights_fields.2.2.2.1, paperL1Weights_fields.2.2.2.2.1,
    paperL1Weights_fields.2.2.2.2.2]
  norm_num

/-- Linear running cost `A x + B u = a₁ P + a₂ N + a₃ D + a₄ C_a + b₁ u_p + b₂ u_a`. -/
def l1RunningCost (w : L1ObjectiveWeights) (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) : ℝ :=
  w.a₁ * x 0 + w.a₂ * x 1 + w.a₃ * x 2 + w.a₄ * x 3 + w.b₁ * u 0 + w.b₂ * u 1

lemma l1RunningCost_def (w : L1ObjectiveWeights) :
    l1RunningCost w = fun x u ↦
      w.a₁ * x 0 + w.a₂ * x 1 + w.a₃ * x 2 + w.a₄ * x 3 + w.b₁ * u 0 + w.b₂ * u 1 := by rfl

@[simp, grind =]
lemma l1RunningCost_apply (w : L1ObjectiveWeights) (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) :
    l1RunningCost w x u =
      w.a₁ * x 0 + w.a₂ * x 1 + w.a₃ * x 2 + w.a₄ * x 3 + w.b₁ * u 0 + w.b₂ * u 1 := by rfl

/-- Linear terminal cost `φ(x(t_f)) = P(t_f) + N(t_f) + D(t_f) + C_a(t_f)`. -/
def l1TerminalCost (x : Fin 4 → ℝ) : ℝ :=
  x 0 + x 1 + x 2 + x 3

lemma l1TerminalCost_def :
    l1TerminalCost = fun x ↦ x 0 + x 1 + x 2 + x 3 := by rfl

@[simp, grind =]
lemma l1TerminalCost_apply (x : Fin 4 → ℝ) :
    l1TerminalCost x = x 0 + x 1 + x 2 + x 3 := by rfl

/-- Exact Fréchet derivative `∇φ(x) = (1, 1, 1, 1)` of `l1TerminalCost`. -/
theorem hasFDerivAt_l1TerminalCost (x : Fin 4 → ℝ) :
    HasFDerivAt l1TerminalCost (proj4 0 + proj4 1 + proj4 2 + proj4 3) x := by
  have h0 := hasFDerivAt_coord4 0 x
  have h1 := hasFDerivAt_coord4 1 x
  have h2 := hasFDerivAt_coord4 2 x
  have h3 := hasFDerivAt_coord4 3 x
  convert ((h0.add h1).add h2).add h3 using 1
  ext y
  simp [l1TerminalCost_apply]

/-- `L¹`-type Bolza objective functional
`J_{L¹} = φ(x(t_f)) + ∫_0^{t_f} (A x(t) + B u(t)) dt`. -/
def l1BolzaCost (w : L1ObjectiveWeights) (t_f : ℝ)
    (x : ℝ → Fin 4 → ℝ) (u : ℝ → Fin 2 → ℝ) : ℝ :=
  l1TerminalCost (x t_f) + ∫ t in (0 : ℝ)..t_f, l1RunningCost w (x t) (u t)

lemma l1BolzaCost_def (w : L1ObjectiveWeights) (t_f : ℝ) :
    l1BolzaCost w t_f = fun x u ↦
      l1TerminalCost (x t_f) + ∫ t in (0 : ℝ)..t_f, l1RunningCost w (x t) (u t) := by rfl

@[simp, grind =]
lemma l1BolzaCost_apply (w : L1ObjectiveWeights) (t_f : ℝ)
    (x : ℝ → Fin 4 → ℝ) (u : ℝ → Fin 2 → ℝ) :
    l1BolzaCost w t_f x u =
      l1TerminalCost (x t_f) + ∫ t in (0 : ℝ)..t_f, l1RunningCost w (x t) (u t) := by rfl

/-- Pontryagin Hamiltonian `H(x, u, λ) = A x + B u + λᵀ (f(x) + g(x) u)` for the `L¹` problem. -/
def l1Hamiltonian (θ : ImmuneParams) (w : L1ObjectiveWeights)
    (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) (lam : Fin 4 → ℝ) : ℝ :=
  l1RunningCost w x u + ∑ i : Fin 4, lam i * immuneVectorField θ x u i

lemma l1Hamiltonian_def (θ : ImmuneParams) (w : L1ObjectiveWeights) :
    l1Hamiltonian θ w = fun x u lam ↦
      l1RunningCost w x u + ∑ i : Fin 4, lam i * immuneVectorField θ x u i := by rfl

@[simp, grind =]
lemma l1Hamiltonian_apply (θ : ImmuneParams) (w : L1ObjectiveWeights)
    (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) (lam : Fin 4 → ℝ) :
    l1Hamiltonian θ w x u lam =
      l1RunningCost w x u + ∑ i : Fin 4, lam i * immuneVectorField θ x u i := by rfl

/-- Pro-inflammatory switching function `φ₁(λ) = ∂H / ∂u_p = b₁ + λ₂` (`lam 1`). -/
def switchingFunction1 (w : L1ObjectiveWeights) (lam : Fin 4 → ℝ) : ℝ :=
  w.b₁ + lam 1

lemma switchingFunction1_def (w : L1ObjectiveWeights) :
    switchingFunction1 w = fun lam ↦ w.b₁ + lam 1 := by rfl

@[simp, grind =]
lemma switchingFunction1_apply (w : L1ObjectiveWeights) (lam : Fin 4 → ℝ) :
    switchingFunction1 w lam = w.b₁ + lam 1 := by rfl

/-- Anti-inflammatory switching function `φ₂(λ) = ∂H / ∂u_a = b₂ + λ₄` (`lam 3`). -/
def switchingFunction2 (w : L1ObjectiveWeights) (lam : Fin 4 → ℝ) : ℝ :=
  w.b₂ + lam 3

lemma switchingFunction2_def (w : L1ObjectiveWeights) :
    switchingFunction2 w = fun lam ↦ w.b₂ + lam 3 := by rfl

@[simp, grind =]
lemma switchingFunction2_apply (w : L1ObjectiveWeights) (lam : Fin 4 → ℝ) :
    switchingFunction2 w lam = w.b₂ + lam 3 := by rfl

/-- Exact control derivatives `∂H/∂u_p = φ₁(λ)` and `∂H/∂u_a = φ₂(λ)` of `l1Hamiltonian`. -/
theorem hasDerivAt_l1Hamiltonian_u (θ : ImmuneParams) (w : L1ObjectiveWeights)
    (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) (lam : Fin 4 → ℝ) :
    HasDerivAt (fun up ↦ l1Hamiltonian θ w x (fun j ↦ if j = 0 then up else u 1) lam)
      (switchingFunction1 w lam) (u 0) ∧
    HasDerivAt (fun ua ↦ l1Hamiltonian θ w x (fun j ↦ if j = 0 then u 0 else ua) lam)
      (switchingFunction2 w lam) (u 1) := by
  constructor
  · let c₀ : ℝ := w.a₁ * x 0 + w.a₂ * x 1 + w.a₃ * x 2 + w.a₄ * x 3 + w.b₂ * u 1 +
      lam 0 * immuneDrift θ x 0 + lam 1 * immuneDrift θ x 1 +
      lam 2 * immuneDrift θ x 2 + lam 3 * (immuneDrift θ x 3 + u 1)
    have hfn : (fun up ↦ l1Hamiltonian θ w x (fun j ↦ if j = 0 then up else u 1) lam) =
        fun up ↦ switchingFunction1 w lam * up + c₀ := by
      ext up
      dsimp only [c₀]
      rw [l1Hamiltonian_apply, l1RunningCost_apply, switchingFunction1_apply, Fin.sum_univ_four,
        immuneVectorField_zero_eq, immuneVectorField_one_eq, immuneVectorField_two_eq,
        immuneVectorField_three_eq, immuneDrift_zero, immuneDrift_one, immuneDrift_two,
        immuneDrift_three]
      simp only [↓reduceIte, one_ne_zero]
      ring
    rw [hfn]
    convert ((hasDerivAt_id' (u 0)).const_mul (switchingFunction1 w lam)).add_const c₀ using 1
    simp
  · let c₁ : ℝ := w.a₁ * x 0 + w.a₂ * x 1 + w.a₃ * x 2 + w.a₄ * x 3 + w.b₁ * u 0 +
      lam 0 * immuneDrift θ x 0 + lam 1 * (immuneDrift θ x 1 + u 0) +
      lam 2 * immuneDrift θ x 2 + lam 3 * immuneDrift θ x 3
    have hfn : (fun ua ↦ l1Hamiltonian θ w x (fun j ↦ if j = 0 then u 0 else ua) lam) =
        fun ua ↦ switchingFunction2 w lam * ua + c₁ := by
      ext ua
      dsimp only [c₁]
      rw [l1Hamiltonian_apply, l1RunningCost_apply, switchingFunction2_apply, Fin.sum_univ_four,
        immuneVectorField_zero_eq, immuneVectorField_one_eq, immuneVectorField_two_eq,
        immuneVectorField_three_eq, immuneDrift_zero, immuneDrift_one, immuneDrift_two,
        immuneDrift_three]
      simp only [↓reduceIte, one_ne_zero]
      ring
    rw [hfn]
    convert ((hasDerivAt_id' (u 1)).const_mul (switchingFunction2 w lam)).add_const c₁ using 1
    simp

/-- Exact costate right-hand side `-∇_x H(x, u, λ)` for the `L¹` Hamiltonian expressed in terms
of `ρ = θ.toReducedParams`, matching corrected equations `(11)`–`(13)`. -/
def l1AdjointRhs (θ : ImmuneParams) (w : L1ObjectiveWeights)
    (x : Fin 4 → ℝ) (lam : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let ρ := θ.toReducedParams
  let P := x 0
  let N := x 1
  let D := x 2
  let Ca := x 3
  let Δ₁ := ρ.g + Ca ^ 2
  let Δ₂ := ρ.n * Ca ^ 2 + ρ.k * P + ρ.l * N + ρ.m * D + ρ.o
  let Δ₃ := (ρ.s * Ca ^ 2 + ρ.r) ^ 6 + ρ.t * N ^ 6
  let Δ₄ := ρ.g * N + ρ.w * D + Ca ^ 2 + ρ.g
  fun i ↦ match i with
  | 0 =>
    -w.a₁ - lam 0 * (ρ.a - 2 * ρ.b * P - ρ.c / (ρ.d + ρ.e * P) +
      ρ.c * ρ.e * P / (ρ.d + ρ.e * P) ^ 2 - ρ.z * N / Δ₁) -
      lam 1 * (ρ.h * (ρ.n * Ca ^ 2 + ρ.o) / Δ₂ ^ 2)
  | 1 =>
    -w.a₂ + lam 0 * (ρ.z * P / Δ₁) -
      lam 1 * (ρ.i * (ρ.n * Ca ^ 2 + ρ.o) / Δ₂ ^ 2 - ρ.p) -
      lam 2 * (6 * ρ.q * (ρ.r + ρ.s * Ca ^ 2) ^ 6 * N ^ 5 / Δ₃ ^ 2) -
      lam 3 * (ρ.u * (ρ.g + Ca ^ 2) / Δ₄ ^ 2)
  | 2 =>
    -w.a₃ - lam 1 * (ρ.j * (ρ.n * Ca ^ 2 + ρ.o) / Δ₂ ^ 2) +
      lam 2 * ρ.mu_d - lam 3 * (ρ.v * (ρ.g + Ca ^ 2) / Δ₄ ^ 2)
  | 3 =>
    -w.a₄ - 2 * lam 0 * (ρ.z * P * N * Ca / Δ₁ ^ 2) +
      lam 1 * (2 * ρ.n * Ca * (ρ.h * P + ρ.i * N + ρ.j * D) / Δ₂ ^ 2) +
      lam 2 * (12 * ρ.q * ρ.s * N ^ 6 * (ρ.s * Ca ^ 2 + ρ.r) ^ 5 * Ca / Δ₃ ^ 2) -
      lam 3 * (-2 * (ρ.u * N + ρ.v * D) * Ca / Δ₄ ^ 2 - ρ.mu_c)

lemma l1AdjointRhs_zero (θ : ImmuneParams) (w : L1ObjectiveWeights)
    (x lam : Fin 4 → ℝ) :
    l1AdjointRhs θ w x lam 0 =
      let ρ := θ.toReducedParams;
      let Δ₁ := ρ.g + x 3 ^ 2;
      let Δ₂ := ρ.n * x 3 ^ 2 + ρ.k * x 0 + ρ.l * x 1 + ρ.m * x 2 + ρ.o;
      -w.a₁ - lam 0 * (ρ.a - 2 * ρ.b * x 0 - ρ.c / (ρ.d + ρ.e * x 0) +
        ρ.c * ρ.e * x 0 / (ρ.d + ρ.e * x 0) ^ 2 - ρ.z * x 1 / Δ₁) -
        lam 1 * (ρ.h * (ρ.n * x 3 ^ 2 + ρ.o) / Δ₂ ^ 2) := by rfl

lemma l1AdjointRhs_one (θ : ImmuneParams) (w : L1ObjectiveWeights)
    (x lam : Fin 4 → ℝ) :
    l1AdjointRhs θ w x lam 1 =
      let ρ := θ.toReducedParams;
      let Δ₁ := ρ.g + x 3 ^ 2;
      let Δ₂ := ρ.n * x 3 ^ 2 + ρ.k * x 0 + ρ.l * x 1 + ρ.m * x 2 + ρ.o;
      let Δ₃ := (ρ.s * x 3 ^ 2 + ρ.r) ^ 6 + ρ.t * x 1 ^ 6;
      let Δ₄ := ρ.g * x 1 + ρ.w * x 2 + x 3 ^ 2 + ρ.g;
      -w.a₂ + lam 0 * (ρ.z * x 0 / Δ₁) -
        lam 1 * (ρ.i * (ρ.n * x 3 ^ 2 + ρ.o) / Δ₂ ^ 2 - ρ.p) -
        lam 2 * (6 * ρ.q * (ρ.r + ρ.s * x 3 ^ 2) ^ 6 * x 1 ^ 5 / Δ₃ ^ 2) -
        lam 3 * (ρ.u * (ρ.g + x 3 ^ 2) / Δ₄ ^ 2) := by rfl

lemma l1AdjointRhs_two (θ : ImmuneParams) (w : L1ObjectiveWeights)
    (x lam : Fin 4 → ℝ) :
    l1AdjointRhs θ w x lam 2 =
      let ρ := θ.toReducedParams;
      let Δ₂ := ρ.n * x 3 ^ 2 + ρ.k * x 0 + ρ.l * x 1 + ρ.m * x 2 + ρ.o;
      let Δ₄ := ρ.g * x 1 + ρ.w * x 2 + x 3 ^ 2 + ρ.g;
      -w.a₃ - lam 1 * (ρ.j * (ρ.n * x 3 ^ 2 + ρ.o) / Δ₂ ^ 2) +
        lam 2 * ρ.mu_d - lam 3 * (ρ.v * (ρ.g + x 3 ^ 2) / Δ₄ ^ 2) := by rfl

lemma l1AdjointRhs_three (θ : ImmuneParams) (w : L1ObjectiveWeights)
    (x lam : Fin 4 → ℝ) :
    l1AdjointRhs θ w x lam 3 =
      let ρ := θ.toReducedParams;
      let Δ₁ := ρ.g + x 3 ^ 2;
      let Δ₂ := ρ.n * x 3 ^ 2 + ρ.k * x 0 + ρ.l * x 1 + ρ.m * x 2 + ρ.o;
      let Δ₃ := (ρ.s * x 3 ^ 2 + ρ.r) ^ 6 + ρ.t * x 1 ^ 6;
      let Δ₄ := ρ.g * x 1 + ρ.w * x 2 + x 3 ^ 2 + ρ.g;
      -w.a₄ - 2 * lam 0 * (ρ.z * x 0 * x 1 * x 3 / Δ₁ ^ 2) +
        lam 1 * (2 * ρ.n * x 3 * (ρ.h * x 0 + ρ.i * x 1 + ρ.j * x 2) / Δ₂ ^ 2) +
        lam 2 * (12 * ρ.q * ρ.s * x 1 ^ 6 * (ρ.s * x 3 ^ 2 + ρ.r) ^ 5 * x 3 / Δ₃ ^ 2) -
        lam 3 * (-2 * (ρ.u * x 1 + ρ.v * x 2) * x 3 / Δ₄ ^ 2 - ρ.mu_c) := by rfl

/-! ### Bang-bang Hamiltonian minimization and exact `-∇_x H` gradient -/

lemma l1Hamiltonian_sub_eq (θ : ImmuneParams) (w : L1ObjectiveWeights)
    (x : Fin 4 → ℝ) (u₁ u₂ : Fin 2 → ℝ) (lam : Fin 4 → ℝ) :
    l1Hamiltonian θ w x u₁ lam - l1Hamiltonian θ w x u₂ lam =
      switchingFunction1 w lam * (u₁ 0 - u₂ 0) +
        switchingFunction2 w lam * (u₁ 1 - u₂ 1) := by
  simp only [l1Hamiltonian_apply, l1RunningCost_apply, switchingFunction1_apply,
    switchingFunction2_apply, Fin.sum_univ_four, immuneVectorField_zero_eq,
    immuneVectorField_one_eq, immuneVectorField_two_eq, immuneVectorField_three_eq]
  ring

/-- **Pointwise Hamiltonian minimization on the control box `[0, N_max] × [0, C_a_max]`.**
Because `l1Hamiltonian` is affine in `(u_p, u_a)` with slopes `φ₁ = b₁ + λ₂` and `φ₂ = b₂ + λ₄`,
an admissible control `uStar` minimizes `H(x, ·, λ)` over `[0, N_max] × [0, C_a_max]` if and only
if it satisfies the bang-bang law whenever `φ₁ ≠ 0` or `φ₂ ≠ 0`. -/
theorem l1Hamiltonian_min_iff_bangBang (θ : ImmuneParams) (w : L1ObjectiveWeights)
    (x : Fin 4 → ℝ) (lam : Fin 4 → ℝ) {N_max C_a_max : ℝ}
    (hN : 0 < N_max) (hCa : 0 < C_a_max)
    {uStar : Fin 2 → ℝ} (hu0 : uStar 0 ∈ Icc 0 N_max) (hu1 : uStar 1 ∈ Icc 0 C_a_max) :
    (∀ u : Fin 2 → ℝ, u 0 ∈ Icc 0 N_max → u 1 ∈ Icc 0 C_a_max →
      l1Hamiltonian θ w x uStar lam ≤ l1Hamiltonian θ w x u lam) ↔
      (0 < switchingFunction1 w lam → uStar 0 = 0) ∧
      (switchingFunction1 w lam < 0 → uStar 0 = N_max) ∧
      (0 < switchingFunction2 w lam → uStar 1 = 0) ∧
      (switchingFunction2 w lam < 0 → uStar 1 = C_a_max) := by
  set φ₁ := switchingFunction1 w lam
  set φ₂ := switchingFunction2 w lam
  constructor
  · intro hmin
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hφ₁
      have h := hmin (fun j : Fin 2 ↦ if j = 0 then 0 else uStar 1) ⟨le_rfl, hN.le⟩ hu1
      rw [← sub_nonneg, l1Hamiltonian_sub_eq] at h
      simp only [↓reduceIte, one_ne_zero, sub_self, mul_zero, add_zero] at h
      nlinarith [hu0.1]
    · intro hφ₁
      have h := hmin (fun j : Fin 2 ↦ if j = 0 then N_max else uStar 1) ⟨hN.le, le_rfl⟩ hu1
      rw [← sub_nonneg, l1Hamiltonian_sub_eq] at h
      simp only [↓reduceIte, one_ne_zero, sub_self, mul_zero, add_zero] at h
      nlinarith [hu0.2]
    · intro hφ₂
      have h := hmin (fun j : Fin 2 ↦ if j = 0 then uStar 0 else 0) hu0 ⟨le_rfl, hCa.le⟩
      rw [← sub_nonneg, l1Hamiltonian_sub_eq] at h
      simp only [↓reduceIte, one_ne_zero, sub_self, mul_zero, zero_add] at h
      nlinarith [hu1.1]
    · intro hφ₂
      have h := hmin (fun j : Fin 2 ↦ if j = 0 then uStar 0 else C_a_max) hu0 ⟨hCa.le, le_rfl⟩
      rw [← sub_nonneg, l1Hamiltonian_sub_eq] at h
      simp only [↓reduceIte, one_ne_zero, sub_self, mul_zero, zero_add] at h
      nlinarith [hu1.2]
  · rintro ⟨h1_pos, h1_neg, h2_pos, h2_neg⟩ u hu0' hu1'
    rw [← sub_nonneg, l1Hamiltonian_sub_eq]
    have ht1 : 0 ≤ φ₁ * (u 0 - uStar 0) := by
      rcases lt_trichotomy φ₁ 0 with hlt | heq | hgt
      · rw [h1_neg hlt]; exact mul_nonneg_of_nonpos_of_nonpos hlt.le (sub_nonpos.mpr hu0'.2)
      · simp [heq]
      · rw [h1_pos hgt]; exact mul_nonneg hgt.le (sub_nonneg.mpr hu0'.1)
    have ht2 : 0 ≤ φ₂ * (u 1 - uStar 1) := by
      rcases lt_trichotomy φ₂ 0 with hlt | heq | hgt
      · rw [h2_neg hlt]; exact mul_nonneg_of_nonpos_of_nonpos hlt.le (sub_nonpos.mpr hu1'.2)
      · simp [heq]
      · rw [h2_pos hgt]; exact mul_nonneg hgt.le (sub_nonneg.mpr hu1'.1)
    linarith

/-- State Fréchet derivative `x ↦ a₁ x₀ + a₂ x₁ + a₃ x₂ + a₄ x₃` of `l1RunningCost w · u`. -/
def l1RunningCostStateFDeriv (w : L1ObjectiveWeights) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  w.a₁ • proj4 0 + w.a₂ • proj4 1 + w.a₃ • proj4 2 + w.a₄ • proj4 3

lemma l1RunningCostStateFDeriv_apply (w : L1ObjectiveWeights) (v : Fin 4 → ℝ) :
    l1RunningCostStateFDeriv w v =
      w.a₁ * v 0 + w.a₂ * v 1 + w.a₃ * v 2 + w.a₄ * v 3 := by
  change (w.a₁ • proj4 0 + w.a₂ • proj4 1 + w.a₃ • proj4 2 + w.a₄ • proj4 3) v = _
  simp [add_apply, smul_apply, smul_eq_mul, proj4_apply]

lemma hasFDerivAt_l1RunningCost (w : L1ObjectiveWeights) (x : Fin 4 → ℝ)
    (u : Fin 2 → ℝ) :
    HasFDerivAt (fun y : Fin 4 → ℝ ↦ l1RunningCost w y u) (l1RunningCostStateFDeriv w) x := by
  have h0 := (hasFDerivAt_coord4 0 x).const_mul w.a₁
  have h1 := (hasFDerivAt_coord4 1 x).const_mul w.a₂
  have h2 := (hasFDerivAt_coord4 2 x).const_mul w.a₃
  have h3 := (hasFDerivAt_coord4 3 x).const_mul w.a₄
  have hdef : l1RunningCostStateFDeriv w =
      w.a₁ • proj4 0 + w.a₂ • proj4 1 + w.a₃ • proj4 2 + w.a₄ • proj4 3 := by rfl
  rw [hdef]
  convert (((h0.add h1).add h2).add h3).add_const (w.b₁ * u 0 + w.b₂ * u 1) using 1
  ext y
  simp [l1RunningCost_apply, add_assoc]

/-- State Fréchet derivative `∇_x H(x, ·, λ)` of `l1Hamiltonian`. -/
def l1HamiltonianStateFDeriv (θ : ImmuneParams) (w : L1ObjectiveWeights)
    (x lam : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  l1RunningCostStateFDeriv w + ∑ i : Fin 4, lam i • reducedDriftFDeriv θ x i

lemma l1HamiltonianStateFDeriv_apply (θ : ImmuneParams) (w : L1ObjectiveWeights)
    (x lam v : Fin 4 → ℝ) :
    l1HamiltonianStateFDeriv θ w x lam v =
      l1RunningCostStateFDeriv w v + ∑ i : Fin 4, lam i * reducedDriftFDeriv θ x i v := by
  change (l1RunningCostStateFDeriv w + ∑ i : Fin 4, lam i • reducedDriftFDeriv θ x i) v = _
  simp [add_apply, sum_apply, smul_apply, smul_eq_mul]

lemma l1HamiltonianStateFDeriv_apply_single (θ : ImmuneParams) (w : L1ObjectiveWeights)
    (x lam : Fin 4 → ℝ) (i : Fin 4) :
    l1HamiltonianStateFDeriv θ w x lam (Pi.single i 1) = -l1AdjointRhs θ w x lam i := by
  rw [l1HamiltonianStateFDeriv_apply, l1RunningCostStateFDeriv_apply, Fin.sum_univ_four]
  match i with
  | 0 =>
    rw [l1AdjointRhs_zero, reducedDriftFDeriv_zero, reducedDriftFDeriv_one,
      reducedDriftFDeriv_two, reducedDriftFDeriv_three]
    simp; ring
  | 1 =>
    rw [l1AdjointRhs_one, reducedDriftFDeriv_zero, reducedDriftFDeriv_one,
      reducedDriftFDeriv_two, reducedDriftFDeriv_three]
    simp; ring
  | 2 =>
    rw [l1AdjointRhs_two, reducedDriftFDeriv_zero, reducedDriftFDeriv_one,
      reducedDriftFDeriv_two, reducedDriftFDeriv_three]
    simp; ring
  | 3 =>
    rw [l1AdjointRhs_three, reducedDriftFDeriv_zero, reducedDriftFDeriv_one,
      reducedDriftFDeriv_two, reducedDriftFDeriv_three]
    simp; ring

lemma hasFDerivAt_l1Hamiltonian (θ : ImmuneParams) (w : L1ObjectiveWeights)
    {x : Fin 4 → ℝ} (hsafe : IsSafeImmuneState θ x) (u : Fin 2 → ℝ) (lam : Fin 4 → ℝ) :
    HasFDerivAt (fun y : Fin 4 → ℝ ↦ l1Hamiltonian θ w y u lam)
      (l1HamiltonianStateFDeriv θ w x lam) x := by
  have hsum : HasFDerivAt
      (fun y : Fin 4 → ℝ ↦ ∑ i : Fin 4, lam i * (reducedImmuneDrift θ.toReducedParams y i +
        immuneControlMatrix u i))
      (∑ i : Fin 4, lam i • reducedDriftFDeriv θ x i) x := by
    have h : HasFDerivAt
        (∑ i : Fin 4, fun y : Fin 4 → ℝ ↦ lam i * (reducedImmuneDrift θ.toReducedParams y i +
          immuneControlMatrix u i))
        (∑ i : Fin 4, lam i • reducedDriftFDeriv θ x i) x :=
      HasFDerivAt.sum (u := Finset.univ) (x := x) fun i _ ↦
        ((hasFDerivAt_reducedDrift θ hsafe i).add_const (immuneControlMatrix u i)).const_mul (lam i)
    convert h using 1; ext y; simp
  have hdef : l1HamiltonianStateFDeriv θ w x lam =
      l1RunningCostStateFDeriv w + ∑ i : Fin 4, lam i • reducedDriftFDeriv θ x i := by rfl
  have hadd : HasFDerivAt
      (fun y : Fin 4 → ℝ ↦ l1RunningCost w y u +
        ∑ i : Fin 4, lam i * (reducedImmuneDrift θ.toReducedParams y i +
          immuneControlMatrix u i))
      (l1HamiltonianStateFDeriv θ w x lam) x := by
    rw [hdef]; exact (hasFDerivAt_l1RunningCost w x u).add hsum
  refine hadd.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_isSafeImmuneState θ).mem_nhds hsafe] with y hy
  simp only [l1Hamiltonian_apply, immuneVectorField_eq_reduced_of_safe θ hy u]

/-- **Exact costate right-hand side `-∇_x H(x, u, λ)`.**
On the non-negative octant `x i ≥ 0`, the partial derivative of `l1Hamiltonian θ w x u lam` along
the `i`-th standard basis vector `Pi.single i 1` equals `-l1AdjointRhs θ w x lam i` for every
control input `u`. -/
theorem l1AdjointRhs_eq_neg_fderiv_hamiltonian (θ : ImmuneParams) (w : L1ObjectiveWeights)
    {x : Fin 4 → ℝ} (hx : ∀ i : Fin 4, 0 ≤ x i) (u : Fin 2 → ℝ) (lam : Fin 4 → ℝ) :
    ∃ D : (Fin 4 → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun y : Fin 4 → ℝ ↦ l1Hamiltonian θ w y u lam) D x ∧
        ∀ i : Fin 4, D (Pi.single i 1) = -l1AdjointRhs θ w x lam i :=
  ⟨l1HamiltonianStateFDeriv θ w x lam,
    hasFDerivAt_l1Hamiltonian θ w (isSafeImmuneState_of_nonneg θ hx) u lam,
    l1HamiltonianStateFDeriv_apply_single θ w x lam⟩

end Papers.arxiv_1610_06655
