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

public import Papers.arxiv_1610_06655.L1Objective
public import PaperLib.Optimization.Control.BoxControl

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Quadratic (`L²`) Optimal Control with Mixed and Pure State-Control Constraints

Formalization of the `L²`-type quadratic Bolza objective functional, the quadratic Pontryagin
Hamiltonian and costate right-hand side `-∇_x H`, mixed control-state inequality constraints with
`BoxControl` KKT characterization and junction conditions, and order-1 pure state constraints with
boundary control laws, trajectory-level multiplier characterization, jump conditions, and
quadratic terminal transversality.

## Main declarations

- `Papers.«arxiv-1610.06655».L2ObjectiveWeights`, `Papers.«arxiv-1610.06655».paperL2Weights`:
  diagonal state and control cost weights `(a₁, a₂, a₃, a₄) = (10, 1, 10, 10)` and
  `(b₁, b₂) = (1, 20)`.
- `Papers.«arxiv-1610.06655».l2RunningCost`, `Papers.«arxiv-1610.06655».l2TerminalCost`,
  `Papers.«arxiv-1610.06655».l2BolzaCost`, `Papers.«arxiv-1610.06655».l2Hamiltonian`,
  `Papers.«arxiv-1610.06655».l2AdjointRhs`,
  `Papers.«arxiv-1610.06655».l2AdjointRhs_eq_neg_fderiv_hamiltonian`: quadratic Bolza cost `J_{L²}`,
  Hamiltonian `H`, and exact state gradient characterization of the `L²` costate equations.
- `Papers.«arxiv-1610.06655».mixedConstraint1`, `Papers.«arxiv-1610.06655».mixedConstraint2`,
  `Papers.«arxiv-1610.06655».mixedAugmentedHamiltonian`,
  `Papers.«arxiv-1610.06655».mixedAdjointRhs`, `Papers.«arxiv-1610.06655».mixedBoundaryUp`,
  `Papers.«arxiv-1610.06655».mixedBoundaryUa`, `Papers.«arxiv-1610.06655».mixedMultiplier1`,
  `Papers.«arxiv-1610.06655».mixedMultiplier2`: mixed control-state inequality constraints,
  augmented Hamiltonian, costate gradient, boundary controls, and Lagrange multipliers.
- `Papers.«arxiv-1610.06655».l2Hamiltonian_mixed_min_iff`,
  `Papers.«arxiv-1610.06655».mixedMultiplier_junction_iff`: `BoxControl` KKT minimization over
  `[0, 0.5 - N] × [0, 0.62 - C_a]` and equivalence of multiplier non-negativity/junction conditions.
- `Papers.«arxiv-1610.06655».pureStateConstraint1`,
  `Papers.«arxiv-1610.06655».pureStateConstraint2`,
  `Papers.«arxiv-1610.06655».pureStateConstraint1TimeDeriv`,
  `Papers.«arxiv-1610.06655».pureStateConstraint2TimeDeriv`,
  `Papers.«arxiv-1610.06655».pureStateBoundaryUp`, `Papers.«arxiv-1610.06655».pureStateBoundaryUa`,
  `Papers.«arxiv-1610.06655».pureStateAugmentedHamiltonian`,
  `Papers.«arxiv-1610.06655».pureStateAdjointRhs`: relative-degree-1 pure state constraints `S₁`,
  `S₂`, boundary controls, and augmented Hamiltonian/adjoint equations.
- `Papers.«arxiv-1610.06655».pureStateMultiplier_eq_of_active_constant_ua`,
  `Papers.«arxiv-1610.06655».pureStateJumpCondition_components`,
  `Papers.«arxiv-1610.06655».l2TerminalTransversality_eq`: trajectory-level multiplier law along an
  active constant-`u_a` boundary arc, costate jump conditions, and terminal transversality
  `λ(t_f) = 2 x(t_f)`.

## Source correspondence

Compiled source `baraOClenhart_041017_JD.tex` (`arXiv:1610.06655`):

- Section 3, equation `(6)` (`\label{Eq:quadObj}`, lines 238–255) and Section 4.2, equations
  `(28)`–`(29)` (`\label{Eq:costL2}`, `\label{eq:hamiltQ}`, lines 595–605):
  `L2ObjectiveWeights`, `paperL2Weights`, `l2RunningCost`, `l2TerminalCost`, `l2BolzaCost`,
  `l2Hamiltonian`, `l2AdjointRhs`.
- Section 4.2.1 (`\label{sec:L2mixed}`, equations `(30)`–`(50)` / `\label{eq:C1}`, `\label{eq:C2}`,
  `\label{eq:augham}`, `\label{adj:mixed}`, `\label{Eq:mix1}`, `\label{Eq:mix2}`,
  `\label{Eq:mu1}`, `\label{Eq:mu2}`, lines 610–682): `mixedConstraint1`, `mixedConstraint2`,
  `mixedAugmentedHamiltonian`, `mixedAdjointRhs`, `mixedBoundaryUp`, `mixedBoundaryUa`,
  `mixedMultiplier1`, `mixedMultiplier2`, `l2FreeControl_eq_of_stationarity`,
  `mixedMultiplier_eq_of_stationarity`, `mixedMultiplier_boundary_formula`,
  `l2Hamiltonian_mixed_min_iff`, `mixedMultiplier_junction_iff`.
- Section 4.2.2 (Remark 4.3, equations `(51)`–`(65)`, lines 703–772):
  `pureStateConstraint1`, `pureStateConstraint2`, `pureStateConstraint1TimeDeriv`,
  `pureStateConstraint2TimeDeriv`, `pureStateBoundaryUp`, `pureStateBoundaryUa`,
  `pureStateAugmentedHamiltonian`, `pureStateAdjointRhs`,
  `pureStateConstraint1_order_one_regular`, `pureStateConstraint2_order_one_regular`,
  `pureStateBoundaryUp_eq_of_active_arc`, `pureStateBoundaryUa_eq_of_active_arc`,
  `l2Hamiltonian_pureBox_min_iff`, `pureStateMultiplier_eq_of_active_constant_ua`,
  `pureStateJumpCondition_components`, `l2TerminalTransversality_eq`.

## Formalization notes

In Section 4.2.2, equation `(60)` (line 748) writes `λ̇₄ = -∂ℋ/∂C_a - λ_{sa}` after `λ_s S(x)`
was already included inside `ℋ` in equations `(57)`–`(58)` (lines 734–735), which double-counts
`-λ_{sa}`; line 750 also writes `∂ℋ/∂u_p = 2 b₂ u_a + λ₄` for `∂ℋ/∂u_a`. `pureStateAdjointRhs`
and `hasDerivAt_pureStateAugmentedHamiltonian_u` use the exact derivatives; see `README.md`
(`## Formalization Notes`).
-/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_1610_06655

/-! ### Quadratic (`L²`) Bolza cost functional, Hamiltonian, and costate gradient -/

/-- Diagonal state weights `(a₁, a₂, a₃, a₄)` and control weights `(b₁, b₂)` for the quadratic
`L²`-type objective functional. -/
@[ext]
structure L2ObjectiveWeights where
  /-- State weight `a₁` on `P²`. -/
  a₁ : ℝ
  /-- State weight `a₂` on `N²`. -/
  a₂ : ℝ
  /-- State weight `a₃` on `D²`. -/
  a₃ : ℝ
  /-- State weight `a₄` on `C_a²`. -/
  a₄ : ℝ
  /-- Control weight `b₁` on `u_p²`. -/
  b₁ : ℝ
  /-- Control weight `b₂` on `u_a²`. -/
  b₂ : ℝ

/-- Paper parameter choice `(a₁, a₂, a₃, a₄) = (10, 1, 10, 10)` and `(b₁, b₂) = (1, 20)` for the
quadratic objective experiments. -/
def paperL2Weights : L2ObjectiveWeights where
  a₁ := 10
  a₂ := 1
  a₃ := 10
  a₄ := 10
  b₁ := 1
  b₂ := 20

lemma paperL2Weights_fields :
    paperL2Weights.a₁ = 10 ∧ paperL2Weights.a₂ = 1 ∧ paperL2Weights.a₃ = 10 ∧
      paperL2Weights.a₄ = 10 ∧ paperL2Weights.b₁ = 1 ∧ paperL2Weights.b₂ = 20 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma paperL2Weights_pos :
    0 < paperL2Weights.a₁ ∧ 0 < paperL2Weights.a₂ ∧ 0 < paperL2Weights.a₃ ∧
      0 < paperL2Weights.a₄ ∧ 0 < paperL2Weights.b₁ ∧ 0 < paperL2Weights.b₂ := by
  rw [paperL2Weights_fields.1, paperL2Weights_fields.2.1, paperL2Weights_fields.2.2.1,
    paperL2Weights_fields.2.2.2.1, paperL2Weights_fields.2.2.2.2.1,
    paperL2Weights_fields.2.2.2.2.2]
  norm_num

/-- Quadratic running cost `x^T A x + u^T B u`. -/
def l2RunningCost (w : L2ObjectiveWeights) (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) : ℝ :=
  w.a₁ * x 0 ^ 2 + w.a₂ * x 1 ^ 2 + w.a₃ * x 2 ^ 2 + w.a₄ * x 3 ^ 2 +
    w.b₁ * u 0 ^ 2 + w.b₂ * u 1 ^ 2

lemma l2RunningCost_def (w : L2ObjectiveWeights) :
    l2RunningCost w = fun x u ↦
      w.a₁ * x 0 ^ 2 + w.a₂ * x 1 ^ 2 + w.a₃ * x 2 ^ 2 + w.a₄ * x 3 ^ 2 +
        w.b₁ * u 0 ^ 2 + w.b₂ * u 1 ^ 2 := by rfl

@[simp, grind =]
lemma l2RunningCost_apply (w : L2ObjectiveWeights) (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) :
    l2RunningCost w x u =
      w.a₁ * x 0 ^ 2 + w.a₂ * x 1 ^ 2 + w.a₃ * x 2 ^ 2 + w.a₄ * x 3 ^ 2 +
        w.b₁ * u 0 ^ 2 + w.b₂ * u 1 ^ 2 := by rfl

/-- Quadratic terminal cost `φ(x(t_f)) = x(t_f)^T x(t_f) = P² + N² + D² + C_a²`. -/
def l2TerminalCost (x : Fin 4 → ℝ) : ℝ :=
  x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2

lemma l2TerminalCost_def :
    l2TerminalCost = fun x ↦ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by rfl

@[simp, grind =]
lemma l2TerminalCost_apply (x : Fin 4 → ℝ) :
    l2TerminalCost x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by rfl

/-- Fréchet derivative `∇φ(x) = (2 P, 2 N, 2 D, 2 C_a)` of `l2TerminalCost`. -/
def l2TerminalCostStateFDeriv (x : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  (2 * x 0) • proj4 0 + (2 * x 1) • proj4 1 + (2 * x 2) • proj4 2 + (2 * x 3) • proj4 3

lemma l2TerminalCostStateFDeriv_apply (x v : Fin 4 → ℝ) :
    l2TerminalCostStateFDeriv x v =
      2 * x 0 * v 0 + 2 * x 1 * v 1 + 2 * x 2 * v 2 + 2 * x 3 * v 3 := by
  change ((2 * x 0) • proj4 0 + (2 * x 1) • proj4 1 + (2 * x 2) • proj4 2 +
    (2 * x 3) • proj4 3) v = _
  simp [add_apply, smul_apply, smul_eq_mul, proj4_apply]

/-- Exact Fréchet differentiability of `l2TerminalCost` (`(65)`). -/
theorem hasFDerivAt_l2TerminalCost (x : Fin 4 → ℝ) :
    HasFDerivAt l2TerminalCost (l2TerminalCostStateFDeriv x) x := by
  have hsq : ∀ i : Fin 4,
      HasFDerivAt (fun y : Fin 4 → ℝ ↦ y i ^ 2) ((2 * x i) • proj4 i) x := fun i ↦ by
    simpa [Nat.add_sub_cancel] using (hasFDerivAt_coord4 i x).pow 2
  have hdef : l2TerminalCostStateFDeriv x =
      (2 * x 0) • proj4 0 + (2 * x 1) • proj4 1 + (2 * x 2) • proj4 2 +
        (2 * x 3) • proj4 3 := by rfl
  rw [hdef]
  exact (((hsq 0).add (hsq 1)).add (hsq 2)).add (hsq 3) |>.congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by rw [l2TerminalCost_apply]; rfl)

lemma l2TerminalCostStateFDeriv_apply_single (x : Fin 4 → ℝ) (i : Fin 4) :
    l2TerminalCostStateFDeriv x (Pi.single i 1) = 2 * x i := by
  rw [l2TerminalCostStateFDeriv_apply]
  fin_cases i <;> simp

/-- Componentwise derivative of `l2TerminalCost` at `x`, yielding the quadratic terminal
transversality vector `λ(t_f) = (2 P(t_f), 2 N(t_f), 2 D(t_f), 2 C_a(t_f))` (`(65)`). -/
theorem l2TerminalTransversality_eq (x : Fin 4 → ℝ) (i : Fin 4) :
    deriv (fun s : ℝ ↦ l2TerminalCost (Function.update x i s)) (x i) = 2 * x i := by
  have hfn : (fun s : ℝ ↦ l2TerminalCost (Function.update x i s)) =
      fun s ↦ s ^ 2 + (l2TerminalCost x - x i ^ 2) := by
    ext s
    fin_cases i <;>
      simp [l2TerminalCost_apply, Function.update_self, Function.update_of_ne] <;> ring
  rw [hfn]
  have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2 + (l2TerminalCost x - x i ^ 2)) (2 * x i) (x i) := by
    simpa using (hasDerivAt_pow 2 (x i)).add_const (l2TerminalCost x - x i ^ 2)
  exact hd.deriv

/-- Quadratic Bolza objective functional
`J_{L²}(x, u) = x(t_f)^T x(t_f) + ∫_0^{t_f} (x(t)^T A x(t) + u(t)^T B u(t)) dt` (`(28)`). -/
def l2BolzaCost (w : L2ObjectiveWeights) (t_f : ℝ)
    (x : ℝ → Fin 4 → ℝ) (u : ℝ → Fin 2 → ℝ) : ℝ :=
  l2TerminalCost (x t_f) + ∫ t in (0 : ℝ)..t_f, l2RunningCost w (x t) (u t)

lemma l2BolzaCost_def (w : L2ObjectiveWeights) (t_f : ℝ) :
    l2BolzaCost w t_f = fun x u ↦
      l2TerminalCost (x t_f) + ∫ t in (0 : ℝ)..t_f, l2RunningCost w (x t) (u t) := by rfl

@[simp, grind =]
lemma l2BolzaCost_apply (w : L2ObjectiveWeights) (t_f : ℝ)
    (x : ℝ → Fin 4 → ℝ) (u : ℝ → Fin 2 → ℝ) :
    l2BolzaCost w t_f x u =
      l2TerminalCost (x t_f) + ∫ t in (0 : ℝ)..t_f, l2RunningCost w (x t) (u t) := by rfl

/-- Quadratic Pontryagin Hamiltonian
`H(x, u, λ) = x^T A x + u^T B u + λ^T (f(x) + g(x) u)` (`(29)`). -/
def l2Hamiltonian (θ : ImmuneParams) (w : L2ObjectiveWeights)
    (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) (lam : Fin 4 → ℝ) : ℝ :=
  l2RunningCost w x u + ∑ i : Fin 4, lam i * immuneVectorField θ x u i

lemma l2Hamiltonian_def (θ : ImmuneParams) (w : L2ObjectiveWeights) :
    l2Hamiltonian θ w = fun x u lam ↦
      l2RunningCost w x u + ∑ i : Fin 4, lam i * immuneVectorField θ x u i := by rfl

@[simp, grind =]
lemma l2Hamiltonian_apply (θ : ImmuneParams) (w : L2ObjectiveWeights)
    (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) (lam : Fin 4 → ℝ) :
    l2Hamiltonian θ w x u lam =
      l2RunningCost w x u + ∑ i : Fin 4, lam i * immuneVectorField θ x u i := by rfl

/-- State-dependent linearized `L¹` weights `(2 a₁ x₀, 2 a₂ x₁, 2 a₃ x₂, 2 a₄ x₃, 0, 0)`
representing `∇_x (x^T A x)` at `x`. -/
def l2LinearWeightsAt (w : L2ObjectiveWeights) (x : Fin 4 → ℝ) : L1ObjectiveWeights where
  a₁ := 2 * w.a₁ * x 0
  a₂ := 2 * w.a₂ * x 1
  a₃ := 2 * w.a₃ * x 2
  a₄ := 2 * w.a₄ * x 3
  b₁ := 0
  b₂ := 0

/-- State Fréchet derivative `2 x^T A` of `l2RunningCost w · u` at `x`. -/
def l2RunningCostStateFDeriv (w : L2ObjectiveWeights) (x : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  l1RunningCostStateFDeriv (l2LinearWeightsAt w x)

lemma l2RunningCostStateFDeriv_apply (w : L2ObjectiveWeights) (x v : Fin 4 → ℝ) :
    l2RunningCostStateFDeriv w x v =
      2 * w.a₁ * x 0 * v 0 + 2 * w.a₂ * x 1 * v 1 +
        2 * w.a₃ * x 2 * v 2 + 2 * w.a₄ * x 3 * v 3 := by
  change l1RunningCostStateFDeriv (l2LinearWeightsAt w x) v = _
  rw [l1RunningCostStateFDeriv_apply]
  rfl

lemma hasFDerivAt_l2RunningCost (w : L2ObjectiveWeights) (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) :
    HasFDerivAt (fun y : Fin 4 → ℝ ↦ l2RunningCost w y u)
      (l2RunningCostStateFDeriv w x) x := by
  have hsq : ∀ i : Fin 4, (c : ℝ) →
      HasFDerivAt (fun y : Fin 4 → ℝ ↦ c * y i ^ 2) ((2 * c * x i) • proj4 i) x :=
    fun i c ↦ by
      refine ((hasFDerivAt_coord4 i x).pow 2).const_mul c |>.congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [smul_apply, smul_eq_mul, proj4_apply]; ring
  have hadd := ((((hsq 0 w.a₁).add (hsq 1 w.a₂)).add (hsq 2 w.a₃)).add (hsq 3 w.a₄)).add_const
    (w.b₁ * u 0 ^ 2 + w.b₂ * u 1 ^ 2)
  refine hadd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_) |>.congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  · rw [l2RunningCost_apply]; simp only [Pi.add_apply]; ring
  · rw [l2RunningCostStateFDeriv_apply]
    simp only [add_apply, smul_apply, smul_eq_mul, proj4_apply]

/-- State Fréchet derivative `∇_x H(x, ·, λ)` of `l2Hamiltonian`. -/
def l2HamiltonianStateFDeriv (θ : ImmuneParams) (w : L2ObjectiveWeights)
    (x lam : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  l1HamiltonianStateFDeriv θ (l2LinearWeightsAt w x) x lam

lemma l2HamiltonianStateFDeriv_apply (θ : ImmuneParams) (w : L2ObjectiveWeights)
    (x lam v : Fin 4 → ℝ) :
    l2HamiltonianStateFDeriv θ w x lam v =
      l2RunningCostStateFDeriv w x v + ∑ i : Fin 4, lam i * reducedDriftFDeriv θ x i v := by
  change l1HamiltonianStateFDeriv θ (l2LinearWeightsAt w x) x lam v = _
  rw [l1HamiltonianStateFDeriv_apply]
  rfl

/-- Exact costate right-hand side `-∇_x H_{L²}(x, u, λ)` for the quadratic Hamiltonian. -/
def l2AdjointRhs (θ : ImmuneParams) (w : L2ObjectiveWeights)
    (x lam : Fin 4 → ℝ) : Fin 4 → ℝ :=
  l1AdjointRhs θ (l2LinearWeightsAt w x) x lam

lemma l2AdjointRhs_apply (θ : ImmuneParams) (w : L2ObjectiveWeights)
    (x lam : Fin 4 → ℝ) (i : Fin 4) :
    l2AdjointRhs θ w x lam i = l1AdjointRhs θ (l2LinearWeightsAt w x) x lam i := by rfl

lemma hasFDerivAt_l2Hamiltonian (θ : ImmuneParams) (w : L2ObjectiveWeights)
    {x : Fin 4 → ℝ} (hsafe : IsSafeImmuneState θ x) (u : Fin 2 → ℝ) (lam : Fin 4 → ℝ) :
    HasFDerivAt (fun y : Fin 4 → ℝ ↦ l2Hamiltonian θ w y u lam)
      (l2HamiltonianStateFDeriv θ w x lam) x := by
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
  have hdef : l2HamiltonianStateFDeriv θ w x lam =
      l2RunningCostStateFDeriv w x + ∑ i : Fin 4, lam i • reducedDriftFDeriv θ x i := by
    ext v
    rw [l2HamiltonianStateFDeriv_apply, add_apply, sum_apply]
    simp [smul_eq_mul]
  have hadd := ((hasFDerivAt_l2RunningCost w x u).add hsum).congr_fderiv hdef.symm
  refine hadd.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_isSafeImmuneState θ).mem_nhds hsafe] with y hy
  simp only [l2Hamiltonian_apply, immuneVectorField_eq_reduced_of_safe θ hy u, Pi.add_apply]

/-- On the non-negative octant, the `i`-th partial derivative of `l2Hamiltonian` equals
`-l2AdjointRhs θ w x lam i`. -/
theorem l2AdjointRhs_eq_neg_fderiv_hamiltonian (θ : ImmuneParams) (w : L2ObjectiveWeights)
    {x : Fin 4 → ℝ} (hx : ∀ i : Fin 4, 0 ≤ x i) (u : Fin 2 → ℝ) (lam : Fin 4 → ℝ) :
    HasFDerivAt (fun y : Fin 4 → ℝ ↦ l2Hamiltonian θ w y u lam)
        (l2HamiltonianStateFDeriv θ w x lam) x ∧
      ∀ i : Fin 4, l2HamiltonianStateFDeriv θ w x lam (Pi.single i 1) =
        -l2AdjointRhs θ w x lam i :=
  ⟨hasFDerivAt_l2Hamiltonian θ w (isSafeImmuneState_of_nonneg θ hx) u lam,
    fun i ↦ l1HamiltonianStateFDeriv_apply_single θ (l2LinearWeightsAt w x) x lam i⟩

/-! ### Mixed control-state inequality constraints (`Section 4.2.1`) -/

/-- First mixed control-state constraint `C₁(N, u_p) = u_p + N - 0.5 ≤ 0` (`(30)`). -/
def mixedConstraint1 (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) : ℝ :=
  u 0 + x 1 - 0.5

@[simp, grind =]
lemma mixedConstraint1_apply (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) :
    mixedConstraint1 x u = u 0 + x 1 - 0.5 := by rfl

/-- Second mixed control-state constraint `C₂(C_a, u_a) = u_a + C_a - 0.62 ≤ 0` (`(31)`). -/
def mixedConstraint2 (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) : ℝ :=
  u 1 + x 3 - 0.62

@[simp, grind =]
lemma mixedConstraint2_apply (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) :
    mixedConstraint2 x u = u 1 + x 3 - 0.62 := by rfl

/-- Regularity of the mixed constraints: `∂C₁/∂u_p = 1 ≠ 0` and `∂C₂/∂u_a = 1 ≠ 0`. -/
theorem mixedConstraints_regular (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) :
    HasDerivAt (fun up ↦ mixedConstraint1 x (fun j ↦ if j = 0 then up else u 1)) 1 (u 0) ∧
      HasDerivAt (fun ua ↦ mixedConstraint2 x (fun j ↦ if j = 0 then u 0 else ua)) 1 (u 1) :=
  ⟨by simpa [mixedConstraint1_apply] using ((hasDerivAt_id (u 0)).add_const (x 1)).sub_const 0.5,
   by simpa [mixedConstraint2_apply] using ((hasDerivAt_id (u 1)).add_const (x 3)).sub_const 0.62⟩

/-- Augmented Hamiltonian for mixed control-state and control non-negativity constraints (`(33)`):
`ℋ(x, u, λ, μ) = H(x, u, λ) + μ₁ C₁(N, u_p) + μ₂ C₂(C_a, u_a) - μ₃ u_p - μ₄ u_a`. -/
def mixedAugmentedHamiltonian (θ : ImmuneParams) (w : L2ObjectiveWeights)
    (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) (lam mu : Fin 4 → ℝ) : ℝ :=
  l2Hamiltonian θ w x u lam +
    mu 0 * mixedConstraint1 x u + mu 1 * mixedConstraint2 x u -
    mu 2 * u 0 - mu 3 * u 1

@[simp, grind =]
lemma mixedAugmentedHamiltonian_apply (θ : ImmuneParams) (w : L2ObjectiveWeights)
    (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) (lam mu : Fin 4 → ℝ) :
    mixedAugmentedHamiltonian θ w x u lam mu =
      l2Hamiltonian θ w x u lam +
        mu 0 * mixedConstraint1 x u + mu 1 * mixedConstraint2 x u -
        mu 2 * u 0 - mu 3 * u 1 := by rfl

/-- Boundary pro-inflammatory control `u_{p_b} = 0.5 - N` along `C₁(N, u_p) = 0` (`(39)`). -/
def mixedBoundaryUp (x : Fin 4 → ℝ) : ℝ :=
  0.5 - x 1

@[simp, grind =]
lemma mixedBoundaryUp_apply (x : Fin 4 → ℝ) : mixedBoundaryUp x = 0.5 - x 1 := by rfl

/-- Boundary anti-inflammatory control `u_{a_b} = 0.62 - C_a` along `C₂(C_a, u_a) = 0` (`(40)`). -/
def mixedBoundaryUa (x : Fin 4 → ℝ) : ℝ :=
  0.62 - x 3

@[simp, grind =]
lemma mixedBoundaryUa_apply (x : Fin 4 → ℝ) : mixedBoundaryUa x = 0.62 - x 3 := by rfl

/-- Mixed-constraint multiplier `μ₁ = -2 b₁ u_p - λ₂` when `u_p > 0` (`μ₃ = 0`) (`(43)`). -/
def mixedMultiplier1 (w : L2ObjectiveWeights) (u_p lam₂ : ℝ) : ℝ :=
  -2 * w.b₁ * u_p - lam₂

@[simp, grind =]
lemma mixedMultiplier1_apply (w : L2ObjectiveWeights) (u_p lam₂ : ℝ) :
    mixedMultiplier1 w u_p lam₂ = -2 * w.b₁ * u_p - lam₂ := by rfl

/-- Mixed-constraint multiplier `μ₂ = -2 b₂ u_a - λ₄` when `u_a > 0` (`μ₄ = 0`) (`(44)`). -/
def mixedMultiplier2 (w : L2ObjectiveWeights) (u_a lam₄ : ℝ) : ℝ :=
  -2 * w.b₂ * u_a - lam₄

@[simp, grind =]
lemma mixedMultiplier2_apply (w : L2ObjectiveWeights) (u_a lam₄ : ℝ) :
    mixedMultiplier2 w u_a lam₄ = -2 * w.b₂ * u_a - lam₄ := by rfl

/-- Costate right-hand side `-∇_x ℋ` for the mixed-constraint augmented Hamiltonian (`(35)`–`(37)`):
`λ̇₁ = -∂H/∂P`, `λ̇₂ = -∂H/∂N - μ₁`, `λ̇₃ = -∂H/∂D`, `λ̇₄ = -∂H/∂C_a - μ₂`. -/
def mixedAdjointRhs (θ : ImmuneParams) (w : L2ObjectiveWeights)
    (x lam mu : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => l2AdjointRhs θ w x lam 0
  | 1 => l2AdjointRhs θ w x lam 1 - mu 0
  | 2 => l2AdjointRhs θ w x lam 2
  | 3 => l2AdjointRhs θ w x lam 3 - mu 1

lemma mixedAdjointRhs_apply (θ : ImmuneParams) (w : L2ObjectiveWeights)
    (x lam mu : Fin 4 → ℝ) :
    mixedAdjointRhs θ w x lam mu 0 = l2AdjointRhs θ w x lam 0 ∧
    mixedAdjointRhs θ w x lam mu 1 = l2AdjointRhs θ w x lam 1 - mu 0 ∧
    mixedAdjointRhs θ w x lam mu 2 = l2AdjointRhs θ w x lam 2 ∧
    mixedAdjointRhs θ w x lam mu 3 = l2AdjointRhs θ w x lam 3 - mu 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Exact state gradient verification `-∇_x ℋ(x, u, λ, μ) = mixedAdjointRhs θ w x lam mu` on the
non-negative octant (`(35)`–`(37)`). -/
theorem mixedAdjointRhs_eq_neg_fderiv_augmented (θ : ImmuneParams) (w : L2ObjectiveWeights)
    {x : Fin 4 → ℝ} (hx : ∀ i : Fin 4, 0 ≤ x i) (u : Fin 2 → ℝ) (lam mu : Fin 4 → ℝ) :
    ∃ D : (Fin 4 → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun y : Fin 4 → ℝ ↦ mixedAugmentedHamiltonian θ w y u lam mu) D x ∧
        ∀ i : Fin 4, D (Pi.single i 1) = -mixedAdjointRhs θ w x lam mu i := by
  obtain ⟨hH, hH_eq⟩ := l2AdjointRhs_eq_neg_fderiv_hamiltonian θ w hx u lam
  let D : (Fin 4 → ℝ) →L[ℝ] ℝ :=
    l2HamiltonianStateFDeriv θ w x lam + mu 0 • proj4 1 + mu 1 • proj4 3
  refine ⟨D, ?_, fun i ↦ ?_⟩
  · have hC1 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ mu 0 * mixedConstraint1 y u)
        (mu 0 • proj4 1) x := by
      have h := (((hasFDerivAt_coord4 1 x).const_add (u 0)).sub_const 0.5).const_mul (mu 0)
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
      simp only [mixedConstraint1_apply]
    have hC2 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ mu 1 * mixedConstraint2 y u)
        (mu 1 • proj4 3) x := by
      have h := (((hasFDerivAt_coord4 3 x).const_add (u 1)).sub_const 0.62).const_mul (mu 1)
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
      simp only [mixedConstraint2_apply]
    exact (((hH.add hC1).add hC2).sub_const (mu 2 * u 0 + mu 3 * u 1)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by
        simp only [mixedAugmentedHamiltonian_apply, Pi.add_apply]; ring)
  · have hD : D (Pi.single i 1) =
        l2HamiltonianStateFDeriv θ w x lam (Pi.single i 1) +
          mu 0 * (Pi.single i 1 : Fin 4 → ℝ) 1 +
          mu 1 * (Pi.single i 1 : Fin 4 → ℝ) 3 := by
      simp [D, add_apply, smul_apply, smul_eq_mul, proj4_apply]
    rw [hD, hH_eq i]
    fin_cases i
    · simp [mixedAdjointRhs]
    · simp [mixedAdjointRhs]; ring
    · simp [mixedAdjointRhs]
    · simp [mixedAdjointRhs]; ring

/-- Exact stationarity derivatives `∂ℋ/∂u_p` and `∂ℋ/∂u_a` of `mixedAugmentedHamiltonian`. -/
theorem hasDerivAt_mixedAugmentedHamiltonian_u (θ : ImmuneParams) (w : L2ObjectiveWeights)
    (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) (lam mu : Fin 4 → ℝ) :
    HasDerivAt (fun up ↦ mixedAugmentedHamiltonian θ w x (fun j ↦ if j = 0 then up else u 1)
      lam mu) (2 * w.b₁ * u 0 + lam 1 + mu 0 - mu 2) (u 0) ∧
    HasDerivAt (fun ua ↦ mixedAugmentedHamiltonian θ w x (fun j ↦ if j = 0 then u 0 else ua)
      lam mu) (2 * w.b₂ * u 1 + lam 3 + mu 1 - mu 3) (u 1) := by
  constructor
  · let c₀ : ℝ := w.a₁ * x 0 ^ 2 + w.a₂ * x 1 ^ 2 + w.a₃ * x 2 ^ 2 + w.a₄ * x 3 ^ 2 +
      w.b₂ * u 1 ^ 2 + lam 0 * immuneDrift θ x 0 + lam 1 * immuneDrift θ x 1 +
      lam 2 * immuneDrift θ x 2 + lam 3 * (immuneDrift θ x 3 + u 1) +
      mu 0 * (x 1 - 0.5) + mu 1 * (u 1 + x 3 - 0.62) - mu 3 * u 1
    have hfn : (fun up ↦ mixedAugmentedHamiltonian θ w x (fun j ↦ if j = 0 then up else u 1)
        lam mu) = fun up ↦ w.b₁ * up ^ 2 + (lam 1 + mu 0 - mu 2) * up + c₀ := by
      ext up; dsimp only [c₀]
      rw [mixedAugmentedHamiltonian_apply, l2Hamiltonian_apply, l2RunningCost_apply,
        mixedConstraint1_apply, mixedConstraint2_apply, Fin.sum_univ_four,
        immuneVectorField_zero_eq, immuneVectorField_one_eq, immuneVectorField_two_eq,
        immuneVectorField_three_eq, immuneDrift_zero, immuneDrift_one, immuneDrift_two,
        immuneDrift_three]
      simp only [↓reduceIte, one_ne_zero]; ring
    rw [hfn]
    have hd := (((hasDerivAt_pow 2 (u 0)).const_mul w.b₁).add
      ((hasDerivAt_id (u 0)).const_mul (lam 1 + mu 0 - mu 2))).add_const c₀
    convert hd using 1
    · simp
    · ring
  · let c₁ : ℝ := w.a₁ * x 0 ^ 2 + w.a₂ * x 1 ^ 2 + w.a₃ * x 2 ^ 2 + w.a₄ * x 3 ^ 2 +
      w.b₁ * u 0 ^ 2 + lam 0 * immuneDrift θ x 0 + lam 1 * (immuneDrift θ x 1 + u 0) +
      lam 2 * immuneDrift θ x 2 + lam 3 * immuneDrift θ x 3 +
      mu 0 * (u 0 + x 1 - 0.5) + mu 1 * (x 3 - 0.62) - mu 2 * u 0
    have hfn : (fun ua ↦ mixedAugmentedHamiltonian θ w x (fun j ↦ if j = 0 then u 0 else ua)
        lam mu) = fun ua ↦ w.b₂ * ua ^ 2 + (lam 3 + mu 1 - mu 3) * ua + c₁ := by
      ext ua; dsimp only [c₁]
      rw [mixedAugmentedHamiltonian_apply, l2Hamiltonian_apply, l2RunningCost_apply,
        mixedConstraint1_apply, mixedConstraint2_apply, Fin.sum_univ_four,
        immuneVectorField_zero_eq, immuneVectorField_one_eq, immuneVectorField_two_eq,
        immuneVectorField_three_eq, immuneDrift_zero, immuneDrift_one, immuneDrift_two,
        immuneDrift_three]
      simp only [↓reduceIte, one_ne_zero]; ring
    rw [hfn]
    have hd := (((hasDerivAt_pow 2 (u 1)).const_mul w.b₂).add
      ((hasDerivAt_id (u 1)).const_mul (lam 3 + mu 1 - mu 3))).add_const c₁
    convert hd using 1
    · simp
    · ring

/-- On free interior arcs (`μ = 0`, `b₁ ≠ 0`, `b₂ ≠ 0`), stationarity `∂ℋ/∂u = 0` yields
`u_p = -λ₂ / (2 b₁)` and `u_a = -λ₄ / (2 b₂)` (`(41)`–`(42)`). -/
theorem l2FreeControl_eq_of_stationarity (w : L2ObjectiveWeights) {u : Fin 2 → ℝ}
    {lam : Fin 4 → ℝ} (hb₁ : w.b₁ ≠ 0) (hb₂ : w.b₂ ≠ 0)
    (hstat₁ : 2 * w.b₁ * u 0 + lam 1 = 0) (hstat₂ : 2 * w.b₂ * u 1 + lam 3 = 0) :
    u 0 = -lam 1 / (2 * w.b₁) ∧ u 1 = -lam 3 / (2 * w.b₂) :=
  ⟨by rw [eq_div_iff (mul_ne_zero two_ne_zero hb₁)]; linarith,
   by rw [eq_div_iff (mul_ne_zero two_ne_zero hb₂)]; linarith⟩

/-- Whenever the lower control bounds are inactive (`μ₃ = μ₄ = 0`), stationarity `∂ℋ/∂u = 0` gives
`μ₁ = -2 b₁ u_p - λ₂`, `μ₂ = -2 b₂ u_a - λ₄`, `u_p = -(λ₂ + μ₁) / (2 b₁)`, and
`u_a = -(λ₄ + μ₂) / (2 b₂)` (`(43)`–`(44)`, `(47)`–`(48)`). -/
theorem mixedMultiplier_eq_of_stationarity (w : L2ObjectiveWeights)
    {u : Fin 2 → ℝ} {lam mu : Fin 4 → ℝ}
    (hb₁ : w.b₁ ≠ 0) (hb₂ : w.b₂ ≠ 0)
    (hmu₂ : mu 2 = 0) (hmu₃ : mu 3 = 0)
    (hstat₁ : 2 * w.b₁ * u 0 + lam 1 + mu 0 - mu 2 = 0)
    (hstat₂ : 2 * w.b₂ * u 1 + lam 3 + mu 1 - mu 3 = 0) :
    mu 0 = mixedMultiplier1 w (u 0) (lam 1) ∧
    mu 1 = mixedMultiplier2 w (u 1) (lam 3) ∧
    u 0 = -(lam 1 + mu 0) / (2 * w.b₁) ∧
    u 1 = -(lam 3 + mu 1) / (2 * w.b₂) := by
  rw [hmu₂] at hstat₁; rw [hmu₃] at hstat₂
  refine ⟨by rw [mixedMultiplier1_apply]; linarith,
    by rw [mixedMultiplier2_apply]; linarith, ?_, ?_⟩
  · rw [eq_div_iff (mul_ne_zero two_ne_zero hb₁)]; linarith
  · rw [eq_div_iff (mul_ne_zero two_ne_zero hb₂)]; linarith

/-- Along active boundary arcs `C₁ = 0` (`u_p = 0.5 - N`) and `C₂ = 0` (`u_a = 0.62 - C_a`),
`μ₁ = -2 b₁ (0.5 - N) - λ₂` and `μ₂ = -2 b₂ (0.62 - C_a) - λ₄` (`(45)`–`(46)`). -/
theorem mixedMultiplier_boundary_formula (w : L2ObjectiveWeights)
    {x : Fin 4 → ℝ} {u : Fin 2 → ℝ} {lam : Fin 4 → ℝ}
    (hC₁ : mixedConstraint1 x u = 0) (hC₂ : mixedConstraint2 x u = 0) :
    u 0 = mixedBoundaryUp x ∧
    u 1 = mixedBoundaryUa x ∧
    mixedMultiplier1 w (u 0) (lam 1) = -2 * w.b₁ * (0.5 - x 1) - lam 1 ∧
    mixedMultiplier2 w (u 1) (lam 3) = -2 * w.b₂ * (0.62 - x 3) - lam 3 := by
  have hu0 : u 0 = mixedBoundaryUp x := by
    rw [mixedConstraint1_apply] at hC₁; rw [mixedBoundaryUp_apply]; linarith
  have hu1 : u 1 = mixedBoundaryUa x := by
    rw [mixedConstraint2_apply] at hC₂; rw [mixedBoundaryUa_apply]; linarith
  exact ⟨hu0, hu1,
    by rw [hu0, mixedMultiplier1_apply, mixedBoundaryUp_apply],
    by rw [hu1, mixedMultiplier2_apply, mixedBoundaryUa_apply]⟩

private lemma l2Hamiltonian_eq_quadObjectives (θ : ImmuneParams) (w : L2ObjectiveWeights)
    (x lam : Fin 4 → ℝ) (v : Fin 2 → ℝ) :
    l2Hamiltonian θ w x v lam =
      Dynamics.quadControlObjective w.b₁ (-lam 1)
        (w.a₁ * x 0 ^ 2 + w.a₂ * x 1 ^ 2 + w.a₃ * x 2 ^ 2 + w.a₄ * x 3 ^ 2 +
          ∑ i : Fin 4, lam i * immuneDrift θ x i) (v 0) +
      Dynamics.quadControlObjective w.b₂ (-lam 3) 0 (v 1) := by
  rw [l2Hamiltonian_apply, l2RunningCost_apply, Dynamics.quadControlObjective_apply,
    Dynamics.quadControlObjective_apply, Fin.sum_univ_four, Fin.sum_univ_four,
    immuneVectorField_zero_eq, immuneVectorField_one_eq, immuneVectorField_two_eq,
    immuneVectorField_three_eq, immuneDrift_zero, immuneDrift_one, immuneDrift_two,
    immuneDrift_three]
  ring

private lemma l2Hamiltonian_box_min_iff (θ : ImmuneParams) (w : L2ObjectiveWeights)
    (x lam : Fin 4 → ℝ) {u₁ u₂ : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂)
    (hb₁ : 0 < w.b₁) (hb₂ : 0 < w.b₂) {v : Fin 2 → ℝ}
    (hv0 : v 0 ∈ Icc 0 u₁) (hv1 : v 1 ∈ Icc 0 u₂) :
    (∀ u : Fin 2 → ℝ, u 0 ∈ Icc 0 u₁ → u 1 ∈ Icc 0 u₂ →
      l2Hamiltonian θ w x v lam ≤ l2Hamiltonian θ w x u lam) ↔
    v 0 = Dynamics.quadControlMinimizer hu₁ w.b₁ (-lam 1) ∧
      v 1 = Dynamics.quadControlMinimizer hu₂ w.b₂ (-lam 3) := by
  let c₀ : ℝ := w.a₁ * x 0 ^ 2 + w.a₂ * x 1 ^ 2 + w.a₃ * x 2 ^ 2 + w.a₄ * x 3 ^ 2 +
    ∑ i : Fin 4, lam i * immuneDrift θ x i
  constructor
  · intro hmin
    have h0 : IsMinOn (Dynamics.quadControlObjective w.b₁ (-lam 1) c₀) (Icc 0 u₁) (v 0) := by
      intro a ha
      have h := hmin (fun j ↦ if j = 0 then a else v 1) ha hv1
      rw [l2Hamiltonian_eq_quadObjectives θ w x lam v,
        l2Hamiltonian_eq_quadObjectives θ w x lam (fun j ↦ if j = 0 then a else v 1)] at h
      simp only [↓reduceIte, one_ne_zero] at h
      exact le_of_add_le_add_right h
    have h1 : IsMinOn (Dynamics.quadControlObjective w.b₂ (-lam 3) 0) (Icc 0 u₂) (v 1) := by
      intro b hb
      have h := hmin (fun j ↦ if j = 0 then v 0 else b) hv0 hb
      rw [l2Hamiltonian_eq_quadObjectives θ w x lam v,
        l2Hamiltonian_eq_quadObjectives θ w x lam (fun j ↦ if j = 0 then v 0 else b)] at h
      simp only [↓reduceIte, one_ne_zero] at h
      exact le_of_add_le_add_left h
    exact ⟨(Dynamics.isMinOn_quadControlObjective_iff hu₁ hb₁ hv0).mp h0,
      (Dynamics.isMinOn_quadControlObjective_iff hu₂ hb₂ hv1).mp h1⟩
  · rintro ⟨hv0_eq, hv1_eq⟩ u hu0 hu1'
    rw [l2Hamiltonian_eq_quadObjectives θ w x lam v,
      l2Hamiltonian_eq_quadObjectives θ w x lam u]
    have h0 :=
      (Dynamics.isMinOn_quadControlObjective_iff (c := c₀) hu₁ hb₁ hv0).mpr hv0_eq hu0
    have h1 :=
      (Dynamics.isMinOn_quadControlObjective_iff (c := 0) hu₂ hb₂ hv1).mpr hv1_eq hu1'
    exact add_le_add h0 h1

/-- **KKT box minimization for the mixed-constrained quadratic Hamiltonian (`Section 4.2.1`).**
Over the mixed-constraint box `[0, 0.5 - N] × [0, 0.62 - C_a]`, minimizing `l2Hamiltonian` is
equivalent to matching `Dynamics.quadControlMinimizer` coordinatewise. -/
theorem l2Hamiltonian_mixed_min_iff (θ : ImmuneParams) (w : L2ObjectiveWeights)
    (x lam : Fin 4 → ℝ) (hx1 : 0 ≤ 0.5 - x 1) (hx3 : 0 ≤ 0.62 - x 3)
    (hb₁ : 0 < w.b₁) (hb₂ : 0 < w.b₂) {v : Fin 2 → ℝ}
    (hv0 : v 0 ∈ Icc 0 (0.5 - x 1)) (hv1 : v 1 ∈ Icc 0 (0.62 - x 3)) :
    (∀ u : Fin 2 → ℝ, 0 ≤ u 0 → mixedConstraint1 x u ≤ 0 →
      0 ≤ u 1 → mixedConstraint2 x u ≤ 0 →
      l2Hamiltonian θ w x v lam ≤ l2Hamiltonian θ w x u lam) ↔
    v 0 = Dynamics.quadControlMinimizer hx1 w.b₁ (-lam 1) ∧
      v 1 = Dynamics.quadControlMinimizer hx3 w.b₂ (-lam 3) := by
  have hequiv :
      (∀ u : Fin 2 → ℝ, 0 ≤ u 0 → mixedConstraint1 x u ≤ 0 →
        0 ≤ u 1 → mixedConstraint2 x u ≤ 0 →
        l2Hamiltonian θ w x v lam ≤ l2Hamiltonian θ w x u lam) ↔
      (∀ u : Fin 2 → ℝ, u 0 ∈ Icc 0 (0.5 - x 1) → u 1 ∈ Icc 0 (0.62 - x 3) →
        l2Hamiltonian θ w x v lam ≤ l2Hamiltonian θ w x u lam) :=
    ⟨fun h u hu0 hu1 ↦ h u hu0.1 (by rw [mixedConstraint1_apply]; linarith [hu0.2])
      hu1.1 (by rw [mixedConstraint2_apply]; linarith [hu1.2]),
     fun h u hu0 hC1 hu1 hC2 ↦
      h u ⟨hu0, by rw [mixedConstraint1_apply] at hC1; linarith⟩
        ⟨hu1, by rw [mixedConstraint2_apply] at hC2; linarith⟩⟩
  rw [hequiv]
  exact l2Hamiltonian_box_min_iff θ w x lam hx1 hx3 hb₁ hb₂ hv0 hv1

/-- **Mixed-constraint saturation, complementarity, and junction characterization (`(45)`–`(50)`).**
For `N < 0.5` and `C_a < 0.62`, saturation at the upper boundary equals non-negativity of the
mixed multiplier `μ₁, μ₂ ≥ 0`, and the switching junction `μ_i = 0` matches the free control with
the boundary control. -/
theorem mixedMultiplier_junction_iff (w : L2ObjectiveWeights)
    {x lam : Fin 4 → ℝ} (hx1 : x 1 < 0.5) (hx3 : x 3 < 0.62)
    (hb₁ : 0 < w.b₁) (hb₂ : 0 < w.b₂) :
    (Dynamics.quadControlMinimizer (sub_pos.mpr hx1).le w.b₁ (-lam 1) = mixedBoundaryUp x ↔
      0 ≤ mixedMultiplier1 w (0.5 - x 1) (lam 1)) ∧
    (Dynamics.quadControlMinimizer (sub_pos.mpr hx3).le w.b₂ (-lam 3) = mixedBoundaryUa x ↔
      0 ≤ mixedMultiplier2 w (0.62 - x 3) (lam 3)) ∧
    (mixedMultiplier1 w (0.5 - x 1) (lam 1) = 0 ↔
      -lam 1 / (2 * w.b₁) = mixedBoundaryUp x) ∧
    (mixedMultiplier2 w (0.62 - x 3) (lam 3) = 0 ↔
      -lam 3 / (2 * w.b₂) = mixedBoundaryUa x) := by
  have hlt1 : (0 : ℝ) < 0.5 - x 1 := sub_pos.mpr hx1
  have hlt3 : (0 : ℝ) < 0.62 - x 3 := sub_pos.mpr hx3
  have hne1 : 2 * w.b₁ ≠ 0 := mul_ne_zero (two_ne_zero (α := ℝ)) hb₁.ne'
  have hne2 : 2 * w.b₂ ≠ 0 := mul_ne_zero (two_ne_zero (α := ℝ)) hb₂.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mixedBoundaryUp_apply, Dynamics.quadControlMinimizer_eq_right_iff hlt1 hb₁,
      mixedMultiplier1_apply]
    constructor <;> intro h <;> linarith
  · rw [mixedBoundaryUa_apply, Dynamics.quadControlMinimizer_eq_right_iff hlt3 hb₂,
      mixedMultiplier2_apply]
    constructor <;> intro h <;> linarith
  · rw [mixedMultiplier1_apply, mixedBoundaryUp_apply]
    constructor <;> intro h
    · rw [div_eq_iff hne1]; linarith
    · rw [div_eq_iff hne1] at h; linarith
  · rw [mixedMultiplier2_apply, mixedBoundaryUa_apply]
    constructor <;> intro h
    · rw [div_eq_iff hne2]; linarith
    · rw [div_eq_iff hne2] at h; linarith

/-! ### Pure state and control constraints (`Section 4.2.2`) -/

/-- First pure state constraint `S₁(N) = N - 0.5 ≤ 0` (`(51)`). -/
def pureStateConstraint1 (x : Fin 4 → ℝ) : ℝ :=
  x 1 - 0.5

@[simp, grind =]
lemma pureStateConstraint1_apply (x : Fin 4 → ℝ) : pureStateConstraint1 x = x 1 - 0.5 := by rfl

/-- Second pure state constraint `S₂(C_a) = C_a - 0.62 ≤ 0` (`(52)`). -/
def pureStateConstraint2 (x : Fin 4 → ℝ) : ℝ :=
  x 3 - 0.62

@[simp, grind =]
lemma pureStateConstraint2_apply (x : Fin 4 → ℝ) : pureStateConstraint2 x = x 3 - 0.62 := by rfl

/-- First time derivative `Ṡ₁(x, u_p) = Ṅ` (`Remark 4.3`, line 723). -/
def pureStateConstraint1TimeDeriv (θ : ImmuneParams) (x : Fin 4 → ℝ) (u_p : ℝ) : ℝ :=
  reducedImmuneDrift θ.toReducedParams x 1 + u_p

@[simp, grind =]
lemma pureStateConstraint1TimeDeriv_apply (θ : ImmuneParams) (x : Fin 4 → ℝ) (u_p : ℝ) :
    pureStateConstraint1TimeDeriv θ x u_p = reducedImmuneDrift θ.toReducedParams x 1 + u_p := by
  rfl

/-- First time derivative `Ṡ₂(x, u_a) = Ċ_a` along the rearranged immune dynamics (`(54)`). -/
def pureStateConstraint2TimeDeriv (θ : ImmuneParams) (x : Fin 4 → ℝ) (u_a : ℝ) : ℝ :=
  reducedImmuneDrift θ.toReducedParams x 3 + u_a

@[simp, grind =]
lemma pureStateConstraint2TimeDeriv_apply (θ : ImmuneParams) (x : Fin 4 → ℝ) (u_a : ℝ) :
    pureStateConstraint2TimeDeriv θ x u_a = reducedImmuneDrift θ.toReducedParams x 3 + u_a := by
  rfl

/-- Boundary pro-inflammatory control `u_{p_b}` maintaining `N(t) ≡ 0.5`
(`Ṡ₁ = 0`, `Remark 4.3`). -/
def pureStateBoundaryUp (θ : ImmuneParams) (x : Fin 4 → ℝ) : ℝ :=
  let ρ := θ.toReducedParams;
  -(ρ.h * x 0 + ρ.i * 0.5 + ρ.j * x 2) /
      (ρ.k * x 0 + ρ.l * 0.5 + ρ.m * x 2 + ρ.n * x 3 ^ 2 + ρ.o) +
    0.5 * ρ.p

lemma pureStateBoundaryUp_apply (θ : ImmuneParams) (x : Fin 4 → ℝ) :
    pureStateBoundaryUp θ x =
      let ρ := θ.toReducedParams;
      -(ρ.h * x 0 + ρ.i * 0.5 + ρ.j * x 2) /
          (ρ.k * x 0 + ρ.l * 0.5 + ρ.m * x 2 + ρ.n * x 3 ^ 2 + ρ.o) +
        0.5 * ρ.p := by rfl

/-- Boundary anti-inflammatory control `u_{a_b}` maintaining `C_a(t) ≡ 0.62` (`Ṡ₂ = 0`, `(56)`). -/
def pureStateBoundaryUa (θ : ImmuneParams) (x : Fin 4 → ℝ) : ℝ :=
  let ρ := θ.toReducedParams;
  -ρ.s_c - (ρ.u * x 1 + ρ.v * x 2) / (ρ.g + 0.62 ^ 2 + ρ.g * x 1 + ρ.w * x 2) +
    0.62 * ρ.mu_c

lemma pureStateBoundaryUa_apply (θ : ImmuneParams) (x : Fin 4 → ℝ) :
    pureStateBoundaryUa θ x =
      let ρ := θ.toReducedParams;
      -ρ.s_c - (ρ.u * x 1 + ρ.v * x 2) / (ρ.g + 0.62 ^ 2 + ρ.g * x 1 + ρ.w * x 2) +
        0.62 * ρ.mu_c := by rfl

/-- Augmented Hamiltonian for pure state constraints `S = [S₁, S₂]^T` and box control bounds
(`(57)`–`(58)`):
`ℋ(x, u, λ, λ_s, μ) = H(x, u, λ) + λ_{sp} S₁(x) + λ_{sa} S₂(x) + μ₁(u_p - 0.5) + μ₂(u_a - 0.62)
  - μ₃ u_p - μ₄ u_a`. -/
def pureStateAugmentedHamiltonian (θ : ImmuneParams) (w : L2ObjectiveWeights)
    (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) (lam : Fin 4 → ℝ)
    (lam_sp lam_sa : ℝ) (mu : Fin 4 → ℝ) : ℝ :=
  l2Hamiltonian θ w x u lam + lam_sp * pureStateConstraint1 x + lam_sa * pureStateConstraint2 x +
    mu 0 * (u 0 - 0.5) + mu 1 * (u 1 - 0.62) - mu 2 * u 0 - mu 3 * u 1

@[simp, grind =]
lemma pureStateAugmentedHamiltonian_apply (θ : ImmuneParams) (w : L2ObjectiveWeights)
    (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) (lam : Fin 4 → ℝ)
    (lam_sp lam_sa : ℝ) (mu : Fin 4 → ℝ) :
    pureStateAugmentedHamiltonian θ w x u lam lam_sp lam_sa mu =
      l2Hamiltonian θ w x u lam +
        lam_sp * pureStateConstraint1 x + lam_sa * pureStateConstraint2 x +
        mu 0 * (u 0 - 0.5) + mu 1 * (u 1 - 0.62) - mu 2 * u 0 - mu 3 * u 1 := by rfl

/-- Exact costate right-hand side `-∇_x ℋ(x, u, λ, λ_s, μ)` for the pure-state augmented
Hamiltonian. Note that `λ_{sa} S₂(x)` is already included in `ℋ`, so `(pureStateAdjointRhs 3)`
equals `l2AdjointRhs 3 - λ_{sa}` (`-∂H/∂C_a - λ_{sa} = -∂ℋ/∂C_a`). -/
def pureStateAdjointRhs (θ : ImmuneParams) (w : L2ObjectiveWeights)
    (x lam : Fin 4 → ℝ) (lam_sp lam_sa : ℝ) : Fin 4 → ℝ
  | 0 => l2AdjointRhs θ w x lam 0
  | 1 => l2AdjointRhs θ w x lam 1 - lam_sp
  | 2 => l2AdjointRhs θ w x lam 2
  | 3 => l2AdjointRhs θ w x lam 3 - lam_sa

lemma pureStateAdjointRhs_apply (θ : ImmuneParams) (w : L2ObjectiveWeights)
    (x lam : Fin 4 → ℝ) (lam_sp lam_sa : ℝ) :
    pureStateAdjointRhs θ w x lam lam_sp lam_sa 0 = l2AdjointRhs θ w x lam 0 ∧
    pureStateAdjointRhs θ w x lam lam_sp lam_sa 1 = l2AdjointRhs θ w x lam 1 - lam_sp ∧
    pureStateAdjointRhs θ w x lam lam_sp lam_sa 2 = l2AdjointRhs θ w x lam 2 ∧
    pureStateAdjointRhs θ w x lam lam_sp lam_sa 3 = l2AdjointRhs θ w x lam 3 - lam_sa :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Exact state gradient verification `-∇_x ℋ = pureStateAdjointRhs` on the non-negative octant. -/
theorem pureStateAdjointRhs_eq_neg_fderiv_augmented (θ : ImmuneParams) (w : L2ObjectiveWeights)
    {x : Fin 4 → ℝ} (hx : ∀ i : Fin 4, 0 ≤ x i) (u : Fin 2 → ℝ) (lam : Fin 4 → ℝ)
    (lam_sp lam_sa : ℝ) (mu : Fin 4 → ℝ) :
    ∃ D : (Fin 4 → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun y : Fin 4 → ℝ ↦
        pureStateAugmentedHamiltonian θ w y u lam lam_sp lam_sa mu) D x ∧
        ∀ i : Fin 4, D (Pi.single i 1) = -pureStateAdjointRhs θ w x lam lam_sp lam_sa i := by
  obtain ⟨hH, hH_eq⟩ := l2AdjointRhs_eq_neg_fderiv_hamiltonian θ w hx u lam
  let D : (Fin 4 → ℝ) →L[ℝ] ℝ :=
    l2HamiltonianStateFDeriv θ w x lam + lam_sp • proj4 1 + lam_sa • proj4 3
  refine ⟨D, ?_, fun i ↦ ?_⟩
  · have hS1 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ lam_sp * pureStateConstraint1 y)
        (lam_sp • proj4 1) x := by
      have h := ((hasFDerivAt_coord4 1 x).sub_const 0.5).const_mul lam_sp
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
      simp only [pureStateConstraint1_apply]
    have hS2 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ lam_sa * pureStateConstraint2 y)
        (lam_sa • proj4 3) x := by
      have h := ((hasFDerivAt_coord4 3 x).sub_const 0.62).const_mul lam_sa
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
      simp only [pureStateConstraint2_apply]
    exact (((hH.add hS1).add hS2).add_const
      (mu 0 * (u 0 - 0.5) + mu 1 * (u 1 - 0.62) - mu 2 * u 0 - mu 3 * u 1)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by
        simp only [pureStateAugmentedHamiltonian_apply, Pi.add_apply]; ring)
  · have hD : D (Pi.single i 1) =
        l2HamiltonianStateFDeriv θ w x lam (Pi.single i 1) +
          lam_sp * (Pi.single i 1 : Fin 4 → ℝ) 1 +
          lam_sa * (Pi.single i 1 : Fin 4 → ℝ) 3 := by
      simp [D, add_apply, smul_apply, smul_eq_mul, proj4_apply]
    rw [hD, hH_eq i]
    fin_cases i
    · simp [pureStateAdjointRhs]
    · simp [pureStateAdjointRhs]; ring
    · simp [pureStateAdjointRhs]
    · simp [pureStateAdjointRhs]; ring

/-- Exact control derivatives `∂ℋ/∂u_p = 2 b₁ u_p + λ₂ + μ₁ - μ₃` and
`∂ℋ/∂u_a = 2 b₂ u_a + λ₄ + μ₂ - μ₄` of `pureStateAugmentedHamiltonian` (correcting line 750). -/
theorem hasDerivAt_pureStateAugmentedHamiltonian_u (θ : ImmuneParams) (w : L2ObjectiveWeights)
    (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) (lam : Fin 4 → ℝ) (lam_sp lam_sa : ℝ) (mu : Fin 4 → ℝ) :
    HasDerivAt (fun up ↦ pureStateAugmentedHamiltonian θ w x
      (fun j ↦ if j = 0 then up else u 1) lam lam_sp lam_sa mu)
      (2 * w.b₁ * u 0 + lam 1 + mu 0 - mu 2) (u 0) ∧
    HasDerivAt (fun ua ↦ pureStateAugmentedHamiltonian θ w x
      (fun j ↦ if j = 0 then u 0 else ua) lam lam_sp lam_sa mu)
      (2 * w.b₂ * u 1 + lam 3 + mu 1 - mu 3) (u 1) := by
  constructor
  · let c₀ : ℝ := w.a₁ * x 0 ^ 2 + w.a₂ * x 1 ^ 2 + w.a₃ * x 2 ^ 2 + w.a₄ * x 3 ^ 2 +
      w.b₂ * u 1 ^ 2 + lam 0 * immuneDrift θ x 0 + lam 1 * immuneDrift θ x 1 +
      lam 2 * immuneDrift θ x 2 + lam 3 * (immuneDrift θ x 3 + u 1) +
      lam_sp * pureStateConstraint1 x + lam_sa * pureStateConstraint2 x -
      mu 0 * 0.5 + mu 1 * (u 1 - 0.62) - mu 3 * u 1
    have hfn : (fun up ↦ pureStateAugmentedHamiltonian θ w x
        (fun j ↦ if j = 0 then up else u 1) lam lam_sp lam_sa mu) =
        fun up ↦ w.b₁ * up ^ 2 + (lam 1 + mu 0 - mu 2) * up + c₀ := by
      ext up; dsimp only [c₀]
      rw [pureStateAugmentedHamiltonian_apply, l2Hamiltonian_apply, l2RunningCost_apply,
        Fin.sum_univ_four, immuneVectorField_zero_eq, immuneVectorField_one_eq,
        immuneVectorField_two_eq, immuneVectorField_three_eq, immuneDrift_zero, immuneDrift_one,
        immuneDrift_two, immuneDrift_three]
      simp only [↓reduceIte, one_ne_zero]; ring
    rw [hfn]
    have hd := (((hasDerivAt_pow 2 (u 0)).const_mul w.b₁).add
      ((hasDerivAt_id (u 0)).const_mul (lam 1 + mu 0 - mu 2))).add_const c₀
    convert hd using 1
    · simp
    · ring
  · let c₁ : ℝ := w.a₁ * x 0 ^ 2 + w.a₂ * x 1 ^ 2 + w.a₃ * x 2 ^ 2 + w.a₄ * x 3 ^ 2 +
      w.b₁ * u 0 ^ 2 + lam 0 * immuneDrift θ x 0 + lam 1 * (immuneDrift θ x 1 + u 0) +
      lam 2 * immuneDrift θ x 2 + lam 3 * immuneDrift θ x 3 +
      lam_sp * pureStateConstraint1 x + lam_sa * pureStateConstraint2 x +
      mu 0 * (u 0 - 0.5) - mu 1 * 0.62 - mu 2 * u 0
    have hfn : (fun ua ↦ pureStateAugmentedHamiltonian θ w x
        (fun j ↦ if j = 0 then u 0 else ua) lam lam_sp lam_sa mu) =
        fun ua ↦ w.b₂ * ua ^ 2 + (lam 3 + mu 1 - mu 3) * ua + c₁ := by
      ext ua; dsimp only [c₁]
      rw [pureStateAugmentedHamiltonian_apply, l2Hamiltonian_apply, l2RunningCost_apply,
        Fin.sum_univ_four, immuneVectorField_zero_eq, immuneVectorField_one_eq,
        immuneVectorField_two_eq, immuneVectorField_three_eq, immuneDrift_zero, immuneDrift_one,
        immuneDrift_two, immuneDrift_three]
      simp only [↓reduceIte, one_ne_zero]; ring
    rw [hfn]
    have hd := (((hasDerivAt_pow 2 (u 1)).const_mul w.b₂).add
      ((hasDerivAt_id (u 1)).const_mul (lam 3 + mu 1 - mu 3))).add_const c₁
    convert hd using 1
    · simp
    · ring

/-- **Relative-degree-1 regularity of `S₁(N) = N - 0.5` (`Remark 4.3`).**
Differentiating `Ṡ₁(x, u_p)` once with respect to `u_p` gives `∂Ṡ₁ / ∂u_p = 1 ≠ 0`
(order `r = 1`). -/
theorem pureStateConstraint1_order_one_regular (θ : ImmuneParams) (x : Fin 4 → ℝ) (u_p : ℝ) :
    HasDerivAt (fun v ↦ pureStateConstraint1TimeDeriv θ x v) 1 u_p ∧
      deriv (fun v ↦ pureStateConstraint1TimeDeriv θ x v) u_p ≠ 0 := by
  have hd : HasDerivAt (fun v ↦ pureStateConstraint1TimeDeriv θ x v) 1 u_p := by
    simpa [pureStateConstraint1TimeDeriv_apply] using (hasDerivAt_id u_p).const_add _
  exact ⟨hd, by rw [hd.deriv]; exact one_ne_zero⟩

/-- **Relative-degree-1 regularity of `S₂(C_a) = C_a - 0.62` (`(55)`).**
Differentiating `Ṡ₂(x, u_a)` once with respect to `u_a` gives `∂Ṡ₂ / ∂u_a = 1 ≠ 0`
(order `r = 1`). -/
theorem pureStateConstraint2_order_one_regular (θ : ImmuneParams) (x : Fin 4 → ℝ) (u_a : ℝ) :
    HasDerivAt (fun v ↦ pureStateConstraint2TimeDeriv θ x v) 1 u_a ∧
      deriv (fun v ↦ pureStateConstraint2TimeDeriv θ x v) u_a ≠ 0 := by
  have hd : HasDerivAt (fun v ↦ pureStateConstraint2TimeDeriv θ x v) 1 u_a := by
    simpa [pureStateConstraint2TimeDeriv_apply] using (hasDerivAt_id u_a).const_add _
  exact ⟨hd, by rw [hd.deriv]; exact one_ne_zero⟩

/-- **Boundary control law along an active `N(t) ≡ 0.5` arc (`Remark 4.3`).** -/
theorem pureStateBoundaryUp_eq_of_active_arc (θ : ImmuneParams)
    {x : ℝ → Fin 4 → ℝ} {u : ℝ → Fin 2 → ℝ} {t₁ t₂ t : ℝ}
    (ht : t ∈ Ioo t₁ t₂) (hactive : ∀ s ∈ Ioo t₁ t₂, x s 1 = 0.5)
    (hx_nonneg : ∀ i : Fin 4, 0 ≤ x t i)
    (hode_N : HasDerivAt (fun s ↦ x s 1) (immuneVectorField θ (x t) (u t) 1) t) :
    u t 0 = pureStateBoundaryUp θ (x t) := by
  have hconst_deriv : HasDerivAt (fun s ↦ x s 1) 0 t :=
    (hasDerivAt_const t (0.5 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioo_mem_nhds ht.1 ht.2) hactive)
  have hrhs_zero : immuneVectorField θ (x t) (u t) 1 = 0 := hode_N.unique hconst_deriv
  rw [immuneVectorField_eq_reduced θ hx_nonneg (u t) 1, reducedImmuneDrift_one,
    immuneControlMatrix_one, hactive t ht] at hrhs_zero
  rw [pureStateBoundaryUp_apply]; dsimp only; rw [neg_div]; linarith

/-- **Boundary control characterization on a pure state constraint arc `C_a(t) ≡ 0.62` (`(56)`).**
If a non-negative trajectory `x : ℝ → Fin 4 → ℝ` satisfies `C_a(t) = 0.62` on an open interval
`(t₁, t₂)` and solves the controlled `C_a` ODE at `t ∈ (t₁, t₂)`, then `u_a(t) = u_{a_b}(x(t))`. -/
theorem pureStateBoundaryUa_eq_of_active_arc (θ : ImmuneParams)
    {x : ℝ → Fin 4 → ℝ} {u : ℝ → Fin 2 → ℝ} {t₁ t₂ t : ℝ}
    (ht : t ∈ Ioo t₁ t₂) (hactive : ∀ s ∈ Ioo t₁ t₂, x s 3 = 0.62)
    (hx_nonneg : ∀ i : Fin 4, 0 ≤ x t i)
    (hode_Ca : HasDerivAt (fun s ↦ x s 3) (immuneVectorField θ (x t) (u t) 3) t) :
    u t 1 = pureStateBoundaryUa θ (x t) := by
  have hconst_deriv : HasDerivAt (fun s ↦ x s 3) 0 t :=
    (hasDerivAt_const t (0.62 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioo_mem_nhds ht.1 ht.2) hactive)
  have hrhs_zero : immuneVectorField θ (x t) (u t) 3 = 0 := hode_Ca.unique hconst_deriv
  rw [immuneVectorField_eq_reduced θ hx_nonneg (u t) 3, reducedImmuneDrift_three,
    immuneControlMatrix_three, hactive t ht] at hrhs_zero
  rw [pureStateBoundaryUa_apply]; linarith

/-- **Box minimization for the pure-state constrained quadratic Hamiltonian (`(62)`–`(63)`).**
On the control box `[0, 0.5] × [0, 0.62]`, minimizing `l2Hamiltonian` is equivalent to matching
`Dynamics.quadControlMinimizer`, giving the free interior law `u_a = -λ₄ / (2 b₂)` whenever
`0 < -λ₄ < 2 b₂ * 0.62`. -/
theorem l2Hamiltonian_pureBox_min_iff (θ : ImmuneParams) (w : L2ObjectiveWeights)
    (x lam : Fin 4 → ℝ) (hb₁ : 0 < w.b₁) (hb₂ : 0 < w.b₂) {v : Fin 2 → ℝ}
    (hv0 : v 0 ∈ Icc (0 : ℝ) 0.5) (hv1 : v 1 ∈ Icc (0 : ℝ) 0.62) :
    (∀ u : Fin 2 → ℝ, u 0 ∈ Icc (0 : ℝ) 0.5 → u 1 ∈ Icc (0 : ℝ) 0.62 →
      l2Hamiltonian θ w x v lam ≤ l2Hamiltonian θ w x u lam) ↔
    v 0 = Dynamics.quadControlMinimizer (by norm_num : (0 : ℝ) ≤ 0.5) w.b₁ (-lam 1) ∧
      v 1 = Dynamics.quadControlMinimizer (by norm_num : (0 : ℝ) ≤ 0.62) w.b₂ (-lam 3) :=
  l2Hamiltonian_box_min_iff θ w x lam (by norm_num) (by norm_num) hb₁ hb₂ hv0 hv1

/-- **Trajectory-level pure-state multiplier law along an active constant-`u_a` arc (`(61)`).**
On an open interval `(t₁, t₂)` where `C_a(s) ≡ 0.62`, the control `u_a(s) ≡ c_a` is constant with
inactive control bounds (`2 b₂ u_a(s) + λ₄(s) = 0`), and the augmented costate ODE
`λ̇₄ = -∂H_{L²}/∂C_a - λ_{sa}` holds, we have `u_a(t) = u_{a_b}(x(t))`, `λ̇₄(t) = 0`, and
`λ_{sa}(t) = -∂H_{L²}/∂C_a(x(t), u(t), λ(t)) = l2AdjointRhs θ w (x t) (lam t) 3`. -/
theorem pureStateMultiplier_eq_of_active_constant_ua (θ : ImmuneParams) (w : L2ObjectiveWeights)
    {x lam : ℝ → Fin 4 → ℝ} {u : ℝ → Fin 2 → ℝ} {lam_sa : ℝ → ℝ}
    {t₁ t₂ t : ℝ} (ht : t ∈ Ioo t₁ t₂) (c_a : ℝ)
    (hactive : ∀ s ∈ Ioo t₁ t₂, x s 3 = 0.62)
    (hx_nonneg : ∀ i : Fin 4, 0 ≤ x t i)
    (hode_Ca : HasDerivAt (fun s ↦ x s 3) (immuneVectorField θ (x t) (u t) 3) t)
    (hua_const : ∀ s ∈ Ioo t₁ t₂, u s 1 = c_a)
    (hstat_ua : ∀ s ∈ Ioo t₁ t₂, 2 * w.b₂ * u s 1 + lam s 3 = 0)
    (hlam4_ode : HasDerivAt (fun s ↦ lam s 3)
      (-(l2HamiltonianStateFDeriv θ w (x t) (lam t) (Pi.single 3 1)) - lam_sa t) t) :
    u t 1 = pureStateBoundaryUa θ (x t) ∧
    HasDerivAt (fun s ↦ lam s 3) 0 t ∧
    lam_sa t = l2AdjointRhs θ w (x t) (lam t) 3 := by
  have hua_bd := pureStateBoundaryUa_eq_of_active_arc θ ht hactive hx_nonneg hode_Ca
  have hlam4_const : ∀ s ∈ Ioo t₁ t₂, lam s 3 = -2 * w.b₂ * c_a := fun s hs ↦ by
    have hst := hstat_ua s hs
    rw [hua_const s hs] at hst
    linarith
  have hlam4_zero : HasDerivAt (fun s ↦ lam s 3) 0 t :=
    (hasDerivAt_const t (-2 * w.b₂ * c_a)).congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioo_mem_nhds ht.1 ht.2) hlam4_const)
  have hrhs_zero : -(l2HamiltonianStateFDeriv θ w (x t) (lam t) (Pi.single 3 1)) - lam_sa t = 0 :=
    hlam4_ode.unique hlam4_zero
  have hgrad3 := (l2AdjointRhs_eq_neg_fderiv_hamiltonian θ w hx_nonneg (u t) (lam t)).2 3
  refine ⟨hua_bd, hlam4_zero, ?_⟩
  rw [hgrad3] at hrhs_zero
  linarith

/-- **Costate jump conditions for first-order pure state constraints `S = (S₁, S₂)` (`(64)`).**
Since `∇S₁(x) = e₁` and `∇S₂(x) = e₃` (`proj4 1` and `proj4 3`), the jump condition
`λ(t_s⁻) = λ(t_s⁺) + β_{sp} ∇S₁(x(t_s)) + β_{sa} ∇S₂(x(t_s))` leaves `λ₁, λ₃` continuous across
entry/exit times while shifting `λ₂` by `β_{sp}` and `λ₄` by `β_{sa}`. -/
theorem pureStateJumpCondition_components (x lam_left lam_right : Fin 4 → ℝ)
    (beta_sp beta_sa : ℝ) :
    HasFDerivAt pureStateConstraint1 (proj4 1) x ∧
    HasFDerivAt pureStateConstraint2 (proj4 3) x ∧
    ((∀ i : Fin 4, lam_left i = lam_right i +
      beta_sp * (proj4 1 (Pi.single i 1)) + beta_sa * (proj4 3 (Pi.single i 1))) ↔
      lam_left 0 = lam_right 0 ∧ lam_left 1 = lam_right 1 + beta_sp ∧
      lam_left 2 = lam_right 2 ∧ lam_left 3 = lam_right 3 + beta_sa) := by
  have hS1 : HasFDerivAt pureStateConstraint1 (proj4 1) x := by
    have h := (hasFDerivAt_coord4 1 x).sub_const 0.5
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    simp only [pureStateConstraint1_apply]
  have hS2 : HasFDerivAt pureStateConstraint2 (proj4 3) x := by
    have h := (hasFDerivAt_coord4 3 x).sub_const 0.62
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    simp only [pureStateConstraint2_apply]
  refine ⟨hS1, hS2, ?_⟩
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using h 0
    · simpa using h 1
    · simpa using h 2
    · simpa using h 3
  · rintro ⟨h0, h1, h2, h3⟩ i
    fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2
    · simpa using h3

end Papers.arxiv_1610_06655
