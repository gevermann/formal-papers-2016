module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Graham Alldredge, Tobias Kyrion, "Robust
   Inversion Methods for Aerosol Spectroscopy", arXiv:1606.01293v2,
   https://arxiv.org/abs/1606.01293. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_1606_01293.PhysicalModel
public import Papers.arxiv_1606_01293.TikhonovMonotonicity

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Sequences
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Moments.Variance

/-!
# Convergence Analysis of Constrained Tikhonov Regularization and Model Generation

Formalization of Sections 3.4 and 3.5 of `RobustMethods.tex` (`arXiv:1606.01293v2`):

1. **Noise-covariance scaling (Assumption 3.8, Equation (3.13))**: diagonal inverse square-root
   covariance scaling `diagCovSqrtInv`, exact scaling identity for `tikhonovObj`, and equivalence
   of the unscaled and rescaled Tikhonov QPs under `α = γ δ²`.
2. **Noise-free convergence rate and minimum-norm limit (Proposition 3.9, Equation (3.14))**: the
   `O(α^{1/2})` residual convergence rate `‖K (n₀ - n_α)‖₂ ≤ √α ‖n₀‖₂` for any `γ = 0` minimizer
   `n₀`, existence and uniqueness of the minimum-norm feasible `γ = 0` minimizer
   `IsMinNormTikhonovZeroSol`, and the limit `lim_{α → 0⁺} n_α = n₀` for the minimum-norm feasible
   solution (and in particular whenever `K` is injective).
3. **Data perturbation stability bounds (Proposition 3.10, Equation (3.15))**:
   `‖K (n_α - ñ_α)‖₂ ≤ ‖r - r̃‖₂` (`α ≥ 0`) and `‖n_α - ñ_α‖₂ ≤ ‖r - r̃‖₂ / √α` (`α > 0`).
4. **Gaussian noise expectation and noisy convergence (Theorem 3.11)**: exact second-moment
   identity `𝔼(‖Σ^{-1/2} δ‖₂²) = N_l δ²` and first-moment bound `𝔼(‖Σ^{-1/2} δ‖₂) ≤ √N_l · δ`,
   Bochner integrability and `L¹`-expectation convergence `lim_{δ → 0⁺} 𝔼(‖n_{α(δ)}^δ - n₀‖₂) = 0`
   under `α(δ) → 0` and `δ² / α(δ) → 0`, both for general `O(δ)` data perturbations and specialized
   to Gaussian measurement noise.
5. **Model generation admissibility (Section 3.5, Algorithm 1)**: existence and uniqueness of the
   strictly positive regularization parameter `γ > 0` and generalized Tikhonov reconstruction
   `n_trial ≥ 0` whenever the discrepancy-principle check
   `R_lsqnng < τ N_l δ² < ‖Σ^{-1/2} e_real‖₂²` holds.

## Main declarations

- `diagCovSqrtInv`, `diagCovSqrtInv_mulVec_apply`, `tikhonovObj_scaled_eq`,
  `tikhonov_scaled_isQPPrimalOpt_iff`.
- `tikhonov_noiseFree_residual_rate_sq`, `tikhonov_noiseFree_residual_isBigO`,
  `isQPPrimalOpt_zero_of_mulVec_eq`, `IsMinNormTikhonovZeroSol`,
  `eq_of_isMinNormTikhonovZeroSol`, `existsUnique_isMinNormTikhonovZeroSol`,
  `isMinNormTikhonovZeroSol_of_injective`, `tendsto_tikhonovSol_of_isMinNormTikhonovZeroSol`,
  `tendsto_tikhonovSol_of_injective`.
- `tikhonovResidual_lip_of_data`, `tikhonovSol_lip_of_data`.
- `noiseNormalizedNormSq_expectation`, `tikhonovNoisy_convergence_of_bigO`,
  `tikhonovNoisy_convergence_gaussian`.
- `modelGeneration_discrepancy_admissible`.

## Source correspondence

- Section 3.4 (Assumption 3.8, Equations (3.13)–(3.15), Proposition 3.9, Proposition 3.10, and
  Theorem 3.11).
- Section 3.5 (Algorithm 1, discrepancy-principle admissibility check).

## Formalization notes

Proposition 3.9 states `lim_{α → 0} n_α = n₀` without requiring `n₀` to be the minimum-norm
feasible `γ = 0` minimizer (or `K` injective); this requirement is made explicit here and in
Theorem 3.11, with a compiling counterexample in `ErrataCounterexamples.lean` and further details
in `README.md` (`## Formalization Notes`).
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_1606_01293

private lemma euclidean_norm_sq_eq_dot {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ sq _

private lemma dot_eq_real_inner {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    u ⬝ᵥ v = ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma transpose_mulVec_dot {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (u : m → ℝ) (v : n → ℝ) :
    (Aᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (A *ᵥ v) := by
  rw [← vecMul_transpose, transpose_transpose, dotProduct_mulVec]

/-! ### 1. Noise-Covariance Scaling and Rescaled Quadratic Program (Section 3.4) -/

section CovarianceScaling

/-- Diagonal inverse square-root covariance matrix `Σ^{-1/2} = diag(σ_1⁻¹, ..., σ_{N_l}⁻¹)` from
Assumption 3.8. -/
noncomputable def diagCovSqrtInv {ι_l : Type*} [DecidableEq ι_l] (σ : ι_l → ℝ) :
    Matrix ι_l ι_l ℝ :=
  Matrix.diagonal fun i ↦ (σ i)⁻¹

lemma diagCovSqrtInv_def {ι_l : Type*} [DecidableEq ι_l] (σ : ι_l → ℝ) :
    diagCovSqrtInv σ = Matrix.diagonal fun i ↦ (σ i)⁻¹ := rfl

variable {ι ι_l κ : Type*} [Fintype ι] [Fintype ι_l]

/-- Applying `diagCovSqrtInv σ` divides each entry `i` by `σ i`. -/
@[simp, grind =]
lemma diagCovSqrtInv_mulVec_apply [DecidableEq ι_l] (σ : ι_l → ℝ) (x : ι_l → ℝ) (i : ι_l) :
    (diagCovSqrtInv σ *ᵥ x) i = x i / σ i := by
  rw [diagCovSqrtInv_def, Matrix.mulVec_diagonal, div_eq_inv_mul]

/-- Scaling identity between the unscaled Tikhonov objective with covariance `Σ_σ = δ² Σ` and the
rescaled objective with `K = Σ^{-1/2} K_N`, `r = Σ^{-1/2} e`, and `α = γ δ²` (`δ > 0`, `σ_i > 0`).
-/
theorem tikhonovObj_scaled_eq [DecidableEq ι_l] (K_N : Matrix ι_l ι ℝ) (e : ι_l → ℝ)
    {σ : ι_l → ℝ} (hσ : ∀ i, 0 < σ i) {δ : ℝ} (hδ : 0 < δ) (γ : ℝ) (n : ι → ℝ) :
    tikhonovObj (diagCovSqrtInv (fun i ↦ δ * σ i) * K_N)
        (diagCovSqrtInv (fun i ↦ δ * σ i) *ᵥ e) γ n =
      (δ ^ 2)⁻¹ *
        tikhonovObj (diagCovSqrtInv σ * K_N) (diagCovSqrtInv σ *ᵥ e) (γ * δ ^ 2) n := by
  have hvec : (diagCovSqrtInv (fun i ↦ δ * σ i) * K_N) *ᵥ n -
        diagCovSqrtInv (fun i ↦ δ * σ i) *ᵥ e =
      δ⁻¹ • ((diagCovSqrtInv σ * K_N) *ᵥ n - diagCovSqrtInv σ *ᵥ e) := by
    ext i
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, diagCovSqrtInv_mulVec_apply]
    have hsi : σ i ≠ 0 := (hσ i).ne'
    field_simp [hδ.ne', hsi]
  rw [tikhonovObj_def, tikhonovObj_def, hvec, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hδ), mul_pow, inv_pow]
  field_simp [hδ.ne']

/-- For `δ > 0` and `σ_i > 0`, solving the unscaled MAP quadratic program with `Σ_σ = δ² Σ` and
parameter `γ` is equivalent to solving the rescaled quadratic program with `α = γ δ²`. -/
theorem tikhonov_scaled_isQPPrimalOpt_iff [DecidableEq ι] [DecidableEq ι_l]
    (K_N : Matrix ι_l ι ℝ) (e : ι_l → ℝ) {σ : ι_l → ℝ} (hσ : ∀ i, 0 < σ i) {δ : ℝ} (hδ : 0 < δ)
    (γ : ℝ) (C : Matrix κ ι ℝ) (b : κ → ℝ) (n : ι → ℝ) :
    Optimization.IsQPPrimalOpt
        (tikhonovHessian (diagCovSqrtInv (fun i ↦ δ * σ i) * K_N) γ)
        (tikhonovGrad (diagCovSqrtInv (fun i ↦ δ * σ i) * K_N)
          (diagCovSqrtInv (fun i ↦ δ * σ i) *ᵥ e)) C b n ↔
      Optimization.IsQPPrimalOpt
        (tikhonovHessian (diagCovSqrtInv σ * K_N) (γ * δ ^ 2))
        (tikhonovGrad (diagCovSqrtInv σ * K_N) (diagCovSqrtInv σ *ᵥ e)) C b n := by
  rw [tikhonov_isQPPrimalOpt_iff, tikhonov_isQPPrimalOpt_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun m _ ↦ ?_
  rw [tikhonovObj_scaled_eq K_N e hσ hδ γ n, tikhonovObj_scaled_eq K_N e hσ hδ γ m]
  exact mul_le_mul_iff_right₀ (inv_pos.mpr (sq_pos_of_pos hδ))

end CovarianceScaling

/-! ### 2. Noise-Free Convergence Rate and Minimum-Norm Limit (Section 3.4) -/

section NoiseFreeConvergence

variable {ι ι_l κ : Type*} [Fintype ι] [Fintype ι_l]

/-- Error estimate `‖K (n₀ - n_α)‖₂² ≤ α ‖n₀‖₂²` and `‖K (n₀ - n_α)‖₂ ≤ √α ‖n₀‖₂` for any
unregularized minimizer `n₀` and regularized minimizer `n_α` (`α ≥ 0`). -/
theorem tikhonov_noiseFree_residual_rate_sq [DecidableEq ι] {K : Matrix ι_l ι ℝ} {r : ι_l → ℝ}
    {C : Matrix κ ι ℝ} {b : κ → ℝ} {α : ℝ} (hα : 0 ≤ α) {n₀ nα : ι → ℝ}
    (hopt0 : Optimization.IsQPPrimalOpt (tikhonovHessian K 0) (tikhonovGrad K r) C b n₀)
    (hoptα : Optimization.IsQPPrimalOpt (tikhonovHessian K α) (tikhonovGrad K r) C b nα) :
    ‖WithLp.toLp 2 (K *ᵥ (n₀ - nα))‖ ^ 2 ≤ α * ‖WithLp.toLp 2 n₀‖ ^ 2 ∧
      ‖WithLp.toLp 2 (K *ᵥ (n₀ - nα))‖ ≤ Real.sqrt α * ‖WithLp.toLp 2 n₀‖ := by
  have hsq : ‖WithLp.toLp 2 (K *ᵥ (n₀ - nα))‖ ^ 2 ≤ α * ‖WithLp.toLp 2 n₀‖ ^ 2 := by
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · have heq := mulVec_eq_of_isQPPrimalOpt_zero hopt0 hoptα
      rw [mulVec_sub, heq, sub_self, WithLp.toLp_zero, norm_zero, zero_pow two_ne_zero, zero_mul]
    · have hvi0 := variational_ineq_tikhonov le_rfl hopt0 hoptα.feasible
      have hviα := variational_ineq_tikhonov hα hoptα hopt0.feasible
      have hsum : ‖WithLp.toLp 2 (K *ᵥ (n₀ - nα))‖ ^ 2 ≤ α * ((n₀ - nα) ⬝ᵥ nα) := by
        have hKeq : ‖WithLp.toLp 2 (K *ᵥ (n₀ - nα))‖ ^ 2 =
            (n₀ - nα) ⬝ᵥ ((Kᵀ * K) *ᵥ (n₀ - nα)) := by
          rw [euclidean_norm_sq_eq_dot, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
            dotProduct_comm]
        have hid : (nα - n₀) ⬝ᵥ ((Kᵀ * K) *ᵥ n₀ - Kᵀ *ᵥ r + (0 : ℝ) • n₀) +
            (n₀ - nα) ⬝ᵥ ((Kᵀ * K) *ᵥ nα - Kᵀ *ᵥ r + α • nα) =
            -((n₀ - nα) ⬝ᵥ ((Kᵀ * K) *ᵥ (n₀ - nα))) + α * ((n₀ - nα) ⬝ᵥ nα) := by
          have hsymm : n₀ ⬝ᵥ ((Kᵀ * K) *ᵥ nα) = nα ⬝ᵥ ((Kᵀ * K) *ᵥ n₀) := by
            rw [dotProduct_mulVec, ← mulVec_transpose, transpose_mul, transpose_transpose,
              dotProduct_comm]
          simp only [zero_smul, add_zero, sub_dotProduct, dotProduct_sub, dotProduct_add,
            dotProduct_smul, mulVec_sub, smul_eq_mul]
          rw [hsymm]
          ring
        rw [hKeq]; linarith
      have hnorm_le : ‖WithLp.toLp 2 nα‖ ≤ ‖WithLp.toLp 2 n₀‖ := by
        have h0' := ((tikhonov_isQPPrimalOpt_iff K r 0 C b n₀).mp hopt0).2 nα hoptα.feasible
        have hα' := ((tikhonov_isQPPrimalOpt_iff K r α C b nα).mp hoptα).2 n₀ hopt0.feasible
        simp only [tikhonovObj_def, mul_zero, zero_mul, add_zero] at h0'
        simp only [tikhonovObj_def] at hα'
        have hsq_le : α * ‖WithLp.toLp 2 nα‖ ^ 2 ≤ α * ‖WithLp.toLp 2 n₀‖ ^ 2 := by linarith
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (le_of_mul_le_mul_left hsq_le hα_pos)
      have hdot_le : (n₀ - nα) ⬝ᵥ nα ≤ ‖WithLp.toLp 2 n₀‖ ^ 2 := by
        rw [sub_dotProduct, dot_eq_real_inner, ← euclidean_norm_sq_eq_dot]
        have hcs : ⟪WithLp.toLp 2 n₀, WithLp.toLp 2 nα⟫_ℝ ≤
            ‖WithLp.toLp 2 n₀‖ * ‖WithLp.toLp 2 nα‖ := real_inner_le_norm _ _
        have hmul : ‖WithLp.toLp 2 n₀‖ * ‖WithLp.toLp 2 nα‖ ≤ ‖WithLp.toLp 2 n₀‖ ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg _)
        linarith [sq_nonneg ‖WithLp.toLp 2 nα‖]
      exact hsum.trans (mul_le_mul_of_nonneg_left hdot_le hα)
  refine ⟨hsq, ?_⟩
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt hα]
  exact hsq

/-- Asymptotic `O(α^{1/2})` residual convergence rate as `α → 0⁺`. -/
theorem tikhonov_noiseFree_residual_isBigO [DecidableEq ι] {K : Matrix ι_l ι ℝ} {r : ι_l → ℝ}
    {C : Matrix κ ι ℝ} {b : κ → ℝ} {n₀ : ι → ℝ} (n : ℝ → ι → ℝ)
    (hopt0 : Optimization.IsQPPrimalOpt (tikhonovHessian K 0) (tikhonovGrad K r) C b n₀)
    (hopt : ∀ α, 0 < α →
      Optimization.IsQPPrimalOpt (tikhonovHessian K α) (tikhonovGrad K r) C b (n α)) :
    (fun α : ℝ ↦ ‖WithLp.toLp 2 (K *ᵥ (n₀ - n α))‖) =O[𝓝[>] (0 : ℝ)]
      (fun α : ℝ ↦ α ^ (1 / 2 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨‖WithLp.toLp 2 n₀‖, eventually_nhdsWithin_of_forall fun α hα ↦ ?_⟩
  have hα_pos : 0 < α := hα
  have hrate := (tikhonov_noiseFree_residual_rate_sq hα_pos.le hopt0 (hopt α hα_pos)).2
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg hα_pos.le _),
    ← Real.sqrt_eq_rpow, mul_comm]
  exact hrate

/-- Every feasible exact solution `K n₀ = r` is an unregularized (`γ = 0`) Tikhonov minimizer. -/
theorem isQPPrimalOpt_zero_of_mulVec_eq [DecidableEq ι] {K : Matrix ι_l ι ℝ} {r : ι_l → ℝ}
    {C : Matrix κ ι ℝ} {b : κ → ℝ} {n₀ : ι → ℝ}
    (hfeas : Optimization.IsQPFeasible C b n₀) (heq : K *ᵥ n₀ = r) :
    Optimization.IsQPPrimalOpt (tikhonovHessian K 0) (tikhonovGrad K r) C b n₀ := by
  rw [tikhonov_isQPPrimalOpt_iff]
  refine ⟨hfeas, fun m _ ↦ ?_⟩
  rw [tikhonovObj_def, tikhonovObj_def, heq, sub_self, WithLp.toLp_zero, norm_zero]
  simp only [zero_pow two_ne_zero, mul_zero, zero_mul, add_zero]
  positivity

/-- Predicate identifying `n₀` as the minimum-norm feasible unregularized (`γ = 0`) minimizer. -/
def IsMinNormTikhonovZeroSol [DecidableEq ι] (K : Matrix ι_l ι ℝ) (r : ι_l → ℝ)
    (C : Matrix κ ι ℝ) (b : κ → ℝ) (n₀ : ι → ℝ) : Prop :=
  Optimization.IsQPPrimalOpt (tikhonovHessian K 0) (tikhonovGrad K r) C b n₀ ∧
    ∀ m, Optimization.IsQPPrimalOpt (tikhonovHessian K 0) (tikhonovGrad K r) C b m →
      ‖WithLp.toLp 2 n₀‖ ≤ ‖WithLp.toLp 2 m‖

lemma isMinNormTikhonovZeroSol_def [DecidableEq ι] (K : Matrix ι_l ι ℝ) (r : ι_l → ℝ)
    (C : Matrix κ ι ℝ) (b : κ → ℝ) (n₀ : ι → ℝ) :
    IsMinNormTikhonovZeroSol K r C b n₀ =
      (Optimization.IsQPPrimalOpt (tikhonovHessian K 0) (tikhonovGrad K r) C b n₀ ∧
        ∀ m, Optimization.IsQPPrimalOpt (tikhonovHessian K 0) (tikhonovGrad K r) C b m →
          ‖WithLp.toLp 2 n₀‖ ≤ ‖WithLp.toLp 2 m‖) := rfl

@[simp, grind =]
lemma isMinNormTikhonovZeroSol_iff [DecidableEq ι] {K : Matrix ι_l ι ℝ} {r : ι_l → ℝ}
    {C : Matrix κ ι ℝ} {b : κ → ℝ} {n₀ : ι → ℝ} :
    IsMinNormTikhonovZeroSol K r C b n₀ ↔
      Optimization.IsQPPrimalOpt (tikhonovHessian K 0) (tikhonovGrad K r) C b n₀ ∧
        ∀ m, Optimization.IsQPPrimalOpt (tikhonovHessian K 0) (tikhonovGrad K r) C b m →
          ‖WithLp.toLp 2 n₀‖ ≤ ‖WithLp.toLp 2 m‖ := Iff.rfl

/-- Uniqueness of the minimum-norm unregularized Tikhonov minimizer. -/
theorem eq_of_isMinNormTikhonovZeroSol [DecidableEq ι] {K : Matrix ι_l ι ℝ} {r : ι_l → ℝ}
    {C : Matrix κ ι ℝ} {b : κ → ℝ} {n₁ n₂ : ι → ℝ}
    (h₁ : IsMinNormTikhonovZeroSol K r C b n₁) (h₂ : IsMinNormTikhonovZeroSol K r C b n₂) :
    n₁ = n₂ := by
  have hmid_opt : Optimization.IsQPPrimalOpt (tikhonovHessian K 0) (tikhonovGrad K r) C b
      ((1 / 2 : ℝ) • n₁ + (1 / 2 : ℝ) • n₂) := by
    rw [tikhonov_isQPPrimalOpt_iff]
    refine ⟨Optimization.convex_qpFeasibleSet C b h₁.1.feasible h₂.1.feasible (by norm_num)
        (by norm_num) (by norm_num), fun m hm ↦ ?_⟩
    have hKeq := mulVec_eq_of_isQPPrimalOpt_zero h₁.1 h₂.1
    have hKmid : K *ᵥ ((1 / 2 : ℝ) • n₁ + (1 / 2 : ℝ) • n₂) = K *ᵥ n₁ := by
      rw [mulVec_add, mulVec_smul, mulVec_smul, hKeq]
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [tikhonovObj_def, hKmid]
    have h1min := ((tikhonov_isQPPrimalOpt_iff K r 0 C b n₁).mp h₁.1).2 m hm
    simpa only [tikhonovObj_def, mul_zero, zero_mul, add_zero] using h1min
  have hle1 := h₁.2 _ hmid_opt
  have hnorm_eq : ‖WithLp.toLp 2 n₁‖ = ‖WithLp.toLp 2 n₂‖ :=
    le_antisymm (h₁.2 n₂ h₂.1) (h₂.2 n₁ h₁.1)
  set u := WithLp.toLp 2 n₁
  set v := WithLp.toLp 2 n₂
  have hmid_eq : WithLp.toLp 2 ((1 / 2 : ℝ) • n₁ + (1 / 2 : ℝ) • n₂) =
      (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v := by
    ext i; simp [u, v]
  rw [hmid_eq] at hle1
  have hpar : (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 -
      ‖(1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v‖ ^ 2 = (1 / 4 : ℝ) * ‖u - v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg (by norm_num), inner_smul_left, inner_smul_right, conj_trivial]
    ring
  have hsq_le : ‖u‖ ^ 2 ≤ ‖(1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle1
  have huv0 : ‖u - v‖ ^ 2 ≤ 0 := by
    have : ‖v‖ = ‖u‖ := hnorm_eq.symm
    rw [this] at hpar
    linarith
  have huv : u = v := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm huv0 (sq_nonneg _))))
  exact funext fun i ↦ congrArg (fun x : EuclideanSpace ℝ ι ↦ x i) huv

/-- Existence and uniqueness of the minimum-norm feasible unregularized (`γ = 0`) Tikhonov
minimizer whenever the feasible polyhedron is nonempty. -/
theorem existsUnique_isMinNormTikhonovZeroSol [DecidableEq ι] [Finite κ]
    (K : Matrix ι_l ι ℝ) (r : ι_l → ℝ) (C : Matrix κ ι ℝ) (b : κ → ℝ)
    (hfeas : ∃ n₀, Optimization.IsQPFeasible C b n₀) :
    ∃! n₀, IsMinNormTikhonovZeroSol K r C b n₀ := by
  obtain ⟨nInit, hInit⟩ := exists_tikhonovSol K r le_rfl C b hfeas
  let S₀ : Set (EuclideanSpace ℝ ι) :=
    {x | Optimization.IsQPPrimalOpt (tikhonovHessian K 0) (tikhonovGrad K r) C b x.ofLp}
  have hS₀_closed : IsClosed S₀ := by
    have heq : S₀ = (WithLp.ofLp ⁻¹' Optimization.qpFeasibleSet C b) ∩
        {x : EuclideanSpace ℝ ι |
          Optimization.qpObj (tikhonovHessian K 0) (tikhonovGrad K r) x.ofLp ≤
            Optimization.qpObj (tikhonovHessian K 0) (tikhonovGrad K r) nInit} := by
      ext x
      simp only [S₀, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
        Optimization.mem_qpFeasibleSet_iff, Optimization.isQPPrimalOpt_iff]
      refine and_congr_right fun hx ↦ ⟨fun hmin ↦ hmin nInit hInit.feasible, fun hle m hm ↦ ?_⟩
      exact hle.trans (hInit.le_of_feasible hm)
    rw [heq]
    have hcont_ofLp : Continuous (WithLp.ofLp : EuclideanSpace ℝ ι → (ι → ℝ)) :=
      (EuclideanSpace.equiv ι ℝ).continuous
    exact (Optimization.isClosed_qpFeasibleSet C b).preimage hcont_ofLp |>.inter
      (isClosed_le ((Optimization.continuous_qpObj _ _).comp hcont_ofLp) continuous_const)
  let T : Set (EuclideanSpace ℝ ι) := S₀ ∩ Metric.closedBall 0 ‖WithLp.toLp 2 nInit‖
  have hT_ne : T.Nonempty := ⟨WithLp.toLp 2 nInit, hInit, by simp [Metric.mem_closedBall]⟩
  have hT_comp : IsCompact T := (isCompact_closedBall (0 : EuclideanSpace ℝ ι) _).inter_left
    hS₀_closed
  obtain ⟨xStar, hxStar_T, hxStar_min⟩ := hT_comp.exists_isMinOn hT_ne continuous_norm.continuousOn
  have hmin : IsMinNormTikhonovZeroSol K r C b xStar.ofLp := by
    refine ⟨hxStar_T.1, fun m hm ↦ ?_⟩
    by_cases hle : ‖WithLp.toLp 2 m‖ ≤ ‖WithLp.toLp 2 nInit‖
    · exact hxStar_min ⟨hm, by simpa [Metric.mem_closedBall] using hle⟩
    · push Not at hle
      have hx_le : ‖xStar‖ ≤ ‖WithLp.toLp 2 nInit‖ := by
        simpa [Metric.mem_closedBall] using hxStar_T.2
      exact hx_le.trans hle.le
  exact ⟨xStar.ofLp, hmin, fun m hm ↦ eq_of_isMinNormTikhonovZeroSol hm hmin⟩

/-- When `K.mulVec` is injective, every unregularized minimizer is automatically the unique
minimum-norm unregularized minimizer. -/
theorem isMinNormTikhonovZeroSol_of_injective [DecidableEq ι] {K : Matrix ι_l ι ℝ} {r : ι_l → ℝ}
    {C : Matrix κ ι ℝ} {b : κ → ℝ} (hK : Function.Injective K.mulVec) {n₀ : ι → ℝ}
    (hopt : Optimization.IsQPPrimalOpt (tikhonovHessian K 0) (tikhonovGrad K r) C b n₀) :
    IsMinNormTikhonovZeroSol K r C b n₀ :=
  ⟨hopt, fun m hm ↦ by rw [hK (mulVec_eq_of_isQPPrimalOpt_zero hopt hm)]⟩

/-- Convergence `lim_{α → 0⁺} n_α = n₀` of the noise-free Tikhonov regularized solutions to the
minimum-norm feasible unregularized solution `n₀` (clarified second assertion of
Proposition 3.9). -/
theorem tendsto_tikhonovSol_of_isMinNormTikhonovZeroSol [DecidableEq ι] {K : Matrix ι_l ι ℝ}
    {r : ι_l → ℝ} {C : Matrix κ ι ℝ} {b : κ → ℝ} {n₀ : ι → ℝ} (n : ℝ → ι → ℝ)
    (hmin0 : IsMinNormTikhonovZeroSol K r C b n₀)
    (hopt : ∀ α, 0 < α →
      Optimization.IsQPPrimalOpt (tikhonovHessian K α) (tikhonovGrad K r) C b (n α)) :
    Tendsto (fun α ↦ WithLp.toLp 2 (n α)) (𝓝[>] (0 : ℝ)) (𝓝 (WithLp.toLp 2 n₀)) := by
  have hnorm_le : ∀ α, 0 < α → ‖WithLp.toLp 2 (n α)‖ ≤ ‖WithLp.toLp 2 n₀‖ := by
    intro α hα
    have h0' := ((tikhonov_isQPPrimalOpt_iff K r 0 C b n₀).mp hmin0.1).2 (n α) (hopt α hα).feasible
    have hα' := ((tikhonov_isQPPrimalOpt_iff K r α C b (n α)).mp (hopt α hα)).2 n₀ hmin0.1.feasible
    simp only [tikhonovObj_def, mul_zero, zero_mul, add_zero] at h0'
    simp only [tikhonovObj_def] at hα'
    have hsq_le : α * ‖WithLp.toLp 2 (n α)‖ ^ 2 ≤ α * ‖WithLp.toLp 2 n₀‖ ^ 2 := by linarith
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (le_of_mul_le_mul_left hsq_le hα)
  rw [tendsto_iff_seq_tendsto]
  intro α hα_tend
  have hα_pos : ∀ᶠ k in atTop, 0 < α k := hα_tend (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))
  have hα_zero : Tendsto α atTop (𝓝 0) := hα_tend.mono_right nhdsWithin_le_nhds
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hα_pos
  have hfreq' : ∀ N : ℕ, ∃ k ≥ N, 0 < α k ∧ ε ≤ dist (WithLp.toLp 2 (n (α k))) (WithLp.toLp 2 n₀) :=
    fun N ↦ by
      obtain ⟨k, hk, hdist⟩ := hfreq (max N N₀)
      exact ⟨k, (le_max_left _ _).trans hk, hN₀ k ((le_max_right _ _).trans hk), hdist⟩
  choose φ_step hφ_ge hφ_pos hφ_dist using hfreq'
  let φ : ℕ → ℕ := Nat.rec (φ_step 0) (fun _ prev ↦ φ_step (prev + 1))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hφ_ge (φ k + 1))
  have hφ_pos' (k : ℕ) : 0 < α (φ k) := by
    cases k with
    | zero => exact hφ_pos 0
    | succ m => exact hφ_pos (φ m + 1)
  have hφ_dist' (k : ℕ) : ε ≤ dist (WithLp.toLp 2 (n (α (φ k)))) (WithLp.toLp 2 n₀) := by
    cases k with
    | zero => exact hφ_dist 0
    | succ m => exact hφ_dist (φ m + 1)
  have hmem_ball (k : ℕ) :
      WithLp.toLp 2 (n (α (φ k))) ∈
        Metric.closedBall (0 : EuclideanSpace ℝ ι) ‖WithLp.toLp 2 n₀‖ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hnorm_le (α (φ k)) (hφ_pos' k)
  obtain ⟨xStar, hxStar_ball, ψ, hψ_mono, hx_conv⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ ι) ‖WithLp.toLp 2 n₀‖).tendsto_subseq hmem_ball
  let idx := φ ∘ ψ
  have hidx_mono : StrictMono idx := hφ_mono.comp hψ_mono
  have hα_sub : Tendsto (fun k ↦ α (idx k)) atTop (𝓝 0) :=
    hα_zero.comp hidx_mono.tendsto_atTop
  have hcont_ofLp : Continuous (WithLp.ofLp : EuclideanSpace ℝ ι → (ι → ℝ)) :=
    (EuclideanSpace.equiv ι ℝ).continuous
  have hxStar_feas : Optimization.IsQPFeasible C b xStar.ofLp := by
    have hclosed := Optimization.isClosed_qpFeasibleSet C b
    have hmem : ∀ k, (WithLp.toLp 2 (n (α (idx k)))).ofLp ∈ Optimization.qpFeasibleSet C b :=
      fun k ↦ (hopt (α (idx k)) (hφ_pos' (ψ k))).feasible
    exact hclosed.mem_of_tendsto ((hcont_ofLp.tendsto xStar).comp hx_conv)
      (Eventually.of_forall hmem)
  have hxStar_opt : Optimization.IsQPPrimalOpt (tikhonovHessian K 0) (tikhonovGrad K r) C b
      xStar.ofLp := by
    rw [tikhonov_isQPPrimalOpt_iff]
    refine ⟨hxStar_feas, fun m hm ↦ ?_⟩
    have hlim_obj : Tendsto
        (fun k ↦ ‖WithLp.toLp 2 (K *ᵥ (WithLp.toLp 2 (n (α (idx k)))).ofLp - r)‖ ^ 2)
        atTop (𝓝 (‖WithLp.toLp 2 (K *ᵥ xStar.ofLp - r)‖ ^ 2)) := by
      let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι_l :=
        K.toEuclideanLin.toContinuousLinearMap
      have heq : (fun x : EuclideanSpace ℝ ι ↦ ‖WithLp.toLp 2 (K *ᵥ x.ofLp - r)‖ ^ 2) =
          fun x ↦ ‖L x - WithLp.toLp 2 r‖ ^ 2 := by
        ext x; congr 2
      have hcont : Continuous (fun x : EuclideanSpace ℝ ι ↦
          ‖WithLp.toLp 2 (K *ᵥ x.ofLp - r)‖ ^ 2) := by
        rw [heq]; exact ((L.continuous.sub continuous_const).norm).pow 2
      exact (hcont.tendsto xStar).comp hx_conv
    have hlim_ub : Tendsto
        (fun k ↦ ‖WithLp.toLp 2 (K *ᵥ n₀ - r)‖ ^ 2 + α (idx k) * ‖WithLp.toLp 2 n₀‖ ^ 2)
        atTop (𝓝 (‖WithLp.toLp 2 (K *ᵥ n₀ - r)‖ ^ 2 + 0 * ‖WithLp.toLp 2 n₀‖ ^ 2)) :=
      tendsto_const_nhds.add (hα_sub.mul tendsto_const_nhds)
    rw [zero_mul, add_zero] at hlim_ub
    have hle_seq : ∀ k, ‖WithLp.toLp 2 (K *ᵥ n (α (idx k)) - r)‖ ^ 2 ≤
        ‖WithLp.toLp 2 (K *ᵥ n₀ - r)‖ ^ 2 + α (idx k) * ‖WithLp.toLp 2 n₀‖ ^ 2 := fun k ↦ by
      have hα' := ((tikhonov_isQPPrimalOpt_iff K r (α (idx k)) C b (n (α (idx k)))).mp
        (hopt (α (idx k)) (hφ_pos' (ψ k)))).2 n₀ hmin0.1.feasible
      simp only [tikhonovObj_def] at hα'
      have hnn : 0 ≤ (1 / 2 : ℝ) * α (idx k) * ‖WithLp.toLp 2 (n (α (idx k)))‖ ^ 2 :=
        mul_nonneg (mul_nonneg (by norm_num) (hφ_pos' (ψ k)).le) (sq_nonneg _)
      linarith
    have hle_res : ‖WithLp.toLp 2 (K *ᵥ xStar.ofLp - r)‖ ^ 2 ≤
        ‖WithLp.toLp 2 (K *ᵥ n₀ - r)‖ ^ 2 :=
      le_of_tendsto_of_tendsto hlim_obj hlim_ub (Eventually.of_forall hle_seq)
    have h0m := ((tikhonov_isQPPrimalOpt_iff K r 0 C b n₀).mp hmin0.1).2 m hm
    simp only [tikhonovObj_def, mul_zero, zero_mul, add_zero] at h0m ⊢
    linarith
  have hxStar_min : IsMinNormTikhonovZeroSol K r C b xStar.ofLp := by
    refine ⟨hxStar_opt, fun m hm ↦ ?_⟩
    have hx_le : ‖xStar‖ ≤ ‖WithLp.toLp 2 n₀‖ := by
      simpa [Metric.mem_closedBall] using hxStar_ball
    exact hx_le.trans (hmin0.2 m hm)
  have hxStar_eq : xStar = WithLp.toLp 2 n₀ := by
    have heq := eq_of_isMinNormTikhonovZeroSol hxStar_min hmin0
    ext i; exact congrFun heq i
  rw [hxStar_eq] at hx_conv
  have hdist_lim : Tendsto (fun k ↦ dist (WithLp.toLp 2 (n (α (idx k)))) (WithLp.toLp 2 n₀))
      atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hx_conv
  have hge_lim : ε ≤ 0 := ge_of_tendsto hdist_lim (Eventually.of_forall fun k ↦ hφ_dist' (ψ k))
  linarith

/-- Corollary of noise-free convergence when `K.mulVec` is injective: `n_α → n₀` as `α → 0⁺` for
the unique unregularized minimizer `n₀`. -/
theorem tendsto_tikhonovSol_of_injective [DecidableEq ι] {K : Matrix ι_l ι ℝ} {r : ι_l → ℝ}
    {C : Matrix κ ι ℝ} {b : κ → ℝ} (hK : Function.Injective K.mulVec) {n₀ : ι → ℝ} (n : ℝ → ι → ℝ)
    (hopt0 : Optimization.IsQPPrimalOpt (tikhonovHessian K 0) (tikhonovGrad K r) C b n₀)
    (hopt : ∀ α, 0 < α →
      Optimization.IsQPPrimalOpt (tikhonovHessian K α) (tikhonovGrad K r) C b (n α)) :
    Tendsto (fun α ↦ WithLp.toLp 2 (n α)) (𝓝[>] (0 : ℝ)) (𝓝 (WithLp.toLp 2 n₀)) :=
  tendsto_tikhonovSol_of_isMinNormTikhonovZeroSol n
    (isMinNormTikhonovZeroSol_of_injective hK hopt0) hopt

end NoiseFreeConvergence

/-! ### 3. Data Perturbation Stability Bounds (Section 3.4) -/

section StabilityBounds

variable {ι ι_l κ : Type*} [Fintype ι] [Fintype ι_l]

private lemma tikhonov_data_stability_sq [DecidableEq ι] {K : Matrix ι_l ι ℝ} {r r' : ι_l → ℝ}
    {C : Matrix κ ι ℝ} {b : κ → ℝ} {α : ℝ} (hα : 0 ≤ α) {nα nα' : ι → ℝ}
    (hopt : Optimization.IsQPPrimalOpt (tikhonovHessian K α) (tikhonovGrad K r) C b nα)
    (hopt' : Optimization.IsQPPrimalOpt (tikhonovHessian K α) (tikhonovGrad K r') C b nα') :
    ‖WithLp.toLp 2 (K *ᵥ (nα - nα'))‖ ^ 2 + α * ‖WithLp.toLp 2 (nα - nα')‖ ^ 2 ≤
      ‖WithLp.toLp 2 (r - r')‖ * ‖WithLp.toLp 2 (K *ᵥ (nα - nα'))‖ := by
  have hvi1 := variational_ineq_tikhonov hα hopt hopt'.feasible
  have hvi2 := variational_ineq_tikhonov hα hopt' hopt.feasible
  have hsum : ‖WithLp.toLp 2 (K *ᵥ (nα - nα'))‖ ^ 2 + α * ‖WithLp.toLp 2 (nα - nα')‖ ^ 2 ≤
      (r - r') ⬝ᵥ (K *ᵥ (nα - nα')) := by
    have hKeq : ‖WithLp.toLp 2 (K *ᵥ (nα - nα'))‖ ^ 2 =
        (nα - nα') ⬝ᵥ ((Kᵀ * K) *ᵥ (nα - nα')) := by
      rw [euclidean_norm_sq_eq_dot, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
        dotProduct_comm]
    have hneq : ‖WithLp.toLp 2 (nα - nα')‖ ^ 2 = (nα - nα') ⬝ᵥ (nα - nα') :=
      euclidean_norm_sq_eq_dot _
    have hid : (nα' - nα) ⬝ᵥ ((Kᵀ * K) *ᵥ nα - Kᵀ *ᵥ r + α • nα) +
        (nα - nα') ⬝ᵥ ((Kᵀ * K) *ᵥ nα' - Kᵀ *ᵥ r' + α • nα') =
        -((nα - nα') ⬝ᵥ ((Kᵀ * K) *ᵥ (nα - nα'))) -
          α * ((nα - nα') ⬝ᵥ (nα - nα')) + (r - r') ⬝ᵥ (K *ᵥ (nα - nα')) := by
      have hsymm : nα ⬝ᵥ ((Kᵀ * K) *ᵥ nα') = nα' ⬝ᵥ ((Kᵀ * K) *ᵥ nα) := by
        rw [dotProduct_mulVec, ← mulVec_transpose, transpose_mul, transpose_transpose,
          dotProduct_comm]
      have hr : (r - r') ⬝ᵥ (K *ᵥ (nα - nα')) =
          (nα - nα') ⬝ᵥ (Kᵀ *ᵥ r) - (nα - nα') ⬝ᵥ (Kᵀ *ᵥ r') := by
        rw [← transpose_mulVec_dot, mulVec_sub, dotProduct_comm, dotProduct_sub]
      rw [hr]
      simp only [sub_dotProduct, dotProduct_sub, dotProduct_add, dotProduct_smul, mulVec_sub,
        smul_eq_mul]
      rw [hsymm, dotProduct_comm nα' nα]
      ring
    rw [hKeq, hneq]; linarith
  have hcs : (r - r') ⬝ᵥ (K *ᵥ (nα - nα')) ≤
      ‖WithLp.toLp 2 (r - r')‖ * ‖WithLp.toLp 2 (K *ᵥ (nα - nα'))‖ := by
    rw [dot_eq_real_inner]
    exact real_inner_le_norm _ _
  exact hsum.trans hcs

/-- First data-perturbation bound of Proposition 3.10 (Equation (3.15), valid for all `α ≥ 0`):
`‖K (n_α - ñ_α)‖₂ ≤ ‖r - r̃‖₂`. -/
theorem tikhonovResidual_lip_of_data [DecidableEq ι] {K : Matrix ι_l ι ℝ} {r r' : ι_l → ℝ}
    {C : Matrix κ ι ℝ} {b : κ → ℝ} {α : ℝ} (hα : 0 ≤ α) {nα nα' : ι → ℝ}
    (hopt : Optimization.IsQPPrimalOpt (tikhonovHessian K α) (tikhonovGrad K r) C b nα)
    (hopt' : Optimization.IsQPPrimalOpt (tikhonovHessian K α) (tikhonovGrad K r') C b nα') :
    ‖WithLp.toLp 2 (K *ᵥ (nα - nα'))‖ ≤ ‖WithLp.toLp 2 (r - r')‖ := by
  have hsq := tikhonov_data_stability_sq hα hopt hopt'
  have hnn : 0 ≤ α * ‖WithLp.toLp 2 (nα - nα')‖ ^ 2 := mul_nonneg hα (sq_nonneg _)
  have hle : ‖WithLp.toLp 2 (K *ᵥ (nα - nα'))‖ ^ 2 ≤
      ‖WithLp.toLp 2 (r - r')‖ * ‖WithLp.toLp 2 (K *ᵥ (nα - nα'))‖ := by linarith
  by_cases h0 : ‖WithLp.toLp 2 (K *ᵥ (nα - nα'))‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hpos : 0 < ‖WithLp.toLp 2 (K *ᵥ (nα - nα'))‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    rw [sq] at hle
    exact le_of_mul_le_mul_right hle hpos

/-- Second data-perturbation bound of Proposition 3.10 (Equation (3.15), `α > 0`):
`‖n_α - ñ_α‖₂ ≤ ‖r - r̃‖₂ / √α`. -/
theorem tikhonovSol_lip_of_data [DecidableEq ι] {K : Matrix ι_l ι ℝ} {r r' : ι_l → ℝ}
    {C : Matrix κ ι ℝ} {b : κ → ℝ} {α : ℝ} (hα : 0 < α) {nα nα' : ι → ℝ}
    (hopt : Optimization.IsQPPrimalOpt (tikhonovHessian K α) (tikhonovGrad K r) C b nα)
    (hopt' : Optimization.IsQPPrimalOpt (tikhonovHessian K α) (tikhonovGrad K r') C b nα') :
    ‖WithLp.toLp 2 (nα - nα')‖ ≤ ‖WithLp.toLp 2 (r - r')‖ / Real.sqrt α := by
  have hsq := tikhonov_data_stability_sq hα.le hopt hopt'
  have hres := tikhonovResidual_lip_of_data hα.le hopt hopt'
  have hmul : α * ‖WithLp.toLp 2 (nα - nα')‖ ^ 2 ≤ ‖WithLp.toLp 2 (r - r')‖ ^ 2 := by
    have h1 : ‖WithLp.toLp 2 (r - r')‖ * ‖WithLp.toLp 2 (K *ᵥ (nα - nα'))‖ ≤
        ‖WithLp.toLp 2 (r - r')‖ ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hres (norm_nonneg _)
    linarith [sq_nonneg ‖WithLp.toLp 2 (K *ᵥ (nα - nα'))‖]
  have hsqrt_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  rw [le_div_iff₀ hsqrt_pos]
  refine (sq_le_sq₀ (mul_nonneg (norm_nonneg _) hsqrt_pos.le) (norm_nonneg _)).mp ?_
  rw [mul_pow, Real.sq_sqrt hα.le, mul_comm _ α]
  exact hmul

end StabilityBounds

/-! ### 4. Gaussian Noise Moments and Convergence of Noisy Reconstructions (Section 3.4) -/

section NoisyConvergence

variable {ι ι_l κ Ω : Type*} [Fintype ι] [Fintype ι_l] [MeasurableSpace Ω]

private lemma integrable_id_chiSquared (d : ℕ) :
    Integrable (fun x : ℝ ↦ x) (TauCeti.Probability.chiSquaredMeasure (d : ℝ)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Nat.cast_zero, TauCeti.Probability.chiSquaredMeasure_zero]
    exact integrable_dirac (by simp)
  · have hpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have h1 := (TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff hpos 1).mpr (by linarith)
    simpa only [Real.rpow_one] using h1

/-- Exact second-moment identity `𝔼(‖Σ^{-1/2} δ‖₂²) = N_l δ²` and `L¹`-bound
`𝔼(‖Σ^{-1/2} δ‖₂) ≤ √N_l · δ` for independent zero-mean Gaussian noise `ξ_i ~ N(0, (δ σ_i)²)`
(`δ > 0`, `σ_i > 0`). -/
theorem noiseNormalizedNormSq_expectation [DecidableEq ι_l] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ι_l → Ω → ℝ} {σ : ι_l → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hσ : ∀ i, 0 < σ i) (hindep : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (gaussianReal 0 ⟨(δ * σ i) ^ 2, sq_nonneg _⟩) P) :
    Integrable (fun ω ↦ ‖WithLp.toLp 2 (diagCovSqrtInv σ *ᵥ fun i ↦ ξ i ω)‖ ^ 2) P ∧
      Integrable (fun ω ↦ ‖WithLp.toLp 2 (diagCovSqrtInv σ *ᵥ fun i ↦ ξ i ω)‖) P ∧
      ∫ ω, ‖WithLp.toLp 2 (diagCovSqrtInv σ *ᵥ fun i ↦ ξ i ω)‖ ^ 2 ∂P =
        (Fintype.card ι_l : ℝ) * δ ^ 2 ∧
      ∫ ω, ‖WithLp.toLp 2 (diagCovSqrtInv σ *ᵥ fun i ↦ ξ i ω)‖ ∂P ≤
        Real.sqrt (Fintype.card ι_l : ℝ) * δ := by
  have hδσ : ∀ i, 0 < δ * σ i := fun i ↦ mul_pos hδ (hσ i)
  have hchi := stdNoiseWeightedSq_hasLaw_chiSquared (μ := fun _ ↦ (0 : ℝ)) hδσ hindep hlaw
  have hsq_eq : (fun ω ↦ ‖WithLp.toLp 2 (diagCovSqrtInv σ *ᵥ fun i ↦ ξ i ω)‖ ^ 2) =
      fun ω ↦ δ ^ 2 * ∑ i : ι_l, ((ξ i ω - 0) / (δ * σ i)) ^ 2 := by
    ext ω
    rw [euclidean_norm_sq_eq_dot, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [diagCovSqrtInv_mulVec_apply, sub_zero]
    field_simp [hδ.ne', (hσ i).ne']
  have hS_int : Integrable (fun ω ↦ ∑ i : ι_l, ((ξ i ω - 0) / (δ * σ i)) ^ 2) P :=
    (integrable_map_measure (g := id) aestronglyMeasurable_id hchi.aemeasurable).mp
      (by rw [hchi.map_eq]; exact integrable_id_chiSquared (Fintype.card ι_l))
  have hsq_int :
      Integrable (fun ω ↦ ‖WithLp.toLp 2 (diagCovSqrtInv σ *ᵥ fun i ↦ ξ i ω)‖ ^ 2) P := by
    rw [hsq_eq]
    exact hS_int.const_mul (δ ^ 2)
  have hnorm_aemeas : AEStronglyMeasurable
      (fun ω ↦ ‖WithLp.toLp 2 (diagCovSqrtInv σ *ᵥ fun i ↦ ξ i ω)‖) P := by
    have hS_aemeas := hchi.aemeasurable
    have hnorm_eq : (fun ω ↦ ‖WithLp.toLp 2 (diagCovSqrtInv σ *ᵥ fun i ↦ ξ i ω)‖) =
        fun ω ↦ Real.sqrt (δ ^ 2 * ∑ i : ι_l, ((ξ i ω - 0) / (δ * σ i)) ^ 2) := by
      ext ω
      rw [← congrFun hsq_eq ω, Real.sqrt_sq (norm_nonneg _)]
    rw [hnorm_eq]
    have hcont : Continuous (fun x : ℝ ↦ Real.sqrt (δ ^ 2 * x)) :=
      Real.continuous_sqrt.comp (continuous_const.mul continuous_id)
    exact hcont.aestronglyMeasurable.comp_aemeasurable hS_aemeas
  have hmemLp : MemLp (fun ω ↦ ‖WithLp.toLp 2 (diagCovSqrtInv σ *ᵥ fun i ↦ ξ i ω)‖) 2 P := by
    rw [memLp_two_iff_integrable_sq_norm hnorm_aemeas]
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hsq_int
  have hnorm_int : Integrable (fun ω ↦ ‖WithLp.toLp 2 (diagCovSqrtInv σ *ᵥ fun i ↦ ξ i ω)‖) P :=
    hmemLp.integrable one_le_two
  have hexp_sq : ∫ ω, ‖WithLp.toLp 2 (diagCovSqrtInv σ *ᵥ fun i ↦ ξ i ω)‖ ^ 2 ∂P =
      (Fintype.card ι_l : ℝ) * δ ^ 2 := by
    rw [hsq_eq, integral_const_mul, stdNoiseWeightedSq_expectation_eq_card hδσ hindep hlaw,
      mul_comm]
  have hexp_norm : ∫ ω, ‖WithLp.toLp 2 (diagCovSqrtInv σ *ᵥ fun i ↦ ξ i ω)‖ ∂P ≤
      Real.sqrt (Fintype.card ι_l : ℝ) * δ := by
    calc ∫ ω, ‖WithLp.toLp 2 (diagCovSqrtInv σ *ᵥ fun i ↦ ξ i ω)‖ ∂P
        ≤ Real.sqrt (∫ ω, ‖WithLp.toLp 2 (diagCovSqrtInv σ *ᵥ fun i ↦ ξ i ω)‖ ^ 2 ∂P) :=
          MeasureTheory.integral_le_sqrt_integral_sq hmemLp
      _ = Real.sqrt ((Fintype.card ι_l : ℝ) * δ ^ 2) := by rw [hexp_sq]
      _ = Real.sqrt (Fintype.card ι_l : ℝ) * δ := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hδ.le]
  exact ⟨hsq_int, hnorm_int, hexp_sq, hexp_norm⟩

/-- Convergence in `L¹` expectation of noisy Tikhonov reconstructions as `δ → 0⁺` under
`𝔼(‖r_δ - r_true‖₂) = O(δ)`, `α(δ) → 0`, and `δ² / α(δ) → 0`, where `n₀` is the minimum-norm
noise-free feasible minimizer (Theorem 3.11). -/
theorem tikhonovNoisy_convergence_of_bigO [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {K : Matrix ι_l ι ℝ} {rTrue : ι_l → ℝ} {C : Matrix κ ι ℝ} {b : κ → ℝ} {n₀ : ι → ℝ}
    {α : ℝ → ℝ} {r : ℝ → Ω → ι_l → ℝ} {nNoisy : ℝ → Ω → ι → ℝ}
    (hmin0 : IsMinNormTikhonovZeroSol K rTrue C b n₀)
    (hα_pos : ∀ δ, 0 < δ → 0 < α δ)
    (hα_zero : Tendsto α (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hδ_α : Tendsto (fun δ ↦ δ ^ 2 / α δ) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hr_meas : ∀ δ, 0 < δ → Measurable (r δ))
    (hr_int : ∀ δ, 0 < δ → Integrable (fun ω ↦ ‖WithLp.toLp 2 (r δ ω - rTrue)‖) P)
    (hr_bigO : (fun δ ↦ ∫ ω, ‖WithLp.toLp 2 (r δ ω - rTrue)‖ ∂P) =O[𝓝[>] (0 : ℝ)] id)
    (hopt_noisy : ∀ δ, 0 < δ → ∀ ω,
      Optimization.IsQPPrimalOpt (tikhonovHessian K (α δ)) (tikhonovGrad K (r δ ω)) C b
        (nNoisy δ ω)) :
    (∀ δ, 0 < δ → Integrable (fun ω ↦ ‖WithLp.toLp 2 (nNoisy δ ω - n₀)‖) P) ∧
      Tendsto (fun δ ↦ ∫ ω, ‖WithLp.toLp 2 (nNoisy δ ω - n₀)‖ ∂P) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hfeas : ∃ m, Optimization.IsQPFeasible C b m := ⟨n₀, hmin0.1.feasible⟩
  choose sol hsol_opt hsol_uniq using fun (a : {t : ℝ // 0 < t}) (y : ι_l → ℝ) ↦
    existsUnique_tikhonovSol K y a.2 C b hfeas
  have hsol_cont : ∀ (a : {t : ℝ // 0 < t}),
      Continuous (fun y : ι_l → ℝ ↦ WithLp.toLp 2 (sol a y)) := fun a ↦ by
    rw [Metric.continuous_iff]
    intro y ε hε
    have hcont_toLp : Continuous (WithLp.toLp 2 : (ι_l → ℝ) → EuclideanSpace ℝ ι_l) :=
      (EuclideanSpace.equiv ι_l ℝ).symm.continuous
    obtain ⟨η, hη, hη_ball⟩ := Metric.continuous_iff.mp hcont_toLp y (ε * Real.sqrt a.1)
      (mul_pos hε (Real.sqrt_pos.mpr a.2))
    refine ⟨η, hη, fun y' hy' ↦ ?_⟩
    have hlip := tikhonovSol_lip_of_data a.2 (hsol_opt a y') (hsol_opt a y)
    have hdist_r : ‖WithLp.toLp 2 (y' - y)‖ < ε * Real.sqrt a.1 := by
      simpa only [dist_eq_norm, WithLp.toLp_sub] using hη_ball y' hy'
    calc dist (WithLp.toLp 2 (sol a y')) (WithLp.toLp 2 (sol a y))
        = ‖WithLp.toLp 2 (sol a y' - sol a y)‖ := by rw [dist_eq_norm, WithLp.toLp_sub]
      _ ≤ ‖WithLp.toLp 2 (y' - y)‖ / Real.sqrt a.1 := hlip
      _ < (ε * Real.sqrt a.1) / Real.sqrt a.1 :=
          div_lt_div_of_pos_right hdist_r (Real.sqrt_pos.mpr a.2)
      _ = ε := mul_div_cancel_right₀ ε (Real.sqrt_pos.mpr a.2).ne'
  let nDet : ℝ → ι → ℝ := fun a ↦ if ha : 0 < a then sol ⟨a, ha⟩ rTrue else n₀
  have hnDet_opt : ∀ a, 0 < a →
      Optimization.IsQPPrimalOpt (tikhonovHessian K a) (tikhonovGrad K rTrue) C b (nDet a) :=
    fun a ha ↦ by simpa [nDet, ha] using hsol_opt ⟨a, ha⟩ rTrue
  have hpointwise : ∀ δ (hδ : 0 < δ) ω,
      ‖WithLp.toLp 2 (nNoisy δ ω - n₀)‖ ≤
        ‖WithLp.toLp 2 (r δ ω - rTrue)‖ / Real.sqrt (α δ) +
          ‖WithLp.toLp 2 (nDet (α δ) - n₀)‖ := fun δ hδ ω ↦ by
    have h1 := tikhonovSol_lip_of_data (hα_pos δ hδ) (hopt_noisy δ hδ ω)
      (hnDet_opt (α δ) (hα_pos δ hδ))
    have htri : WithLp.toLp 2 (nNoisy δ ω - n₀) =
        WithLp.toLp 2 (nNoisy δ ω - nDet (α δ)) + WithLp.toLp 2 (nDet (α δ) - n₀) := by
      ext i; simp
    rw [htri]
    linarith [norm_add_le (WithLp.toLp 2 (nNoisy δ ω - nDet (α δ)))
      (WithLp.toLp 2 (nDet (α δ) - n₀))]
  have hint_noisy : ∀ δ, 0 < δ → Integrable (fun ω ↦ ‖WithLp.toLp 2 (nNoisy δ ω - n₀)‖) P := by
    intro δ hδ
    have ha : 0 < α δ := hα_pos δ hδ
    have heq_fn : (fun ω ↦ ‖WithLp.toLp 2 (nNoisy δ ω - n₀)‖) =
        (fun y : ι_l → ℝ ↦ ‖WithLp.toLp 2 (sol ⟨α δ, ha⟩ y) - WithLp.toLp 2 n₀‖) ∘ r δ := by
      ext ω
      have hsol_eq : nNoisy δ ω = sol ⟨α δ, ha⟩ (r δ ω) :=
        hsol_uniq ⟨α δ, ha⟩ (r δ ω) (nNoisy δ ω) (hopt_noisy δ hδ ω)
      simp [hsol_eq, WithLp.toLp_sub]
    have hmeas : AEStronglyMeasurable (fun ω ↦ ‖WithLp.toLp 2 (nNoisy δ ω - n₀)‖) P := by
      rw [heq_fn]
      exact (((hsol_cont ⟨α δ, ha⟩).sub continuous_const).norm).measurable.comp (hr_meas δ hδ)
        |>.aestronglyMeasurable
    have hdom : Integrable (fun ω ↦
        ‖WithLp.toLp 2 (r δ ω - rTrue)‖ / Real.sqrt (α δ) +
          ‖WithLp.toLp 2 (nDet (α δ) - n₀)‖) P :=
      ((hr_int δ hδ).div_const _).add (integrable_const _)
    exact hdom.mono' hmeas (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hpointwise δ hδ ω)
  refine ⟨hint_noisy, ?_⟩
  have hexp_bound : ∀ δ, 0 < δ →
      ∫ ω, ‖WithLp.toLp 2 (nNoisy δ ω - n₀)‖ ∂P ≤
        (∫ ω, ‖WithLp.toLp 2 (r δ ω - rTrue)‖ ∂P) / Real.sqrt (α δ) +
          ‖WithLp.toLp 2 (nDet (α δ) - n₀)‖ := fun δ hδ ↦ by
    have hdom : Integrable (fun ω ↦
        ‖WithLp.toLp 2 (r δ ω - rTrue)‖ / Real.sqrt (α δ) +
          ‖WithLp.toLp 2 (nDet (α δ) - n₀)‖) P :=
      ((hr_int δ hδ).div_const _).add (integrable_const _)
    calc ∫ ω, ‖WithLp.toLp 2 (nNoisy δ ω - n₀)‖ ∂P
        ≤ ∫ ω, (‖WithLp.toLp 2 (r δ ω - rTrue)‖ / Real.sqrt (α δ) +
            ‖WithLp.toLp 2 (nDet (α δ) - n₀)‖) ∂P :=
          integral_mono (hint_noisy δ hδ) hdom (hpointwise δ hδ)
      _ = (∫ ω, ‖WithLp.toLp 2 (r δ ω - rTrue)‖ ∂P) / Real.sqrt (α δ) +
            ‖WithLp.toLp 2 (nDet (α δ) - n₀)‖ := by
          rw [integral_add ((hr_int δ hδ).div_const _) (integrable_const _), integral_div,
            integral_const, probReal_univ, one_smul]
  have hterm1 : Tendsto
      (fun δ ↦ (∫ ω, ‖WithLp.toLp 2 (r δ ω - rTrue)‖ ∂P) / Real.sqrt (α δ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    obtain ⟨C₀, hC₀_ev⟩ := Asymptotics.isBigO_iff.mp hr_bigO
    have hsqrt_lim : Tendsto (fun δ ↦ Real.sqrt (δ ^ 2 / α δ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hδ_α
    have hub_lim : Tendsto (fun δ ↦ max C₀ 0 * Real.sqrt (δ ^ 2 / α δ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hsqrt_lim
    refine squeeze_zero' (eventually_nhdsWithin_of_forall fun δ hδ ↦
        div_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (Real.sqrt_nonneg _))
      ?_ hub_lim
    filter_upwards [hC₀_ev, self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with δ hδ_big hδ_pos
    have hnn_int : 0 ≤ ∫ ω, ‖WithLp.toLp 2 (r δ ω - rTrue)‖ ∂P :=
      integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_of_nonneg hnn_int, id_eq, Real.norm_of_nonneg hδ_pos.le] at hδ_big
    have hle_max : ∫ ω, ‖WithLp.toLp 2 (r δ ω - rTrue)‖ ∂P ≤ max C₀ 0 * δ :=
      hδ_big.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ_pos.le)
    calc (∫ ω, ‖WithLp.toLp 2 (r δ ω - rTrue)‖ ∂P) / Real.sqrt (α δ)
        ≤ (max C₀ 0 * δ) / Real.sqrt (α δ) :=
          div_le_div_of_nonneg_right hle_max (Real.sqrt_nonneg _)
      _ = max C₀ 0 * Real.sqrt (δ ^ 2 / α δ) := by
          rw [Real.sqrt_div (sq_nonneg δ), Real.sqrt_sq hδ_pos.le, mul_div_assoc]
  have hterm2 : Tendsto (fun δ ↦ ‖WithLp.toLp 2 (nDet (α δ) - n₀)‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hdet_tend := tendsto_tikhonovSol_of_isMinNormTikhonovZeroSol nDet hmin0 hnDet_opt
    have hα_nhds : Tendsto α (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hα_zero
        (eventually_nhdsWithin_of_forall fun δ hδ ↦ hα_pos δ hδ)
    have hcomp := hdet_tend.comp hα_nhds
    have hnorm := tendsto_iff_norm_sub_tendsto_zero.mp hcomp
    simpa only [Function.comp_def, ← WithLp.toLp_sub] using hnorm
  have hsum_lim : Tendsto
      (fun δ ↦ (∫ ω, ‖WithLp.toLp 2 (r δ ω - rTrue)‖ ∂P) / Real.sqrt (α δ) +
        ‖WithLp.toLp 2 (nDet (α δ) - n₀)‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [add_zero] using hterm1.add hterm2
  exact squeeze_zero'
    (eventually_nhdsWithin_of_forall fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (eventually_nhdsWithin_of_forall fun δ hδ ↦ hexp_bound δ hδ) hsum_lim

/-- Gaussian-noise specialization of Theorem 3.11 under Assumption 3.8:
if `ξ δ i ~ N(0, (δ σ_i)²)` are independent measurable noise components and
`r δ ω = Σ^{-1/2} (e_true + ξ δ ω)`, then `lim_{δ → 0⁺} 𝔼(‖n_{α(δ)}^δ - n₀‖₂) = 0`. -/
theorem tikhonovNoisy_convergence_gaussian [DecidableEq ι] [DecidableEq ι_l]
    {P : Measure Ω} [IsProbabilityMeasure P] {K_N : Matrix ι_l ι ℝ} {eTrue σ : ι_l → ℝ}
    {C : Matrix κ ι ℝ} {b : κ → ℝ} {n₀ : ι → ℝ} {α : ℝ → ℝ}
    {ξ : ℝ → ι_l → Ω → ℝ} {nNoisy : ℝ → Ω → ι → ℝ}
    (hσ : ∀ i, 0 < σ i)
    (hmin0 : IsMinNormTikhonovZeroSol (diagCovSqrtInv σ * K_N) (diagCovSqrtInv σ *ᵥ eTrue) C b n₀)
    (hα_pos : ∀ δ, 0 < δ → 0 < α δ)
    (hα_zero : Tendsto α (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hδ_α : Tendsto (fun δ ↦ δ ^ 2 / α δ) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hξ_meas : ∀ δ, 0 < δ → ∀ i, Measurable (ξ δ i))
    (hξ_indep : ∀ δ, 0 < δ → iIndepFun (ξ δ) P)
    (hξ_law : ∀ δ, 0 < δ → ∀ i, HasLaw (ξ δ i) (gaussianReal 0 ⟨(δ * σ i) ^ 2, sq_nonneg _⟩) P)
    (hopt_noisy : ∀ δ, 0 < δ → ∀ ω,
      Optimization.IsQPPrimalOpt (tikhonovHessian (diagCovSqrtInv σ * K_N) (α δ))
        (tikhonovGrad (diagCovSqrtInv σ * K_N)
          (diagCovSqrtInv σ *ᵥ (eTrue + fun i ↦ ξ δ i ω))) C b (nNoisy δ ω)) :
    Tendsto (fun δ ↦ ∫ ω, ‖WithLp.toLp 2 (nNoisy δ ω - n₀)‖ ∂P) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let r : ℝ → Ω → ι_l → ℝ := fun δ ω ↦ diagCovSqrtInv σ *ᵥ (eTrue + fun i ↦ ξ δ i ω)
  have hr_diff : ∀ δ ω, r δ ω - diagCovSqrtInv σ *ᵥ eTrue =
      diagCovSqrtInv σ *ᵥ fun i ↦ ξ δ i ω := fun δ ω ↦ by
    simp only [r, mulVec_add, add_sub_cancel_left]
  have hr_meas : ∀ δ, 0 < δ → Measurable (r δ) := fun δ hδ ↦ by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    simp only [r, diagCovSqrtInv_mulVec_apply, Pi.add_apply]
    exact (measurable_const.add (hξ_meas δ hδ i)).div_const (σ i)
  have hmom := fun δ hδ ↦ noiseNormalizedNormSq_expectation hδ hσ (hξ_indep δ hδ) (hξ_law δ hδ)
  have hr_int : ∀ δ, 0 < δ →
      Integrable (fun ω ↦ ‖WithLp.toLp 2 (r δ ω - diagCovSqrtInv σ *ᵥ eTrue)‖) P := fun δ hδ ↦ by
    simp_rw [hr_diff δ]
    exact (hmom δ hδ).2.1
  have hr_bigO : (fun δ ↦ ∫ ω, ‖WithLp.toLp 2 (r δ ω - diagCovSqrtInv σ *ᵥ eTrue)‖ ∂P)
      =O[𝓝[>] (0 : ℝ)] id := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨Real.sqrt (Fintype.card ι_l : ℝ), eventually_nhdsWithin_of_forall fun δ hδ ↦ ?_⟩
    have hδ_pos : 0 < δ := hδ
    simp_rw [hr_diff δ]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), id_eq,
      Real.norm_of_nonneg hδ_pos.le]
    exact (hmom δ hδ_pos).2.2.2
  exact (tikhonovNoisy_convergence_of_bigO hmin0 hα_pos hα_zero hδ_α hr_meas hr_int hr_bigO
    hopt_noisy).2

end NoisyConvergence

/-! ### 5. Algorithm 1 Discrepancy-Principle Admissibility (Section 3.5) -/

section ModelGeneration

/-- Admissibility guarantee for Algorithm 1 (Section 3.5, discrepancy-principle check): for a
positive-definite regularization matrix `R` and nonnegativity constraints `n ≥ 0`, whenever the
unregularized nonnegative least-squares residual squared `R_lsqnng = ‖K n₀ - r‖₂²` and target
residual squared `τTarget` (e.g. `τ_j N_l δ²`) satisfy `R_lsqnng < τTarget < ‖r‖₂²`, there exists a
unique strictly positive `γ > 0` and a unique nonnegative minimizer `nTrial` of the generalized
Tikhonov objective with squared residual equal to `τTarget`. -/
theorem modelGeneration_discrepancy_admissible {N N_l : ℕ}
    (K : Matrix (Fin N_l) (Fin N) ℝ) (r : Fin N_l → ℝ)
    {R : Matrix (Fin N) (Fin N) ℝ} (hR : R.PosDef) {n₀ : Fin N → ℝ}
    (hopt0 : Optimization.IsQPPrimalOpt (tikhonovHessian K 0) (tikhonovGrad K r)
      (-(1 : Matrix (Fin N) (Fin N) ℝ)) 0 n₀)
    {τTarget : ℝ} (hlow : ‖WithLp.toLp 2 (K *ᵥ n₀ - r)‖ ^ 2 < τTarget)
    (hhigh : τTarget < ‖WithLp.toLp 2 r‖ ^ 2) :
    ∃! γ : ℝ, 0 < γ ∧ ∃! nTrial : Fin N → ℝ,
      (∀ i, 0 ≤ nTrial i) ∧
      (∀ m : Fin N → ℝ, (∀ i, 0 ≤ m i) →
        (1 / 2 : ℝ) * ‖WithLp.toLp 2 (K *ᵥ nTrial - r)‖ ^ 2 +
            (1 / 2 : ℝ) * γ * (nTrial ⬝ᵥ (R *ᵥ nTrial)) ≤
          (1 / 2 : ℝ) * ‖WithLp.toLp 2 (K *ᵥ m - r)‖ ^ 2 +
            (1 / 2 : ℝ) * γ * (m ⬝ᵥ (R *ᵥ m))) ∧
      ‖WithLp.toLp 2 (K *ᵥ nTrial - r)‖ ^ 2 = τTarget := by
  obtain ⟨U, _, _, hUU, hU_det, _, hred0⟩ :=
    generalized_tikhonov_cholesky_reduction K r (1 : Matrix (Fin N) (Fin N) ℝ) hR 0
  have hred : ∀ (γ : ℝ) (v : Fin N → ℝ),
      ((1 / 2 : ℝ) * ‖WithLp.toLp 2 (K *ᵥ (U⁻¹ *ᵥ v) - r)‖ ^ 2 +
          (1 / 2 : ℝ) * γ * ((U⁻¹ *ᵥ v) ⬝ᵥ (R *ᵥ (U⁻¹ *ᵥ v))) =
        tikhonovObj (K * U⁻¹) r γ v) ∧
      (Optimization.IsQPFeasible (-(1 : Matrix (Fin N) (Fin N) ℝ)) 0 (U⁻¹ *ᵥ v) ↔
        Optimization.IsQPFeasible (-(1 * U⁻¹)) 0 v) := fun γ v ↦ by
    constructor
    · rw [tikhonovObj_def, ← hUU, mulVec_mulVec]
      have hquad : (U⁻¹ *ᵥ v) ⬝ᵥ ((Uᵀ * U) *ᵥ (U⁻¹ *ᵥ v)) = ‖WithLp.toLp 2 v‖ ^ 2 := by
        rw [← mulVec_mulVec, ← transpose_mulVec_dot, transpose_transpose, mulVec_mulVec,
          Matrix.mul_nonsing_inv U hU_det, one_mulVec, euclidean_norm_sq_eq_dot]
      rw [hquad]
    · exact (hred0 v).2
  let K' := K * U⁻¹
  let C' := (1 : Matrix (Fin N) (Fin N) ℝ) * U⁻¹
  have hU_mul : ∀ n : Fin N → ℝ, U⁻¹ *ᵥ (U *ᵥ n) = n := fun n ↦ by
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul U hU_det, one_mulVec]
  have hfeas0 : ∃ v, Optimization.IsQPFeasible (-C') 0 v := ⟨0, fun i ↦ by simp⟩
  have hex_v : ∀ γ : ℝ, 0 ≤ γ →
      ∃ v : Fin N → ℝ, Optimization.IsQPPrimalOpt (tikhonovHessian K' γ) (tikhonovGrad K' r)
        (-C') 0 v := fun γ hγ ↦ exists_tikhonovSol K' r hγ (-C') 0 hfeas0
  let v : ℝ → Fin N → ℝ := fun γ ↦
    if hγ : 0 ≤ γ then Classical.choose (hex_v γ hγ) else 0
  have hv_opt : ∀ γ, 0 ≤ γ →
      Optimization.IsQPPrimalOpt (tikhonovHessian K' γ) (tikhonovGrad K' r) (-C') 0 (v γ) :=
    fun γ hγ ↦ by simpa only [v, dite_eq_left hγ] using Classical.choose_spec (hex_v γ hγ)
  have hv0_opt : Optimization.IsQPPrimalOpt (tikhonovHessian K' 0) (tikhonovGrad K' r) (-C') 0
      (U *ᵥ n₀) := by
    rw [tikhonov_isQPPrimalOpt_iff]
    refine ⟨(hred 0 (U *ᵥ n₀)).2.mp (by rw [hU_mul]; exact hopt0.feasible), fun w hw ↦ ?_⟩
    have hm_feas := (hred 0 w).2.mpr hw
    have h0min := ((tikhonov_isQPPrimalOpt_iff K r 0 (-1) 0 n₀).mp hopt0).2 (U⁻¹ *ᵥ w) hm_feas
    rw [← (hred 0 (U *ᵥ n₀)).1, ← (hred 0 w).1, hU_mul]
    simpa only [tikhonovObj_def, mul_zero, zero_mul, add_zero] using h0min
  have hres0_eq : ‖WithLp.toLp 2 (K' *ᵥ v 0 - r)‖ = ‖WithLp.toLp 2 (K *ᵥ n₀ - r)‖ := by
    have hmv := mulVec_eq_of_isQPPrimalOpt_zero (hv_opt 0 le_rfl) hv0_opt
    rw [hmv]; simp only [K', ← mulVec_mulVec, hU_mul]
  have hlt0 : ‖WithLp.toLp 2 (K' *ᵥ v 0 - r)‖ < ‖WithLp.toLp 2 r‖ := by
    rw [hres0_eq]
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hlow.trans hhigh)
  have hlt_all : ∀ γ, 0 ≤ γ → ‖WithLp.toLp 2 (K' *ᵥ v γ - r)‖ < ‖WithLp.toLp 2 r‖ := fun γ hγ ↦
    (ne_zero_forall_of_exists (hv_opt 0 le_rfl) hlt0 γ hγ (v γ) (hv_opt γ hγ)).1
  have hbij := discrepancy_principle_bijection v hv_opt hlt_all
  have hτ_pos : 0 < τTarget := lt_of_le_of_lt (sq_nonneg _) hlow
  have hτ_mem : Real.sqrt τTarget ∈
      Set.Ico ‖WithLp.toLp 2 (K' *ᵥ v 0 - r)‖ ‖WithLp.toLp 2 r‖ := by
    refine ⟨?_, ?_⟩
    · rw [hres0_eq]
      exact (sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
        (by rwa [Real.sq_sqrt hτ_pos.le]) |>.le
    · exact (sq_lt_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp
        (by rwa [Real.sq_sqrt hτ_pos.le])
  obtain ⟨γ, ⟨hγ_nn, hγ_eq⟩, hγ_uniq⟩ := hbij.2 (Real.sqrt τTarget) hτ_mem
  have hγ_pos : 0 < γ := by
    refine lt_of_le_of_ne hγ_nn fun h0 ↦ ?_
    rw [← h0, hres0_eq] at hγ_eq
    have hsq := congrArg (· ^ 2) hγ_eq
    rw [Real.sq_sqrt hτ_pos.le] at hsq
    linarith
  have hequiv_gen : ∀ (γ' : ℝ) (n : Fin N → ℝ),
      ((∀ i, 0 ≤ n i) ∧
        ∀ m : Fin N → ℝ, (∀ i, 0 ≤ m i) →
          (1 / 2 : ℝ) * ‖WithLp.toLp 2 (K *ᵥ n - r)‖ ^ 2 +
              (1 / 2 : ℝ) * γ' * (n ⬝ᵥ (R *ᵥ n)) ≤
            (1 / 2 : ℝ) * ‖WithLp.toLp 2 (K *ᵥ m - r)‖ ^ 2 +
              (1 / 2 : ℝ) * γ' * (m ⬝ᵥ (R *ᵥ m))) ↔
        Optimization.IsQPPrimalOpt (tikhonovHessian K' γ') (tikhonovGrad K' r) (-C') 0
          (U *ᵥ n) := by
    intro γ' n
    have hfeas_iff : ∀ m : Fin N → ℝ, (∀ i, 0 ≤ m i) ↔
        Optimization.IsQPFeasible (-(1 : Matrix (Fin N) (Fin N) ℝ)) 0 m := fun m ↦ by
      simp [Optimization.isQPFeasible_iff, neg_mulVec, one_mulVec]
    rw [tikhonov_isQPPrimalOpt_iff, hfeas_iff n]
    refine and_congr (by simpa only [hU_mul] using (hred γ' (U *ᵥ n)).2) ?_
    constructor
    · intro hmin w hw
      have hm := (hfeas_iff (U⁻¹ *ᵥ w)).mpr ((hred γ' w).2.mpr hw)
      have hle := hmin (U⁻¹ *ᵥ w) hm
      rw [← (hred γ' (U *ᵥ n)).1, ← (hred γ' w).1, hU_mul]
      exact hle
    · intro hmin m hm
      have hw := (hred γ' (U *ᵥ m)).2.mp (by rwa [hU_mul, ← hfeas_iff])
      have hle := hmin (U *ᵥ m) hw
      rw [← (hred γ' (U *ᵥ n)).1, ← (hred γ' (U *ᵥ m)).1, hU_mul, hU_mul] at hle
      exact hle
  refine ⟨γ, ⟨hγ_pos, ?_⟩, ?_⟩
  · refine ⟨U⁻¹ *ᵥ v γ, ⟨?_, ?_, ?_⟩, ?_⟩
    · have h1 := (hequiv_gen γ (U⁻¹ *ᵥ v γ)).mpr (by
        rw [mulVec_mulVec, Matrix.mul_nonsing_inv U hU_det, one_mulVec]
        exact hv_opt γ hγ_nn)
      exact h1.1
    · have h1 := (hequiv_gen γ (U⁻¹ *ᵥ v γ)).mpr (by
        rw [mulVec_mulVec, Matrix.mul_nonsing_inv U hU_det, one_mulVec]
        exact hv_opt γ hγ_nn)
      exact h1.2
    · rw [show K *ᵥ (U⁻¹ *ᵥ v γ) = K' *ᵥ v γ by rw [mulVec_mulVec], hγ_eq,
        Real.sq_sqrt hτ_pos.le]
    · rintro n' ⟨hn'1, hn'2, _⟩
      have hopt' := (hequiv_gen γ n').mp ⟨hn'1, hn'2⟩
      have hveq : U *ᵥ n' = v γ :=
        Optimization.eq_of_isQPPrimalOpt_of_posDef (tikhonovHessian_posDef K' hγ_pos) hopt'
          (hv_opt γ hγ_nn)
      rw [← hU_mul n', hveq]
  · rintro γ' ⟨hγ'_pos, n', ⟨hn'1, hn'2, hres'⟩, _⟩
    have hopt' := (hequiv_gen γ' n').mp ⟨hn'1, hn'2⟩
    have hveq : U *ᵥ n' = v γ' :=
      Optimization.eq_of_isQPPrimalOpt_of_posDef (tikhonovHessian_posDef K' hγ'_pos) hopt'
        (hv_opt γ' hγ'_pos.le)
    have hnorm' : ‖WithLp.toLp 2 (K' *ᵥ v γ' - r)‖ = Real.sqrt τTarget := by
      have hKv : K' *ᵥ v γ' = K *ᵥ n' := by
        rw [← hveq, mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul U hU_det,
          Matrix.mul_one]
      rw [hKv, ← Real.sqrt_sq (norm_nonneg _), hres']
    exact hγ_uniq γ' ⟨hγ'_pos.le, hnorm'⟩

end ModelGeneration

end Papers.arxiv_1606_01293
