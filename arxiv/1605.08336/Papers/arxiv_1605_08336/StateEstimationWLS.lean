module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirsad Cosovic, Dejan Vukobratovic,
   "Distributed Gauss-Newton Method for AC State Estimation: A Belief Propagation Approach",
   arXiv:1605.08336 (v1), https://arxiv.org/abs/1605.08336. Original paper copyright (c) 2016
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Star
public import Mathlib.Data.Fintype.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.Filter.Extr
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Weighted Least-Squares and Gauss-Newton AC State Estimation

This module formalizes the centralized nonlinear weighted least-squares (WLS) and Gauss-Newton
formulation for AC electric power system state estimation from Cosovic and Vukobratovic,
*Distributed Gauss-Newton Method for AC State Estimation: A Belief Propagation Approach*
(`arXiv:1605.08336v1`).

## Main Definitions

* `Papers.arxiv_1605_08336.residualVec`: measurement residual vector `r(x) = z - h(x)` (Eq. (1)).
* `Papers.arxiv_1605_08336.precisionWeightMatrix`, `sqrtPrecisionMatrix`: diagonal precision
  weight matrix `W = diag(v_m⁻¹)` and its square root `W^{1/2}`.
* `Papers.arxiv_1605_08336.nonlinearLikelihood`, `nonlinearWlsObjective`: full nonlinear
  Gaussian likelihood (Eq. (3)) and nonlinear WLS objective.
* `Papers.arxiv_1605_08336.linearizedMeas`: linearized measurement map `g(Δx) = J Δx` (Eq. (6)).
* `Papers.arxiv_1605_08336.jointResidualLikelihood`: joint Gaussian likelihood of independent
  measurement residuals (Eqs. (7)–(8)).
* `Papers.arxiv_1605_08336.wlsObjective`: weighted least-squares objective
  `‖W^{1/2}(r - J Δx)‖₂² = ∑ m, (v m)⁻¹ * (r m - (J *ᵥ dx) m) ^ 2` (Eq. (5)).
* `Papers.arxiv_1605_08336.SatisfiesNormalEq`: Gauss-Newton weighted normal equations
  `(Jᵀ * W * J) *ᵥ Δx = (Jᵀ * W) *ᵥ r` (Eq. (4.1)).
* `Papers.arxiv_1605_08336.jacobianMatrix`: analytical Jacobian matrix `∂h_m / ∂x_i` (Eq. (15)).
* `Papers.arxiv_1605_08336.gaussNewtonOuterStep`, `gaussNewtonWlsStep`,
  `gaussNewtonTrajectory`, `gaussNewtonWlsTrajectory`: Gauss-Newton updates and trajectories
  (Eqs. (4.1)–(4.2), (8)).
* `Papers.arxiv_1605_08336.rmseMetric`: root mean square error convergence metric
  `(1 / n) * ‖x̂ - x^ν‖₂` (Eq. (19)).

## Main Results

* `Papers.arxiv_1605_08336.isMaxOn_nonlinearLikelihood_iff_isMinOn_nonlinearWls`: equivalence
  between nonlinear MLE/MAP (Eq. (3)) and nonlinear WLS minimization.
* `Papers.arxiv_1605_08336.jointResidualLikelihood_eq_const_mul_exp`,
  `Papers.arxiv_1605_08336.isMaxOn_likelihood_iff_isMinOn_wls`: equivalence between maximizing the
  Gaussian residual likelihood (Eq. (8)) and minimizing the linearized WLS objective (Eq. (5)).
* `Papers.arxiv_1605_08336.wlsObjective_eq_norm_sq`,
  `Papers.arxiv_1605_08336.rmseMetric_eq_norm`: exact Euclidean `L²` norm identities.
* `Papers.arxiv_1605_08336.satisfiesNormalEq_iff_componentwise`,
  `Papers.arxiv_1605_08336.wlsObjective_add`,
  `Papers.arxiv_1605_08336.isMinOn_wlsObjective_iff_satisfiesNormalEq`: exact quadratic expansion
  and characterization of global WLS minimizers via the weighted normal equations.
* `Papers.arxiv_1605_08336.posDef_weightedGramMatrix`,
  `Papers.arxiv_1605_08336.unique_normalEq_of_injective`,
  `Papers.arxiv_1605_08336.gaussNewtonWlsStep_satisfiesNormalEq`: positive definiteness of
  `Jᵀ * W * J` and optimality of the Gauss-Newton WLS step under full column rank.

All declarations are proved under standard Lean axioms.
-/

noncomputable section

public section

namespace Papers.arxiv_1605_08336

open scoped NNReal Real
open Matrix ProbabilityTheory

section StateEstimationModel

/-- Measurement residual vector `r(x) = z - h(x)` comparing observed measurements `z` with the
nonlinear AC measurement model `h(x)`. -/
def residualVec {N M : Type*} (h : (N → ℝ) → (M → ℝ)) (z : M → ℝ) (x : N → ℝ) : M → ℝ :=
  fun m ↦ z m - h x m

theorem residualVec_def {N M : Type*} (h : (N → ℝ) → (M → ℝ)) (z : M → ℝ) (x : N → ℝ) :
    residualVec h z x = fun m ↦ z m - h x m := by
  ext m
  simp [residualVec]

@[simp]
theorem residualVec_apply {N M : Type*} (h : (N → ℝ) → (M → ℝ)) (z : M → ℝ) (x : N → ℝ) (m : M) :
    residualVec h z x m = z m - h x m := by
  simp [residualVec]

/-- Diagonal precision weight matrix `W = diag(v_m⁻¹)` formed from measurement variances `v`. -/
def precisionWeightMatrix {M : Type*} [DecidableEq M] (v : M → ℝ) : Matrix M M ℝ :=
  Matrix.diagonal (fun m ↦ (v m)⁻¹)

theorem precisionWeightMatrix_def {M : Type*} [DecidableEq M] (v : M → ℝ) :
    precisionWeightMatrix v = Matrix.diagonal (fun m ↦ (v m)⁻¹) := by
  simp [precisionWeightMatrix]

@[simp]
theorem precisionWeightMatrix_apply {M : Type*} [DecidableEq M] (v : M → ℝ) (m₁ m₂ : M) :
    precisionWeightMatrix v m₁ m₂ = if m₁ = m₂ then (v m₁)⁻¹ else 0 := by
  simp [precisionWeightMatrix, Matrix.diagonal_apply]

theorem precisionWeightMatrix_isSymm {M : Type*} [DecidableEq M] (v : M → ℝ) :
    (precisionWeightMatrix v).IsSymm := by
  rw [precisionWeightMatrix_def]
  exact Matrix.isSymm_diagonal _

theorem precisionWeightMatrix_posSemidef {M : Type*} [Finite M] [DecidableEq M] {v : M → ℝ}
    (hv : ∀ m, 0 ≤ v m) :
    (precisionWeightMatrix v).PosSemidef := by
  have _ : Fintype M := Fintype.ofFinite M
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (precisionWeightMatrix_isSymm v) (fun x ↦ ?_)
  simp only [precisionWeightMatrix_def, Matrix.mulVec_diagonal, dotProduct, star_trivial]
  refine Finset.sum_nonneg (fun m _ ↦ ?_)
  have hsq : x m * ((v m)⁻¹ * x m) = (v m)⁻¹ * (x m) ^ 2 := by ring
  rw [hsq]
  exact mul_nonneg (inv_nonneg.mpr (hv m)) (sq_nonneg _)

theorem precisionWeightMatrix_posDef {M : Type*} [Finite M] [DecidableEq M] {v : M → ℝ}
    (hv : ∀ m, 0 < v m) :
    (precisionWeightMatrix v).PosDef := by
  have _ : Fintype M := Fintype.ofFinite M
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (precisionWeightMatrix_isSymm v) (fun x hx ↦ ?_)
  simp only [precisionWeightMatrix_def, Matrix.mulVec_diagonal, dotProduct, star_trivial]
  obtain ⟨m₀, hm₀⟩ := Function.ne_iff.mp hx
  refine Finset.sum_pos' (fun m _ ↦ ?_) ⟨m₀, Finset.mem_univ m₀, ?_⟩
  · have hsq : x m * ((v m)⁻¹ * x m) = (v m)⁻¹ * (x m) ^ 2 := by ring
    rw [hsq]
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt (hv m))) (sq_nonneg _)
  · have hsq : x m₀ * ((v m₀)⁻¹ * x m₀) = (v m₀)⁻¹ * (x m₀) ^ 2 := by ring
    rw [hsq]
    exact mul_pos (inv_pos.mpr (hv m₀)) (sq_pos_of_ne_zero hm₀)

/-- Diagonal square-root precision matrix `W^{1/2} = diag((√(v_m))⁻¹)`. -/
def sqrtPrecisionMatrix {M : Type*} [DecidableEq M] (v : M → ℝ) : Matrix M M ℝ :=
  Matrix.diagonal (fun m ↦ (Real.sqrt (v m))⁻¹)

theorem sqrtPrecisionMatrix_def {M : Type*} [DecidableEq M] (v : M → ℝ) :
    sqrtPrecisionMatrix v = Matrix.diagonal (fun m ↦ (Real.sqrt (v m))⁻¹) := by
  simp [sqrtPrecisionMatrix]

@[simp]
theorem sqrtPrecisionMatrix_apply {M : Type*} [DecidableEq M] (v : M → ℝ) (m₁ m₂ : M) :
    sqrtPrecisionMatrix v m₁ m₂ = if m₁ = m₂ then (Real.sqrt (v m₁))⁻¹ else 0 := by
  simp [sqrtPrecisionMatrix, Matrix.diagonal_apply]

theorem sqrtPrecisionMatrix_isSymm {M : Type*} [DecidableEq M] (v : M → ℝ) :
    (sqrtPrecisionMatrix v).IsSymm := by
  rw [sqrtPrecisionMatrix_def]
  exact Matrix.isSymm_diagonal _

theorem sqrtPrecisionMatrix_mul_self {M : Type*} [Fintype M] [DecidableEq M]
    {v : M → ℝ} (hv : ∀ m, 0 ≤ v m) :
    sqrtPrecisionMatrix v * sqrtPrecisionMatrix v = precisionWeightMatrix v := by
  rw [sqrtPrecisionMatrix_def, precisionWeightMatrix_def, Matrix.diagonal_mul_diagonal]
  congr 1
  ext m
  rw [← sq, inv_pow, Real.sq_sqrt (hv m)]

/-- Linearized measurement increment map `g(Δx) = J Δx` associated with Jacobian matrix `J`. -/
def linearizedMeas {N M : Type*} [Fintype N] (J : Matrix M N ℝ) (dx : N → ℝ) : M → ℝ :=
  J.mulVec dx

theorem linearizedMeas_def {N M : Type*} [Fintype N] (J : Matrix M N ℝ) (dx : N → ℝ) :
    linearizedMeas J dx = J.mulVec dx := by
  simp [linearizedMeas]

@[simp]
theorem linearizedMeas_apply {N M : Type*} [Fintype N] (J : Matrix M N ℝ) (dx : N → ℝ) (m : M) :
    linearizedMeas J dx m = J.mulVec dx m := by
  simp [linearizedMeas]

theorem linearizedMeas_zero {N M : Type*} [Fintype N] (J : Matrix M N ℝ) :
    linearizedMeas J 0 = 0 := by
  simp [linearizedMeas]

theorem linearizedMeas_add {N M : Type*} [Fintype N] (J : Matrix M N ℝ) (dx₁ dx₂ : N → ℝ) :
    linearizedMeas J (dx₁ + dx₂) = linearizedMeas J dx₁ + linearizedMeas J dx₂ := by
  simp [linearizedMeas, Matrix.mulVec_add]

/-- Full nonlinear Gaussian likelihood `∏ m, N(z_m | h_m(x), v_m)` of independent measurements
(Eq. (3)). -/
def nonlinearLikelihood {N M : Type*} [Fintype M]
    (h : (N → ℝ) → (M → ℝ)) (z v : M → ℝ) (x : N → ℝ) : ℝ :=
  ∏ m : M, ProbabilityTheory.gaussianPDFReal (h x m) (v m).toNNReal (z m)

theorem nonlinearLikelihood_def {N M : Type*} [Fintype M]
    (h : (N → ℝ) → (M → ℝ)) (z v : M → ℝ) :
    nonlinearLikelihood h z v =
      fun x ↦ ∏ m : M, ProbabilityTheory.gaussianPDFReal (h x m) (v m).toNNReal (z m) := by
  ext x
  simp [nonlinearLikelihood]

@[simp]
theorem nonlinearLikelihood_apply {N M : Type*} [Fintype M]
    (h : (N → ℝ) → (M → ℝ)) (z v : M → ℝ) (x : N → ℝ) :
    nonlinearLikelihood h z v x =
      ∏ m : M, ProbabilityTheory.gaussianPDFReal (h x m) (v m).toNNReal (z m) := by
  simp [nonlinearLikelihood]

theorem nonlinearLikelihood_nonneg {N M : Type*} [Fintype M]
    (h : (N → ℝ) → (M → ℝ)) (z v : M → ℝ) (x : N → ℝ) :
    0 ≤ nonlinearLikelihood h z v x := by
  rw [nonlinearLikelihood_apply]
  exact Finset.prod_nonneg (fun m _ ↦ gaussianPDFReal_nonneg _ _ _)

theorem nonlinearLikelihood_pos {N M : Type*} [Fintype M]
    (h : (N → ℝ) → (M → ℝ)) (z : M → ℝ) {v : M → ℝ} (hv : ∀ m, 0 < v m) (x : N → ℝ) :
    0 < nonlinearLikelihood h z v x := by
  rw [nonlinearLikelihood_apply]
  refine Finset.prod_pos (fun m _ ↦ gaussianPDFReal_pos _ _ _ ?_)
  exact ne_of_gt (Real.toNNReal_pos.mpr (hv m))

/-- Full nonlinear weighted least-squares objective `∑ m, v_m⁻¹ * (z_m - h_m(x)) ^ 2`. -/
def nonlinearWlsObjective {N M : Type*} [Fintype M]
    (h : (N → ℝ) → (M → ℝ)) (z v : M → ℝ) (x : N → ℝ) : ℝ :=
  ∑ m : M, (v m)⁻¹ * (z m - h x m) ^ 2

theorem nonlinearWlsObjective_def {N M : Type*} [Fintype M]
    (h : (N → ℝ) → (M → ℝ)) (z v : M → ℝ) :
    nonlinearWlsObjective h z v = fun x ↦ ∑ m : M, (v m)⁻¹ * (z m - h x m) ^ 2 := by
  ext x
  simp [nonlinearWlsObjective]

@[simp]
theorem nonlinearWlsObjective_apply {N M : Type*} [Fintype M]
    (h : (N → ℝ) → (M → ℝ)) (z v : M → ℝ) (x : N → ℝ) :
    nonlinearWlsObjective h z v x = ∑ m : M, (v m)⁻¹ * (z m - h x m) ^ 2 := by
  simp [nonlinearWlsObjective]

theorem nonlinearWlsObjective_nonneg {N M : Type*} [Fintype M]
    (h : (N → ℝ) → (M → ℝ)) (z : M → ℝ) {v : M → ℝ} (hv : ∀ m, 0 ≤ v m) (x : N → ℝ) :
    0 ≤ nonlinearWlsObjective h z v x := by
  rw [nonlinearWlsObjective_apply]
  exact Finset.sum_nonneg (fun m _ ↦ mul_nonneg (inv_nonneg.mpr (hv m)) (sq_nonneg _))

theorem nonlinearWlsObjective_eq_dotProduct_mulVec {N M : Type*} [Fintype M] [DecidableEq M]
    (h : (N → ℝ) → (M → ℝ)) (z v : M → ℝ) (x : N → ℝ) :
    nonlinearWlsObjective h z v x =
      residualVec h z x ⬝ᵥ (precisionWeightMatrix v *ᵥ residualVec h z x) := by
  simp only [nonlinearWlsObjective_apply, precisionWeightMatrix_def, Matrix.mulVec_diagonal,
    dotProduct, residualVec_apply]
  refine Finset.sum_congr rfl (fun m _ ↦ ?_)
  ring

theorem nonlinearWlsObjective_eq_norm_sq {N M : Type*} [Fintype M] [DecidableEq M]
    (h : (N → ℝ) → (M → ℝ)) (z : M → ℝ) {v : M → ℝ} (hv : ∀ m, 0 ≤ v m) (x : N → ℝ) :
    nonlinearWlsObjective h z v x =
      ‖(WithLp.toLp 2 (sqrtPrecisionMatrix v *ᵥ residualVec h z x) :
        EuclideanSpace ℝ M)‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [nonlinearWlsObjective_apply, sqrtPrecisionMatrix_def, Matrix.mulVec_diagonal,
    residualVec_apply]
  refine Finset.sum_congr rfl (fun m _ ↦ ?_)
  change (v m)⁻¹ * (z m - h x m) ^ 2 = ((Real.sqrt (v m))⁻¹ * (z m - h x m)) ^ 2
  rw [mul_pow, inv_pow, Real.sq_sqrt (hv m)]

theorem nonlinearLikelihood_eq_const_mul_exp {N M : Type*} [Fintype M]
    (h : (N → ℝ) → (M → ℝ)) (z : M → ℝ) {v : M → ℝ} (hv : ∀ m, 0 < v m) (x : N → ℝ) :
    nonlinearLikelihood h z v x =
      (∏ m : M, (Real.sqrt (2 * Real.pi * v m))⁻¹) *
        Real.exp (-(1 / 2) * nonlinearWlsObjective h z v x) := by
  have hfactor : ∀ m : M,
      ProbabilityTheory.gaussianPDFReal (h x m) (v m).toNNReal (z m) =
        (Real.sqrt (2 * Real.pi * v m))⁻¹ *
          Real.exp (-(1 / 2) * ((v m)⁻¹ * (z m - h x m) ^ 2)) := by
    intro m
    have hvm : ((v m).toNNReal : ℝ) = v m := Real.coe_toNNReal (v m) (le_of_lt (hv m))
    rw [gaussianPDFReal_def]
    dsimp only
    rw [hvm]
    congr 2
    ring
  simp_rw [nonlinearLikelihood_apply, hfactor, Finset.prod_mul_distrib,
    nonlinearWlsObjective_apply, Finset.mul_sum, Real.exp_sum]

theorem nonlinearLikelihood_le_iff_nonlinearWls_ge {N M : Type*} [Fintype M]
    (h : (N → ℝ) → (M → ℝ)) (z : M → ℝ) {v : M → ℝ} (hv : ∀ m, 0 < v m) (x₁ x₂ : N → ℝ) :
    nonlinearLikelihood h z v x₁ ≤ nonlinearLikelihood h z v x₂ ↔
      nonlinearWlsObjective h z v x₂ ≤ nonlinearWlsObjective h z v x₁ := by
  rw [nonlinearLikelihood_eq_const_mul_exp h z hv x₁,
    nonlinearLikelihood_eq_const_mul_exp h z hv x₂]
  have hconst : 0 < ∏ m : M, (Real.sqrt (2 * Real.pi * v m))⁻¹ := by
    refine Finset.prod_pos (fun m _ ↦ inv_pos.mpr (Real.sqrt_pos.mpr ?_))
    positivity [hv m]
  rw [mul_le_mul_iff_right₀ hconst, Real.exp_le_exp]
  constructor <;> intro hle <;> linarith

/-- Equivalence between maximizing the nonlinear Gaussian likelihood (Eq. (3)) and minimizing the
nonlinear weighted least-squares objective over `Set.univ`. -/
theorem isMaxOn_nonlinearLikelihood_iff_isMinOn_nonlinearWls {N M : Type*} [Fintype M]
    (h : (N → ℝ) → (M → ℝ)) (z : M → ℝ) {v : M → ℝ} (hv : ∀ m, 0 < v m) (x : N → ℝ) :
    IsMaxOn (nonlinearLikelihood h z v) Set.univ x ↔
      IsMinOn (nonlinearWlsObjective h z v) Set.univ x := by
  have hiff : ∀ x₁ x₂ : N → ℝ,
      nonlinearLikelihood h z v x₁ ≤ nonlinearLikelihood h z v x₂ ↔
        nonlinearWlsObjective h z v x₂ ≤ nonlinearWlsObjective h z v x₁ :=
    nonlinearLikelihood_le_iff_nonlinearWls_ge h z hv
  generalize nonlinearLikelihood h z v = f at hiff ⊢
  generalize nonlinearWlsObjective h z v = g at hiff ⊢
  rw [isMaxOn_iff, isMinOn_iff]
  constructor
  · intro hmax x' hmem
    exact (hiff x' x).mp (hmax x' hmem)
  · intro hmin x' hmem
    exact (hiff x' x).mpr (hmin x' hmem)

end StateEstimationModel

section LikelihoodAndWLS

/-- Joint Gaussian likelihood `∏ m, N(r_m | (J Δx)_m, v_m)` of independent measurement residuals
under linearized state increments `Δx`. -/
def jointResidualLikelihood {N M : Type*} [Fintype N] [Fintype M]
    (r v : M → ℝ) (J : Matrix M N ℝ) (dx : N → ℝ) : ℝ :=
  ∏ m : M, ProbabilityTheory.gaussianPDFReal (J.mulVec dx m) (v m).toNNReal (r m)

theorem jointResidualLikelihood_def {N M : Type*} [Fintype N] [Fintype M]
    (r v : M → ℝ) (J : Matrix M N ℝ) :
    jointResidualLikelihood r v J =
      fun dx ↦ ∏ m : M, ProbabilityTheory.gaussianPDFReal (J.mulVec dx m) (v m).toNNReal (r m) := by
  ext dx
  simp [jointResidualLikelihood]

@[simp]
theorem jointResidualLikelihood_apply {N M : Type*} [Fintype N] [Fintype M]
    (r v : M → ℝ) (J : Matrix M N ℝ) (dx : N → ℝ) :
    jointResidualLikelihood r v J dx =
      ∏ m : M, ProbabilityTheory.gaussianPDFReal (J.mulVec dx m) (v m).toNNReal (r m) := by
  simp [jointResidualLikelihood]

theorem jointResidualLikelihood_nonneg {N M : Type*} [Fintype N] [Fintype M]
    (r v : M → ℝ) (J : Matrix M N ℝ) (dx : N → ℝ) :
    0 ≤ jointResidualLikelihood r v J dx := by
  rw [jointResidualLikelihood_apply]
  exact Finset.prod_nonneg (fun m _ ↦ gaussianPDFReal_nonneg _ _ _)

theorem jointResidualLikelihood_pos {N M : Type*} [Fintype N] [Fintype M]
    {r v : M → ℝ} (hv : ∀ m, 0 < v m) (J : Matrix M N ℝ) (dx : N → ℝ) :
    0 < jointResidualLikelihood r v J dx := by
  rw [jointResidualLikelihood_apply]
  refine Finset.prod_pos (fun m _ ↦ gaussianPDFReal_pos _ _ _ ?_)
  exact ne_of_gt (Real.toNNReal_pos.mpr (hv m))

/-- Linearized weighted least-squares objective `∑ m, v_m⁻¹ * (r_m - (J Δx)_m) ^ 2`. -/
def wlsObjective {N M : Type*} [Fintype N] [Fintype M]
    (r v : M → ℝ) (J : Matrix M N ℝ) (dx : N → ℝ) : ℝ :=
  ∑ m : M, (v m)⁻¹ * (r m - J.mulVec dx m) ^ 2

theorem wlsObjective_def {N M : Type*} [Fintype N] [Fintype M]
    (r v : M → ℝ) (J : Matrix M N ℝ) :
    wlsObjective r v J = fun dx ↦ ∑ m : M, (v m)⁻¹ * (r m - J.mulVec dx m) ^ 2 := by
  ext dx
  simp [wlsObjective]

@[simp]
theorem wlsObjective_apply {N M : Type*} [Fintype N] [Fintype M]
    (r v : M → ℝ) (J : Matrix M N ℝ) (dx : N → ℝ) :
    wlsObjective r v J dx = ∑ m : M, (v m)⁻¹ * (r m - J.mulVec dx m) ^ 2 := by
  simp [wlsObjective]

theorem wlsObjective_nonneg {N M : Type*} [Fintype N] [Fintype M]
    {r v : M → ℝ} (hv : ∀ m, 0 ≤ v m) (J : Matrix M N ℝ) (dx : N → ℝ) :
    0 ≤ wlsObjective r v J dx := by
  rw [wlsObjective_apply]
  refine Finset.sum_nonneg (fun m _ ↦ ?_)
  exact mul_nonneg (inv_nonneg.mpr (hv m)) (sq_nonneg _)

/-- Quadratic form representation `u ⬝ᵥ (W *ᵥ u)` of the weighted least-squares objective with
residual mismatch `u = r - J *ᵥ dx`. -/
theorem wlsObjective_eq_dotProduct_mulVec {N M : Type*} [Fintype N] [Fintype M] [DecidableEq M]
    (r v : M → ℝ) (J : Matrix M N ℝ) (dx : N → ℝ) :
    wlsObjective r v J dx =
      (r - J.mulVec dx) ⬝ᵥ (precisionWeightMatrix v *ᵥ (r - J.mulVec dx)) := by
  simp only [wlsObjective_apply, precisionWeightMatrix_def, Matrix.mulVec_diagonal,
    dotProduct, Pi.sub_apply]
  refine Finset.sum_congr rfl (fun m _ ↦ ?_)
  ring

/-- Exact `L²` norm representation `‖W^{1/2}(r - J Δx)‖₂²` of the linearized weighted
least-squares objective (Eq. (5)). -/
theorem wlsObjective_eq_norm_sq {N M : Type*} [Fintype N] [Fintype M] [DecidableEq M]
    {v : M → ℝ} (hv : ∀ m, 0 ≤ v m) (r : M → ℝ) (J : Matrix M N ℝ) (dx : N → ℝ) :
    wlsObjective r v J dx =
      ‖(WithLp.toLp 2 (sqrtPrecisionMatrix v *ᵥ (r - J.mulVec dx)) :
        EuclideanSpace ℝ M)‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [wlsObjective_apply, sqrtPrecisionMatrix_def, Matrix.mulVec_diagonal, Pi.sub_apply]
  refine Finset.sum_congr rfl (fun m _ ↦ ?_)
  change (v m)⁻¹ * (r m - J.mulVec dx m) ^ 2 =
    ((Real.sqrt (v m))⁻¹ * (r m - J.mulVec dx m)) ^ 2
  rw [mul_pow, inv_pow, Real.sq_sqrt (hv m)]

/-- Factorization of the joint Gaussian residual likelihood into a state-independent normalizing
constant times `exp (-(1 / 2) * wlsObjective r v J dx)`. -/
theorem jointResidualLikelihood_eq_const_mul_exp {N M : Type*} [Fintype N] [Fintype M]
    {r v : M → ℝ} (hv : ∀ m, 0 < v m) (J : Matrix M N ℝ) (dx : N → ℝ) :
    jointResidualLikelihood r v J dx =
      (∏ m : M, (Real.sqrt (2 * Real.pi * v m))⁻¹) *
        Real.exp (-(1 / 2) * wlsObjective r v J dx) := by
  have hfactor : ∀ m : M,
      ProbabilityTheory.gaussianPDFReal (J.mulVec dx m) (v m).toNNReal (r m) =
        (Real.sqrt (2 * Real.pi * v m))⁻¹ *
          Real.exp (-(1 / 2) * ((v m)⁻¹ * (r m - J.mulVec dx m) ^ 2)) := by
    intro m
    have hvm : ((v m).toNNReal : ℝ) = v m := Real.coe_toNNReal (v m) (le_of_lt (hv m))
    rw [gaussianPDFReal_def]
    dsimp only
    rw [hvm]
    congr 2
    ring
  simp_rw [jointResidualLikelihood_apply, hfactor, Finset.prod_mul_distrib, wlsObjective_apply,
    Finset.mul_sum, Real.exp_sum]

/-- Monotone anti-correspondence between joint Gaussian likelihood values and weighted
least-squares objective values when all measurement variances are strictly positive. -/
theorem jointResidualLikelihood_le_iff_wlsObjective_ge {N M : Type*} [Fintype N] [Fintype M]
    {r v : M → ℝ} (hv : ∀ m, 0 < v m) (J : Matrix M N ℝ) (dx₁ dx₂ : N → ℝ) :
    jointResidualLikelihood r v J dx₁ ≤ jointResidualLikelihood r v J dx₂ ↔
      wlsObjective r v J dx₂ ≤ wlsObjective r v J dx₁ := by
  rw [jointResidualLikelihood_eq_const_mul_exp hv J dx₁,
    jointResidualLikelihood_eq_const_mul_exp hv J dx₂]
  have hconst : 0 < ∏ m : M, (Real.sqrt (2 * Real.pi * v m))⁻¹ := by
    refine Finset.prod_pos (fun m _ ↦ inv_pos.mpr (Real.sqrt_pos.mpr ?_))
    positivity [hv m]
  rw [mul_le_mul_iff_right₀ hconst, Real.exp_le_exp]
  constructor <;> intro h <;> linarith

/-- Equivalence of maximum a posteriori / maximum likelihood increment estimation and weighted
least-squares minimization over `Set.univ`. -/
theorem isMaxOn_likelihood_iff_isMinOn_wls {N M : Type*} [Fintype N] [Fintype M]
    {r v : M → ℝ} (hv : ∀ m, 0 < v m) (J : Matrix M N ℝ) (dx : N → ℝ) :
    IsMaxOn (jointResidualLikelihood r v J) Set.univ dx ↔
      IsMinOn (wlsObjective r v J) Set.univ dx := by
  have hiff : ∀ dx₁ dx₂ : N → ℝ,
      jointResidualLikelihood r v J dx₁ ≤ jointResidualLikelihood r v J dx₂ ↔
        wlsObjective r v J dx₂ ≤ wlsObjective r v J dx₁ :=
    jointResidualLikelihood_le_iff_wlsObjective_ge hv J
  generalize jointResidualLikelihood r v J = f at hiff ⊢
  generalize wlsObjective r v J = g at hiff ⊢
  rw [isMaxOn_iff, isMinOn_iff]
  constructor
  · intro h dx' hmem
    exact (hiff dx' dx).mp (h dx' hmem)
  · intro h dx' hmem
    exact (hiff dx' dx).mpr (h dx' hmem)

end LikelihoodAndWLS

section NormalEquations

/-- Gauss-Newton weighted normal equations `(Jᵀ * W * J) *ᵥ Δx = (Jᵀ * W) *ᵥ r`. -/
def SatisfiesNormalEq {N M : Type*} [Fintype N] [Fintype M] [DecidableEq M]
    (J : Matrix M N ℝ) (v r : M → ℝ) (dx : N → ℝ) : Prop :=
  (Jᵀ * precisionWeightMatrix v * J).mulVec dx = (Jᵀ * precisionWeightMatrix v).mulVec r

theorem satisfiesNormalEq_def {N M : Type*} [Fintype N] [Fintype M] [DecidableEq M]
    (J : Matrix M N ℝ) (v r : M → ℝ) (dx : N → ℝ) :
    SatisfiesNormalEq J v r dx =
      ((Jᵀ * precisionWeightMatrix v * J).mulVec dx = (Jᵀ * precisionWeightMatrix v).mulVec r) := by
  simp [SatisfiesNormalEq]

/-- Componentwise orthogonality characterization of the weighted normal equations: the weighted
residual `W *ᵥ (r - J *ᵥ dx)` is orthogonal to every column of `J`. -/
theorem satisfiesNormalEq_iff_componentwise {N M : Type*} [Fintype N] [Fintype M] [DecidableEq M]
    (J : Matrix M N ℝ) (v r : M → ℝ) (dx : N → ℝ) :
    SatisfiesNormalEq J v r dx ↔
      ∀ i : N, ∑ m : M, J m i * (v m)⁻¹ * (r m - J.mulVec dx m) = 0 := by
  rw [satisfiesNormalEq_def, funext_iff]
  refine forall_congr' (fun i ↦ ?_)
  have hlhs : ((Jᵀ * precisionWeightMatrix v * J).mulVec dx) i =
      ∑ m : M, J m i * (v m)⁻¹ * (J.mulVec dx m) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct, precisionWeightMatrix_def, Matrix.diagonal_mul,
      Matrix.transpose_apply]
    refine Finset.sum_congr rfl (fun m _ ↦ ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    ring
  have hrhs : ((Jᵀ * precisionWeightMatrix v).mulVec r) i =
      ∑ m : M, J m i * (v m)⁻¹ * r m := by
    simp [Matrix.mulVec, dotProduct, precisionWeightMatrix_def, mul_assoc]
  rw [hlhs, hrhs]
  have hdiff :
      (∑ m : M, J m i * (v m)⁻¹ * r m) - (∑ m : M, J m i * (v m)⁻¹ * (J.mulVec dx m)) =
        ∑ m : M, J m i * (v m)⁻¹ * (r m - J.mulVec dx m) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun m _ ↦ ?_)
    ring
  constructor
  · intro h
    rw [← hdiff, h, sub_self]
  · intro h
    linarith [hdiff]

/-- Exact second-order Taylor expansion of the quadratic weighted least-squares objective around
an increment `dx` along a perturbation `δ`. -/
theorem wlsObjective_add {N M : Type*} [Fintype N] [Fintype M]
    (r v : M → ℝ) (J : Matrix M N ℝ) (dx δ : N → ℝ) :
    wlsObjective r v J (dx + δ) =
      wlsObjective r v J dx -
        2 * (∑ i : N, δ i * ∑ m : M, J m i * (v m)⁻¹ * (r m - J.mulVec dx m)) +
        ∑ m : M, (v m)⁻¹ * (J.mulVec δ m) ^ 2 := by
  have hcross :
      (∑ i : N, δ i * ∑ m : M, J m i * (v m)⁻¹ * (r m - J.mulVec dx m)) =
        ∑ m : M, (v m)⁻¹ * (r m - J.mulVec dx m) * (J.mulVec δ m) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m _ ↦ ?_)
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    ring
  rw [hcross]
  simp only [wlsObjective_apply, Matrix.mulVec_add, Pi.add_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun m _ ↦ ?_)
  ring

/-- Global optimality characterization: when all variances are strictly positive, `dx` minimizes
the weighted least-squares objective if and only if `dx` satisfies the weighted normal
equations. -/
theorem isMinOn_wlsObjective_iff_satisfiesNormalEq {N M : Type*} [Fintype N] [Fintype M]
    [DecidableEq M] {r v : M → ℝ} (hv : ∀ m, 0 < v m) (J : Matrix M N ℝ) (dx : N → ℝ) :
    (∀ dx' : N → ℝ, wlsObjective r v J dx ≤ wlsObjective r v J dx') ↔
      SatisfiesNormalEq J v r dx := by
  classical
  rw [satisfiesNormalEq_iff_componentwise]
  constructor
  · intro hmin i
    set g : ℝ := ∑ m : M, J m i * (v m)⁻¹ * (r m - J.mulVec dx m)
    set q : ℝ := ∑ m : M, (v m)⁻¹ * (J.mulVec (Pi.single i 1) m) ^ 2
    have hq_nonneg : 0 ≤ q := by
      refine Finset.sum_nonneg (fun m _ ↦ ?_)
      exact mul_nonneg (inv_nonneg.mpr (le_of_lt (hv m))) (sq_nonneg _)
    have hquad : ∀ t : ℝ, 0 ≤ -2 * (t * g) + t ^ 2 * q := by
      intro t
      have hstep := hmin (dx + t • Pi.single i 1)
      rw [wlsObjective_add] at hstep
      have hlin :
          (∑ j : N, (t • Pi.single i (1 : ℝ)) j *
              ∑ m : M, J m j * (v m)⁻¹ * (r m - J.mulVec dx m)) = t * g := by
        simp [g, Pi.single_apply]
      have hquad_term :
          (∑ m : M, (v m)⁻¹ * (J.mulVec (t • Pi.single i 1) m) ^ 2) = t ^ 2 * q := by
        simp only [q, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun m _ ↦ ?_)
        ring
      rw [hlin, hquad_term] at hstep
      linarith
    have hspec := hquad (g / (q + 1))
    have hq1 : 0 < q + 1 := by linarith
    have hmul : 0 ≤ (-2 * (g / (q + 1) * g) + (g / (q + 1)) ^ 2 * q) * (q + 1) ^ 2 :=
      mul_nonneg hspec (sq_nonneg _)
    have hne : q + 1 ≠ 0 := ne_of_gt hq1
    have hsimp :
        (-2 * (g / (q + 1) * g) + (g / (q + 1)) ^ 2 * q) * (q + 1) ^ 2 =
          -(g ^ 2 * (q + 2)) := by
      field_simp [hne]
      ring
    rw [hsimp] at hmul
    have hsq : g ^ 2 ≤ 0 := by nlinarith
    nlinarith [sq_nonneg g]
  · intro hnorm dx'
    have hdecomp : dx' = dx + (dx' - dx) := (add_sub_cancel dx dx').symm
    rw [hdecomp, wlsObjective_add]
    have hlin :
        (∑ i : N, (dx' - dx) i * ∑ m : M, J m i * (v m)⁻¹ * (r m - J.mulVec dx m)) = 0 := by
      refine Finset.sum_eq_zero (fun i _ ↦ ?_)
      rw [hnorm i, mul_zero]
    have hquad_nonneg : 0 ≤ ∑ m : M, (v m)⁻¹ * (J.mulVec (dx' - dx) m) ^ 2 := by
      refine Finset.sum_nonneg (fun m _ ↦ ?_)
      exact mul_nonneg (inv_nonneg.mpr (le_of_lt (hv m))) (sq_nonneg _)
    linarith

/-- Formulation of global WLS optimality in terms of `IsMinOn` on `Set.univ`. -/
theorem isMinOn_univ_wlsObjective_iff_satisfiesNormalEq {N M : Type*} [Fintype N] [Fintype M]
    [DecidableEq M] {r v : M → ℝ} (hv : ∀ m, 0 < v m) (J : Matrix M N ℝ) (dx : N → ℝ) :
    IsMinOn (wlsObjective r v J) Set.univ dx ↔ SatisfiesNormalEq J v r dx := by
  have hiff := isMinOn_wlsObjective_iff_satisfiesNormalEq (r := r) hv J dx
  generalize wlsObjective r v J = g at hiff ⊢
  rw [isMinOn_iff]
  constructor
  · intro h
    exact hiff.mp (fun dx' ↦ h dx' (Set.mem_univ dx'))
  · intro h dx' _
    exact hiff.mpr h dx'

end NormalEquations

section GainMatrixAndUniqueness

/-- Positive semidefiniteness of the weighted gain matrix `Jᵀ * W * J` for nonnegative
measurement variances. -/
theorem weightedGramMatrix_posSemidef {N M : Type*} [Finite N] [Fintype M] [DecidableEq M]
    {v : M → ℝ} (hv : ∀ m, 0 ≤ v m) (J : Matrix M N ℝ) :
    (Jᵀ * precisionWeightMatrix v * J).PosSemidef := by
  have hW : (precisionWeightMatrix v).PosSemidef := precisionWeightMatrix_posSemidef hv
  simpa using hW.conjTranspose_mul_mul_same J

/-- Positive definiteness of the weighted gain matrix `Jᵀ * W * J` when all measurement variances
are strictly positive and the Jacobian `J` has full column rank (`Function.Injective J.mulVec`). -/
theorem posDef_weightedGramMatrix {N M : Type*} [Fintype N] [Fintype M] [DecidableEq M]
    {v : M → ℝ} (hv : ∀ m, 0 < v m) {J : Matrix M N ℝ} (hJ : Function.Injective J.mulVec) :
    (Jᵀ * precisionWeightMatrix v * J).PosDef := by
  have hW : (precisionWeightMatrix v).PosDef := precisionWeightMatrix_posDef hv
  simpa using hW.conjTranspose_mul_mul_same hJ

/-- Closed-form inverse solution of the weighted normal equations when `J` has full column
rank and all measurement variances are strictly positive. -/
theorem normalEq_sol_of_injective {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    [DecidableEq M] {v : M → ℝ} (hv : ∀ m, 0 < v m) {J : Matrix M N ℝ}
    (hJ : Function.Injective J.mulVec) (r : M → ℝ) :
    SatisfiesNormalEq J v r
      ((Jᵀ * precisionWeightMatrix v * J)⁻¹.mulVec
        ((Jᵀ * precisionWeightMatrix v).mulVec r)) := by
  have hG : (Jᵀ * precisionWeightMatrix v * J).PosDef := posDef_weightedGramMatrix hv hJ
  have hdet : IsUnit (Jᵀ * precisionWeightMatrix v * J).det :=
    Ne.isUnit (ne_of_gt hG.det_pos)
  rw [satisfiesNormalEq_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mulVec]

/-- Existence and uniqueness of the Gauss-Newton increment satisfying the weighted normal
equations under positive measurement variances and full column rank of `J`. -/
theorem unique_normalEq_of_injective {N M : Type*} [Fintype N] [Fintype M] [DecidableEq M]
    {v : M → ℝ} (hv : ∀ m, 0 < v m) {J : Matrix M N ℝ}
    (hJ : Function.Injective J.mulVec) (r : M → ℝ) :
    ∃! dx : N → ℝ, SatisfiesNormalEq J v r dx := by
  classical
  refine ⟨(Jᵀ * precisionWeightMatrix v * J)⁻¹.mulVec ((Jᵀ * precisionWeightMatrix v).mulVec r),
    normalEq_sol_of_injective hv hJ r, ?_⟩
  intro dx hdx
  have hG : (Jᵀ * precisionWeightMatrix v * J).PosDef := posDef_weightedGramMatrix hv hJ
  apply hG.mulVec_injective
  rw [hdx, normalEq_sol_of_injective hv hJ r]

end GainMatrixAndUniqueness

section OuterIterationAndRMSE

/-- Outer Gauss-Newton state update `x^{ν+1} = x^ν + Δx^ν`. -/
def gaussNewtonOuterStep {N : Type*} (x dx : N → ℝ) : N → ℝ :=
  x + dx

theorem gaussNewtonOuterStep_def {N : Type*} (x dx : N → ℝ) :
    gaussNewtonOuterStep x dx = x + dx := by
  simp [gaussNewtonOuterStep]

@[simp]
theorem gaussNewtonOuterStep_apply {N : Type*} (x dx : N → ℝ) (i : N) :
    gaussNewtonOuterStep x dx i = x i + dx i := by
  simp [gaussNewtonOuterStep]

/-- Sequence of outer Gauss-Newton state iterates starting from `x₀` under increment rule `step`. -/
def gaussNewtonTrajectory {N : Type*} (step : (N → ℝ) → (N → ℝ)) (x₀ : N → ℝ) : ℕ → (N → ℝ)
  | 0 => x₀
  | k + 1 => gaussNewtonTrajectory step x₀ k + step (gaussNewtonTrajectory step x₀ k)

@[simp]
theorem gaussNewtonTrajectory_zero {N : Type*} (step : (N → ℝ) → (N → ℝ)) (x₀ : N → ℝ) :
    gaussNewtonTrajectory step x₀ 0 = x₀ := by
  simp [gaussNewtonTrajectory]

@[simp]
theorem gaussNewtonTrajectory_succ {N : Type*}
    (step : (N → ℝ) → (N → ℝ)) (x₀ : N → ℝ) (k : ℕ) :
    gaussNewtonTrajectory step x₀ (k + 1) =
      gaussNewtonOuterStep (gaussNewtonTrajectory step x₀ k)
        (step (gaussNewtonTrajectory step x₀ k)) := by
  simp [gaussNewtonTrajectory, gaussNewtonOuterStep]

/-- Analytical Jacobian matrix `J(x)_{m, i} = ∂h_m / ∂x_i` defined via coordinate-wise
derivatives (Eq. (15)). -/
def jacobianMatrix {N M : Type*} [DecidableEq N] (h : (N → ℝ) → (M → ℝ)) (x : N → ℝ) :
    Matrix M N ℝ :=
  Matrix.of fun m i ↦ deriv (fun t : ℝ ↦ h (Function.update x i t) m) (x i)

theorem jacobianMatrix_def {N M : Type*} [DecidableEq N]
    (h : (N → ℝ) → (M → ℝ)) (x : N → ℝ) :
    jacobianMatrix h x =
      Matrix.of fun m i ↦ deriv (fun t : ℝ ↦ h (Function.update x i t) m) (x i) := by
  unfold jacobianMatrix
  rfl

@[simp]
theorem jacobianMatrix_apply {N M : Type*} [DecidableEq N]
    (h : (N → ℝ) → (M → ℝ)) (x : N → ℝ) (m : M) (i : N) :
    jacobianMatrix h x m i = deriv (fun t : ℝ ↦ h (Function.update x i t) m) (x i) := by
  simp [jacobianMatrix]

/-- If changing state coordinate `i` does not alter measurement `h _ m`, then the corresponding
Jacobian entry `∂h_m / ∂x_i` vanishes identically. -/
theorem jacobianMatrix_eq_zero_of_const {N M : Type*} [DecidableEq N]
    (h : (N → ℝ) → (M → ℝ)) (x : N → ℝ) (m : M) (i : N)
    (hc : ∀ t : ℝ, h (Function.update x i t) m = h x m) :
    jacobianMatrix h x m i = 0 := by
  rw [jacobianMatrix_apply]
  have hfn : (fun t : ℝ ↦ h (Function.update x i t) m) = fun _ ↦ h x m := funext hc
  rw [hfn, deriv_const']

/-- Closed-form Gauss-Newton WLS increment `(J(x)ᵀ W J(x))⁻¹ J(x)ᵀ W r(x)` solving Eq. (4.1)
at operating point `x`. -/
def gaussNewtonWlsStep {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
    (h : (N → ℝ) → (M → ℝ)) (J : (N → ℝ) → Matrix M N ℝ) (z v : M → ℝ) (x : N → ℝ) :
    N → ℝ :=
  ((J x)ᵀ * precisionWeightMatrix v * J x)⁻¹.mulVec
    (((J x)ᵀ * precisionWeightMatrix v).mulVec (residualVec h z x))

theorem gaussNewtonWlsStep_def {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
    (h : (N → ℝ) → (M → ℝ)) (J : (N → ℝ) → Matrix M N ℝ) (z v : M → ℝ) (x : N → ℝ) :
    gaussNewtonWlsStep h J z v x =
      ((J x)ᵀ * precisionWeightMatrix v * J x)⁻¹.mulVec
        (((J x)ᵀ * precisionWeightMatrix v).mulVec (residualVec h z x)) := by
  simp [gaussNewtonWlsStep]

theorem gaussNewtonWlsStep_satisfiesNormalEq {N M : Type*}
    [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
    (h : (N → ℝ) → (M → ℝ)) (J : (N → ℝ) → Matrix M N ℝ) (z : M → ℝ) {v : M → ℝ}
    (hv : ∀ m, 0 < v m) {x : N → ℝ} (hJ : Function.Injective (J x).mulVec) :
    SatisfiesNormalEq (J x) v (residualVec h z x) (gaussNewtonWlsStep h J z v x) :=
  normalEq_sol_of_injective hv hJ (residualVec h z x)

theorem gaussNewtonWlsStep_isMinOn_wls {N M : Type*}
    [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
    (h : (N → ℝ) → (M → ℝ)) (J : (N → ℝ) → Matrix M N ℝ) (z : M → ℝ) {v : M → ℝ}
    (hv : ∀ m, 0 < v m) {x : N → ℝ} (hJ : Function.Injective (J x).mulVec) :
    IsMinOn (wlsObjective (residualVec h z x) v (J x)) Set.univ
      (gaussNewtonWlsStep h J z v x) :=
  (isMinOn_univ_wlsObjective_iff_satisfiesNormalEq hv (J x) _).mpr
    (gaussNewtonWlsStep_satisfiesNormalEq h J z hv hJ)

theorem gaussNewtonWlsStep_isMaxOn_likelihood {N M : Type*}
    [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
    (h : (N → ℝ) → (M → ℝ)) (J : (N → ℝ) → Matrix M N ℝ) (z : M → ℝ) {v : M → ℝ}
    (hv : ∀ m, 0 < v m) {x : N → ℝ} (hJ : Function.Injective (J x).mulVec) :
    IsMaxOn (jointResidualLikelihood (residualVec h z x) v (J x)) Set.univ
      (gaussNewtonWlsStep h J z v x) :=
  (isMaxOn_likelihood_iff_isMinOn_wls hv (J x) _).mpr
    (gaussNewtonWlsStep_isMinOn_wls h J z hv hJ)

/-- Outer Gauss-Newton state trajectory `x^{ν+1} = x^ν + Δx^ν` driven by `gaussNewtonWlsStep`
(Eqs. (4.1)–(4.2) and (8)). -/
def gaussNewtonWlsTrajectory {N M : Type*}
    [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
    (h : (N → ℝ) → (M → ℝ)) (J : (N → ℝ) → Matrix M N ℝ) (z v : M → ℝ) (x₀ : N → ℝ) :
    ℕ → (N → ℝ) :=
  gaussNewtonTrajectory (gaussNewtonWlsStep h J z v) x₀

@[simp]
theorem gaussNewtonWlsTrajectory_zero {N M : Type*}
    [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
    (h : (N → ℝ) → (M → ℝ)) (J : (N → ℝ) → Matrix M N ℝ) (z v : M → ℝ) (x₀ : N → ℝ) :
    gaussNewtonWlsTrajectory h J z v x₀ 0 = x₀ := by
  simp [gaussNewtonWlsTrajectory]

@[simp]
theorem gaussNewtonWlsTrajectory_succ {N M : Type*}
    [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
    (h : (N → ℝ) → (M → ℝ)) (J : (N → ℝ) → Matrix M N ℝ) (z v : M → ℝ) (x₀ : N → ℝ) (ν : ℕ) :
    gaussNewtonWlsTrajectory h J z v x₀ (ν + 1) =
      gaussNewtonOuterStep (gaussNewtonWlsTrajectory h J z v x₀ ν)
        (gaussNewtonWlsStep h J z v (gaussNewtonWlsTrajectory h J z v x₀ ν)) := by
  simp [gaussNewtonWlsTrajectory]

theorem gaussNewtonWlsTrajectory_step_satisfiesNormalEq {N M : Type*}
    [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
    (h : (N → ℝ) → (M → ℝ)) (J : (N → ℝ) → Matrix M N ℝ) (z : M → ℝ) {v : M → ℝ}
    (hv : ∀ m, 0 < v m) (x₀ : N → ℝ) (ν : ℕ)
    (hJ : Function.Injective (J (gaussNewtonWlsTrajectory h J z v x₀ ν)).mulVec) :
    let x := gaussNewtonWlsTrajectory h J z v x₀ ν
    SatisfiesNormalEq (J x) v (residualVec h z x) (gaussNewtonWlsStep h J z v x) :=
  gaussNewtonWlsStep_satisfiesNormalEq h J z hv hJ

/-- Root mean square error metric `(1 / n) * ‖xHat - xNu‖₂` tracking convergence of an iterate
`xNu` toward the reference WLS estimate `xHat`. -/
def rmseMetric {N : Type*} [Fintype N] (xHat xNu : N → ℝ) : ℝ :=
  (Fintype.card N : ℝ)⁻¹ * Real.sqrt (∑ i : N, (xHat i - xNu i) ^ 2)

theorem rmseMetric_def {N : Type*} [Fintype N] (xHat xNu : N → ℝ) :
    rmseMetric xHat xNu = (Fintype.card N : ℝ)⁻¹ * Real.sqrt (∑ i : N, (xHat i - xNu i) ^ 2) := by
  simp [rmseMetric]

@[simp]
theorem rmseMetric_apply {N : Type*} [Fintype N] (xHat xNu : N → ℝ) :
    rmseMetric xHat xNu = (Fintype.card N : ℝ)⁻¹ * Real.sqrt (∑ i : N, (xHat i - xNu i) ^ 2) := by
  simp [rmseMetric]

/-- Euclidean `L²` norm representation `(1 / n) * ‖x̂ - x^ν‖₂` of `rmseMetric` (Eq. (19)). -/
theorem rmseMetric_eq_norm {N : Type*} [Fintype N] (xHat xNu : N → ℝ) :
    rmseMetric xHat xNu =
      (Fintype.card N : ℝ)⁻¹ * ‖(WithLp.toLp 2 (xHat - xNu) : EuclideanSpace ℝ N)‖ := by
  rw [rmseMetric_apply, EuclideanSpace.norm_eq]
  congr 2
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  simp [Real.norm_eq_abs, sq_abs]

theorem rmseMetric_nonneg {N : Type*} [Fintype N] (xHat xNu : N → ℝ) :
    0 ≤ rmseMetric xHat xNu := by
  rw [rmseMetric_apply]
  positivity

theorem rmseMetric_eq_zero_iff {N : Type*} [Fintype N] [Nonempty N] (xHat xNu : N → ℝ) :
    rmseMetric xHat xNu = 0 ↔ xHat = xNu := by
  rw [rmseMetric_apply, mul_eq_zero]
  have hcard : ((Fintype.card N : ℝ)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  simp only [hcard, false_or, Real.sqrt_eq_zero']
  have hnonneg : 0 ≤ ∑ i : N, (xHat i - xNu i) ^ 2 :=
    Finset.sum_nonneg (fun i _ ↦ sq_nonneg _)
  constructor
  · intro hle
    have hzero : ∑ i : N, (xHat i - xNu i) ^ 2 = 0 := le_antisymm hle hnonneg
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)] at hzero
    ext i
    have hi := hzero i (Finset.mem_univ i)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)
  · intro heq
    subst heq
    simp

theorem rmseMetric_symm {N : Type*} [Fintype N] (xHat xNu : N → ℝ) :
    rmseMetric xHat xNu = rmseMetric xNu xHat := by
  simp only [rmseMetric_apply]
  congr 2
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  ring

theorem rmseMetric_self {N : Type*} [Fintype N] (x : N → ℝ) :
    rmseMetric x x = 0 := by
  simp

end OuterIterationAndRMSE

end Papers.arxiv_1605_08336
