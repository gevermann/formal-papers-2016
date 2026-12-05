module

/- Source paper attribution (adapted work):
   Adapted from: Haishan Ye, Luo Luo, Zhihua Zhang, "Revisiting Sub-sampled Newton Methods",
   arXiv:1608.02875v2, https://arxiv.org/abs/1608.02875. Copyright (c) 2016 Haishan Ye, Luo Luo,
   Zhihua Zhang (retained under CC BY 4.0), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
public import PaperLib.Probability.Concentration.LeverageScoreSampling
public import PaperLib.Probability.Concentration.MatrixChernoff
public import TauCeti.Analysis.Calculus.Morse.Linearization

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Analysis.Matrix.Loewner.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Hessian

/-!
# Preliminaries, Matrix Norms, Standing Hypotheses, and Sketching Tools

Foundational definitions and analytic/spectral bridges for *Revisiting Sub-sampled Newton Methods*
(`arXiv:1608.02875v2`, submitted 2016-09-05), over `EuclideanSpace ℝ (Fin p)` and
`Matrix (Fin m) (Fin n) ℝ` with `Matrix.Norms.L2Operator` and `MatrixOrder`.

## Main declarations

- **Finite-sum & Hessian**: `finiteSumObj`, `gradient_finiteSumObj`,
  `contDiff_finiteSumObj`, `contDiffOn_finiteSumObj`,
  `convexOn_finiteSumObj`, `hessianMatrix`,
  `toEuclideanCLM_hessianMatrix`, `toEuclideanLin_hessianMatrix`,
  `l2_opNorm_hessianMatrix_eq`, `isSymm_hessianMatrix`,
  `contDiffAt_isSymm_hessianMatrix`,
  `posSemidef_hessianMatrix_of_convexOn`, `hessianMatrix_avg_eq`,
  `continuousAt_hessianMatrix_of_contDiffAt`,
  `continuousOn_hessianMatrix_of_contDiffOn`,
  `lambdaMin_eq_minEigenvalue`.
- **Norms & condition number**: `frobeniusNorm`,
  `frobeniusNorm_sq_eq_trace_transpose_mul`, `l2_opNorm_le_frobeniusNorm`,
  `frobeniusNorm_le_sqrt_mul_l2_opNorm`, `matrixANorm`,
  `matrixANorm_sq_eq_inner`, `matrixANorm_sq_eq_dotProduct`,
  `matrixANorm_eq_sqrt_inner`,
  `sqrt_minEigenvalue_mul_norm_le_matrixANorm`,
  `matrixANorm_le_sqrt_maxEigenvalue_mul_norm`, `condNumber`,
  `condNumber_eq_maxEigenvalue_div_minEigenvalue`.
- **Problem hypotheses**: `HasComponentHessianBound`,
  `HasComponentHessianBound.norm_hessianMatrix_finiteSumObj_le`,
  `HasMinHessianEig`, `HasMinHessianEig.smul_one_le`,
  `HasMinHessianEig.posDef`, `HasMinHessianEig.l2_opNorm_inv_le`,
  `HasLipschitzHessianOn`,
  `hasLipschitzHessianOn_univ_of_hasLipschitzHessian`.
- **Star-norm & rates**: `starNorm`, `inv_norm_le_starNorm`,
  `starNorm_le_norm`, `ConvergesLinearly`,
  `ConvergesSuperlinearly`, `ConvergesQuadratically`,
  `HasLinearQuadraticStep`, `HasLinearQuadraticRate`,
  `convergesLinearly_of_eventually_step_le`,
  `convergesSuperlinearly_of_step_ratio`,
  `convergesQuadratically_of_step_sq_le`.
- **Subspace embeddings & coherence**: `IsSubspaceEmbedding`,
  `isSubspaceEmbedding_iff_loewner`,
  `IsSubspaceEmbedding.of_orthonormal_range_eq`,
  `matrixLeverageScore`, `matrixLeverageScore_nonneg`,
  `matrixLeverageScore_eq_leverageScore_of_orthonormal`,
  `matrixCoherence`, `matrixCoherence_eq_of_orthonormal`,
  `matrixCoherence_nonneg`,
  `matrixLeverageScore_le_matrixCoherence_div`.

## Source correspondence

From `inexct_newton.tex` (`arXiv:1608.02875v2`, Sections 1–2):
- Sec. 1, Eq. (1): `finiteSumObj`.
- Sec. 2.1, Eqs. (3)–(4): `frobeniusNorm`, `matrixANorm`, `condNumber`, `starNorm`,
  `ConvergesLinearly`, `ConvergesSuperlinearly`, `ConvergesQuadratically`,
  `HasLinearQuadraticStep`, `HasLinearQuadraticRate`, `HasComponentHessianBound`,
  `HasMinHessianEig`, `HasLipschitzHessianOn`.
- Sec. 2.2, Definitions 1–2: `IsSubspaceEmbedding`, `matrixLeverageScore`, `matrixCoherence`.

## Formalization Notes

Two minor typographical notes in Section 2 of `inexct_newton.tex`:
1. Sec. 2.1 (line 429): the linear-quadratic inequality writes `x^{(t+1)} - x^*` in the first RHS
   term instead of `x^{(t)} - x^*` (cf. Eq. (9) in Theorem 3 and Theorem 7, Part 3).
2. Sec. 2.2 (line 463, Definition 2): `\mu(A) = \frac{n}{d} \max_i \|v_{i,*}\|_2^2` uses `n` for
   row count `m`; line 455 normalizes `\ell_i = \|v_{i,*}\|_F^2 / d`, whereas `matrixLeverageScore`
   records unnormalized row leverage `\|v_{i,*}\|_2^2` summing to `d`.
-/

public section

noncomputable section

open Filter InnerProductSpace Matrix Set Topology
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_1608_02875

/-! ### 1. Finite-Sum Objective and Euclidean Hessian -/

section FiniteSumAndHessian
variable {n p : ℕ}

/-- Uniform finite-sum objective `(1 / n) * ∑ i, f i x` on `EuclideanSpace ℝ (Fin p)`. -/
def finiteSumObj (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ) (x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, f i x

/-- Definitional unfolding of `finiteSumObj`. -/
theorem finiteSumObj_def (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) : finiteSumObj f x = (n : ℝ)⁻¹ * ∑ i : Fin n, f i x := by rfl

/-- Gradient of `finiteSumObj f` at `x` when every component `f i` is differentiable at `x`. -/
theorem gradient_finiteSumObj {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {x : EuclideanSpace ℝ (Fin p)} (hf : ∀ i : Fin n, DifferentiableAt ℝ (f i) x) :
    gradient (finiteSumObj f) x = (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (f i) x :=
  PaperLib.Optimization.gradient_avg f hf

/-- `finiteSumObj f` inherits `ContDiff ℝ m` when every component `f i` is `ContDiff ℝ m`. -/
theorem contDiff_finiteSumObj {m : WithTop ℕ∞} {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : ∀ i : Fin n, ContDiff ℝ m (f i)) : ContDiff ℝ m (finiteSumObj f) :=
  contDiff_const.mul (ContDiff.sum fun i _ ↦ hf i)

/-- `finiteSumObj f` inherits `ContDiffOn ℝ m · s` when every `f i` is `ContDiffOn ℝ m · s`. -/
theorem contDiffOn_finiteSumObj {m : WithTop ℕ∞} {s : Set (EuclideanSpace ℝ (Fin p))}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} (hf : ∀ i : Fin n, ContDiffOn ℝ m (f i) s) :
    ContDiffOn ℝ m (finiteSumObj f) s :=
  contDiffOn_const.mul (ContDiffOn.sum fun i _ ↦ hf i)

/-- `finiteSumObj f` preserves convexity on a convex set `s`. -/
theorem convexOn_finiteSumObj {s : Set (EuclideanSpace ℝ (Fin p))} (hs : Convex ℝ s)
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} (hf : ∀ i : Fin n, ConvexOn ℝ s (f i)) :
    ConvexOn ℝ s (finiteSumObj f) := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [finiteSumObj, smul_eq_mul]
  have hsum : ∑ i : Fin n, f i (a • x + b • y) ≤ ∑ i : Fin n, (a * f i x + b * f i y) :=
    Finset.sum_le_sum fun i _ ↦ (hf i).2 hx hy ha hb hab
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, f i (a • x + b • y)
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (a * f i x + b * f i y) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = a * ((n : ℝ)⁻¹ * ∑ i : Fin n, f i x) + b * ((n : ℝ)⁻¹ * ∑ i : Fin n, f i y) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring

end FiniteSumAndHessian

section HessianMatrix
variable {p : ℕ}

/-- The `p × p` real Hessian matrix of `g : EuclideanSpace ℝ (Fin p) → ℝ` at `x`, obtained
from `TauCeti.hessianOperator g x` via `(Matrix.toEuclideanCLM (𝕜 := ℝ)).symm`. -/
def hessianMatrix (g : EuclideanSpace ℝ (Fin p) → ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin p) (Fin p) ℝ :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (TauCeti.hessianOperator g x)

/-- Definitional unfolding of `hessianMatrix`. -/
theorem hessianMatrix_def (g : EuclideanSpace ℝ (Fin p) → ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    hessianMatrix g x = (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (TauCeti.hessianOperator g x) := by
  rfl

/-- Applying `Matrix.toEuclideanCLM` to `hessianMatrix g x` recovers `TauCeti.hessianOperator`. -/
@[simp, grind =]
theorem toEuclideanCLM_hessianMatrix (g : EuclideanSpace ℝ (Fin p) → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (hessianMatrix g x) = TauCeti.hessianOperator g x :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply _

/-- Applying `Matrix.toEuclideanLin` to `hessianMatrix g x` recovers `TauCeti.hessianOperator`. -/
@[simp, grind =]
theorem toEuclideanLin_hessianMatrix (g : EuclideanSpace ℝ (Fin p) → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    Matrix.toEuclideanLin (hessianMatrix g x) =
      (TauCeti.hessianOperator g x : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) := by
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, toEuclideanCLM_hessianMatrix]

/-- The `L2Operator` norm of `hessianMatrix g x` equals `‖TauCeti.hessianOperator g x‖`. -/
theorem l2_opNorm_hessianMatrix_eq (g : EuclideanSpace ℝ (Fin p) → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) : ‖hessianMatrix g x‖ = ‖TauCeti.hessianOperator g x‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM, toEuclideanCLM_hessianMatrix]

/-- Symmetry of `hessianMatrix g x` when `g` is differentiable near `x` and `gradient g` is
differentiable at `x`. -/
theorem isSymm_hessianMatrix {g : EuclideanSpace ℝ (Fin p) → ℝ} {x : EuclideanSpace ℝ (Fin p)}
    (hg : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y) (hgrad : DifferentiableAt ℝ (gradient g) x) :
    (hessianMatrix g x).IsSymm := by
  refine Matrix.isHermitian_iff_isSymm.mp (Matrix.isSymmetric_toEuclideanLin_iff.mp ?_)
  rw [toEuclideanLin_hessianMatrix]
  exact PaperLib.Optimization.isSymmetric_hessianOperator_of_differentiableAt hg hgrad

/-- Symmetry of `hessianMatrix g x` when `g` is `C²` at `x`. -/
theorem contDiffAt_isSymm_hessianMatrix {g : EuclideanSpace ℝ (Fin p) → ℝ}
    {x : EuclideanSpace ℝ (Fin p)} (hg : ContDiffAt ℝ 2 g x) : (hessianMatrix g x).IsSymm :=
  isSymm_hessianMatrix
    ((hg.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt (by norm_num))
    hg.hasFDerivAt_gradient.differentiableAt

/-- Positive semidefiniteness of `hessianMatrix g x` for a `C²` function convex on a
neighborhood `s` of `x`. -/
theorem posSemidef_hessianMatrix_of_convexOn {s : Set (EuclideanSpace ℝ (Fin p))}
    {g : EuclideanSpace ℝ (Fin p) → ℝ} {x : EuclideanSpace ℝ (Fin p)}
    (hconv : ConvexOn ℝ s g) (hs : s ∈ 𝓝 x) (hg : ContDiffAt ℝ 2 g x) :
    (hessianMatrix g x).PosSemidef := by
  have hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
    (hg.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  have hpos := hconv.isPositive_of_hasFDerivAt_gradient hs hd hg.hasFDerivAt_gradient
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (contDiffAt_isSymm_hessianMatrix hg)) fun v ↦ ?_
  have heq : star v ⬝ᵥ hessianMatrix g x *ᵥ v =
      ⟪(TauCeti.hessianOperator g x) (WithLp.toLp 2 v), WithLp.toLp 2 v⟫_ℝ := by
    rw [real_inner_comm, ← toEuclideanCLM_hessianMatrix, Matrix.inner_toEuclideanCLM]; simp
  exact heq ▸ hpos.2 (WithLp.toLp 2 v)

/-- Linearity of `hessianMatrix` under uniform finite-sum averaging. -/
theorem hessianMatrix_avg_eq {n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    {x : EuclideanSpace ℝ (Fin p)} (hf : ∀ i : Fin n, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (f i) y)
    (hg : ∀ i : Fin n, DifferentiableAt ℝ (gradient (f i)) x) :
    hessianMatrix (finiteSumObj f) x = (n : ℝ)⁻¹ • ∑ i : Fin n, hessianMatrix (f i) x := by
  have hgrad_ev : gradient (finiteSumObj f) =ᶠ[𝓝 x]
      fun y ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (f i) y := by
    filter_upwards [Filter.eventually_all.mpr hf] with y hy; exact gradient_finiteSumObj hy
  have hsum : HasFDerivAt (fun y ↦ ∑ i : Fin n, gradient (f i) y)
      (∑ i : Fin n, fderiv ℝ (gradient (f i)) x) x :=
    HasFDerivAt.fun_sum fun i _ ↦ (hg i).hasFDerivAt
  have hsm : (fun y ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (f i) y) =
      (n : ℝ)⁻¹ • fun y ↦ ∑ i : Fin n, gradient (f i) y := rfl
  have hop : TauCeti.hessianOperator (finiteSumObj f) x =
      (n : ℝ)⁻¹ • ∑ i : Fin n, TauCeti.hessianOperator (f i) x := by
    rw [← TauCeti.fderiv_gradient, hgrad_ev.fderiv_eq, hsm, (hsum.const_smul (n : ℝ)⁻¹).fderiv]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ TauCeti.fderiv_gradient (f i) x
  simp only [hessianMatrix_def, hop, map_smul, map_sum]

/-- Continuity of `hessianMatrix g` at a point where `g` is `C²`. -/
theorem continuousAt_hessianMatrix_of_contDiffAt {g : EuclideanSpace ℝ (Fin p) → ℝ}
    {x : EuclideanSpace ℝ (Fin p)} (hg : ContDiffAt ℝ 2 g x) : ContinuousAt (hessianMatrix g) x :=
  Matrix.continuous_toEuclideanCLM_symm.continuousAt.comp
    (hg.contDiffAt_hessianOperator (m := 0) le_rfl).continuousAt

/-- Continuity of `hessianMatrix g` on an open set `s` where `g` is `C²`. -/
theorem continuousOn_hessianMatrix_of_contDiffOn {s : Set (EuclideanSpace ℝ (Fin p))}
    (hs : IsOpen s) {g : EuclideanSpace ℝ (Fin p) → ℝ} (hg : ContDiffOn ℝ 2 g s) :
    ContinuousOn (hessianMatrix g) s := by
  intro x hx
  exact (continuousAt_hessianMatrix_of_contDiffAt
    (hg.contDiffAt (hs.mem_nhds hx))).continuousWithinAt

/-- Bridge identifying `Matrix.lambdaMin` with `IsHermitian.minEigenvalue` on `[NeZero p]`. -/
theorem lambdaMin_eq_minEigenvalue [NeZero p] {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) : A.lambdaMin = hA.minEigenvalue := by
  obtain ⟨i₀, hi₀⟩ := hA.exists_eigenvalues_eq_lambdaMin
  obtain ⟨j₀, hj₀⟩ := hA.isLeast_range_eigenvalues_minEigenvalue.1
  exact le_antisymm (hj₀ ▸ hA.lambdaMin_le_eigenvalues j₀)
    (hi₀ ▸ hA.minEigenvalue_le_eigenvalues i₀)

end HessianMatrix

/-! ### 2. Frobenius Norm, A-Norm, and Condition Number -/

section NormsAndCondition

/-- Frobenius norm `√(∑ i, ∑ j, A i j ^ 2)` of a real `m × n` matrix. -/
def frobeniusNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin m, ∑ j : Fin n, A i j ^ 2)

/-- Definitional unfolding of `frobeniusNorm`. -/
theorem frobeniusNorm_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNorm A = Real.sqrt (∑ i : Fin m, ∑ j : Fin n, A i j ^ 2) := by rfl

/-- Squared Frobenius norm equals the trace of `Aᵀ * A`. -/
theorem frobeniusNorm_sq_eq_trace_transpose_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNorm A ^ 2 = (Aᵀ * A).trace := by
  have hnn : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [frobeniusNorm_def, Real.sq_sqrt hnn, Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.transpose_apply, sq]

/-- The `L2Operator` norm of a real matrix is at most its Frobenius norm. -/
theorem l2_opNorm_le_frobeniusNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ≤ frobeniusNorm A := by
  have hfn : 0 ≤ frobeniusNorm A := Real.sqrt_nonneg _
  have hnn : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hfn fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hfn (norm_nonneg _))).mp ?_
  rw [mul_pow]
  change ‖(Matrix.toEuclideanLin (𝕜 := ℝ) A) x‖ ^ 2 ≤ frobeniusNorm A ^ 2 * ‖x‖ ^ 2
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, frobeniusNorm_def, Real.sq_sqrt hnn,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hrow : ‖((Matrix.toEuclideanLin (𝕜 := ℝ) A) x) i‖ ^ 2 = (∑ j : Fin n, A i j * x j) ^ 2 := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hrow]
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ x j)).trans_eq ?_
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]

/-- The Frobenius norm of an `m × n` real matrix is at most `√n * ‖A‖`. -/
theorem frobeniusNorm_le_sqrt_mul_l2_opNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNorm A ≤ Real.sqrt (n : ℝ) * ‖A‖ := by
  let _ : NormedAddCommGroup (Matrix (Fin m) (Fin n) ℝ) := Matrix.frobeniusNormedAddCommGroup
  have hfeq : frobeniusNorm A = @Norm.norm (Matrix (Fin m) (Fin n) ℝ)
      Matrix.frobeniusSeminormedAddCommGroup.toNorm A := by
    rw [frobeniusNorm_def, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hfeq]; simpa only [Fintype.card_fin] using Matrix.frobenius_norm_le_sqrt_card_mul_l2_opNorm A

variable {p : ℕ}

/-- The `A`-norm `‖(CFC.sqrt A) x‖` on `EuclideanSpace ℝ (Fin p)`. -/
def matrixANorm (A : Matrix (Fin p) (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ‖(CFC.sqrt A).toEuclideanLin x‖

/-- Definitional unfolding of `matrixANorm`. -/
theorem matrixANorm_def (A : Matrix (Fin p) (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    matrixANorm A x = ‖(CFC.sqrt A).toEuclideanLin x‖ := by rfl

/-- Nonnegativity of `matrixANorm`. -/
theorem matrixANorm_nonneg (A : Matrix (Fin p) (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    0 ≤ matrixANorm A x := norm_nonneg _

/-- `matrixANorm A` vanishes at `0`. -/
@[simp, grind =]
theorem matrixANorm_zero (A : Matrix (Fin p) (Fin p) ℝ) : matrixANorm A 0 = 0 := by
  simp [matrixANorm_def]

/-- Triangle inequality for `matrixANorm`. -/
theorem matrixANorm_add_le (A : Matrix (Fin p) (Fin p) ℝ) (x y : EuclideanSpace ℝ (Fin p)) :
    matrixANorm A (x + y) ≤ matrixANorm A x + matrixANorm A y := by
  rw [matrixANorm_def, matrixANorm_def, matrixANorm_def, map_add]; exact norm_add_le _ _

/-- Absolute homogeneity of `matrixANorm`. -/
@[simp, grind =]
theorem matrixANorm_smul (A : Matrix (Fin p) (Fin p) ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    matrixANorm A (c • x) = |c| * matrixANorm A x := by
  rw [matrixANorm_def, matrixANorm_def, map_smul, norm_smul, Real.norm_eq_abs]

/-- For a positive-semidefinite matrix `A`, `(matrixANorm A x) ^ 2 = ⟪x, A x⟫_ℝ`. -/
theorem matrixANorm_sq_eq_inner {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) (x : EuclideanSpace ℝ (Fin p)) :
    matrixANorm A x ^ 2 = ⟪x, A.toEuclideanLin x⟫_ℝ := by
  have h1 := (CFC.sqrt A).inner_toEuclideanLin_toEuclideanLin (1 : Matrix (Fin p) (Fin p) ℝ) x
  rw [show (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin ((CFC.sqrt A).toEuclideanLin x) =
      (CFC.sqrt A).toEuclideanLin x by simp [Matrix.toEuclideanLin],
    Matrix.mul_one, (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian.eq,
    CFC.sqrt_mul_sqrt_self A hA.nonneg] at h1
  rw [matrixANorm_def, ← real_inner_self_eq_norm_sq, h1]

/-- For a positive-semidefinite matrix `A`, `(matrixANorm A x) ^ 2 = x.ofLp ⬝ᵥ A *ᵥ x.ofLp`. -/
theorem matrixANorm_sq_eq_dotProduct {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) (x : EuclideanSpace ℝ (Fin p)) :
    matrixANorm A x ^ 2 = x.ofLp ⬝ᵥ A *ᵥ x.ofLp := by
  rw [matrixANorm_sq_eq_inner hA x, ← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]

/-- For a positive-semidefinite matrix `A`, `matrixANorm A x = √⟪x, A x⟫_ℝ`. -/
theorem matrixANorm_eq_sqrt_inner {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) (x : EuclideanSpace ℝ (Fin p)) :
    matrixANorm A x = Real.sqrt ⟪x, A.toEuclideanLin x⟫_ℝ := by
  rw [← matrixANorm_sq_eq_inner hA x, Real.sqrt_sq (matrixANorm_nonneg A x)]

/-- Lower Euclidean comparison for the `A`-norm: `√(λ_min(A)) * ‖x‖ ≤ matrixANorm A x`. -/
theorem sqrt_minEigenvalue_mul_norm_le_matrixANorm [NeZero p]
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef) (x : EuclideanSpace ℝ (Fin p)) :
    Real.sqrt hA.isHermitian.minEigenvalue * ‖x‖ ≤ matrixANorm A x := by
  have hquad : hA.isHermitian.minEigenvalue * ‖x‖ ^ 2 ≤ matrixANorm A x ^ 2 := by
    rw [matrixANorm_sq_eq_inner hA.posSemidef x]
    simpa only [RCLike.re_to_real] using hA.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner x
  exact (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (matrixANorm_nonneg A x)).mp (by rwa [mul_pow, Real.sq_sqrt hA.minEigenvalue_pos.le])

/-- Upper Euclidean comparison for the `A`-norm: `matrixANorm A x ≤ √(λ_max(A)) * ‖x‖`. -/
theorem matrixANorm_le_sqrt_maxEigenvalue_mul_norm [NeZero p]
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef) (x : EuclideanSpace ℝ (Fin p)) :
    matrixANorm A x ≤ Real.sqrt hA.isHermitian.maxEigenvalue * ‖x‖ := by
  have hmax_nn : 0 ≤ hA.isHermitian.maxEigenvalue :=
    hA.minEigenvalue_pos.le.trans hA.isHermitian.minEigenvalue_le_maxEigenvalue
  have hquad : matrixANorm A x ^ 2 ≤ hA.isHermitian.maxEigenvalue * ‖x‖ ^ 2 := by
    rw [matrixANorm_sq_eq_inner hA.posSemidef x]
    simpa only [RCLike.re_to_real] using hA.isHermitian.re_inner_le_maxEigenvalue_mul_norm_sq x
  exact (sq_le_sq₀ (matrixANorm_nonneg A x)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp (by rwa [mul_pow, Real.sq_sqrt hmax_nn])

/-- Spectral condition number `‖A‖ * ‖A⁻¹‖` of a square real matrix under `L2Operator`. -/
def condNumber (A : Matrix (Fin p) (Fin p) ℝ) : ℝ := ‖A‖ * ‖A⁻¹‖

/-- Definitional unfolding of `condNumber`. -/
theorem condNumber_def (A : Matrix (Fin p) (Fin p) ℝ) : condNumber A = ‖A‖ * ‖A⁻¹‖ := by rfl

/-- For a positive-definite real matrix on `[NeZero p]`, `condNumber A = λ_max(A) / λ_min(A)`. -/
theorem condNumber_eq_maxEigenvalue_div_minEigenvalue [NeZero p]
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef) :
    condNumber A = hA.isHermitian.maxEigenvalue / hA.isHermitian.minEigenvalue :=
  hA.l2_opNorm_mul_l2_opNorm_inv

end NormsAndCondition

/-! ### 3. Standing Problem Hypotheses -/

section ProblemHypotheses
variable {n p : ℕ}

/-- Componentwise Hessian operator-norm bound `max_i ‖∇² f_i(x)‖ ≤ K`. -/
def HasComponentHessianBound (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (K : ℝ) : Prop := ∀ i : Fin n, ‖hessianMatrix (f i) x‖ ≤ K

/-- Definitional unfolding of `HasComponentHessianBound`. -/
theorem hasComponentHessianBound_def (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (K : ℝ) :
    HasComponentHessianBound f x K = (∀ i : Fin n, ‖hessianMatrix (f i) x‖ ≤ K) := by rfl

/-- Characterization of `HasComponentHessianBound`. -/
@[simp, grind =]
theorem hasComponentHessianBound_iff {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {x : EuclideanSpace ℝ (Fin p)} {K : ℝ} :
    HasComponentHessianBound f x K ↔ ∀ i : Fin n, ‖hessianMatrix (f i) x‖ ≤ K := by rfl

/-- When `0 ≤ K`, a componentwise Hessian bound `K` transfers to `finiteSumObj f`. -/
theorem HasComponentHessianBound.norm_hessianMatrix_finiteSumObj_le
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {x : EuclideanSpace ℝ (Fin p)} {K : ℝ}
    (hK : HasComponentHessianBound f x K) (hK0 : 0 ≤ K)
    (hf : ∀ i : Fin n, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (f i) y)
    (hg : ∀ i : Fin n, DifferentiableAt ℝ (gradient (f i)) x) :
    ‖hessianMatrix (finiteSumObj f) x‖ ≤ K := by
  rw [hessianMatrix_avg_eq f hf hg, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  by_cases hn : n = 0
  · subst hn; simpa using hK0
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, hessianMatrix (f i) x‖
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖hessianMatrix (f i) x‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
      _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, K :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hK i) (inv_nonneg.mpr hn_pos.le)
      _ = K := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]

/-- Lower bound `σ ≤ λ_min(∇² F(x))` on the smallest eigenvalue of the Hessian matrix at `x`. -/
def HasMinHessianEig (F : EuclideanSpace ℝ (Fin p) → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (σ : ℝ) : Prop := σ ≤ (hessianMatrix F x).lambdaMin

/-- Definitional unfolding of `HasMinHessianEig`. -/
theorem hasMinHessianEig_def (F : EuclideanSpace ℝ (Fin p) → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (σ : ℝ) :
    HasMinHessianEig F x σ = (σ ≤ (hessianMatrix F x).lambdaMin) := by rfl

/-- Characterization of `HasMinHessianEig`. -/
@[simp, grind =]
theorem hasMinHessianEig_iff {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {x : EuclideanSpace ℝ (Fin p)} {σ : ℝ} :
    HasMinHessianEig F x σ ↔ σ ≤ (hessianMatrix F x).lambdaMin := by rfl

/-- Loewner lower bound `σ • 1 ≤ hessianMatrix F x` from `HasMinHessianEig` and symmetry. -/
theorem HasMinHessianEig.smul_one_le [NeZero p] {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {x : EuclideanSpace ℝ (Fin p)} {σ : ℝ} (h : HasMinHessianEig F x σ)
    (hsym : (hessianMatrix F x).IsSymm) :
    σ • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ hessianMatrix F x :=
  (hsym.le_lambdaMin_iff_smul_one_le σ).mp (hasMinHessianEig_iff.mp h)

/-- Positive definiteness of `hessianMatrix F x` when `0 < σ` and `HasMinHessianEig F x σ`. -/
theorem HasMinHessianEig.posDef [NeZero p] {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {x : EuclideanSpace ℝ (Fin p)} {σ : ℝ} (h : HasMinHessianEig F x σ) (hσ : 0 < σ)
    (hsym : (hessianMatrix F x).IsSymm) : (hessianMatrix F x).PosDef := by
  have hH := Matrix.isHermitian_iff_isSymm.mpr hsym
  refine hH.posDef_iff_minEigenvalue_pos.mpr ?_
  rw [← lambdaMin_eq_minEigenvalue hH]; exact hσ.trans_le (hasMinHessianEig_iff.mp h)

/-- Inverse operator-norm bound `‖(hessianMatrix F x)⁻¹‖ ≤ σ⁻¹` when `0 < σ`. -/
theorem HasMinHessianEig.l2_opNorm_inv_le [NeZero p] {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {x : EuclideanSpace ℝ (Fin p)} {σ : ℝ} (h : HasMinHessianEig F x σ) (hσ : 0 < σ)
    (hsym : (hessianMatrix F x).IsSymm) : ‖(hessianMatrix F x)⁻¹‖ ≤ σ⁻¹ := by
  rw [(h.posDef hσ hsym).l2_opNorm_inv_eq_inv_minEigenvalue, ← lambdaMin_eq_minEigenvalue]
  exact inv_anti₀ hσ (hasMinHessianEig_iff.mp h)

/-- `L`-Lipschitz continuity of `hessianMatrix F` on a subset `U` in `L2Operator` norm. -/
def HasLipschitzHessianOn (F : EuclideanSpace ℝ (Fin p) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin p))) (L : ℝ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, ‖hessianMatrix F x - hessianMatrix F y‖ ≤ L * ‖x - y‖

/-- Definitional unfolding of `HasLipschitzHessianOn`. -/
theorem hasLipschitzHessianOn_def (F : EuclideanSpace ℝ (Fin p) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin p))) (L : ℝ) :
    HasLipschitzHessianOn F U L =
      (∀ x ∈ U, ∀ y ∈ U, ‖hessianMatrix F x - hessianMatrix F y‖ ≤ L * ‖x - y‖) := by rfl

/-- Characterization of `HasLipschitzHessianOn`. -/
@[simp, grind =]
theorem hasLipschitzHessianOn_iff {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin p))} {L : ℝ} :
    HasLipschitzHessianOn F U L ↔
      ∀ x ∈ U, ∀ y ∈ U, ‖hessianMatrix F x - hessianMatrix F y‖ ≤ L * ‖x - y‖ := by rfl

/-- Bridge from global `TauCeti.HasLipschitzHessian L F` to `HasLipschitzHessianOn F univ L`. -/
theorem hasLipschitzHessianOn_univ_of_hasLipschitzHessian {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {L : ℝ} (h : PaperLib.Optimization.HasLipschitzHessian L F) :
    HasLipschitzHessianOn F Set.univ L := by
  intro x _ y _
  rw [← Matrix.l2_opNorm_toEuclideanCLM, map_sub, toEuclideanCLM_hessianMatrix,
    toEuclideanCLM_hessianMatrix]
  exact h.lipschitz_hessian x y

end ProblemHypotheses

/-! ### 4. Star-Norm, Convergence Rates, and Transfer Lemmas -/

section ConvergenceRates
variable {p : ℕ}

/-- The `‖·‖_*` norm `‖Hstar y‖` used in local convergence analyses around `x^*`. -/
def starNorm (Hstar : Matrix (Fin p) (Fin p) ℝ) (y : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ‖Hstar.toEuclideanLin y‖

/-- Definitional unfolding of `starNorm`. -/
theorem starNorm_def (Hstar : Matrix (Fin p) (Fin p) ℝ) (y : EuclideanSpace ℝ (Fin p)) :
    starNorm Hstar y = ‖Hstar.toEuclideanLin y‖ := by rfl

/-- Nonnegativity of `starNorm`. -/
theorem starNorm_nonneg (Hstar : Matrix (Fin p) (Fin p) ℝ) (y : EuclideanSpace ℝ (Fin p)) :
    0 ≤ starNorm Hstar y := norm_nonneg _

/-- Triangle inequality for `starNorm`. -/
theorem starNorm_add_le (Hstar : Matrix (Fin p) (Fin p) ℝ) (y z : EuclideanSpace ℝ (Fin p)) :
    starNorm Hstar (y + z) ≤ starNorm Hstar y + starNorm Hstar z := by
  rw [starNorm_def, starNorm_def, starNorm_def, map_add]; exact norm_add_le _ _

/-- Absolute homogeneity of `starNorm`. -/
@[simp, grind =]
theorem starNorm_smul (Hstar : Matrix (Fin p) (Fin p) ℝ) (c : ℝ) (y : EuclideanSpace ℝ (Fin p)) :
    starNorm Hstar (c • y) = |c| * starNorm Hstar y := by
  rw [starNorm_def, starNorm_def, map_smul, norm_smul, Real.norm_eq_abs]

private lemma norm_le_norm_inv_mul_starNorm_of_isUnit {Hstar : Matrix (Fin p) (Fin p) ℝ}
    (hH : IsUnit Hstar) (y : EuclideanSpace ℝ (Fin p)) : ‖y‖ ≤ ‖Hstar⁻¹‖ * starNorm Hstar y := by
  have hdet : IsUnit Hstar.det := (Matrix.isUnit_iff_isUnit_det Hstar).mp hH
  have hmul : Hstar⁻¹ * Hstar = 1 := Matrix.nonsing_inv_mul Hstar hdet
  have h1 : (Hstar⁻¹ * Hstar).toEuclideanLin y =
      Hstar⁻¹.toEuclideanLin (Hstar.toEuclideanLin y) := by
    ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hy : Hstar⁻¹.toEuclideanLin (Hstar.toEuclideanLin y) = y := by
    rw [← h1, hmul]; ext i; simp [Matrix.toEuclideanLin]
  have hle := (Matrix.toEuclideanCLM (𝕜 := ℝ) Hstar⁻¹).le_opNorm (Hstar.toEuclideanLin y)
  rw [Matrix.toEuclideanCLM_apply, hy, Matrix.l2_opNorm_toEuclideanCLM] at hle
  exact hle

/-- For an invertible matrix `Hstar`, `starNorm Hstar y = 0` iff `y = 0`. -/
theorem starNorm_eq_zero_iff {Hstar : Matrix (Fin p) (Fin p) ℝ} (hH : IsUnit Hstar)
    {y : EuclideanSpace ℝ (Fin p)} : starNorm Hstar y = 0 ↔ y = 0 := by
  refine ⟨fun h ↦ ?_, fun hy ↦ by subst hy; simp [starNorm_def]⟩
  have hle := norm_le_norm_inv_mul_starNorm_of_isUnit hH y
  rw [h, mul_zero] at hle; exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg y))

/-- Lower comparison `‖Hstar⁻¹‖⁻¹ * ‖y‖ ≤ starNorm Hstar y` for positive-definite `Hstar`. -/
theorem inv_norm_le_starNorm {Hstar : Matrix (Fin p) (Fin p) ℝ}
    (hH : Hstar.PosDef) (y : EuclideanSpace ℝ (Fin p)) :
    ‖Hstar⁻¹‖⁻¹ * ‖y‖ ≤ starNorm Hstar y := by
  by_cases hp : p = 0
  · subst hp; rw [Subsingleton.elim y 0]; simp [starNorm_def]
  · have : NeZero p := ⟨hp⟩
    have hinv_pos : 0 < ‖Hstar⁻¹‖ := by
      rw [hH.l2_opNorm_inv_eq_inv_minEigenvalue, inv_pos]; exact hH.minEigenvalue_pos
    exact (inv_mul_le_iff₀ hinv_pos).mpr (norm_le_norm_inv_mul_starNorm_of_isUnit hH.isUnit y)

/-- Upper comparison `starNorm Hstar y ≤ ‖Hstar‖ * ‖y‖` for any square matrix `Hstar`. -/
theorem starNorm_le_norm (Hstar : Matrix (Fin p) (Fin p) ℝ)
    (y : EuclideanSpace ℝ (Fin p)) :
    starNorm Hstar y ≤ ‖Hstar‖ * ‖y‖ := Hstar.l2_opNorm_mulVec y

/-- Linear convergence of `x` to `xStar` in `starNorm Hstar`. -/
def ConvergesLinearly (Hstar : Matrix (Fin p) (Fin p) ℝ) (x : ℕ → EuclideanSpace ℝ (Fin p))
    (xStar : EuclideanSpace ℝ (Fin p)) : Prop :=
  Tendsto x atTop (𝓝 xStar) ∧
    (∀ᶠ t in atTop, starNorm Hstar (x t - xStar) = 0 →
      starNorm Hstar (x (t + 1) - xStar) = 0) ∧
    atTop.IsBoundedUnder (· ≤ ·)
      (fun t ↦ starNorm Hstar (x (t + 1) - xStar) / starNorm Hstar (x t - xStar)) ∧
    Filter.limsup
      (fun t ↦ starNorm Hstar (x (t + 1) - xStar) / starNorm Hstar (x t - xStar)) atTop < 1

/-- Definitional unfolding of `ConvergesLinearly`. -/
theorem convergesLinearly_def (Hstar : Matrix (Fin p) (Fin p) ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin p)) (xStar : EuclideanSpace ℝ (Fin p)) :
    ConvergesLinearly Hstar x xStar = (Tendsto x atTop (𝓝 xStar) ∧
      (∀ᶠ t in atTop, starNorm Hstar (x t - xStar) = 0 →
        starNorm Hstar (x (t + 1) - xStar) = 0) ∧
      atTop.IsBoundedUnder (· ≤ ·)
        (fun t ↦ starNorm Hstar (x (t + 1) - xStar) / starNorm Hstar (x t - xStar)) ∧
      Filter.limsup (fun t ↦
        starNorm Hstar (x (t + 1) - xStar) / starNorm Hstar (x t - xStar)) atTop < 1) := by rfl

/-- Characterization of `ConvergesLinearly`. -/
@[simp, grind =]
theorem convergesLinearly_iff {Hstar : Matrix (Fin p) (Fin p) ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin p)} {xStar : EuclideanSpace ℝ (Fin p)} :
    ConvergesLinearly Hstar x xStar ↔ Tendsto x atTop (𝓝 xStar) ∧
      (∀ᶠ t in atTop, starNorm Hstar (x t - xStar) = 0 →
        starNorm Hstar (x (t + 1) - xStar) = 0) ∧
      atTop.IsBoundedUnder (· ≤ ·)
        (fun t ↦ starNorm Hstar (x (t + 1) - xStar) / starNorm Hstar (x t - xStar)) ∧
      Filter.limsup (fun t ↦
        starNorm Hstar (x (t + 1) - xStar) / starNorm Hstar (x t - xStar)) atTop < 1 := by rfl

/-- Superlinear convergence of `x` to `xStar` in `starNorm Hstar`. -/
def ConvergesSuperlinearly (Hstar : Matrix (Fin p) (Fin p) ℝ) (x : ℕ → EuclideanSpace ℝ (Fin p))
    (xStar : EuclideanSpace ℝ (Fin p)) : Prop :=
  Tendsto x atTop (𝓝 xStar) ∧
    (∀ᶠ t in atTop, starNorm Hstar (x t - xStar) = 0 →
      starNorm Hstar (x (t + 1) - xStar) = 0) ∧
    atTop.IsBoundedUnder (· ≤ ·)
      (fun t ↦ starNorm Hstar (x (t + 1) - xStar) / starNorm Hstar (x t - xStar)) ∧
    Filter.limsup
      (fun t ↦ starNorm Hstar (x (t + 1) - xStar) / starNorm Hstar (x t - xStar)) atTop = 0

/-- Definitional unfolding of `ConvergesSuperlinearly`. -/
theorem convergesSuperlinearly_def (Hstar : Matrix (Fin p) (Fin p) ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin p)) (xStar : EuclideanSpace ℝ (Fin p)) :
    ConvergesSuperlinearly Hstar x xStar = (Tendsto x atTop (𝓝 xStar) ∧
      (∀ᶠ t in atTop, starNorm Hstar (x t - xStar) = 0 →
        starNorm Hstar (x (t + 1) - xStar) = 0) ∧
      atTop.IsBoundedUnder (· ≤ ·)
        (fun t ↦ starNorm Hstar (x (t + 1) - xStar) / starNorm Hstar (x t - xStar)) ∧
      Filter.limsup (fun t ↦
        starNorm Hstar (x (t + 1) - xStar) / starNorm Hstar (x t - xStar)) atTop = 0) := by rfl

/-- Characterization of `ConvergesSuperlinearly`. -/
@[simp, grind =]
theorem convergesSuperlinearly_iff {Hstar : Matrix (Fin p) (Fin p) ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin p)} {xStar : EuclideanSpace ℝ (Fin p)} :
    ConvergesSuperlinearly Hstar x xStar ↔ Tendsto x atTop (𝓝 xStar) ∧
      (∀ᶠ t in atTop, starNorm Hstar (x t - xStar) = 0 →
        starNorm Hstar (x (t + 1) - xStar) = 0) ∧
      atTop.IsBoundedUnder (· ≤ ·)
        (fun t ↦ starNorm Hstar (x (t + 1) - xStar) / starNorm Hstar (x t - xStar)) ∧
      Filter.limsup (fun t ↦
        starNorm Hstar (x (t + 1) - xStar) / starNorm Hstar (x t - xStar)) atTop = 0 := by rfl

/-- Quadratic convergence of `x` to `xStar` in `starNorm Hstar`. -/
def ConvergesQuadratically (Hstar : Matrix (Fin p) (Fin p) ℝ) (x : ℕ → EuclideanSpace ℝ (Fin p))
    (xStar : EuclideanSpace ℝ (Fin p)) : Prop :=
  Tendsto x atTop (𝓝 xStar) ∧
    (∀ᶠ t in atTop, starNorm Hstar (x t - xStar) = 0 →
      starNorm Hstar (x (t + 1) - xStar) = 0) ∧
    atTop.IsBoundedUnder (· ≤ ·)
      (fun t ↦ starNorm Hstar (x (t + 1) - xStar) / starNorm Hstar (x t - xStar) ^ 2)

/-- Definitional unfolding of `ConvergesQuadratically`. -/
theorem convergesQuadratically_def (Hstar : Matrix (Fin p) (Fin p) ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin p)) (xStar : EuclideanSpace ℝ (Fin p)) :
    ConvergesQuadratically Hstar x xStar = (Tendsto x atTop (𝓝 xStar) ∧
      (∀ᶠ t in atTop, starNorm Hstar (x t - xStar) = 0 →
        starNorm Hstar (x (t + 1) - xStar) = 0) ∧
      atTop.IsBoundedUnder (· ≤ ·) (fun t ↦
        starNorm Hstar (x (t + 1) - xStar) / starNorm Hstar (x t - xStar) ^ 2)) := by rfl

/-- Characterization of `ConvergesQuadratically`. -/
@[simp, grind =]
theorem convergesQuadratically_iff {Hstar : Matrix (Fin p) (Fin p) ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin p)} {xStar : EuclideanSpace ℝ (Fin p)} :
    ConvergesQuadratically Hstar x xStar ↔ Tendsto x atTop (𝓝 xStar) ∧
      (∀ᶠ t in atTop, starNorm Hstar (x t - xStar) = 0 →
        starNorm Hstar (x (t + 1) - xStar) = 0) ∧
      atTop.IsBoundedUnder (· ≤ ·) (fun t ↦
        starNorm Hstar (x (t + 1) - xStar) / starNorm Hstar (x t - xStar) ^ 2) := by rfl

/-- Single-step linear-quadratic contraction inequality from `xCurr` to `xNext` toward `xStar`. -/
def HasLinearQuadraticStep (Hstar : Matrix (Fin p) (Fin p) ℝ)
    (xCurr xNext xStar : EuclideanSpace ℝ (Fin p)) (ρ₁ ρ₂ : ℝ) : Prop :=
  starNorm Hstar (xNext - xStar) ≤
    ρ₁ * starNorm Hstar (xCurr - xStar) + ρ₂ * starNorm Hstar (xCurr - xStar) ^ 2

/-- Definitional unfolding of `HasLinearQuadraticStep`. -/
theorem hasLinearQuadraticStep_def (Hstar : Matrix (Fin p) (Fin p) ℝ)
    (xCurr xNext xStar : EuclideanSpace ℝ (Fin p)) (ρ₁ ρ₂ : ℝ) :
    HasLinearQuadraticStep Hstar xCurr xNext xStar ρ₁ ρ₂ = (starNorm Hstar (xNext - xStar) ≤
      ρ₁ * starNorm Hstar (xCurr - xStar) + ρ₂ * starNorm Hstar (xCurr - xStar) ^ 2) := by rfl

/-- Characterization of `HasLinearQuadraticStep`. -/
@[simp, grind =]
theorem hasLinearQuadraticStep_iff {Hstar : Matrix (Fin p) (Fin p) ℝ}
    {xCurr xNext xStar : EuclideanSpace ℝ (Fin p)} {ρ₁ ρ₂ : ℝ} :
    HasLinearQuadraticStep Hstar xCurr xNext xStar ρ₁ ρ₂ ↔ starNorm Hstar (xNext - xStar) ≤
      ρ₁ * starNorm Hstar (xCurr - xStar) + ρ₂ * starNorm Hstar (xCurr - xStar) ^ 2 := by rfl

/-- Sequence-level linear-quadratic convergence rate of `x` to `xStar` in `starNorm Hstar`. -/
def HasLinearQuadraticRate (Hstar : Matrix (Fin p) (Fin p) ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin p)) (xStar : EuclideanSpace ℝ (Fin p)) : Prop :=
  Tendsto x atTop (𝓝 xStar) ∧
    ∃ ρ₁ ρ₂ : ℝ, 0 ≤ ρ₁ ∧ ρ₁ < 1 ∧ 0 ≤ ρ₂ ∧
      ∀ᶠ t in atTop, HasLinearQuadraticStep Hstar (x t) (x (t + 1)) xStar ρ₁ ρ₂

/-- Definitional unfolding of `HasLinearQuadraticRate`. -/
theorem hasLinearQuadraticRate_def (Hstar : Matrix (Fin p) (Fin p) ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin p)) (xStar : EuclideanSpace ℝ (Fin p)) :
    HasLinearQuadraticRate Hstar x xStar = (Tendsto x atTop (𝓝 xStar) ∧
      ∃ ρ₁ ρ₂ : ℝ, 0 ≤ ρ₁ ∧ ρ₁ < 1 ∧ 0 ≤ ρ₂ ∧
        ∀ᶠ t in atTop, HasLinearQuadraticStep Hstar (x t) (x (t + 1)) xStar ρ₁ ρ₂) := by rfl

/-- Characterization of `HasLinearQuadraticRate`. -/
@[simp, grind =]
theorem hasLinearQuadraticRate_iff {Hstar : Matrix (Fin p) (Fin p) ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin p)} {xStar : EuclideanSpace ℝ (Fin p)} :
    HasLinearQuadraticRate Hstar x xStar ↔ Tendsto x atTop (𝓝 xStar) ∧
      ∃ ρ₁ ρ₂ : ℝ, 0 ≤ ρ₁ ∧ ρ₁ < 1 ∧ 0 ≤ ρ₂ ∧
        ∀ᶠ t in atTop, HasLinearQuadraticStep Hstar (x t) (x (t + 1)) xStar ρ₁ ρ₂ := by rfl

private lemma tendsto_of_eventually_step_le {Hstar : Matrix (Fin p) (Fin p) ℝ}
    (hH : IsUnit Hstar) {x : ℕ → EuclideanSpace ℝ (Fin p)} {xStar : EuclideanSpace ℝ (Fin p)}
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hstep : ∀ᶠ t in atTop, starNorm Hstar (x (t + 1) - xStar) ≤
      ρ * starNorm Hstar (x t - xStar)) : Tendsto x atTop (𝓝 xStar) := by
  rw [Filter.eventually_atTop] at hstep; obtain ⟨T, hT⟩ := hstep
  have hgeom : ∀ k : ℕ, starNorm Hstar (x (k + T) - xStar) ≤
      ρ ^ k * starNorm Hstar (x T - xStar) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      calc starNorm Hstar (x ((k + 1) + T) - xStar)
          = starNorm Hstar (x ((k + T) + 1) - xStar) := by rw [add_right_comm]
        _ ≤ ρ * starNorm Hstar (x (k + T) - xStar) := hT (k + T) (Nat.le_add_left T k)
        _ ≤ ρ * (ρ ^ k * starNorm Hstar (x T - xStar)) := mul_le_mul_of_nonneg_left ih hρ0
        _ = ρ ^ (k + 1) * starNorm Hstar (x T - xStar) := by rw [pow_succ']; ring
  have hstar_tend : Tendsto (fun t ↦ starNorm Hstar (x t - xStar)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ ρ ^ k * starNorm Hstar (x T - xStar)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const
        (starNorm Hstar (x T - xStar))
    exact (tendsto_add_atTop_iff_nat T).mp
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
        (fun _ ↦ starNorm_nonneg Hstar _) hgeom)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hstar_tend.const_mul ‖Hstar⁻¹‖)
      (fun _ ↦ norm_nonneg _) (fun t ↦ norm_le_norm_inv_mul_starNorm_of_isUnit hH (x t - xStar)))

private lemma ratio_le_of_step_le {Hstar : Matrix (Fin p) (Fin p) ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin p)} {xStar : EuclideanSpace ℝ (Fin p)} {c : ℝ} {t : ℕ}
    (hc : 0 ≤ c) (h : starNorm Hstar (x (t + 1) - xStar) ≤ c * starNorm Hstar (x t - xStar)) :
    starNorm Hstar (x (t + 1) - xStar) / starNorm Hstar (x t - xStar) ≤ c := by
  by_cases h0 : starNorm Hstar (x t - xStar) = 0
  · simp [h0, hc]
  · exact (div_le_iff₀ (lt_of_le_of_ne (starNorm_nonneg Hstar _) (Ne.symm h0))).mpr h

/-- Transfer from an eventual linear contraction step `‖e_{t+1}‖_* ≤ ρ * ‖e_t‖_*` (`ρ < 1`)
with invertible `Hstar` to `ConvergesLinearly Hstar x xStar`. -/
theorem convergesLinearly_of_eventually_step_le {Hstar : Matrix (Fin p) (Fin p) ℝ}
    (hH : IsUnit Hstar) {x : ℕ → EuclideanSpace ℝ (Fin p)} {xStar : EuclideanSpace ℝ (Fin p)}
    {ρ : ℝ} (hρ1 : ρ < 1)
    (hstep : ∀ᶠ t in atTop, starNorm Hstar (x (t + 1) - xStar) ≤
      ρ * starNorm Hstar (x t - xStar)) : ConvergesLinearly Hstar x xStar := by
  set ρ' : ℝ := max ρ 0
  have hρ'0 : 0 ≤ ρ' := le_max_right ρ 0
  have hρ'1 : ρ' < 1 := max_lt hρ1 zero_lt_one
  have hstep' : ∀ᶠ t in atTop, starNorm Hstar (x (t + 1) - xStar) ≤
      ρ' * starNorm Hstar (x t - xStar) :=
    hstep.mono fun _ ht ↦ ht.trans (mul_le_mul_of_nonneg_right (le_max_left ρ 0)
      (starNorm_nonneg Hstar _))
  have hzero : ∀ᶠ t in atTop, starNorm Hstar (x t - xStar) = 0 →
      starNorm Hstar (x (t + 1) - xStar) = 0 :=
    hstep'.mono fun _ ht h0 ↦ le_antisymm (by simpa [h0] using ht) (starNorm_nonneg Hstar _)
  have hratio : ∀ᶠ t in atTop,
      starNorm Hstar (x (t + 1) - xStar) / starNorm Hstar (x t - xStar) ≤ ρ' :=
    hstep'.mono fun _ ht ↦ ratio_le_of_step_le hρ'0 ht
  refine convergesLinearly_iff.mpr
    ⟨tendsto_of_eventually_step_le hH hρ'0 hρ'1 hstep', hzero,
      ⟨ρ', Filter.eventually_map.mpr hratio⟩, ?_⟩
  refine (Filter.limsup_le_of_le ⟨0, fun b hb ↦ ?_⟩ hratio).trans_lt hρ'1
  obtain ⟨t, ht⟩ := (Filter.eventually_map.mp hb).exists
  exact (div_nonneg (starNorm_nonneg Hstar _) (starNorm_nonneg Hstar _)).trans ht

/-- Transfer from a diminishing step ratio `‖e_{t+1}‖_* ≤ γ t * ‖e_t‖_*` with `γ t → 0` and
invertible `Hstar` to `ConvergesSuperlinearly Hstar x xStar`. -/
theorem convergesSuperlinearly_of_step_ratio {Hstar : Matrix (Fin p) (Fin p) ℝ}
    (hH : IsUnit Hstar) {x : ℕ → EuclideanSpace ℝ (Fin p)} {xStar : EuclideanSpace ℝ (Fin p)}
    {γ : ℕ → ℝ} (hγ : Tendsto γ atTop (𝓝 0))
    (hstep : ∀ᶠ t in atTop, starNorm Hstar (x (t + 1) - xStar) ≤
      γ t * starNorm Hstar (x t - xStar)) : ConvergesSuperlinearly Hstar x xStar := by
  have hhalf : ∀ᶠ t in atTop, γ t ≤ (1 / 2 : ℝ) := hγ.eventually (Iic_mem_nhds (by norm_num))
  have hstep_half : ∀ᶠ t in atTop, starNorm Hstar (x (t + 1) - xStar) ≤
      (1 / 2 : ℝ) * starNorm Hstar (x t - xStar) := by
    filter_upwards [hstep, hhalf] with t ht hlt
    exact ht.trans (mul_le_mul_of_nonneg_right hlt (starNorm_nonneg Hstar _))
  have hzero : ∀ᶠ t in atTop, starNorm Hstar (x t - xStar) = 0 →
      starNorm Hstar (x (t + 1) - xStar) = 0 :=
    hstep_half.mono fun _ ht h0 ↦ le_antisymm (by simpa [h0] using ht) (starNorm_nonneg Hstar _)
  have hratio_le : ∀ᶠ t in atTop,
      starNorm Hstar (x (t + 1) - xStar) / starNorm Hstar (x t - xStar) ≤ max (γ t) 0 := by
    filter_upwards [hstep] with t ht
    exact ratio_le_of_step_le (le_max_right _ 0)
      (ht.trans (mul_le_mul_of_nonneg_right (le_max_left _ 0) (starNorm_nonneg Hstar _)))
  have hratio_tend : Tendsto
      (fun t ↦ starNorm Hstar (x (t + 1) - xStar) / starNorm Hstar (x t - xStar)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hγ.max (tendsto_const_nhds (x := (0 : ℝ))))
      (Eventually.of_forall fun _ ↦
        div_nonneg (starNorm_nonneg Hstar _) (starNorm_nonneg Hstar _)) hratio_le
  exact convergesSuperlinearly_iff.mpr
    ⟨tendsto_of_eventually_step_le hH (by norm_num) (by norm_num) hstep_half, hzero,
      ⟨(1 / 2 : ℝ), Filter.eventually_map.mpr
        (hstep_half.mono fun _ ht ↦ ratio_le_of_step_le (by norm_num) ht)⟩,
      hratio_tend.limsup_eq⟩

/-- Transfer from an eventual quadratic bound `‖e_{t+1}‖_* ≤ C * ‖e_t‖_*^2` and `x t → xStar`
to `ConvergesQuadratically Hstar x xStar`. -/
theorem convergesQuadratically_of_step_sq_le {Hstar : Matrix (Fin p) (Fin p) ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin p)} {xStar : EuclideanSpace ℝ (Fin p)}
    (htend : Tendsto x atTop (𝓝 xStar)) {C : ℝ}
    (hstep : ∀ᶠ t in atTop, starNorm Hstar (x (t + 1) - xStar) ≤
      C * starNorm Hstar (x t - xStar) ^ 2) : ConvergesQuadratically Hstar x xStar := by
  have hzero : ∀ᶠ t in atTop, starNorm Hstar (x t - xStar) = 0 →
      starNorm Hstar (x (t + 1) - xStar) = 0 :=
    hstep.mono fun _ ht h0 ↦ le_antisymm (by simpa [h0] using ht) (starNorm_nonneg Hstar _)
  have hbdd : atTop.IsBoundedUnder (· ≤ ·)
      (fun t ↦ starNorm Hstar (x (t + 1) - xStar) / starNorm Hstar (x t - xStar) ^ 2) := by
    refine ⟨max C 0, Filter.eventually_map.mpr (hstep.mono fun t ht ↦ ?_)⟩
    by_cases h0 : starNorm Hstar (x t - xStar) = 0
    · simp [h0]
    · have hsq_pos : 0 < starNorm Hstar (x t - xStar) ^ 2 :=
        sq_pos_of_pos (lt_of_le_of_ne (starNorm_nonneg Hstar _) (Ne.symm h0))
      exact (div_le_iff₀ hsq_pos).mpr
        (ht.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg _)))
  exact convergesQuadratically_iff.mpr ⟨htend, hzero, hbdd⟩

end ConvergenceRates

/-! ### 5. Subspace Embeddings, Leverage Scores, and Coherence -/

section SubspaceEmbeddingsAndCoherence

/-- `S ∈ ℝ^{s×m}` is an `ε`-subspace embedding for `A ∈ ℝ^{m×d}` if
`(1 - ε) * ‖A x‖^2 ≤ ‖S A x‖^2 ≤ (1 + ε) * ‖A x‖^2` for all `x ∈ ℝ^d`. -/
def IsSubspaceEmbedding {s m d : ℕ} (S : Matrix (Fin s) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin d) ℝ) (ε : ℝ) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin d),
    (1 - ε) * ‖A.toEuclideanLin x‖ ^ 2 ≤ ‖(S * A).toEuclideanLin x‖ ^ 2 ∧
      ‖(S * A).toEuclideanLin x‖ ^ 2 ≤ (1 + ε) * ‖A.toEuclideanLin x‖ ^ 2

/-- Definitional unfolding of `IsSubspaceEmbedding`. -/
theorem isSubspaceEmbedding_def {s m d : ℕ} (S : Matrix (Fin s) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin d) ℝ) (ε : ℝ) :
    IsSubspaceEmbedding S A ε = (∀ x : EuclideanSpace ℝ (Fin d),
      (1 - ε) * ‖A.toEuclideanLin x‖ ^ 2 ≤ ‖(S * A).toEuclideanLin x‖ ^ 2 ∧
        ‖(S * A).toEuclideanLin x‖ ^ 2 ≤ (1 + ε) * ‖A.toEuclideanLin x‖ ^ 2) := by rfl

/-- Characterization of `IsSubspaceEmbedding`. -/
@[simp, grind =]
theorem isSubspaceEmbedding_iff {s m d : ℕ} {S : Matrix (Fin s) (Fin m) ℝ}
    {A : Matrix (Fin m) (Fin d) ℝ} {ε : ℝ} :
    IsSubspaceEmbedding S A ε ↔ ∀ x : EuclideanSpace ℝ (Fin d),
      (1 - ε) * ‖A.toEuclideanLin x‖ ^ 2 ≤ ‖(S * A).toEuclideanLin x‖ ^ 2 ∧
        ‖(S * A).toEuclideanLin x‖ ^ 2 ≤ (1 + ε) * ‖A.toEuclideanLin x‖ ^ 2 := by rfl

private lemma toEuclideanLin_mul_apply {k m n : ℕ} (P : Matrix (Fin k) (Fin m) ℝ)
    (Q : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (P * Q).toEuclideanLin x = P.toEuclideanLin (Q.toEuclideanLin x) := by
  ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma norm_sq_toEuclideanLin_eq_dotProduct {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ‖M.toEuclideanLin x‖ ^ 2 = x.ofLp ⬝ᵥ (Mᵀ * M) *ᵥ x.ofLp := by
  have h1 := M.inner_toEuclideanLin_toEuclideanLin (1 : Matrix (Fin m) (Fin m) ℝ) x
  rw [show (1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin (M.toEuclideanLin x) =
      M.toEuclideanLin x by simp [Matrix.toEuclideanLin],
    Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial] at h1
  rw [← real_inner_self_eq_norm_sq, h1, ← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]

private lemma isHermitian_transpose_mul_self {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ) :
    (Mᵀ * M).IsHermitian := by simpa using Matrix.isHermitian_conjTranspose_mul_self M

private lemma isHermitian_smul_real_mat {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) (c : ℝ) : (c • M).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hM.eq]

/-- Loewner-order characterization of an `ε`-subspace embedding:
`(1 - ε) • (Aᵀ * A) ≤ Aᵀ * Sᵀ * S * A ≤ (1 + ε) • (Aᵀ * A)`. -/
theorem isSubspaceEmbedding_iff_loewner {s m d : ℕ} (S : Matrix (Fin s) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin d) ℝ) (ε : ℝ) :
    IsSubspaceEmbedding S A ε ↔
      (1 - ε) • (Aᵀ * A) ≤ Aᵀ * Sᵀ * S * A ∧ Aᵀ * Sᵀ * S * A ≤ (1 + ε) • (Aᵀ * A) := by
  have hGram : (S * A)ᵀ * (S * A) = Aᵀ * Sᵀ * S * A := by
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc]
  have hH1 : (Aᵀ * Sᵀ * S * A - (1 - ε) • (Aᵀ * A)).IsHermitian :=
    hGram ▸ (isHermitian_transpose_mul_self (S * A)).sub
      (isHermitian_smul_real_mat (isHermitian_transpose_mul_self A) (1 - ε))
  have hH2 : ((1 + ε) • (Aᵀ * A) - Aᵀ * Sᵀ * S * A).IsHermitian :=
    hGram ▸ (isHermitian_smul_real_mat (isHermitian_transpose_mul_self A) (1 + ε)).sub
      (isHermitian_transpose_mul_self (S * A))
  rw [Matrix.le_iff, Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec,
    Matrix.posSemidef_iff_dotProduct_mulVec, isSubspaceEmbedding_iff]
  constructor
  · intro h
    refine ⟨⟨hH1, fun v ↦ ?_⟩, ⟨hH2, fun v ↦ ?_⟩⟩
    · have hv := (h (WithLp.toLp 2 v)).1
      rw [norm_sq_toEuclideanLin_eq_dotProduct, norm_sq_toEuclideanLin_eq_dotProduct, hGram] at hv
      simpa [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul] using hv
    · have hv := (h (WithLp.toLp 2 v)).2
      rw [norm_sq_toEuclideanLin_eq_dotProduct, norm_sq_toEuclideanLin_eq_dotProduct, hGram] at hv
      simpa [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul] using hv
  · intro ⟨⟨_, hlo⟩, ⟨_, hhi⟩⟩ x
    have h1 := hlo x.ofLp; have h2 := hhi x.ofLp
    rw [norm_sq_toEuclideanLin_eq_dotProduct, norm_sq_toEuclideanLin_eq_dotProduct, hGram]
    exact ⟨by simpa [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul] using h1,
      by simpa [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul] using h2⟩

/-- Transport an `ε`-subspace embedding from a column-orthonormal basis `V` to any matrix `A`
with `LinearMap.range A.toEuclideanLin = LinearMap.range V.toEuclideanLin`. -/
theorem IsSubspaceEmbedding.of_orthonormal_range_eq {s m d r : ℕ}
    {S : Matrix (Fin s) (Fin m) ℝ} {A : Matrix (Fin m) (Fin d) ℝ}
    {V : Matrix (Fin m) (Fin r) ℝ} {ε : ℝ} (hV : Vᵀ * V = 1)
    (hrange : LinearMap.range A.toEuclideanLin = LinearMap.range V.toEuclideanLin)
    (hSV : ∀ z : EuclideanSpace ℝ (Fin r),
      (1 - ε) * ‖z‖ ^ 2 ≤ ‖(S * V).toEuclideanLin z‖ ^ 2 ∧
        ‖(S * V).toEuclideanLin z‖ ^ 2 ≤ (1 + ε) * ‖z‖ ^ 2) :
    IsSubspaceEmbedding S A ε := by
  intro x
  obtain ⟨z, hz⟩ : A.toEuclideanLin x ∈ LinearMap.range V.toEuclideanLin := hrange ▸ ⟨x, rfl⟩
  have hVz : ‖V.toEuclideanLin z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [norm_sq_toEuclideanLin_eq_dotProduct, hV, one_mulVec, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hSA : (S * A).toEuclideanLin x = (S * V).toEuclideanLin z := by
    rw [toEuclideanLin_mul_apply, ← hz, ← toEuclideanLin_mul_apply]
  rw [← hz, hVz, hSA]; exact hSV z

/-- Unnormalized `i`-th row leverage score `(A * (Aᵀ * A)⁻¹ * Aᵀ) i i` of
`A : Matrix (Fin m) (Fin d) ℝ`. -/
def matrixLeverageScore {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (i : Fin m) : ℝ :=
  (A * (Aᵀ * A)⁻¹ * Aᵀ) i i

/-- Definitional unfolding of `matrixLeverageScore`. -/
theorem matrixLeverageScore_def {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (i : Fin m) :
    matrixLeverageScore A i = (A * (Aᵀ * A)⁻¹ * Aᵀ) i i := by rfl

/-- Nonnegativity of `matrixLeverageScore` for all matrices `A`. -/
theorem matrixLeverageScore_nonneg {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (i : Fin m) :
    0 ≤ matrixLeverageScore A i := by
  rw [matrixLeverageScore_def]
  have hG : (Aᵀ * A).PosSemidef := by simpa using Matrix.posSemidef_conjTranspose_mul_self A
  have hP : (A * (Aᵀ * A)⁻¹ * Aᵀ).PosSemidef := by
    simpa [Matrix.mul_assoc] using hG.inv.mul_mul_conjTranspose_same A
  simpa [dotProduct, mulVec, Pi.single_apply] using
    hP.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ))

private lemma transpose_toEuclideanLin_eq_zero_of_mem_range_orthogonal {m d : ℕ}
    (M : Matrix (Fin m) (Fin d) ℝ) {w : EuclideanSpace ℝ (Fin m)}
    (hw : w ∈ (LinearMap.range M.toEuclideanLin)ᗮ) : Mᵀ.toEuclideanLin w = 0 := by
  apply ext_inner_left ℝ; intro x; simp only [inner_zero_right]
  have h0 : ⟪M.toEuclideanLin x, w⟫_ℝ = 0 :=
    ((LinearMap.range M.toEuclideanLin).mem_orthogonal w).mp hw _ ⟨x, rfl⟩
  have hadj : ⟪x, Mᵀ.toEuclideanLin w⟫_ℝ = ⟪M.toEuclideanLin x, w⟫_ℝ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  rw [hadj, h0]

/-- For a full-column-rank matrix `A` and any orthonormal basis `V` (`Vᵀ * V = 1`) with the same
column space, `matrixLeverageScore A i` equals `Matrix.leverageScore V i`. -/
theorem matrixLeverageScore_eq_leverageScore_of_orthonormal {m d r : ℕ}
    {A : Matrix (Fin m) (Fin d) ℝ} (hA : Function.Injective A.toEuclideanLin)
    {V : Matrix (Fin m) (Fin r) ℝ} (hV : Vᵀ * V = 1)
    (hrange : LinearMap.range A.toEuclideanLin = LinearMap.range V.toEuclideanLin)
    (i : Fin m) : matrixLeverageScore A i = Matrix.leverageScore V i := by
  have hG_pd : (Aᵀ * A).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_transpose_mul_self A) fun x hx ↦ ?_
    let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
    have hv : v ≠ 0 := fun hv0 ↦ hx (by simpa [v] using congrArg WithLp.ofLp hv0)
    have hAv : A.toEuclideanLin v ≠ 0 := fun h0 ↦ hv (hA (h0.trans (map_zero _).symm))
    rw [star_trivial, show x ⬝ᵥ (Aᵀ * A) *ᵥ x = ‖A.toEuclideanLin v‖ ^ 2 from
      (norm_sq_toEuclideanLin_eq_dotProduct A v).symm]
    exact sq_pos_of_pos (norm_pos_iff.mpr hAv)
  have hG_det : IsUnit (Aᵀ * A).det := (Matrix.isUnit_iff_isUnit_det _).mp hG_pd.isUnit
  set Q : Matrix (Fin m) (Fin m) ℝ := A * (Aᵀ * A)⁻¹ * Aᵀ
  set P : Matrix (Fin m) (Fin m) ℝ := V * Vᵀ
  have hQ_eq : Q.toEuclideanLin = P.toEuclideanLin := by
    refine LinearMap.ext fun u ↦ ?_
    obtain ⟨y, hy, w, hw, hyw⟩ := (LinearMap.range A.toEuclideanLin).exists_add_mem_mem_orthogonal u
    have hyA : Q.toEuclideanLin y = y := by
      obtain ⟨x, rfl⟩ := hy
      have hmul : Q * A = A := by
        simp only [Q, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hG_det, Matrix.mul_one]
      rw [← toEuclideanLin_mul_apply, hmul]
    have hyV : P.toEuclideanLin y = y := by
      obtain ⟨z, rfl⟩ := hrange ▸ hy
      have hmul : P * V = V := by simp only [P, Matrix.mul_assoc, hV, Matrix.mul_one]
      rw [← toEuclideanLin_mul_apply, hmul]
    have hwQ : Q.toEuclideanLin w = 0 := by
      rw [show Q = (A * (Aᵀ * A)⁻¹) * Aᵀ from rfl, toEuclideanLin_mul_apply,
        transpose_toEuclideanLin_eq_zero_of_mem_range_orthogonal A hw, map_zero]
    have hwP : P.toEuclideanLin w = 0 := by
      rw [show P = V * Vᵀ from rfl, toEuclideanLin_mul_apply,
        transpose_toEuclideanLin_eq_zero_of_mem_range_orthogonal V (hrange ▸ hw), map_zero]
    rw [hyw, map_add, map_add, hyA, hwQ, hyV, hwP]
  have hmat : Q = P := Matrix.toEuclideanLin.injective hQ_eq
  rw [matrixLeverageScore_def, Matrix.leverageScore_def]
  change Q i i = ∑ j : Fin r, ‖V i j‖ ^ 2
  rw [hmat]; simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Real.norm_eq_abs, sq_abs]
  simp only [sq]

/-- Matrix coherence `μ(A) = (m / d) * max_i matrixLeverageScore A i` of
`A : Matrix (Fin m) (Fin d) ℝ`. -/
def matrixCoherence {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) : ℝ :=
  ((m : ℝ) / (d : ℝ)) * sSup (Set.range (matrixLeverageScore A))

/-- Definitional unfolding of `matrixCoherence`. -/
theorem matrixCoherence_def {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    matrixCoherence A = ((m : ℝ) / (d : ℝ)) * sSup (Set.range (matrixLeverageScore A)) := by rfl

/-- Characterization of `matrixCoherence A` via `Matrix.leverageScore V` for any orthonormal
basis `V` (`Vᵀ * V = 1`) spanning the column space of a full-column-rank matrix `A`. -/
theorem matrixCoherence_eq_of_orthonormal {m d : ℕ}
    {A : Matrix (Fin m) (Fin d) ℝ} (hA : Function.Injective A.toEuclideanLin)
    {V : Matrix (Fin m) (Fin d) ℝ} (hV : Vᵀ * V = 1)
    (hrange : LinearMap.range A.toEuclideanLin = LinearMap.range V.toEuclideanLin) :
    matrixCoherence A = ((m : ℝ) / (d : ℝ)) * sSup (Set.range (Matrix.leverageScore V)) := by
  rw [matrixCoherence_def, show matrixLeverageScore A = Matrix.leverageScore V from
    funext fun i ↦ matrixLeverageScore_eq_leverageScore_of_orthonormal hA hV hrange i]

/-- Nonnegativity of `matrixCoherence`. -/
theorem matrixCoherence_nonneg {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    0 ≤ matrixCoherence A := by
  rw [matrixCoherence_def]
  refine mul_nonneg (div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg d)) ?_
  by_cases hm : m = 0
  · subst hm; rw [Set.range_eq_empty, Real.sSup_empty]
  · have i₀ : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
    exact (matrixLeverageScore_nonneg A i₀).trans
      (le_csSup (Set.finite_range _).bddAbove ⟨i₀, rfl⟩)

/-- Coherence upper bound on row leverage scores:
`matrixLeverageScore A i ≤ matrixCoherence A * d / m`. -/
theorem matrixLeverageScore_le_matrixCoherence_div {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℝ) (i : Fin m) :
    matrixLeverageScore A i ≤ matrixCoherence A * (d : ℝ) / (m : ℝ) := by
  by_cases hd : d = 0
  · subst hd
    have h0 : matrixLeverageScore A i = 0 := by simp [matrixLeverageScore_def, Matrix.mul_apply]
    simp [h0]
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Fin.pos i)
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    refine (le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩).trans_eq ?_
    rw [matrixCoherence_def]; field_simp [hm_pos.ne', hd_pos.ne']

end SubspaceEmbeddingsAndCoherence

end Papers.arxiv_1608_02875

end

end
