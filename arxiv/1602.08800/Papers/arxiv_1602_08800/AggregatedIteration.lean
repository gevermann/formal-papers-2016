module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly Bulgakov, "Iterative Aggregation
   Method for Solving Principal Component Analysis Problems", arXiv:1602.08800 (v1),
   https://arxiv.org/abs/1602.08800. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Papers.arxiv_1602_08800.CovarianceAndAggregation
public import Papers.arxiv_1602_08800.PowerIteration

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Aggregated Subspace Iteration, Spectral Boost, and Optimal Step Parameter

This module formalizes Section 4 (compiled Eq. (10)–(13)) of Vitaly Bulgakov's preprint
*Iterative Aggregation Method for Solving Principal Component Analysis Problems*
(`arXiv:1602.08800v1`), under standard Lean axioms.

## Main declarations

- **Aggregated boost operator and modified subspace iteration (compiled Eq. (10))**:
  - `Papers.arxiv_1602_08800.aggFilterMatrix`,
    `Papers.arxiv_1602_08800.isHermitian_aggFilterMatrix`,
    `Papers.arxiv_1602_08800.posSemidef_aggFilterMatrix`,
    `Papers.arxiv_1602_08800.aggFilterMatrix_rankOneProjector_eq`,
    `Papers.arxiv_1602_08800.aggFilterMatrix_rankOneProjector_mulVec`.
  - `Papers.arxiv_1602_08800.boostedVec`,
    `Papers.arxiv_1602_08800.aggSubspaceStep`,
    `Papers.arxiv_1602_08800.aggSubspaceStep_zero_eq_subspaceIterStep`,
    `Papers.arxiv_1602_08800.orthonormal_aggSubspaceStep`,
    `Papers.arxiv_1602_08800.aggSubspaceIter`,
    `Papers.arxiv_1602_08800.orthonormal_aggSubspaceIter_succ`.
- **Exact eigenbasis boost identity and asymptotic dominance (compiled Eq. (11))**:
  - `Papers.arxiv_1602_08800.aggFilterMatrix_eigenbasis_apply`,
    `Papers.arxiv_1602_08800.boostedVec_eigenbasis_decomp`,
    `Papers.arxiv_1602_08800.boostedVec_eigenbasis_decomp_of_eq_sum`,
    `Papers.arxiv_1602_08800.norm_sq_sub_starProjection_boostedVec_eigenbasis`,
    `Papers.arxiv_1602_08800.sin_vecAngle_boostedVec_eigenbasis_le`,
    `Papers.arxiv_1602_08800.tendsto_sin_vecAngle_boostedVec_atTop`,
    `Papers.arxiv_1602_08800.tendsto_sin_vecAngle_boostedVec_atBot`,
    `Papers.arxiv_1602_08800.isEigenpair_boostedVec_of_off_eq_zero`.
- **Residual objective and quadratic criticality equation (compiled Eq. (12))**:
  - `Papers.arxiv_1602_08800.residualPhi`,
    `Papers.arxiv_1602_08800.residualPhiSq`,
    `Papers.arxiv_1602_08800.boostedNormResidualPhi`,
    `Papers.arxiv_1602_08800.quadCritCoeff2`,
    `Papers.arxiv_1602_08800.quadCritCoeff1`,
    `Papers.arxiv_1602_08800.quadCritCoeff0`,
    `Papers.arxiv_1602_08800.quadCritPoly`,
    `Papers.arxiv_1602_08800.hasDerivAt_residualPhiSq_boosted`,
    `Papers.arxiv_1602_08800.deriv_residualPhiSq_boosted_eq_zero_iff`,
    `Papers.arxiv_1602_08800.quadCritPoly_eq_zero_of_isLocalMin_residualPhi`,
    `Papers.arxiv_1602_08800.quadCritPoly_eq_zero_of_isMin_residualPhi`,
    `Papers.arxiv_1602_08800.unnormResidualAlphaOpt`,
    `Papers.arxiv_1602_08800.unnormResidual_sq_sub_min`,
    `Papers.arxiv_1602_08800.unnormResidual_min`.
- **Structural analysis and counterexample for compiled Eq. (13) (TeX equation label `12`)**:
  - `Papers.arxiv_1602_08800.paperEq12Num`,
    `Papers.arxiv_1602_08800.paperEq12Den`,
    `Papers.arxiv_1602_08800.paperEq12Alpha`,
    `Papers.arxiv_1602_08800.paperEq12Num_eq_inner_residual`,
    `Papers.arxiv_1602_08800.paperEq12Den_sub_norm_sq_residual`,
    `Papers.arxiv_1602_08800.erratum_eq12_not_minimizer`,
    `Papers.arxiv_1602_08800.aggSubspaceStep_diag_witness`.

## Source correspondence

From `aggregation_pca.tex` (`arXiv:1602.08800v1`), Section 4 (compiled equation numbers):
- Eq. (10) (TeX label `9`): `aggFilterMatrix`, `boostedVec`, `aggSubspaceStep`, `aggSubspaceIter`,
  and `orthonormal_aggSubspaceStep`.
- Eq. (11) (TeX label `10`): `aggFilterMatrix_eigenbasis_apply`, `boostedVec_eigenbasis_decomp`,
  `norm_sq_sub_starProjection_boostedVec_eigenbasis`, `sin_vecAngle_boostedVec_eigenbasis_le`,
  `tendsto_sin_vecAngle_boostedVec_atTop`, `tendsto_sin_vecAngle_boostedVec_atBot`.
- Eq. (12) (TeX label `11`): `residualPhi`, `boostedNormResidualPhi`, `quadCritPoly`,
  `hasDerivAt_residualPhiSq_boosted`, `deriv_residualPhiSq_boosted_eq_zero_iff`,
  `quadCritPoly_eq_zero_of_isLocalMin_residualPhi`.
- Eq. (13) (TeX label `12`): `paperEq12Num`, `paperEq12Den`, `paperEq12Alpha`,
  `paperEq12Num_eq_inner_residual`, `paperEq12Den_sub_norm_sq_residual`, and
  `erratum_eq12_not_minimizer` (identifiers reflect the source TeX equation label `12`).

## Formalization notes

- **`arXiv:1602.08800v1`, `aggregation_pca.tex`, Section 4, compiled Eq. (12)–(13)**:
  Differentiating the normalized residual objective `Φ(α) = ‖A ũ(α) - λ ũ(α)‖` in compiled
  Eq. (12) with respect to `α` produces the quadratic criticality equation
  `quadCritPoly a b ra rb α = 0` (`deriv_residualPhiSq_boosted_eq_zero_iff`). However, the
  closed-form linear ratio stated in compiled Eq. (13) (TeX equation label `12`),
  `α = -((A² u, A F u) - 2 λ (A² u, F u) + λ² (A u, F u)) /
    ((A u, A F u) - 2 λ (A u, F u) + λ² (F u, F u))`,
  neither solves the quadratic criticality equation in compiled Eq. (12) nor minimizes either the
  normalized residual `Φ` or the unnormalized residual `‖A(A u + α F u) - λ(A u + α F u)‖`.
  Structurally, for symmetric `A`, the numerator equals `⟪r_a, r_b⟫`
  (`paperEq12Num_eq_inner_residual`), whereas the denominator differs from `‖r_b‖²` by
  `⟪a - A b, A b - 2 (λ b)⟫` (`paperEq12Den_sub_norm_sq_residual`). Theorem
  `erratum_eq12_not_minimizer` exhibits an explicit `2 × 4` centered data matrix `X` with
  positive-definite `A = covMatrix X`, 2-cluster `A₀ = aggCovMatrix X K`, top unit eigenvector `q`
  of `A₀`, unit iterate `u`, and Rayleigh quotient `λ = 354 / 25` where the compiled Eq. (13)
  parameter `-7387 / 82088` has nonzero derivative in compiled Eq. (12) and gives strictly larger
  normalized and unnormalized residuals than `α = 1`, `α = 0`, and `α = -1`. See `README.md`
  (`## Formalization Notes`).
-/

@[expose] public section

open scoped InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_1602_08800

/-! ### Private Euclidean and Calculus Helpers -/

private lemma norm_add_smul_sq {m : ℕ} (a b : EuclideanSpace ℝ (Fin m)) (α : ℝ) :
    ‖a + α • b‖ ^ 2 = ‖a‖ ^ 2 + 2 * α * ⟪a, b⟫_ℝ + α ^ 2 * ‖b‖ ^ 2 := by
  rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private lemma hasDerivAt_quad_norm_sq (c0 c1 c2 α : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c0 + 2 * t * c1 + t ^ 2 * c2) (2 * (c1 + α * c2)) α := by
  have h1 : HasDerivAt (fun t : ℝ ↦ c0 + 2 * t * c1) (2 * c1) α :=
    ((((hasDerivAt_id α).const_mul (2 * c1)).const_add c0).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by dsimp; ring)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * c2) (2 * α * c2) α :=
    ((((hasDerivAt_id α).pow 2).mul_const c2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ rfl)).congr_deriv (by norm_num [id_eq])
  exact ((h1.add h2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ rfl)).congr_deriv (by ring)

private lemma inner_eq_dotProduct_agg {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) :
    ⟪x, y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-! ### 1. Aggregated Boost Operator and Modified Subspace Iteration -/

section BoostAndSubspaceStep

/-- The aggregated filter matrix `F = P * A * P` formed from `A` and projector `P`. When `A` and
`P` do not commute, `P * A * P ≤ A` need not hold in the Loewner order. -/
def aggFilterMatrix {m : ℕ} (A P : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  P * A * P

/-- Definitional formula for `aggFilterMatrix`. -/
theorem aggFilterMatrix_def {m : ℕ} (A P : Matrix (Fin m) (Fin m) ℝ) :
    aggFilterMatrix A P = P * A * P := rfl

/-- Filtering the zero matrix yields zero. -/
@[simp, grind =]
theorem aggFilterMatrix_zero_left {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) :
    aggFilterMatrix 0 P = 0 := by
  simp [aggFilterMatrix_def]

/-- Filtering with the zero projector yields zero. -/
@[simp, grind =]
theorem aggFilterMatrix_zero_right {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    aggFilterMatrix A 0 = 0 := by
  simp [aggFilterMatrix_def]

/-- Filtering with the identity matrix leaves `A` unchanged. -/
@[simp, grind =]
theorem aggFilterMatrix_one_right {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    aggFilterMatrix A 1 = A := by
  simp [aggFilterMatrix_def]

/-- Euclidean operator factorization `(aggFilterMatrix A P).toEuclideanLin = P ∘ₗ A ∘ₗ P`. -/
theorem aggFilterMatrix_toEuclideanLin {m : ℕ} (A P : Matrix (Fin m) (Fin m) ℝ) :
    (aggFilterMatrix A P).toEuclideanLin =
      P.toEuclideanLin ∘ₗ A.toEuclideanLin ∘ₗ P.toEuclideanLin := by
  rw [aggFilterMatrix_def, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same,
    LinearMap.comp_assoc]

/-- The filter matrix `P * A * P` is real symmetric whenever `A` and `P` are real symmetric. -/
theorem isHermitian_aggFilterMatrix {m : ℕ} {A P : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (hP : P.IsHermitian) : (aggFilterMatrix A P).IsHermitian := by
  rw [Matrix.IsHermitian, aggFilterMatrix_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    hP.eq, hA.eq, Matrix.mul_assoc]

/-- The filter matrix `P * A * P` is positive semidefinite whenever `A` is positive semidefinite
and `P` is real symmetric. -/
theorem posSemidef_aggFilterMatrix {m : ℕ} {A P : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosSemidef) (hP : P.IsHermitian) : (aggFilterMatrix A P).PosSemidef := by
  rw [aggFilterMatrix_def]
  have h := hA.mul_mul_conjTranspose_same P
  rwa [hP.eq] at h

/-- In the Loewner order, `0 ≤ aggFilterMatrix A P` when `A.PosSemidef` and `P.IsHermitian`. -/
theorem aggFilterMatrix_nonneg_of_posSemidef {m : ℕ} {A P : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosSemidef) (hP : P.IsHermitian) : 0 ≤ aggFilterMatrix A P :=
  (posSemidef_aggFilterMatrix hA hP).nonneg

/-- For `P = rankOneProjector q`, `P * A * P = ⟪q, A q⟫ • P`. -/
theorem aggFilterMatrix_rankOneProjector_eq {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (q : EuclideanSpace ℝ (Fin m)) :
    aggFilterMatrix A (rankOneProjector q) = ⟪q, A.toEuclideanLin q⟫_ℝ • rankOneProjector q := by
  ext i j
  rw [aggFilterMatrix_def, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
    rankOneProjector_apply]
  have hinner :
      ⟪q, A.toEuclideanLin q⟫_ℝ = ∑ k : Fin m, ∑ r : Fin m, q.ofLp k * A k r * q.ofLp r := by
    rw [inner_eq_dotProduct_agg]
    change q.ofLp ⬝ᵥ (A *ᵥ q.ofLp) = _
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hinner, Finset.sum_mul]
  simp_rw [Matrix.mul_apply, rankOneProjector_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring

/-- Action of `(aggFilterMatrix A (rankOneProjector q)).toEuclideanLin` on a vector `u`. -/
theorem aggFilterMatrix_rankOneProjector_mulVec {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (q u : EuclideanSpace ℝ (Fin m)) :
    (aggFilterMatrix A (rankOneProjector q)).toEuclideanLin u =
      (⟪q, u⟫_ℝ * ⟪q, A.toEuclideanLin q⟫_ℝ) • q := by
  rw [aggFilterMatrix_toEuclideanLin, LinearMap.comp_apply, LinearMap.comp_apply,
    rankOneProjector_mulVec q u, map_smul, rankOneProjector_mulVec, inner_smul_right]

/-- For any rank-one projector `rankOneProjector q`, the filter matrix `P * A * P` has matrix
rank at most `1`. -/
theorem rank_aggFilterMatrix_rankOneProjector_le_one {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (q : EuclideanSpace ℝ (Fin m)) :
    (aggFilterMatrix A (rankOneProjector q)).rank ≤ 1 := by
  rw [aggFilterMatrix_def]
  calc
    (rankOneProjector q * A * rankOneProjector q).rank
        ≤ (rankOneProjector q * A).rank := Matrix.rank_mul_le_left _ _
    _ ≤ (rankOneProjector q).rank := Matrix.rank_mul_le_left _ _
    _ ≤ 1 := Matrix.rank_vecMulVec_le q.ofLp q.ofLp

/-- Boosted iteration vector `B u = A u + α • (P A P) u`. -/
noncomputable def boostedVec {m : ℕ} (A P : Matrix (Fin m) (Fin m) ℝ) (α : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  A.toEuclideanLin u + α • (aggFilterMatrix A P).toEuclideanLin u

/-- Definitional formula for `boostedVec`. -/
theorem boostedVec_def {m : ℕ} (A P : Matrix (Fin m) (Fin m) ℝ) (α : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    boostedVec A P α u = A.toEuclideanLin u + α • (aggFilterMatrix A P).toEuclideanLin u := rfl

/-- Setting boost parameter `α = 0` recovers the standard power iterate `A u`. -/
@[simp, grind =]
theorem boostedVec_zero {m : ℕ} (A P : Matrix (Fin m) (Fin m) ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    boostedVec A P 0 u = A.toEuclideanLin u := by
  simp [boostedVec_def]

/-- Boosting the zero vector yields zero. -/
@[simp, grind =]
theorem boostedVec_zero_vec {m : ℕ} (A P : Matrix (Fin m) (Fin m) ℝ) (α : ℝ) :
    boostedVec A P α 0 = 0 := by
  simp [boostedVec_def]

/-- Setting the projector matrix `P = 0` recovers `A u`. -/
@[simp, grind =]
theorem boostedVec_proj_zero {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (α : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) : boostedVec A 0 α u = A.toEuclideanLin u := by
  simp [boostedVec_def]

/-- Matrix-operator form of `boostedVec`. -/
theorem boostedVec_eq_toEuclideanLin {m : ℕ} (A P : Matrix (Fin m) (Fin m) ℝ) (α : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    boostedVec A P α u = (A + α • aggFilterMatrix A P).toEuclideanLin u := by
  apply WithLp.ofLp_injective 2
  change A *ᵥ u.ofLp + α • (aggFilterMatrix A P *ᵥ u.ofLp) =
    (A + α • aggFilterMatrix A P) *ᵥ u.ofLp
  rw [Matrix.add_mulVec, Matrix.smul_mulVec]

/-- Explicit expansion of `boostedVec` for `rankOneProjector q`. -/
theorem boostedVec_eq_add_smul_rankOneProjector {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (q : EuclideanSpace ℝ (Fin m)) (α : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    boostedVec A (rankOneProjector q) α u =
      A.toEuclideanLin u + (α * ⟪q, u⟫_ℝ * ⟪q, A.toEuclideanLin q⟫_ℝ) • q := by
  rw [boostedVec_def, aggFilterMatrix_rankOneProjector_mulVec, smul_smul, mul_assoc]

/-- One step of the modified aggregated subspace iteration: form `boostedVec A (P i) (α i) (U i)`,
normalize each vector, and orthonormalize via Gram–Schmidt. -/
noncomputable def aggSubspaceStep {m l : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (P : Fin l → Matrix (Fin m) (Fin m) ℝ) (α : Fin l → ℝ)
    (U : Fin l → EuclideanSpace ℝ (Fin m)) : Fin l → EuclideanSpace ℝ (Fin m) :=
  InnerProductSpace.gramSchmidtNormed ℝ
    (fun i ↦ normalizeVec (boostedVec A (P i) (α i) (U i)))

/-- Definitional formula for `aggSubspaceStep`. -/
theorem aggSubspaceStep_def {m l : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (P : Fin l → Matrix (Fin m) (Fin m) ℝ) (α : Fin l → ℝ)
    (U : Fin l → EuclideanSpace ℝ (Fin m)) :
    aggSubspaceStep A P α U =
      InnerProductSpace.gramSchmidtNormed ℝ
        (fun i ↦ normalizeVec (boostedVec A (P i) (α i) (U i))) := rfl

/-- With `α = 0`, `aggSubspaceStep` coincides with `subspaceIterStep`. -/
@[simp, grind =]
theorem aggSubspaceStep_zero_eq_subspaceIterStep {m l : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (P : Fin l → Matrix (Fin m) (Fin m) ℝ) (U : Fin l → EuclideanSpace ℝ (Fin m)) :
    aggSubspaceStep A P 0 U = subspaceIterStep A U := by
  simp [aggSubspaceStep_def, subspaceIterStep_def]

/-- With `P = 0`, `aggSubspaceStep` coincides with `subspaceIterStep`. -/
@[simp, grind =]
theorem aggSubspaceStep_proj_zero_eq_subspaceIterStep {m l : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (α : Fin l → ℝ) (U : Fin l → EuclideanSpace ℝ (Fin m)) :
    aggSubspaceStep A 0 α U = subspaceIterStep A U := by
  simp [aggSubspaceStep_def, subspaceIterStep_def]

/-- Unconditionally, `aggSubspaceStep A P α U` spans the same subspace as the boosted vectors. -/
theorem span_aggSubspaceStep {m l : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (P : Fin l → Matrix (Fin m) (Fin m) ℝ) (α : Fin l → ℝ)
    (U : Fin l → EuclideanSpace ℝ (Fin m)) :
    Submodule.span ℝ (Set.range (aggSubspaceStep A P α U)) =
      Submodule.span ℝ (Set.range (fun i ↦ boostedVec A (P i) (α i) (U i))) := by
  rw [aggSubspaceStep_def, InnerProductSpace.span_gramSchmidtNormed_range,
    InnerProductSpace.span_gramSchmidt, span_range_normalizeVec]

/-- Normalization preserves linear independence of a finite family of vectors. -/
theorem linearIndependent_normalizeVec_iff {m l : ℕ} (f : Fin l → EuclideanSpace ℝ (Fin m)) :
    LinearIndependent ℝ (fun i ↦ normalizeVec (f i)) ↔ LinearIndependent ℝ f := by
  constructor
  · intro hli
    have hfne : ∀ j : Fin l, f j ≠ 0 := by
      intro j h0
      have hnz := hli.ne_zero j
      simp [h0] at hnz
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro c hc i
    have hc' : ∑ j : Fin l, (c j * ‖f j‖) • normalizeVec (f j) = 0 := by
      rw [← hc]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [normalizeVec_def, smul_smul, mul_assoc,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hfne j)), mul_one]
    exact (mul_eq_zero.mp (hli _ hc' i)).resolve_right (norm_ne_zero_iff.mpr (hfne i))
  · intro hli
    have hfne := hli.ne_zero
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro c hc i
    have hc' : ∑ j : Fin l, (c j * ‖f j‖⁻¹) • f j = 0 := by
      simpa [normalizeVec_def, smul_smul] using hc
    exact (mul_eq_zero.mp (hli _ hc' i)).resolve_right
      (inv_ne_zero (norm_ne_zero_iff.mpr (hfne i)))

/-- When the normalized boosted vectors are linearly independent, one step of aggregated subspace
iteration produces an orthonormal family spanning the boosted subspace. -/
theorem orthonormal_aggSubspaceStep {m l : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (P : Fin l → Matrix (Fin m) (Fin m) ℝ) (α : Fin l → ℝ)
    (U : Fin l → EuclideanSpace ℝ (Fin m))
    (hli : LinearIndependent ℝ (fun i ↦ normalizeVec (boostedVec A (P i) (α i) (U i)))) :
    Orthonormal ℝ (aggSubspaceStep A P α U) ∧
      Submodule.span ℝ (Set.range (aggSubspaceStep A P α U)) =
        Submodule.span ℝ (Set.range (fun i ↦ boostedVec A (P i) (α i) (U i))) :=
  ⟨InnerProductSpace.gramSchmidtNormed_orthonormal hli, span_aggSubspaceStep A P α U⟩

/-- Multi-step aggregated subspace iteration with step-parameter schedule `α : ℕ → Fin l → ℝ`. -/
noncomputable def aggSubspaceIter {m l : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (P : Fin l → Matrix (Fin m) (Fin m) ℝ) (α : ℕ → Fin l → ℝ)
    (U₀ : Fin l → EuclideanSpace ℝ (Fin m)) : ℕ → Fin l → EuclideanSpace ℝ (Fin m) :=
  Nat.rec U₀ (fun k U ↦ aggSubspaceStep A P (α k) U)

/-- Base case `k = 0` of `aggSubspaceIter`. -/
@[simp, grind =]
theorem aggSubspaceIter_zero {m l : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (P : Fin l → Matrix (Fin m) (Fin m) ℝ) (α : ℕ → Fin l → ℝ)
    (U₀ : Fin l → EuclideanSpace ℝ (Fin m)) : aggSubspaceIter A P α U₀ 0 = U₀ := rfl

/-- Recursive step `k + 1` of `aggSubspaceIter`. -/
@[simp, grind =]
theorem aggSubspaceIter_succ {m l : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (P : Fin l → Matrix (Fin m) (Fin m) ℝ) (α : ℕ → Fin l → ℝ)
    (U₀ : Fin l → EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    aggSubspaceIter A P α U₀ (k + 1) =
      aggSubspaceStep A P (α k) (aggSubspaceIter A P α U₀ k) := rfl

/-- With zero boost schedule `α = 0`, `aggSubspaceIter` agrees identically with `subspaceIter`. -/
theorem aggSubspaceIter_zero_eq_subspaceIter {m l : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (P : Fin l → Matrix (Fin m) (Fin m) ℝ) (U₀ : Fin l → EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    aggSubspaceIter A P 0 U₀ k = subspaceIter A U₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [aggSubspaceIter_succ, subspaceIter_succ, ih]
    exact aggSubspaceStep_zero_eq_subspaceIterStep A P _

/-- At step `k + 1`, when the normalized boosted vectors at step `k` are linearly independent,
`aggSubspaceIter` yields an orthonormal family spanning the boosted subspace. -/
theorem orthonormal_aggSubspaceIter_succ {m l : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (P : Fin l → Matrix (Fin m) (Fin m) ℝ) (α : ℕ → Fin l → ℝ)
    (U₀ : Fin l → EuclideanSpace ℝ (Fin m)) (k : ℕ)
    (hli : LinearIndependent ℝ
      (fun i ↦ normalizeVec (boostedVec A (P i) (α k i) (aggSubspaceIter A P α U₀ k i)))) :
    Orthonormal ℝ (aggSubspaceIter A P α U₀ (k + 1)) ∧
      Submodule.span ℝ (Set.range (aggSubspaceIter A P α U₀ (k + 1))) =
        Submodule.span ℝ
          (Set.range (fun i ↦ boostedVec A (P i) (α k i) (aggSubspaceIter A P α U₀ k i))) :=
  orthonormal_aggSubspaceStep A P (α k) (aggSubspaceIter A P α U₀ k) hli

end BoostAndSubspaceStep

/-! ### 2. Exact Eigenbasis Boost Identity and Asymptotic Dominance -/

section EigenbasisBoost

/-- When `P = rankOneProjector (hA.eigenvectorBasis k)` for real symmetric `A`, applying
`P * A * P` scales that eigenvector component by `hA.eigenvalues k`. -/
theorem aggFilterMatrix_eigenbasis_apply {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (k : Fin m) (u : EuclideanSpace ℝ (Fin m)) :
    (aggFilterMatrix A (rankOneProjector (hA.eigenvectorBasis k))).toEuclideanLin u =
      (⟪hA.eigenvectorBasis k, u⟫_ℝ * hA.eigenvalues k) • hA.eigenvectorBasis k := by
  rw [aggFilterMatrix_rankOneProjector_mulVec, (isEigenpair_eigenvectorBasis hA k).2,
    inner_smul_right, hA.eigenvectorBasis.inner_eq_one, mul_one]

/-- Exact eigenbasis boost identity: for a real symmetric matrix `A` and projector `P_k` onto its
`k`-th eigenvector, `A u + α P_k A P_k u` amplifies the `k`-th eigencomponent by `1 + α` while
leaving all orthogonal eigencomponents unchanged. -/
theorem boostedVec_eigenbasis_decomp {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (k : Fin m) (α : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    boostedVec A (rankOneProjector (hA.eigenvectorBasis k)) α u =
      (∑ i ∈ Finset.univ.erase k,
        (⟪hA.eigenvectorBasis i, u⟫_ℝ * hA.eigenvalues i) • hA.eigenvectorBasis i) +
      (⟪hA.eigenvectorBasis k, u⟫_ℝ * hA.eigenvalues k * (1 + α)) • hA.eigenvectorBasis k := by
  rw [boostedVec_def, aggFilterMatrix_eigenbasis_apply hA k u]
  have hAu : A.toEuclideanLin u =
      ∑ i : Fin m, (⟪hA.eigenvectorBasis i, u⟫_ℝ * hA.eigenvalues i) • hA.eigenvectorBasis i := by
    simpa only [pow_one] using pow_toEuclideanLin_eq_sum_eigenbasis hA 1 u
  rw [hAu, ← Finset.sum_erase_add Finset.univ
    (fun i : Fin m ↦ (⟪hA.eigenvectorBasis i, u⟫_ℝ * hA.eigenvalues i) • hA.eigenvectorBasis i)
    (Finset.mem_univ k), add_assoc, smul_smul, ← add_smul]
  congr 2
  ring

/-- Coefficient-explicit version of `boostedVec_eigenbasis_decomp` given
`u = ∑ i, c i • hA.eigenvectorBasis i`. -/
theorem boostedVec_eigenbasis_decomp_of_eq_sum {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (k : Fin m) (α : ℝ) (c : Fin m → ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (hu : u = ∑ i : Fin m, c i • hA.eigenvectorBasis i) :
    boostedVec A (rankOneProjector (hA.eigenvectorBasis k)) α u =
      (∑ i ∈ Finset.univ.erase k, (c i * hA.eigenvalues i) • hA.eigenvectorBasis i) +
      (c k * hA.eigenvalues k * (1 + α)) • hA.eigenvectorBasis k := by
  have hcoeff (j : Fin m) : ⟪hA.eigenvectorBasis j, u⟫_ℝ = c j := by
    rw [hu, inner_sum, Finset.sum_eq_single j]
    · rw [inner_smul_right, hA.eigenvectorBasis.inner_eq_one, mul_one]
    · intro i _ hij
      rw [inner_smul_right, hA.eigenvectorBasis.inner_eq_zero hij.symm, mul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  simpa only [hcoeff] using boostedVec_eigenbasis_decomp hA k α u

/-- Orthogonal projection of the boosted vector onto `span {hA.eigenvectorBasis k}`. -/
theorem starProjection_boostedVec_eigenbasis {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (k : Fin m) (α : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    (Submodule.span ℝ {hA.eigenvectorBasis k}).starProjection
        (boostedVec A (rankOneProjector (hA.eigenvectorBasis k)) α u) =
      (⟪hA.eigenvectorBasis k, u⟫_ℝ * hA.eigenvalues k * (1 + α)) • hA.eigenvectorBasis k := by
  rw [Submodule.starProjection_unit_singleton ℝ (hA.eigenvectorBasis.norm_eq_one k),
    boostedVec_eigenbasis_decomp hA k α u, inner_add_right, inner_sum]
  have horth : ∑ i ∈ Finset.univ.erase k,
      ⟪hA.eigenvectorBasis k,
        (⟪hA.eigenvectorBasis i, u⟫_ℝ * hA.eigenvalues i) • hA.eigenvectorBasis i⟫_ℝ = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [inner_smul_right, hA.eigenvectorBasis.inner_eq_zero (Finset.mem_erase.mp hi).1.symm,
      mul_zero]
  rw [horth, zero_add, inner_smul_right, hA.eigenvectorBasis.inner_eq_one, mul_one]

/-- Orthogonal complement of `boostedVec` relative to `span {hA.eigenvectorBasis k}` is
independent of `α`. -/
theorem boostedVec_sub_starProjection_eigenbasis {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (k : Fin m) (α : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    boostedVec A (rankOneProjector (hA.eigenvectorBasis k)) α u -
        (Submodule.span ℝ {hA.eigenvectorBasis k}).starProjection
          (boostedVec A (rankOneProjector (hA.eigenvectorBasis k)) α u) =
      ∑ i ∈ Finset.univ.erase k,
        (⟪hA.eigenvectorBasis i, u⟫_ℝ * hA.eigenvalues i) • hA.eigenvectorBasis i := by
  rw [starProjection_boostedVec_eigenbasis hA k α u, boostedVec_eigenbasis_decomp hA k α u,
    add_sub_cancel_right]

private lemma norm_sq_erase_eigenbasis {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (k : Fin m) (u : EuclideanSpace ℝ (Fin m)) :
    ‖∑ i ∈ Finset.univ.erase k,
        (⟪hA.eigenvectorBasis i, u⟫_ℝ * hA.eigenvalues i) • hA.eigenvectorBasis i‖ ^ 2 =
      ∑ i ∈ Finset.univ.erase k, (⟪hA.eigenvectorBasis i, u⟫_ℝ * hA.eigenvalues i) ^ 2 := by
  let f : Fin m → ℝ := fun i ↦
    if i = k then 0 else ⟪hA.eigenvectorBasis i, u⟫_ℝ * hA.eigenvalues i
  have hsum_eq :
      ∑ i ∈ Finset.univ.erase k,
        (⟪hA.eigenvectorBasis i, u⟫_ℝ * hA.eigenvalues i) • hA.eigenvectorBasis i =
      ∑ i : Fin m, f i • hA.eigenvectorBasis i := by
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ f i • hA.eigenvectorBasis i)
      (Finset.mem_univ k)]
    simp only [f, ↓reduceIte, zero_smul, zero_add]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [(Finset.mem_erase.mp hi).1, ↓reduceIte]
  rw [← real_inner_self_eq_norm_sq, hsum_eq, hA.eigenvectorBasis.orthonormal.inner_sum,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [f, ↓reduceIte, starRingEnd_apply, star_zero, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp only [(Finset.mem_erase.mp hi).1, ↓reduceIte, star_trivial, sq]

/-- Exact squared Euclidean norm of `boostedVec` in the eigenbasis. -/
theorem norm_sq_boostedVec_eigenbasis {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (k : Fin m) (α : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    ‖boostedVec A (rankOneProjector (hA.eigenvectorBasis k)) α u‖ ^ 2 =
      (∑ i ∈ Finset.univ.erase k, (⟪hA.eigenvectorBasis i, u⟫_ℝ * hA.eigenvalues i) ^ 2) +
        (⟪hA.eigenvectorBasis k, u⟫_ℝ * hA.eigenvalues k * (1 + α)) ^ 2 := by
  set v := boostedVec A (rankOneProjector (hA.eigenvectorBasis k)) α u
  set S := Submodule.span ℝ {hA.eigenvectorBasis k}
  have hpyth := Submodule.norm_sq_eq_add_norm_sq_starProjection v S
  rw [Submodule.starProjection_orthogonal_val, boostedVec_sub_starProjection_eigenbasis hA k α u,
    starProjection_boostedVec_eigenbasis hA k α u, norm_smul, Real.norm_eq_abs,
    hA.eigenvectorBasis.norm_eq_one k, mul_one, sq_abs, norm_sq_erase_eigenbasis hA k u,
    add_comm] at hpyth
  exact hpyth

/-- Closed formula for the squared orthogonal residual of the normalized boosted vector relative
to `span {hA.eigenvectorBasis k}`. -/
theorem norm_sq_sub_starProjection_boostedVec_eigenbasis {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (k : Fin m) (α : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    let v := boostedVec A (rankOneProjector (hA.eigenvectorBasis k)) α u
    let w := normalizeVec v
    let S := Submodule.span ℝ {hA.eigenvectorBasis k}
    ‖w - S.starProjection w‖ ^ 2 =
      (∑ i ∈ Finset.univ.erase k, (⟪hA.eigenvectorBasis i, u⟫_ℝ * hA.eigenvalues i) ^ 2) /
        ((∑ i ∈ Finset.univ.erase k, (⟪hA.eigenvectorBasis i, u⟫_ℝ * hA.eigenvalues i) ^ 2) +
          (⟪hA.eigenvectorBasis k, u⟫_ℝ * hA.eigenvalues k * (1 + α)) ^ 2) := by
  dsimp only
  set v := boostedVec A (rankOneProjector (hA.eigenvectorBasis k)) α u
  set S := Submodule.span ℝ {hA.eigenvectorBasis k}
  have hlin : normalizeVec v - S.starProjection (normalizeVec v) =
      (‖v‖⁻¹ : ℝ) • (v - S.starProjection v) := by
    simp only [normalizeVec_def, map_smul, smul_sub]
  rw [hlin, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (norm_nonneg v)), mul_pow,
    inv_pow, inv_mul_eq_div, boostedVec_sub_starProjection_eigenbasis hA k α u,
    norm_sq_erase_eigenbasis hA k u, norm_sq_boostedVec_eigenbasis hA k α u]

/-- Exact squared sine of the angle between `boostedVec` and the `k`-th eigenvector whenever the
boosted vector is nonzero. -/
theorem sin_vecAngle_boostedVec_eigenbasis_sq {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (k : Fin m) (α : ℝ) (u : EuclideanSpace ℝ (Fin m))
    (hb : boostedVec A (rankOneProjector (hA.eigenvectorBasis k)) α u ≠ 0) :
    Real.sin (Submodule.vecAngle ℝ
        (boostedVec A (rankOneProjector (hA.eigenvectorBasis k)) α u)
        (hA.eigenvectorBasis k)) ^ 2 =
      (∑ i ∈ Finset.univ.erase k, (⟪hA.eigenvectorBasis i, u⟫_ℝ * hA.eigenvalues i) ^ 2) /
        ((∑ i ∈ Finset.univ.erase k, (⟪hA.eigenvectorBasis i, u⟫_ℝ * hA.eigenvalues i) ^ 2) +
          (⟪hA.eigenvectorBasis k, u⟫_ℝ * hA.eigenvalues k * (1 + α)) ^ 2) := by
  set v := boostedVec A (rankOneProjector (hA.eigenvectorBasis k)) α u
  set q := hA.eigenvectorBasis k
  rw [Submodule.sin_vecAngle_eq ℝ hb (hA.eigenvectorBasis.orthonormal.ne_zero k), div_pow,
    ← norm_sq_sub_starProjection_boostedVec_eigenbasis hA k α u]
  have hlin : normalizeVec v - (Submodule.span ℝ {q}).starProjection (normalizeVec v) =
      (‖v‖⁻¹ : ℝ) • (v - (Submodule.span ℝ {q}).starProjection v) := by
    simp only [normalizeVec_def, map_smul, smul_sub]
  rw [hlin, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (norm_nonneg v)), mul_pow,
    inv_pow, inv_mul_eq_div]

/-- Explicit `O(1 / |1 + α|)` upper bound on the sine of the angle between `boostedVec` and the
`k`-th eigenvector whenever `⟪q_k, u⟫ ≠ 0`, `λ_k ≠ 0`, and `1 + α ≠ 0`. -/
theorem sin_vecAngle_boostedVec_eigenbasis_le {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (k : Fin m) (α : ℝ) (u : EuclideanSpace ℝ (Fin m))
    (hck : ⟪hA.eigenvectorBasis k, u⟫_ℝ ≠ 0) (hlam : hA.eigenvalues k ≠ 0) (hα : 1 + α ≠ 0) :
    boostedVec A (rankOneProjector (hA.eigenvectorBasis k)) α u ≠ 0 ∧
      Real.sin (Submodule.vecAngle ℝ
          (boostedVec A (rankOneProjector (hA.eigenvectorBasis k)) α u)
          (hA.eigenvectorBasis k)) ≤
        ‖∑ i ∈ Finset.univ.erase k,
            (⟪hA.eigenvectorBasis i, u⟫_ℝ * hA.eigenvalues i) • hA.eigenvectorBasis i‖ /
          (|1 + α| * |⟪hA.eigenvectorBasis k, u⟫_ℝ * hA.eigenvalues k|) := by
  set v := boostedVec A (rankOneProjector (hA.eigenvectorBasis k)) α u
  set q := hA.eigenvectorBasis k
  set v_perp := ∑ i ∈ Finset.univ.erase k,
    (⟪hA.eigenvectorBasis i, u⟫_ℝ * hA.eigenvalues i) • hA.eigenvectorBasis i
  set s : ℝ := ⟪q, u⟫_ℝ * hA.eigenvalues k
  have hs_ne : s ≠ 0 := mul_ne_zero hck hlam
  have hnorm_ge_sq : (|1 + α| * |s|) ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_sq_boostedVec_eigenbasis hA k α u, mul_pow, sq_abs, sq_abs]
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.univ.erase k,
        (⟪hA.eigenvectorBasis i, u⟫_ℝ * hA.eigenvalues i) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsq_eq : (1 + α) ^ 2 * s ^ 2 = (s * (1 + α)) ^ 2 := by ring
    linarith
  have hden_pos : 0 < |1 + α| * |s| := mul_pos (abs_pos.mpr hα) (abs_pos.mpr hs_ne)
  have hnorm_ge : |1 + α| * |s| ≤ ‖v‖ :=
    (sq_le_sq₀ hden_pos.le (norm_nonneg v)).1 hnorm_ge_sq
  have hv_ne : v ≠ 0 := norm_pos_iff.mp (hden_pos.trans_le hnorm_ge)
  refine ⟨hv_ne, ?_⟩
  rw [Submodule.sin_vecAngle_eq ℝ hv_ne (hA.eigenvectorBasis.orthonormal.ne_zero k),
    boostedVec_sub_starProjection_eigenbasis hA k α u]
  exact div_le_div_of_nonneg_left (norm_nonneg v_perp) hden_pos hnorm_ge

/-- One-step asymptotic dominance (`α → +∞`): as `α → +∞`, the sine of the angle between
`A u + α P_k A P_k u` and `q_k` converges to `0`. -/
theorem tendsto_sin_vecAngle_boostedVec_atTop {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (k : Fin m) (u : EuclideanSpace ℝ (Fin m))
    (hck : ⟪hA.eigenvectorBasis k, u⟫_ℝ ≠ 0) (hlam : hA.eigenvalues k ≠ 0) :
    Filter.Tendsto
      (fun α : ℝ ↦ Real.sin (Submodule.vecAngle ℝ
        (boostedVec A (rankOneProjector (hA.eigenvectorBasis k)) α u)
        (hA.eigenvectorBasis k)))
      Filter.atTop (nhds 0) := by
  set v_perp := ∑ i ∈ Finset.univ.erase k,
    (⟪hA.eigenvectorBasis i, u⟫_ℝ * hA.eigenvalues i) • hA.eigenvectorBasis i
  set s : ℝ := ⟪hA.eigenvectorBasis k, u⟫_ℝ * hA.eigenvalues k
  have hs_abs_pos : 0 < |s| := abs_pos.mpr (mul_ne_zero hck hlam)
  have htend_abs : Filter.Tendsto (fun α : ℝ ↦ |1 + α| * |s|) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b / |s| - 1, fun α hα ↦ ?_⟩
    have hle : b / |s| ≤ |1 + α| := le_trans (by linarith) (le_abs_self (1 + α))
    calc b = (b / |s|) * |s| := (div_mul_cancel₀ b hs_abs_pos.ne').symm
      _ ≤ |1 + α| * |s| := mul_le_mul_of_nonneg_right hle hs_abs_pos.le
  have htend_rhs : Filter.Tendsto (fun α : ℝ ↦ ‖v_perp‖ / (|1 + α| * |s|))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop htend_abs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (-1 : ℝ)] with α hα
    have hv_ne := (sin_vecAngle_boostedVec_eigenbasis_le hA k α u hck hlam (by linarith)).1
    rw [Submodule.sin_vecAngle_eq ℝ hv_ne (hA.eigenvectorBasis.orthonormal.ne_zero k)]
    exact div_nonneg (norm_nonneg _) (norm_nonneg _)
  · filter_upwards [Filter.eventually_gt_atTop (-1 : ℝ)] with α hα
    exact (sin_vecAngle_boostedVec_eigenbasis_le hA k α u hck hlam (by linarith)).2

/-- Symmetric asymptotic dominance (`α → -∞`): as `α → -∞`, the sine of the angle between
`A u + α P_k A P_k u` and `q_k` also converges to `0`. -/
theorem tendsto_sin_vecAngle_boostedVec_atBot {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (k : Fin m) (u : EuclideanSpace ℝ (Fin m))
    (hck : ⟪hA.eigenvectorBasis k, u⟫_ℝ ≠ 0) (hlam : hA.eigenvalues k ≠ 0) :
    Filter.Tendsto
      (fun α : ℝ ↦ Real.sin (Submodule.vecAngle ℝ
        (boostedVec A (rankOneProjector (hA.eigenvectorBasis k)) α u)
        (hA.eigenvectorBasis k)))
      Filter.atBot (nhds 0) := by
  set v_perp := ∑ i ∈ Finset.univ.erase k,
    (⟪hA.eigenvectorBasis i, u⟫_ℝ * hA.eigenvalues i) • hA.eigenvectorBasis i
  set s : ℝ := ⟪hA.eigenvectorBasis k, u⟫_ℝ * hA.eigenvalues k
  have hs_abs_pos : 0 < |s| := abs_pos.mpr (mul_ne_zero hck hlam)
  have htend_abs : Filter.Tendsto (fun α : ℝ ↦ |1 + α| * |s|) Filter.atBot Filter.atTop := by
    rw [Filter.tendsto_atBot_atTop]
    intro b
    refine ⟨-(b / |s|) - 1, fun α hα ↦ ?_⟩
    have hle : b / |s| ≤ |1 + α| := le_trans (by linarith) (neg_le_abs (1 + α))
    calc b = (b / |s|) * |s| := (div_mul_cancel₀ b hs_abs_pos.ne').symm
      _ ≤ |1 + α| * |s| := mul_le_mul_of_nonneg_right hle hs_abs_pos.le
  have htend_rhs : Filter.Tendsto (fun α : ℝ ↦ ‖v_perp‖ / (|1 + α| * |s|))
      Filter.atBot (nhds 0) :=
    tendsto_const_nhds.div_atTop htend_abs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs ?_ ?_
  · filter_upwards [Filter.eventually_lt_atBot (-1 : ℝ)] with α hα
    have hv_ne := (sin_vecAngle_boostedVec_eigenbasis_le hA k α u hck hlam (by linarith)).1
    rw [Submodule.sin_vecAngle_eq ℝ hv_ne (hA.eigenvectorBasis.orthonormal.ne_zero k)]
    exact div_nonneg (norm_nonneg _) (norm_nonneg _)
  · filter_upwards [Filter.eventually_lt_atBot (-1 : ℝ)] with α hα
    exact (sin_vecAngle_boostedVec_eigenbasis_le hA k α u hck hlam (by linarith)).2

/-- Exact one-step eigenvector recovery when all off-`k` components satisfy
`⟪q_i, u⟫ * λ_i = 0`. -/
theorem isEigenpair_boostedVec_of_off_eq_zero {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (k : Fin m) (α : ℝ) (u : EuclideanSpace ℝ (Fin m))
    (hoff : ∀ i : Fin m, i ≠ k → ⟪hA.eigenvectorBasis i, u⟫_ℝ * hA.eigenvalues i = 0)
    (hck : ⟪hA.eigenvectorBasis k, u⟫_ℝ ≠ 0) (hlam : hA.eigenvalues k ≠ 0) (hα : 1 + α ≠ 0) :
    IsEigenpair A (hA.eigenvalues k)
      (boostedVec A (rankOneProjector (hA.eigenvectorBasis k)) α u) := by
  have hsum0 : ∑ i ∈ Finset.univ.erase k,
      (⟪hA.eigenvectorBasis i, u⟫_ℝ * hA.eigenvalues i) • hA.eigenvectorBasis i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [hoff i (Finset.mem_erase.mp hi).1, zero_smul]
  have hv_eq : boostedVec A (rankOneProjector (hA.eigenvectorBasis k)) α u =
      (⟪hA.eigenvectorBasis k, u⟫_ℝ * hA.eigenvalues k * (1 + α)) • hA.eigenvectorBasis k := by
    rw [boostedVec_eigenbasis_decomp hA k α u, hsum0, zero_add]
  have hc_ne : ⟪hA.eigenvectorBasis k, u⟫_ℝ * hA.eigenvalues k * (1 + α) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hck hlam) hα
  refine ⟨?_, ?_⟩
  · rw [hv_eq]
    exact smul_ne_zero hc_ne (hA.eigenvectorBasis.orthonormal.ne_zero k)
  · rw [hv_eq, map_smul, (isEigenpair_eigenvectorBasis hA k).2, smul_comm]

end EigenbasisBoost

/-! ### 3. Residual Objective, Rational Derivative, and Quadratic Criticality -/

section ResidualAndCriticality

/-- Residual norm `Φ(A, λ, v) = ‖A v - λ v‖`. -/
noncomputable def residualPhi {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (lam : ℝ)
    (v : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ‖A.toEuclideanLin v - lam • v‖

/-- Definitional formula for `residualPhi`. -/
theorem residualPhi_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (lam : ℝ)
    (v : EuclideanSpace ℝ (Fin m)) : residualPhi A lam v = ‖A.toEuclideanLin v - lam • v‖ := rfl

/-- `residualPhi` is always nonnegative. -/
theorem residualPhi_nonneg {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (lam : ℝ)
    (v : EuclideanSpace ℝ (Fin m)) : 0 ≤ residualPhi A lam v := norm_nonneg _

/-- Residual norm at `0` vanishes. -/
@[simp, grind =]
theorem residualPhi_zero {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (lam : ℝ) :
    residualPhi A lam 0 = 0 := by simp [residualPhi_def]

/-- `residualPhi A lam v = 0` if and only if `A v = λ v`. -/
theorem residualPhi_eq_zero_iff {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (lam : ℝ)
    (v : EuclideanSpace ℝ (Fin m)) : residualPhi A lam v = 0 ↔ A.toEuclideanLin v = lam • v := by
  rw [residualPhi_def, norm_eq_zero, sub_eq_zero]

/-- Positive homogeneity of `residualPhi` under scalar multiplication. -/
theorem residualPhi_smul {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (lam c : ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    residualPhi A lam (c • v) = |c| * residualPhi A lam v := by
  rw [residualPhi_def, map_smul, smul_comm lam c v, ← smul_sub, norm_smul, Real.norm_eq_abs,
    residualPhi_def]

/-- Every eigenpair has residual norm zero. -/
theorem residualPhi_eq_zero_of_isEigenpair {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {lam : ℝ}
    {v : EuclideanSpace ℝ (Fin m)} (hv : IsEigenpair A lam v) : residualPhi A lam v = 0 :=
  (residualPhi_eq_zero_iff A lam v).mpr hv.2

/-- Squared residual norm `‖A v - λ v‖²`. -/
noncomputable def residualPhiSq {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (lam : ℝ)
    (v : EuclideanSpace ℝ (Fin m)) : ℝ := residualPhi A lam v ^ 2

/-- Definitional formula for `residualPhiSq`. -/
theorem residualPhiSq_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (lam : ℝ)
    (v : EuclideanSpace ℝ (Fin m)) : residualPhiSq A lam v = residualPhi A lam v ^ 2 := rfl

/-- `residualPhiSq` is nonnegative. -/
theorem residualPhiSq_nonneg {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (lam : ℝ)
    (v : EuclideanSpace ℝ (Fin m)) : 0 ≤ residualPhiSq A lam v := sq_nonneg _

/-- `residualPhiSq` vanishes at `0`. -/
@[simp, grind =]
theorem residualPhiSq_zero {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (lam : ℝ) :
    residualPhiSq A lam 0 = 0 := by simp [residualPhiSq_def]

/-- Scaling property for `residualPhiSq`. -/
theorem residualPhiSq_smul {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (lam c : ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    residualPhiSq A lam (c • v) = c ^ 2 * residualPhiSq A lam v := by
  rw [residualPhiSq_def, residualPhi_smul, mul_pow, sq_abs, residualPhiSq_def]

/-- Normalized boosted residual objective `α ↦ Φ(A, λ, normalizeVec (A u + α P A P u))`. -/
noncomputable def boostedNormResidualPhi {m : ℕ} (A P : Matrix (Fin m) (Fin m) ℝ) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (α : ℝ) : ℝ :=
  residualPhi A lam (normalizeVec (boostedVec A P α u))

/-- Definitional formula for `boostedNormResidualPhi`. -/
theorem boostedNormResidualPhi_def {m : ℕ} (A P : Matrix (Fin m) (Fin m) ℝ) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (α : ℝ) :
    boostedNormResidualPhi A P lam u α = residualPhi A lam (normalizeVec (boostedVec A P α u)) :=
  rfl

/-- `boostedNormResidualPhi` is always nonnegative. -/
theorem boostedNormResidualPhi_nonneg {m : ℕ} (A P : Matrix (Fin m) (Fin m) ℝ) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (α : ℝ) : 0 ≤ boostedNormResidualPhi A P lam u α :=
  residualPhi_nonneg _ _ _

/-- Ratio form `‖A v - λ v‖ / ‖v‖` for `boostedNormResidualPhi` (also valid at `v = 0` by
division totalization). -/
theorem boostedNormResidualPhi_eq_div {m : ℕ} (A P : Matrix (Fin m) (Fin m) ℝ) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (α : ℝ) :
    boostedNormResidualPhi A P lam u α =
      residualPhi A lam (boostedVec A P α u) / ‖boostedVec A P α u‖ := by
  rw [boostedNormResidualPhi_def, normalizeVec_def, residualPhi_smul,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_eq_div]

/-- Exact rational expression `‖r_a + α r_b‖² / ‖a + α b‖²` for the squared normalized
residual objective. -/
theorem boostedNormResidualPhi_sq_eq {m : ℕ} (A P : Matrix (Fin m) (Fin m) ℝ) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (α : ℝ) :
    let a := A.toEuclideanLin u
    let b := (aggFilterMatrix A P).toEuclideanLin u
    let ra := A.toEuclideanLin a - lam • a
    let rb := A.toEuclideanLin b - lam • b
    boostedNormResidualPhi A P lam u α ^ 2 = ‖ra + α • rb‖ ^ 2 / ‖a + α • b‖ ^ 2 := by
  dsimp only
  rw [boostedNormResidualPhi_eq_div, div_pow, residualPhi_def, boostedVec_def]
  have hvec : A.toEuclideanLin (A.toEuclideanLin u + α • (aggFilterMatrix A P).toEuclideanLin u) -
      lam • (A.toEuclideanLin u + α • (aggFilterMatrix A P).toEuclideanLin u) =
      (A.toEuclideanLin (A.toEuclideanLin u) - lam • A.toEuclideanLin u) +
        α • (A.toEuclideanLin ((aggFilterMatrix A P).toEuclideanLin u) -
          lam • (aggFilterMatrix A P).toEuclideanLin u) := by
    rw [map_add, map_smul]
    module
  rw [hvec]

/-- Quadratic term coefficient `‖r_b‖² ⟪a, b⟫ - ⟪r_a, r_b⟫ ‖b‖²` of the criticality equation. -/
noncomputable def quadCritCoeff2 {m : ℕ} (a b ra rb : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ‖rb‖ ^ 2 * ⟪a, b⟫_ℝ - ⟪ra, rb⟫_ℝ * ‖b‖ ^ 2

/-- Definitional formula for `quadCritCoeff2`. -/
theorem quadCritCoeff2_def {m : ℕ} (a b ra rb : EuclideanSpace ℝ (Fin m)) :
    quadCritCoeff2 a b ra rb = ‖rb‖ ^ 2 * ⟪a, b⟫_ℝ - ⟪ra, rb⟫_ℝ * ‖b‖ ^ 2 := rfl

/-- Linear term coefficient `‖r_b‖² ‖a‖² - ‖r_a‖² ‖b‖²` of the criticality equation. -/
noncomputable def quadCritCoeff1 {m : ℕ} (a b ra rb : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ‖rb‖ ^ 2 * ‖a‖ ^ 2 - ‖ra‖ ^ 2 * ‖b‖ ^ 2

/-- Definitional formula for `quadCritCoeff1`. -/
theorem quadCritCoeff1_def {m : ℕ} (a b ra rb : EuclideanSpace ℝ (Fin m)) :
    quadCritCoeff1 a b ra rb = ‖rb‖ ^ 2 * ‖a‖ ^ 2 - ‖ra‖ ^ 2 * ‖b‖ ^ 2 := rfl

/-- Constant term coefficient `⟪r_a, r_b⟫ ‖a‖² - ‖r_a‖² ⟪a, b⟫` of the criticality equation. -/
noncomputable def quadCritCoeff0 {m : ℕ} (a b ra rb : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ⟪ra, rb⟫_ℝ * ‖a‖ ^ 2 - ‖ra‖ ^ 2 * ⟪a, b⟫_ℝ

/-- Definitional formula for `quadCritCoeff0`. -/
theorem quadCritCoeff0_def {m : ℕ} (a b ra rb : EuclideanSpace ℝ (Fin m)) :
    quadCritCoeff0 a b ra rb = ⟪ra, rb⟫_ℝ * ‖a‖ ^ 2 - ‖ra‖ ^ 2 * ⟪a, b⟫_ℝ := rfl

/-- Quadratic criticality polynomial whose vanishing is equivalent to `d(Φ²)/dα = 0` on the
nonvanishing locus `a + α b ≠ 0`. -/
noncomputable def quadCritPoly {m : ℕ} (a b ra rb : EuclideanSpace ℝ (Fin m)) (α : ℝ) : ℝ :=
  quadCritCoeff2 a b ra rb * α ^ 2 + quadCritCoeff1 a b ra rb * α + quadCritCoeff0 a b ra rb

/-- Definitional formula for `quadCritPoly`. -/
theorem quadCritPoly_def {m : ℕ} (a b ra rb : EuclideanSpace ℝ (Fin m)) (α : ℝ) :
    quadCritPoly a b ra rb α =
      quadCritCoeff2 a b ra rb * α ^ 2 + quadCritCoeff1 a b ra rb * α + quadCritCoeff0 a b ra rb :=
  rfl

/-- Exact derivative of the squared normalized residual objective `α ↦ Φ(α)²` on the open locus
where `boostedVec A P α₀ u ≠ 0`. -/
theorem hasDerivAt_residualPhiSq_boosted {m : ℕ} (A P : Matrix (Fin m) (Fin m) ℝ) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) {α₀ : ℝ} (hα : boostedVec A P α₀ u ≠ 0) :
    let a := A.toEuclideanLin u
    let b := (aggFilterMatrix A P).toEuclideanLin u
    let ra := A.toEuclideanLin a - lam • a
    let rb := A.toEuclideanLin b - lam • b
    HasDerivAt (fun α : ℝ ↦ residualPhi A lam (normalizeVec (boostedVec A P α u)) ^ 2)
      (2 * quadCritPoly a b ra rb α₀ / (‖a + α₀ • b‖ ^ 2) ^ 2) α₀ := by
  dsimp only
  set a := A.toEuclideanLin u
  set b := (aggFilterMatrix A P).toEuclideanLin u
  set ra := A.toEuclideanLin a - lam • a
  set rb := A.toEuclideanLin b - lam • b
  have hfun : (fun α : ℝ ↦ residualPhi A lam (normalizeVec (boostedVec A P α u)) ^ 2) =
      fun α : ℝ ↦
        (‖ra‖ ^ 2 + 2 * α * ⟪ra, rb⟫_ℝ + α ^ 2 * ‖rb‖ ^ 2) /
          (‖a‖ ^ 2 + 2 * α * ⟪a, b⟫_ℝ + α ^ 2 * ‖b‖ ^ 2) := by
    ext α
    rw [← boostedNormResidualPhi_def, boostedNormResidualPhi_sq_eq, norm_add_smul_sq,
      norm_add_smul_sq]
  have hD_eq : ‖a‖ ^ 2 + 2 * α₀ * ⟪a, b⟫_ℝ + α₀ ^ 2 * ‖b‖ ^ 2 = ‖a + α₀ • b‖ ^ 2 :=
    (norm_add_smul_sq a b α₀).symm
  have hD_ne : ‖a‖ ^ 2 + 2 * α₀ * ⟪a, b⟫_ℝ + α₀ ^ 2 * ‖b‖ ^ 2 ≠ 0 := by
    rw [hD_eq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hα)
  have hN := hasDerivAt_quad_norm_sq (‖ra‖ ^ 2) ⟪ra, rb⟫_ℝ (‖rb‖ ^ 2) α₀
  have hD := hasDerivAt_quad_norm_sq (‖a‖ ^ 2) ⟪a, b⟫_ℝ (‖b‖ ^ 2) α₀
  have hdiv := hN.div hD hD_ne
  rw [hfun]
  refine hdiv.congr_deriv ?_
  rw [quadCritPoly_def, quadCritCoeff2_def, quadCritCoeff1_def, quadCritCoeff0_def]
  congr 1
  · ring
  · rw [hD_eq]

/-- Closed formula for `deriv` of `α ↦ Φ(α)²` when `boostedVec A P α₀ u ≠ 0`. -/
theorem deriv_residualPhiSq_boosted_eq {m : ℕ} (A P : Matrix (Fin m) (Fin m) ℝ) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) {α₀ : ℝ} (hα : boostedVec A P α₀ u ≠ 0) :
    let a := A.toEuclideanLin u
    let b := (aggFilterMatrix A P).toEuclideanLin u
    let ra := A.toEuclideanLin a - lam • a
    let rb := A.toEuclideanLin b - lam • b
    deriv (fun α : ℝ ↦ residualPhi A lam (normalizeVec (boostedVec A P α u)) ^ 2) α₀ =
      2 * quadCritPoly a b ra rb α₀ / (‖a + α₀ • b‖ ^ 2) ^ 2 :=
  (hasDerivAt_residualPhiSq_boosted A P lam u hα).deriv

/-- Criticality equivalence: at any `α₀` with `boostedVec A P α₀ u ≠ 0`, `d(Φ²)/dα(α₀) = 0`
if and only if `α₀` is a root of `quadCritPoly`. -/
theorem deriv_residualPhiSq_boosted_eq_zero_iff {m : ℕ} (A P : Matrix (Fin m) (Fin m) ℝ)
    (lam : ℝ) (u : EuclideanSpace ℝ (Fin m)) {α₀ : ℝ} (hα : boostedVec A P α₀ u ≠ 0) :
    let a := A.toEuclideanLin u
    let b := (aggFilterMatrix A P).toEuclideanLin u
    let ra := A.toEuclideanLin a - lam • a
    let rb := A.toEuclideanLin b - lam • b
    deriv (fun α : ℝ ↦ residualPhi A lam (normalizeVec (boostedVec A P α u)) ^ 2) α₀ = 0 ↔
      quadCritPoly a b ra rb α₀ = 0 := by
  dsimp only
  rw [deriv_residualPhiSq_boosted_eq A P lam u hα]
  have hden_ne : (‖A.toEuclideanLin u + α₀ • (aggFilterMatrix A P).toEuclideanLin u‖ ^ 2) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (pow_ne_zero 2 (norm_ne_zero_iff.mpr hα))
  simp [div_eq_zero_iff, hden_ne]

/-- Exact derivative of the unsquared normalized residual `α ↦ Φ(α)` whenever both
`boostedVec A P α₀ u ≠ 0` and `Φ(α₀) ≠ 0`. -/
theorem hasDerivAt_residualPhi_boosted {m : ℕ} (A P : Matrix (Fin m) (Fin m) ℝ) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) {α₀ : ℝ} (hα : boostedVec A P α₀ u ≠ 0)
    (hphi : residualPhi A lam (normalizeVec (boostedVec A P α₀ u)) ≠ 0) :
    let a := A.toEuclideanLin u
    let b := (aggFilterMatrix A P).toEuclideanLin u
    let ra := A.toEuclideanLin a - lam • a
    let rb := A.toEuclideanLin b - lam • b
    let phi0 := residualPhi A lam (normalizeVec (boostedVec A P α₀ u))
    HasDerivAt (fun α : ℝ ↦ residualPhi A lam (normalizeVec (boostedVec A P α u)))
      (quadCritPoly a b ra rb α₀ / (phi0 * (‖a + α₀ • b‖ ^ 2) ^ 2)) α₀ := by
  dsimp only
  set a := A.toEuclideanLin u
  set b := (aggFilterMatrix A P).toEuclideanLin u
  set ra := A.toEuclideanLin a - lam • a
  set rb := A.toEuclideanLin b - lam • b
  set phi0 := residualPhi A lam (normalizeVec (boostedVec A P α₀ u))
  have hsqrt_eq : (fun α : ℝ ↦ residualPhi A lam (normalizeVec (boostedVec A P α u))) =
      fun α : ℝ ↦ Real.sqrt (residualPhi A lam (normalizeVec (boostedVec A P α u)) ^ 2) := by
    ext α
    exact (Real.sqrt_sq (residualPhi_nonneg _ _ _)).symm
  have hsq_ne : residualPhi A lam (normalizeVec (boostedVec A P α₀ u)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 hphi
  have hderiv_sqrt := (hasDerivAt_residualPhiSq_boosted A P lam u hα).sqrt hsq_ne
  rw [hsqrt_eq]
  refine hderiv_sqrt.congr_deriv ?_
  rw [Real.sqrt_sq (residualPhi_nonneg _ _ _)]
  dsimp only [a, b, ra, rb, phi0]
  have hden_ne : (‖A.toEuclideanLin u + α₀ • (aggFilterMatrix A P).toEuclideanLin u‖ ^ 2) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (pow_ne_zero 2 (norm_ne_zero_iff.mpr hα))
  field_simp [hphi, hden_ne]

/-- Necessary quadratic criticality condition at any local minimizer of the normalized residual
objective `Φ` on the nonvanishing locus (even when `Φ(α₀) = 0`). -/
theorem quadCritPoly_eq_zero_of_isLocalMin_residualPhi {m : ℕ} (A P : Matrix (Fin m) (Fin m) ℝ)
    (lam : ℝ) (u : EuclideanSpace ℝ (Fin m)) {α₀ : ℝ}
    (hmin : IsLocalMin (fun α : ℝ ↦ residualPhi A lam (normalizeVec (boostedVec A P α u))) α₀)
    (hα : boostedVec A P α₀ u ≠ 0) :
    let a := A.toEuclideanLin u
    let b := (aggFilterMatrix A P).toEuclideanLin u
    let ra := A.toEuclideanLin a - lam • a
    let rb := A.toEuclideanLin b - lam • b
    quadCritPoly a b ra rb α₀ = 0 := by
  dsimp only
  have hmin_sq :
      IsLocalMin (fun α : ℝ ↦ residualPhi A lam (normalizeVec (boostedVec A P α u)) ^ 2) α₀ := by
    filter_upwards [hmin] with α hle
    exact (sq_le_sq₀ (residualPhi_nonneg _ _ _) (residualPhi_nonneg _ _ _)).mpr hle
  exact (deriv_residualPhiSq_boosted_eq_zero_iff A P lam u hα).mp hmin_sq.deriv_eq_zero

/-- Necessary quadratic criticality condition at any global minimizer of the normalized residual
objective `Φ` on `ℝ` with `boostedVec A P α₀ u ≠ 0`. -/
theorem quadCritPoly_eq_zero_of_isMin_residualPhi {m : ℕ} (A P : Matrix (Fin m) (Fin m) ℝ)
    (lam : ℝ) (u : EuclideanSpace ℝ (Fin m)) {α₀ : ℝ}
    (hmin : ∀ α : ℝ,
      residualPhi A lam (normalizeVec (boostedVec A P α₀ u)) ≤
        residualPhi A lam (normalizeVec (boostedVec A P α u)))
    (hα : boostedVec A P α₀ u ≠ 0) :
    let a := A.toEuclideanLin u
    let b := (aggFilterMatrix A P).toEuclideanLin u
    let ra := A.toEuclideanLin a - lam • a
    let rb := A.toEuclideanLin b - lam • b
    quadCritPoly a b ra rb α₀ = 0 :=
  quadCritPoly_eq_zero_of_isLocalMin_residualPhi A P lam u (Filter.Eventually.of_forall hmin) hα

/-- Exact closed-form global minimizer `-⟪r_a, r_b⟫ / ‖r_b‖²` of the unnormalized linear residual
`α ↦ ‖A(A u + α F u) - λ(A u + α F u)‖` (totalized to `0` when `r_b = 0`). -/
noncomputable def unnormResidualAlphaOpt {m : ℕ} (A P : Matrix (Fin m) (Fin m) ℝ) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  let a := A.toEuclideanLin u
  let b := (aggFilterMatrix A P).toEuclideanLin u
  (-⟪A.toEuclideanLin a - lam • a, A.toEuclideanLin b - lam • b⟫_ℝ) /
    ‖A.toEuclideanLin b - lam • b‖ ^ 2

/-- Definitional formula for `unnormResidualAlphaOpt`. -/
theorem unnormResidualAlphaOpt_def {m : ℕ} (A P : Matrix (Fin m) (Fin m) ℝ) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    unnormResidualAlphaOpt A P lam u =
      (-⟪A.toEuclideanLin (A.toEuclideanLin u) - lam • A.toEuclideanLin u,
          A.toEuclideanLin ((aggFilterMatrix A P).toEuclideanLin u) -
            lam • (aggFilterMatrix A P).toEuclideanLin u⟫_ℝ) /
        ‖A.toEuclideanLin ((aggFilterMatrix A P).toEuclideanLin u) -
          lam • (aggFilterMatrix A P).toEuclideanLin u‖ ^ 2 := rfl

/-- Exact completing-the-square identity for the unnormalized squared residual around
`unnormResidualAlphaOpt` when `r_b ≠ 0`. -/
theorem unnormResidual_sq_sub_min {m : ℕ} (A P : Matrix (Fin m) (Fin m) ℝ) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (α : ℝ)
    (hrb : A.toEuclideanLin ((aggFilterMatrix A P).toEuclideanLin u) -
        lam • (aggFilterMatrix A P).toEuclideanLin u ≠ 0) :
    let b := (aggFilterMatrix A P).toEuclideanLin u
    let rb := A.toEuclideanLin b - lam • b
    residualPhi A lam (boostedVec A P α u) ^ 2 -
        residualPhi A lam (boostedVec A P (unnormResidualAlphaOpt A P lam u) u) ^ 2 =
      ‖rb‖ ^ 2 * (α - unnormResidualAlphaOpt A P lam u) ^ 2 := by
  dsimp only
  set a := A.toEuclideanLin u
  set b := (aggFilterMatrix A P).toEuclideanLin u
  set ra := A.toEuclideanLin a - lam • a
  set rb := A.toEuclideanLin b - lam • b
  set α_opt := unnormResidualAlphaOpt A P lam u
  have hlin (t : ℝ) : residualPhi A lam (boostedVec A P t u) ^ 2 = ‖ra + t • rb‖ ^ 2 := by
    rw [residualPhi_def, boostedVec_def]
    congr 2
    rw [map_add, map_smul]
    module
  rw [hlin α, hlin α_opt, norm_add_smul_sq, norm_add_smul_sq]
  have hrb_sq_ne : ‖rb‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hrb)
  have hα_def : α_opt = (-⟪ra, rb⟫_ℝ) / ‖rb‖ ^ 2 := by
    rw [show α_opt = unnormResidualAlphaOpt A P lam u from rfl, unnormResidualAlphaOpt_def]
  rw [hα_def]
  field_simp [hrb_sq_ne]
  ring

/-- Global optimality of `unnormResidualAlphaOpt` for the unnormalized residual
`α ↦ residualPhi A lam (boostedVec A P α u)`. -/
theorem unnormResidual_min {m : ℕ} (A P : Matrix (Fin m) (Fin m) ℝ) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (α : ℝ) :
    residualPhi A lam (boostedVec A P (unnormResidualAlphaOpt A P lam u) u) ≤
      residualPhi A lam (boostedVec A P α u) := by
  set b := (aggFilterMatrix A P).toEuclideanLin u
  set rb := A.toEuclideanLin b - lam • b
  by_cases hrb : rb = 0
  · have hconst (t : ℝ) :
        residualPhi A lam (boostedVec A P t u) =
          ‖A.toEuclideanLin (A.toEuclideanLin u) - lam • A.toEuclideanLin u‖ := by
      rw [residualPhi_def, boostedVec_def]
      congr 1
      have hrb' : A.toEuclideanLin b - lam • b = 0 := hrb
      have hlin : A.toEuclideanLin (A.toEuclideanLin u + t • b) -
          lam • (A.toEuclideanLin u + t • b) =
          (A.toEuclideanLin (A.toEuclideanLin u) - lam • A.toEuclideanLin u) +
            t • (A.toEuclideanLin b - lam • b) := by
        rw [map_add, map_smul]
        module
      rw [hlin, hrb', smul_zero, add_zero]
    rw [hconst, hconst]
  · refine (sq_le_sq₀ (residualPhi_nonneg _ _ _) (residualPhi_nonneg _ _ _)).1 ?_
    have hdiff := unnormResidual_sq_sub_min A P lam u α hrb
    have hnn : 0 ≤ ‖rb‖ ^ 2 * (α - unnormResidualAlphaOpt A P lam u) ^ 2 := by positivity
    linarith

end ResidualAndCriticality

/-! ### 4. Compiled Eq. (13) (TeX Label `12`) Analysis and Counterexample -/

section Eq12AnalysisAndWitnesses

/-- Numerator of the closed-form step parameter formula in compiled Eq. (13) (TeX equation label
`12`): `⟪A² u, A F u⟫ - 2 λ ⟪A² u, F u⟫ + λ² ⟪A u, F u⟫`, where `F = aggFilterMatrix A P`. -/
noncomputable def paperEq12Num {m : ℕ} (A P : Matrix (Fin m) (Fin m) ℝ) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  let a := A.toEuclideanLin u
  let b := (aggFilterMatrix A P).toEuclideanLin u
  ⟪A.toEuclideanLin a, A.toEuclideanLin b⟫_ℝ - 2 * lam * ⟪A.toEuclideanLin a, b⟫_ℝ +
    lam ^ 2 * ⟪a, b⟫_ℝ

/-- Definitional formula for `paperEq12Num`. -/
theorem paperEq12Num_def {m : ℕ} (A P : Matrix (Fin m) (Fin m) ℝ) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    paperEq12Num A P lam u =
      ⟪A.toEuclideanLin (A.toEuclideanLin u),
          A.toEuclideanLin ((aggFilterMatrix A P).toEuclideanLin u)⟫_ℝ -
        2 * lam *
          ⟪A.toEuclideanLin (A.toEuclideanLin u), (aggFilterMatrix A P).toEuclideanLin u⟫_ℝ +
        lam ^ 2 * ⟪A.toEuclideanLin u, (aggFilterMatrix A P).toEuclideanLin u⟫_ℝ := rfl

/-- Denominator of the closed-form step parameter formula in compiled Eq. (13) (TeX equation label
`12`): `⟪A u, A F u⟫ - 2 λ ⟪A u, F u⟫ + λ² ‖F u‖²`, where `F = aggFilterMatrix A P`. -/
noncomputable def paperEq12Den {m : ℕ} (A P : Matrix (Fin m) (Fin m) ℝ) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  let a := A.toEuclideanLin u
  let b := (aggFilterMatrix A P).toEuclideanLin u
  ⟪a, A.toEuclideanLin b⟫_ℝ - 2 * lam * ⟪a, b⟫_ℝ + lam ^ 2 * ‖b‖ ^ 2

/-- Definitional formula for `paperEq12Den`. -/
theorem paperEq12Den_def {m : ℕ} (A P : Matrix (Fin m) (Fin m) ℝ) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    paperEq12Den A P lam u =
      ⟪A.toEuclideanLin u, A.toEuclideanLin ((aggFilterMatrix A P).toEuclideanLin u)⟫_ℝ -
        2 * lam * ⟪A.toEuclideanLin u, (aggFilterMatrix A P).toEuclideanLin u⟫_ℝ +
        lam ^ 2 * ‖(aggFilterMatrix A P).toEuclideanLin u‖ ^ 2 := rfl

/-- Closed-form step parameter `- paperEq12Num / paperEq12Den` from compiled Eq. (13) (TeX
equation label `12`). -/
noncomputable def paperEq12Alpha {m : ℕ} (A P : Matrix (Fin m) (Fin m) ℝ) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (-paperEq12Num A P lam u) / paperEq12Den A P lam u

/-- Definitional formula for `paperEq12Alpha`. -/
theorem paperEq12Alpha_def {m : ℕ} (A P : Matrix (Fin m) (Fin m) ℝ) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    paperEq12Alpha A P lam u = (-paperEq12Num A P lam u) / paperEq12Den A P lam u := rfl

/-- When `A` is real symmetric, `paperEq12Num` agrees with `⟪r_a, r_b⟫`. -/
theorem paperEq12Num_eq_inner_residual {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (P : Matrix (Fin m) (Fin m) ℝ) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    let a := A.toEuclideanLin u
    let b := (aggFilterMatrix A P).toEuclideanLin u
    paperEq12Num A P lam u = ⟪A.toEuclideanLin a - lam • a, A.toEuclideanLin b - lam • b⟫_ℝ := by
  dsimp only
  set a := A.toEuclideanLin u
  set b := (aggFilterMatrix A P).toEuclideanLin u
  have hsymm : ⟪a, A.toEuclideanLin b⟫_ℝ = ⟪A.toEuclideanLin a, b⟫_ℝ :=
    ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hA) a b).symm
  simp only [paperEq12Num_def, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    conj_trivial, hsymm]
  ring

/-- Structural discrepancy in the denominator: `paperEq12Den - ‖r_b‖² = ⟪a - A b, A b - 2 (λ b)⟫`.
-/
theorem paperEq12Den_sub_norm_sq_residual {m : ℕ} (A P : Matrix (Fin m) (Fin m) ℝ) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    let a := A.toEuclideanLin u
    let b := (aggFilterMatrix A P).toEuclideanLin u
    paperEq12Den A P lam u - ‖A.toEuclideanLin b - lam • b‖ ^ 2 =
      ⟪a - A.toEuclideanLin b, A.toEuclideanLin b - (2 : ℕ) • (lam • b)⟫_ℝ := by
  dsimp only
  set a := A.toEuclideanLin u
  set b := (aggFilterMatrix A P).toEuclideanLin u
  simp only [paperEq12Den_def, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, inner_sub_left, inner_sub_right, two_nsmul, inner_add_right,
    real_inner_self_eq_norm_sq, real_inner_comm b (A.toEuclideanLin b)]
  ring

/-- Genuine-domain counterexample refuting optimality and criticality of `paperEq12Alpha`
(compiled Eq. (13), TeX equation label `12`): on the centered `2 × 4` data matrix
`X = !![3, 1, -2, -2; 1, -1, 0, 0]` with cluster partition `K = ![{0, 1}, {2, 3}]`,
positive-definite covariance `A = covMatrix X`, aggregated covariance `A₀ = aggCovMatrix X K`,
top unit eigenvector `q = (1, 0)` of `A₀` with top eigenvalue `8`, unit iterate
`u = (4 / 5, 3 / 5)`, and Rayleigh quotient `λ = 354 / 25`, the closed-form parameter
`α = -7387 / 82088` satisfies neither criticality for `Φ²` in compiled Eq. (12) nor minimality
for the normalized or unnormalized residual. -/
theorem erratum_eq12_not_minimizer :
    let X : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![3, 1, -2, -2], ![1, -1, 0, 0]]
    let K : Fin 2 → Finset (Fin 4) := ![{0, 1}, {2, 3}]
    let A := covMatrix X
    let A₀ := aggCovMatrix X K
    let q : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let P := rankOneProjector q
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(4 / 5 : ℝ), 3 / 5]
    let lam := rayleighApprox A u
    let α12 := paperEq12Alpha A P lam u
    IsCenteredData X ∧
      ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ K ∧
      A.PosDef ∧
      IsEigenpair A₀ 8 q ∧
      ‖q‖ = 1 ∧
      8 = (isHermitian_aggCovMatrix X K).eigenvalues₀ 0 ∧
      ‖u‖ = 1 ∧
      lam = 354 / 25 ∧
      0 < paperEq12Den A P lam u ∧
      α12 = -7387 / 82088 ∧
      boostedVec A P α12 u ≠ 0 ∧
      boostedVec A P 0 u ≠ 0 ∧
      boostedVec A P 1 u ≠ 0 ∧
      boostedVec A P (-1) u ≠ 0 ∧
      residualPhi A lam (normalizeVec (boostedVec A P 1 u)) <
        residualPhi A lam (normalizeVec (boostedVec A P α12 u)) ∧
      residualPhi A lam (normalizeVec (boostedVec A P 0 u)) <
        residualPhi A lam (normalizeVec (boostedVec A P α12 u)) ∧
      deriv (fun α : ℝ ↦ residualPhi A lam (normalizeVec (boostedVec A P α u)) ^ 2) α12 ≠ 0 ∧
      residualPhi A lam (boostedVec A P (-1) u) <
        residualPhi A lam (boostedVec A P α12 u) := by
  dsimp only
  set X : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![3, 1, -2, -2], ![1, -1, 0, 0]]
  set K : Fin 2 → Finset (Fin 4) := ![{0, 1}, {2, 3}]
  set A := covMatrix X
  set A₀ := aggCovMatrix X K
  set q : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  set P := rankOneProjector q
  set u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(4 / 5 : ℝ), 3 / 5]
  set lam := rayleighApprox A u
  set α12 := paperEq12Alpha A P lam u
  have hcent : IsCenteredData X := by
    intro i; fin_cases i <;> simp [X, Fin.sum_univ_four]; norm_num
  have hpart : ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ K := by
    rw [ProbabilityTheory.isClusterPartition_iff]
    refine ⟨by ext j; fin_cases j <;> simp [K, Fin.exists_fin_two], fun a _ b _ hab ↦ ?_⟩
    dsimp only [Function.onFun, K]
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide
  have hA_eq : A = Matrix.of ![![(18 : ℝ), 2], ![2, 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, covMatrix_apply, X, Fin.sum_univ_four] <;> norm_num
  have hA_posdef : A.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_covMatrix X, fun x hx ↦ ?_⟩
    have hquad : star x ⬝ᵥ (A *ᵥ x) = 16 * x 0 ^ 2 + 2 * (x 0 + x 1) ^ 2 := by
      rw [hA_eq]
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [hquad]
    have hx_ne : x 0 ≠ 0 ∨ x 0 + x 1 ≠ 0 := by
      by_contra h0
      push Not at h0
      apply hx; ext i; fin_cases i
      · exact h0.1
      · have hx1 : x 1 = 0 := by linarith [h0.1, h0.2]
        exact hx1
    rcases hx_ne with h0 | h01
    · have : 0 < 16 * x 0 ^ 2 := by positivity
      linarith [sq_nonneg (x 0 + x 1)]
    · have : 0 < 2 * (x 0 + x 1) ^ 2 := by positivity
      linarith [sq_nonneg (x 0)]
  have hA0_eq : A₀ = Matrix.diagonal ![(8 : ℝ), 0] := by
    have hX0 : aggDataMatrix X K = Matrix.of ![![(2 : ℝ), -2], ![0, 0]] := by
      ext i k; fin_cases i <;> fin_cases k <;>
        simp [aggDataMatrix_apply, X, K] <;> norm_num
    rw [show A₀ = aggDataMatrix X K * (aggDataMatrix X K)ᵀ from rfl, hX0]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hq_norm : ‖q‖ = 1 := by simp [q]
  have hq_ne : q ≠ 0 := by simp [q]
  have hA0q : A₀.toEuclideanLin q = (8 : ℝ) • q := by
    ext i; fin_cases i <;> simp [hA0_eq, q, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have heigpair : IsEigenpair A₀ 8 q := ⟨hq_ne, hA0q⟩
  have heig8 : 8 = (isHermitian_aggCovMatrix X K).eigenvalues₀ 0 := by
    have hA0_herm := isHermitian_aggCovMatrix X K
    have hlo : 8 ≤ hA0_herm.eigenvalues₀ 0 := by
      have hrb := rayleigh_covMatrix_le_eigenvalues₀_zero (aggDataMatrix X K) q hA0_herm
      change ⟪q, A₀.toEuclideanLin q⟫_ℝ ≤ hA0_herm.eigenvalues₀ 0 * ‖q‖ ^ 2 at hrb
      rw [hA0q, inner_smul_right, real_inner_self_eq_norm_sq, hq_norm, one_pow, mul_one,
        mul_one] at hrb
      exact hrb
    have hhi : hA0_herm.eigenvalues₀ 0 ≤ A₀.trace :=
      principal_eigenvalue_covMatrix_le_trace (aggDataMatrix X K) hA0_herm
    have htr : A₀.trace = 8 := by rw [hA0_eq, Matrix.trace_diagonal, Fin.sum_univ_two]; norm_num
    linarith
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [u]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg u) zero_le_one).1 hsq
  have ha_eq : A.toEuclideanLin u = WithLp.toLp 2 ![(78 / 5 : ℝ), 14 / 5] := by
    ext i; fin_cases i <;> simp [hA_eq, u, Matrix.toEuclideanLin, Matrix.toLpLin_apply] <;> norm_num
  have hlam_eq : lam = 354 / 25 := by
    rw [show lam = rayleighApprox A u from rfl, rayleighApprox_def, hu_norm, one_pow, div_one,
      ha_eq, inner_eq_dotProduct_agg, dotProduct, Fin.sum_univ_two]
    simp [u]; norm_num
  have hP_eq : P = Matrix.diagonal ![(1 : ℝ), 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, rankOneProjector_apply, q]
  have hb_eq : (aggFilterMatrix A P).toEuclideanLin u = WithLp.toLp 2 ![(72 / 5 : ℝ), 0] := by
    have hF_eq : aggFilterMatrix A P = Matrix.diagonal ![(18 : ℝ), 0] := by
      rw [aggFilterMatrix_def, hP_eq, hA_eq]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
    ext i; fin_cases i <;>
      simp [hF_eq, u, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]; norm_num
  have hA2u_eq : A.toEuclideanLin (A.toEuclideanLin u) =
      WithLp.toLp 2 ![(1432 / 5 : ℝ), 184 / 5] := by
    rw [ha_eq]; ext i; fin_cases i <;>
      simp [hA_eq, Matrix.toEuclideanLin, Matrix.toLpLin_apply] <;> norm_num
  have hAFu_eq : A.toEuclideanLin ((aggFilterMatrix A P).toEuclideanLin u) =
      WithLp.toLp 2 ![(1296 / 5 : ℝ), 144 / 5] := by
    rw [hb_eq]; ext i; fin_cases i <;>
      simp [hA_eq, Matrix.toEuclideanLin, Matrix.toLpLin_apply] <;> norm_num
  have hra_eq : A.toEuclideanLin (A.toEuclideanLin u) - lam • A.toEuclideanLin u =
      WithLp.toLp 2 ![(8188 / 125 : ℝ), -356 / 125] := by
    rw [hA2u_eq, ha_eq, hlam_eq]; ext i; fin_cases i <;> simp <;> norm_num
  have hrb_eq : A.toEuclideanLin ((aggFilterMatrix A P).toEuclideanLin u) -
        lam • (aggFilterMatrix A P).toEuclideanLin u =
      WithLp.toLp 2 ![(6912 / 125 : ℝ), 144 / 5] := by
    rw [hAFu_eq, hb_eq, hlam_eq]; ext i; fin_cases i <;> simp; norm_num
  have hnum_eq : paperEq12Num A P lam u = 55313856 / 15625 := by
    rw [paperEq12Num_def, hA2u_eq, hAFu_eq, ha_eq, hb_eq, hlam_eq]
    simp only [inner_eq_dotProduct_agg, dotProduct, Fin.sum_univ_two]; norm_num
  have hden_eq : paperEq12Den A P lam u = 614674944 / 15625 := by
    rw [paperEq12Den_def, hAFu_eq, ha_eq, hb_eq, hlam_eq, EuclideanSpace.norm_sq_eq]
    simp only [inner_eq_dotProduct_agg, dotProduct, Fin.sum_univ_two]; norm_num
  have hden_pos : 0 < paperEq12Den A P lam u := by rw [hden_eq]; norm_num
  have hα12_eq : α12 = -7387 / 82088 := by
    rw [show α12 = paperEq12Alpha A P lam u from rfl, paperEq12Alpha_def, hnum_eq, hden_eq]
    norm_num
  have hboost_ne (t : ℝ) : boostedVec A P t u ≠ 0 := by
    have hsq_pos : 0 < ‖boostedVec A P t u‖ ^ 2 := by
      rw [boostedVec_def, ha_eq, hb_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd, PiLp.add_apply,
        Matrix.cons_val_zero, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero, norm_div]
      positivity
    intro h0
    simp [h0] at hsq_pos
  have hphi_sq (t : ℝ) :
      residualPhi A lam (normalizeVec (boostedVec A P t u)) ^ 2 =
        ((8188 / 125 + t * (6912 / 125)) ^ 2 + (-356 / 125 + t * (144 / 5)) ^ 2) /
          ((78 / 5 + t * (72 / 5)) ^ 2 + (14 / 5) ^ 2) := by
    rw [← boostedNormResidualPhi_def, boostedNormResidualPhi_sq_eq, hra_eq, hrb_eq, ha_eq, hb_eq,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs,
      sq_abs]
    ring
  have hphi_unnorm_sq (t : ℝ) :
      residualPhi A lam (boostedVec A P t u) ^ 2 =
        (8188 / 125 + t * (6912 / 125)) ^ 2 + (-356 / 125 + t * (144 / 5)) ^ 2 := by
    rw [residualPhi_def, boostedVec_def]
    have hdiff :
        A.toEuclideanLin (A.toEuclideanLin u + t • (aggFilterMatrix A P).toEuclideanLin u) -
            lam • (A.toEuclideanLin u + t • (aggFilterMatrix A P).toEuclideanLin u) =
          (A.toEuclideanLin (A.toEuclideanLin u) - lam • A.toEuclideanLin u) +
            t • (A.toEuclideanLin ((aggFilterMatrix A P).toEuclideanLin u) -
              lam • (aggFilterMatrix A P).toEuclideanLin u) := by
      rw [map_add, map_smul]; module
    rw [hdiff, hra_eq, hrb_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs,
      sq_abs]
  have hlt1 : residualPhi A lam (normalizeVec (boostedVec A P 1 u)) <
      residualPhi A lam (normalizeVec (boostedVec A P α12 u)) := by
    refine (sq_lt_sq₀ (residualPhi_nonneg _ _ _) (residualPhi_nonneg _ _ _)).1 ?_
    rw [hphi_sq 1, hphi_sq α12, hα12_eq]; norm_num
  have hlt0 : residualPhi A lam (normalizeVec (boostedVec A P 0 u)) <
      residualPhi A lam (normalizeVec (boostedVec A P α12 u)) := by
    refine (sq_lt_sq₀ (residualPhi_nonneg _ _ _) (residualPhi_nonneg _ _ _)).1 ?_
    rw [hphi_sq 0, hphi_sq α12, hα12_eq]; norm_num
  have hderiv_ne :
      deriv (fun α : ℝ ↦ residualPhi A lam (normalizeVec (boostedVec A P α u)) ^ 2) α12 ≠ 0 := by
    refine mt (deriv_residualPhiSq_boosted_eq_zero_iff A P lam u (hboost_ne α12)).mp ?_
    rw [quadCritPoly_def, quadCritCoeff2_def, quadCritCoeff1_def, quadCritCoeff0_def,
      hra_eq, hrb_eq, ha_eq, hb_eq, hα12_eq]
    simp only [EuclideanSpace.norm_sq_eq, inner_eq_dotProduct_agg, dotProduct, Fin.sum_univ_two,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, sq_abs]
    norm_num
  have hlt_unnorm : residualPhi A lam (boostedVec A P (-1) u) <
      residualPhi A lam (boostedVec A P α12 u) := by
    refine (sq_lt_sq₀ (residualPhi_nonneg _ _ _) (residualPhi_nonneg _ _ _)).1 ?_
    rw [hphi_unnorm_sq (-1), hphi_unnorm_sq α12, hα12_eq]; norm_num
  exact ⟨hcent, hpart, hA_posdef, heigpair, hq_norm, heig8, hu_norm, hlam_eq, hden_pos,
    hα12_eq, hboost_ne α12, hboost_ne 0, hboost_ne 1, hboost_ne (-1), hlt1, hlt0, hderiv_ne,
    hlt_unnorm⟩

/-- Diagonal commuting witness demonstrating `boostedVec` eigencomponent amplification, exact
orthonormality of `aggSubspaceStep`, and strict angle decrease on `Fin 2`. -/
theorem aggSubspaceStep_diag_witness :
    let X : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![2, -2, 0, 0], ![0, 0, 1, -1]]
    let K : Fin 3 → Finset (Fin 4) := ![{0}, {1}, {2, 3}]
    let A := covMatrix X
    let A₀ := aggCovMatrix X K
    let q₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let q₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let P : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![rankOneProjector q₀, rankOneProjector q₁]
    let U₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![(1 : ℝ), 1], WithLp.toLp 2 ![(1 : ℝ), -1]]
    let α : Fin 2 → ℝ := ![3, 0]
    IsCenteredData X ∧
      ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ K ∧
      IsEigenpair A₀ 8 q₀ ∧
      boostedVec A (P 0) 3 (U₀ 0) = WithLp.toLp 2 ![(32 : ℝ), 2] ∧
      Orthonormal ℝ (aggSubspaceStep A P α U₀) ∧
      Submodule.span ℝ (Set.range (aggSubspaceStep A P α U₀)) = ⊤ ∧
      Real.sin (Submodule.vecAngle ℝ (boostedVec A (P 0) 3 (U₀ 0)) q₀) <
        Real.sin (Submodule.vecAngle ℝ (boostedVec A (P 0) 0 (U₀ 0)) q₀) := by
  dsimp only
  set X : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![2, -2, 0, 0], ![0, 0, 1, -1]]
  set K : Fin 3 → Finset (Fin 4) := ![{0}, {1}, {2, 3}]
  set A := covMatrix X
  set A₀ := aggCovMatrix X K
  set q₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  set q₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  set P : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![rankOneProjector q₀, rankOneProjector q₁]
  set U₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![(1 : ℝ), 1], WithLp.toLp 2 ![(1 : ℝ), -1]]
  set α : Fin 2 → ℝ := ![3, 0]
  have hcent : IsCenteredData X := by intro i; fin_cases i <;> simp [X, Fin.sum_univ_four]
  have hpart : ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ K := by
    rw [ProbabilityTheory.isClusterPartition_iff]
    refine ⟨by ext j; fin_cases j <;> simp [K, Fin.exists_fin_succ], fun a _ b _ hab ↦ ?_⟩
    dsimp only [Function.onFun, K]
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide
  have hA_eq : A = Matrix.diagonal ![(8 : ℝ), 2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, covMatrix_apply, X, Fin.sum_univ_four] <;> norm_num
  have hA0_eq : A₀ = Matrix.diagonal ![(8 : ℝ), 0] := by
    have hX0 : aggDataMatrix X K = Matrix.of ![![(2 : ℝ), -2, 0], ![0, 0, 0]] := by
      ext i k; fin_cases i <;> fin_cases k <;> simp [aggDataMatrix_apply, X, K]
    rw [show A₀ = aggDataMatrix X K * (aggDataMatrix X K)ᵀ from rfl, hX0]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have heig : IsEigenpair A₀ 8 q₀ := by
    refine ⟨by simp [q₀], ?_⟩
    ext i; fin_cases i <;> simp [hA0_eq, q₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hb0_3 : boostedVec A (P 0) 3 (U₀ 0) = WithLp.toLp 2 ![(32 : ℝ), 2] := by
    rw [show P 0 = rankOneProjector q₀ from rfl, boostedVec_eq_add_smul_rankOneProjector]
    have hAu : A.toEuclideanLin (U₀ 0) = WithLp.toLp 2 ![(8 : ℝ), 2] := by
      ext i; fin_cases i <;>
        simp [hA_eq, U₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    have hAq : A.toEuclideanLin q₀ = WithLp.toLp 2 ![(8 : ℝ), 0] := by
      ext i; fin_cases i <;> simp [hA_eq, q₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have hqu : ⟪q₀, U₀ 0⟫_ℝ = 1 := by
      rw [inner_eq_dotProduct_agg, dotProduct, Fin.sum_univ_two]; simp [q₀, U₀]
    have hqAq : ⟪q₀, A.toEuclideanLin q₀⟫_ℝ = 8 := by
      rw [hAq, inner_eq_dotProduct_agg, dotProduct, Fin.sum_univ_two]; simp [q₀]
    rw [hAu, hqu, hqAq]; ext i; fin_cases i <;> simp [q₀]; norm_num
  have hb0_0 : boostedVec A (P 0) 0 (U₀ 0) = WithLp.toLp 2 ![(8 : ℝ), 2] := by
    rw [boostedVec_zero]; ext i; fin_cases i <;>
      simp [hA_eq, U₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hb1 : boostedVec A (P 1) (α 1) (U₀ 1) = WithLp.toLp 2 ![(8 : ℝ), -2] := by
    rw [show α 1 = (0 : ℝ) from rfl, boostedVec_zero]; ext i; fin_cases i <;>
      simp [hA_eq, U₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hli_boost : LinearIndependent ℝ (fun i ↦ boostedVec A (P i) (α i) (U₀ i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
    have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
    simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
      show α 0 = 3 from rfl, hb0_3, hb1, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc0 hc1
    fin_cases i <;> dsimp <;> linarith
  obtain ⟨horth, hspan⟩ :=
    orthonormal_aggSubspaceStep A P α U₀ ((linearIndependent_normalizeVec_iff _).mpr hli_boost)
  have hspan_top : Submodule.span ℝ (Set.range (aggSubspaceStep A P α U₀)) = ⊤ := by
    rw [hspan, eq_top_iff]
    intro x _
    have hx : x = ((x 0 + 4 * x 1) / 40) • boostedVec A (P 0) (α 0) (U₀ 0) +
        ((x 0 - 16 * x 1) / 40) • boostedVec A (P 1) (α 1) (U₀ 1) := by
      ext i; rw [show α 0 = 3 from rfl, hb0_3, hb1]; fin_cases i <;> simp <;> ring
    rw [hx]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have hsin_lt : Real.sin (Submodule.vecAngle ℝ (boostedVec A (P 0) 3 (U₀ 0)) q₀) <
      Real.sin (Submodule.vecAngle ℝ (boostedVec A (P 0) 0 (U₀ 0)) q₀) := by
    have hv3_ne : boostedVec A (P 0) 3 (U₀ 0) ≠ 0 := fun h0 ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; rw [hb0_3] at this; simp at this
    have hv0_ne : boostedVec A (P 0) 0 (U₀ 0) ≠ 0 := fun h0 ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; rw [hb0_0] at this; simp at this
    have hq_norm : ‖q₀‖ = 1 := by simp [q₀]
    rw [Submodule.sin_vecAngle_eq ℝ hv3_ne (by simp [q₀]),
      Submodule.sin_vecAngle_eq ℝ hv0_ne (by simp [q₀])]
    refine (sq_lt_sq₀ (div_nonneg (norm_nonneg _) (norm_nonneg _))
      (div_nonneg (norm_nonneg _) (norm_nonneg _))).1 ?_
    have hp3 : (Submodule.span ℝ {q₀}).starProjection (boostedVec A (P 0) 3 (U₀ 0)) =
        (32 : ℝ) • q₀ := by
      rw [Submodule.starProjection_unit_singleton ℝ hq_norm, hb0_3, inner_eq_dotProduct_agg,
        dotProduct, Fin.sum_univ_two]; simp [q₀]
    have hp0 : (Submodule.span ℝ {q₀}).starProjection (boostedVec A (P 0) 0 (U₀ 0)) =
        (8 : ℝ) • q₀ := by
      rw [Submodule.starProjection_unit_singleton ℝ hq_norm, hb0_0, inner_eq_dotProduct_agg,
        dotProduct, Fin.sum_univ_two]; simp [q₀]
    rw [div_pow, div_pow, hp3, hp0, hb0_3, hb0_0]
    have hn3 : ‖WithLp.toLp 2 ![(32 : ℝ), 2] - (32 : ℝ) • q₀‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [q₀]; norm_num
    have hd3 : ‖WithLp.toLp 2 ![(32 : ℝ), 2]‖ ^ 2 = 1028 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp; norm_num
    have hn0 : ‖WithLp.toLp 2 ![(8 : ℝ), 2] - (8 : ℝ) • q₀‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [q₀]; norm_num
    have hd0 : ‖WithLp.toLp 2 ![(8 : ℝ), 2]‖ ^ 2 = 68 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp; norm_num
    rw [hn3, hd3, hn0, hd0]; norm_num
  exact ⟨hcent, hpart, heig, hb0_3, horth, hspan_top, hsin_lt⟩

end Eq12AnalysisAndWitnesses

end Papers.arxiv_1602_08800
