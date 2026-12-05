module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly Bulgakov, "Iterative Aggregation
   Method for Solving Principal Component Analysis Problems", arXiv:1602.08800 (v1),
   https://arxiv.org/abs/1602.08800. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1602_08800.CovarianceAndAggregation
public import Papers.arxiv_1602_08800.PowerIteration

import TauCeti.Analysis.Matrix.HoffmanWielandt

/-!
# Convergence Error Metrics, Gap Bounds, and End-to-End PCA Convergence

Formalization of the Frobenius-norm convergence metrics from Section 5 of Vitaly Bulgakov,
*Iterative Aggregation Method for Solving Principal Component Analysis Problems*
(`arXiv:1602.08800v1`), together with spectral gap stability bounds, Rayleigh optimality, and
end-to-end power iteration convergence, under standard Lean axioms.

## Main declarations

- **Iterate matrix assembly**:
  - `Papers.arxiv_1602_08800.approxBasisMatrix`,
    `Papers.arxiv_1602_08800.transpose_approxBasisMatrix_mul_self_eq_one_of_orthonormal`,
    `Papers.arxiv_1602_08800.mulVec_approxBasisMatrix_euclideanBasis`,
    `Papers.arxiv_1602_08800.mul_diagonal_col`: matrix assembly `U` of approximate eigenvector
    columns, orthonormality identity `Uᵀ * U = 1`, and columnwise residual formula.
  - `Papers.arxiv_1602_08800.approxEigenDiag`,
    `Papers.arxiv_1602_08800.rayleighEigenDiag`: diagonal matrices of eigenvalue and Rayleigh
    quotient approximations.
- **Section 5 error metrics**:
  - `Papers.arxiv_1602_08800.eigenvalueRelError`,
    `Papers.arxiv_1602_08800.eigenvalueRelError_sq_eq`,
    `Papers.arxiv_1602_08800.eigenvalueRelError_eq_zero_iff`,
    `Papers.arxiv_1602_08800.tendsto_eigenvalueRelError_zero`: relative Frobenius eigenvalue
    difference `‖Λ^{k+1} - Λ^k‖_F / ‖Λ^k‖_F` and Cauchy-type convergence to `0`.
  - `Papers.arxiv_1602_08800.residualFrobError`,
    `Papers.arxiv_1602_08800.rayleighResidualFrobError`,
    `Papers.arxiv_1602_08800.residualFrobError_sq_eq_sum`,
    `Papers.arxiv_1602_08800.residualFrobError_eq_zero_iff`,
    `Papers.arxiv_1602_08800.rayleighApprox_minimizes_col_residual`,
    `Papers.arxiv_1602_08800.rayleighResidualFrobError_le_residualFrobError`: residual Frobenius
    error `‖A U - U Λ‖_F`, exact columnwise sum-of-squares decomposition, and Rayleigh quotient
    minimality.
- **Spectral gap, Ritz stability, and end-to-end convergence**:
  - `Papers.arxiv_1602_08800.sin_vecAngle_le_residualFrobError_div_eigengap`,
    `Papers.arxiv_1602_08800.abs_inner_le_residualFrobError_of_eigengap`: Parlett angle and
    orthogonality bounds controlled by `residualFrobError`.
  - `Papers.arxiv_1602_08800.norm_ritzMatrix_sub_approxEigenDiag_le`,
    `Papers.arxiv_1602_08800.sum_sq_eigenvalues₀_ritzMatrix_sub_le`: Ritz projection residual
    and Hoffman–Wielandt eigenvalue bounds for orthonormal frames.
  - `Papers.arxiv_1602_08800.tendsto_errors_powerIteration`: end-to-end convergence of both
    Section 5 error metrics to `0` for power iteration on `covMatrix X`.
- **Non-vacuity benchmark witness**:
  - `Papers.arxiv_1602_08800.convergenceErrors_finTwo_witness`: concrete `2 × 4` data matrix
    witness verifying exact and approximate orthonormal frames, strict Rayleigh minimality, and
    spectral gap angle bounds.

## Source correspondence

From `aggregation_pca.tex` (`arXiv:1602.08800v1`):
- Section 5 (`Error_1` and `Error_2`): `approxBasisMatrix`, `approxEigenDiag`,
  `eigenvalueRelError`, `residualFrobError`, `rayleighResidualFrobError`,
  `sin_vecAngle_le_residualFrobError_div_eigengap`, `tendsto_errors_powerIteration`, and
  `convergenceErrors_finTwo_witness`.

## Formalization notes

See `README.md` (`## Formalization Notes`). None for Section 5.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_1602_08800

/-! ### Private Frobenius, Inner-Product, and Orthonormal Helpers -/

private lemma inner_eq_dotProduct {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) :
    ⟪x, y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma sum_sq_inner_le_norm_sq_of_orthonormal {m l : ℕ}
    {U : Fin l → EuclideanSpace ℝ (Fin m)} (hU : Orthonormal ℝ U)
    (v : EuclideanSpace ℝ (Fin m)) :
    ∑ i : Fin l, ⟪U i, v⟫_ℝ ^ 2 ≤ ‖v‖ ^ 2 := by
  let p : EuclideanSpace ℝ (Fin m) := ∑ i : Fin l, ⟪U i, v⟫_ℝ • U i
  have hp_norm : ‖p‖ ^ 2 = ∑ i : Fin l, ⟪U i, v⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hU.inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (starRingEnd ℝ) ⟪U i, v⟫_ℝ = ⟪U i, v⟫_ℝ from rfl, sq]
  have hvp_inner : ⟪p, v - p⟫_ℝ = 0 := by
    rw [inner_sub_right, sub_eq_zero]
    have h1 : ⟪p, v⟫_ℝ = ∑ i : Fin l, ⟪U i, v⟫_ℝ ^ 2 := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left, sq]
    rw [h1, real_inner_self_eq_norm_sq, hp_norm]
  have hpyth : ‖v‖ ^ 2 = ‖p‖ ^ 2 + ‖v - p‖ ^ 2 := by
    have hv_eq : p + (v - p) = v := add_sub_cancel p v
    conv_lhs => rw [← hv_eq]
    rw [sq, sq, sq,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero p (v - p) hvp_inner]
  rw [← hp_norm]
  linarith [sq_nonneg ‖v - p‖]

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_eq_sum_cols {m l : ℕ} (M : Matrix (Fin m) (Fin l) ℝ) :
    ‖M‖ ^ 2 = ∑ j : Fin l, ∑ i : Fin m, M i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sq]

private lemma tendsto_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (g : ι → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (g i))) :
    Filter.Tendsto (fun k ↦ ∑ i ∈ s, f i k) Filter.atTop (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact tendsto_const_nhds
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Iterate Matrix Assembly -/

section IterateAssembly

/-- Assemble an `m × l` matrix whose `j`-th column is the Euclidean vector `U j`. -/
def approxBasisMatrix {m l : ℕ} (U : Fin l → EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin m) (Fin l) ℝ :=
  Matrix.of fun i j ↦ U j i

/-- Definitional expansion of `approxBasisMatrix`. -/
theorem approxBasisMatrix_def {m l : ℕ} (U : Fin l → EuclideanSpace ℝ (Fin m)) :
    approxBasisMatrix U = Matrix.of fun i j ↦ U j i :=
  rfl

/-- Entrywise evaluation of `approxBasisMatrix`. -/
@[simp, grind =]
theorem approxBasisMatrix_apply {m l : ℕ} (U : Fin l → EuclideanSpace ℝ (Fin m))
    (i : Fin m) (j : Fin l) :
    approxBasisMatrix U i j = U j i :=
  rfl

/-- Column `j` of `approxBasisMatrix U` coincides with `(U j).ofLp`. -/
theorem approxBasisMatrix_col {m l : ℕ} (U : Fin l → EuclideanSpace ℝ (Fin m)) (j : Fin l) :
    (approxBasisMatrix U).col j = (U j).ofLp := by
  ext i
  rfl

/-- Entry `(j₁, j₂)` of the Gram matrix `Uᵀ * U` equals the Euclidean inner product `⟪U j₁, U j₂⟫`.
-/
theorem transpose_approxBasisMatrix_mul_self {m l : ℕ} (U : Fin l → EuclideanSpace ℝ (Fin m))
    (j₁ j₂ : Fin l) :
    ((approxBasisMatrix U)ᵀ * approxBasisMatrix U) j₁ j₂ = ⟪U j₁, U j₂⟫_ℝ := by
  rw [Matrix.mul_apply, inner_eq_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ rfl

/-- When the column family `U` is orthonormal, `Uᵀ * U = 1`. -/
theorem transpose_approxBasisMatrix_mul_self_eq_one_of_orthonormal {m l : ℕ}
    {U : Fin l → EuclideanSpace ℝ (Fin m)} (hU : Orthonormal ℝ U) :
    (approxBasisMatrix U)ᵀ * approxBasisMatrix U = 1 := by
  ext j₁ j₂
  rw [transpose_approxBasisMatrix_mul_self, orthonormal_iff_ite.mp hU j₁ j₂, Matrix.one_apply]

/-- Multiplying `approxBasisMatrix U` by the `j`-th standard basis vector yields `(U j).ofLp`. -/
theorem mulVec_approxBasisMatrix_single {m l : ℕ} (U : Fin l → EuclideanSpace ℝ (Fin m))
    (j : Fin l) :
    approxBasisMatrix U *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp = (U j).ofLp := by
  ext i
  rw [Matrix.mulVec, dotProduct]
  simp only [PiLp.ofLp_single]
  rw [Finset.sum_eq_single j]
  · simp [approxBasisMatrix_apply]
  · intro k _ hkj
    simp [hkj]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Applying `(approxBasisMatrix U).toEuclideanLin` to the `j`-th standard orthonormal basis
vector `EuclideanSpace.basisFun (Fin l) ℝ j` recovers `U j`. -/
theorem mulVec_approxBasisMatrix_euclideanBasis {m l : ℕ} (U : Fin l → EuclideanSpace ℝ (Fin m))
    (j : Fin l) :
    (approxBasisMatrix U).toEuclideanLin (EuclideanSpace.basisFun (Fin l) ℝ j) = U j := by
  apply WithLp.ofLp_injective 2
  rw [EuclideanSpace.basisFun_apply]
  exact mulVec_approxBasisMatrix_single U j

/-- Column `j` of `A * approxBasisMatrix U` equals `(A.toEuclideanLin (U j)).ofLp`. -/
theorem mul_approxBasisMatrix_col {m l : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (U : Fin l → EuclideanSpace ℝ (Fin m)) (j : Fin l) :
    (A * approxBasisMatrix U).col j = (A.toEuclideanLin (U j)).ofLp := by
  ext i
  change (A * approxBasisMatrix U) i j = (A *ᵥ (U j).ofLp) i
  rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rfl

/-- Column `j` of `approxBasisMatrix U * Matrix.diagonal lam` equals `(lam j • U j).ofLp`. -/
theorem approxBasisMatrix_mul_diagonal_col {m l : ℕ} (U : Fin l → EuclideanSpace ℝ (Fin m))
    (lam : Fin l → ℝ) (j : Fin l) :
    (approxBasisMatrix U * Matrix.diagonal lam).col j = (lam j • U j).ofLp := by
  ext i
  change (approxBasisMatrix U * Matrix.diagonal lam) i j = lam j * U j i
  rw [Matrix.mul_diagonal, approxBasisMatrix_apply, mul_comm]

/-- Column `j` of the residual matrix `A * U - U * diag(λ)` equals
`(A.toEuclideanLin (U j) - lam j • U j).ofLp`. -/
theorem mul_diagonal_col {m l : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (U : Fin l → EuclideanSpace ℝ (Fin m)) (lam : Fin l → ℝ) (j : Fin l) :
    (A * approxBasisMatrix U - approxBasisMatrix U * Matrix.diagonal lam).col j =
      (A.toEuclideanLin (U j) - lam j • U j).ofLp := by
  ext i
  change (A * approxBasisMatrix U) i j - (approxBasisMatrix U * Matrix.diagonal lam) i j =
    (A.toEuclideanLin (U j)).ofLp i - (lam j • U j).ofLp i
  have h1 := congrFun (mul_approxBasisMatrix_col A U j) i
  have h2 := congrFun (approxBasisMatrix_mul_diagonal_col U lam j) i
  simpa [Matrix.col_apply] using congrArg₂ (· - ·) h1 h2

/-- Diagonal matrix `diag(λ₀, ..., λ_{l-1})` of eigenvalue approximations. -/
def approxEigenDiag {l : ℕ} (lam : Fin l → ℝ) : Matrix (Fin l) (Fin l) ℝ :=
  Matrix.diagonal lam

/-- Definitional expansion of `approxEigenDiag`. -/
theorem approxEigenDiag_def {l : ℕ} (lam : Fin l → ℝ) :
    approxEigenDiag lam = Matrix.diagonal lam :=
  rfl

/-- Entrywise evaluation of `approxEigenDiag`. -/
@[simp, grind =]
theorem approxEigenDiag_apply {l : ℕ} (lam : Fin l → ℝ) (i j : Fin l) :
    approxEigenDiag lam i j = if i = j then lam i else 0 :=
  Matrix.diagonal_apply lam i j

open scoped Matrix.Norms.Frobenius in
/-- Squared Frobenius norm of the diagonal matrix `approxEigenDiag lam`. -/
theorem approxEigenDiag_norm_sq_eq_sum {l : ℕ} (lam : Fin l → ℝ) :
    ‖approxEigenDiag lam‖ ^ 2 = ∑ j : Fin l, lam j ^ 2 := by
  rw [approxEigenDiag_def, Matrix.frobenius_norm_diagonal, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

open scoped Matrix.Norms.Frobenius in
/-- Positivity criterion for the Frobenius norm of `approxEigenDiag lam`. -/
theorem approxEigenDiag_norm_pos_iff {l : ℕ} (lam : Fin l → ℝ) :
    0 < ‖approxEigenDiag lam‖ ↔ ∃ j : Fin l, lam j ≠ 0 := by
  have hdiag0 : Matrix.diagonal lam = 0 ↔ lam = 0 := by
    constructor
    · intro h
      ext j
      have hj := congrArg (fun M : Matrix (Fin l) (Fin l) ℝ ↦ M j j) h
      simpa only [Matrix.diagonal_apply_eq, Matrix.zero_apply, Pi.zero_apply] using hj
    · intro h
      subst h
      ext i j
      simp
  rw [norm_pos_iff, ne_eq, approxEigenDiag_def, hdiag0, funext_iff]
  push Not
  rfl

/-- Diagonal matrix of Rayleigh quotient approximations `rayleighApprox A (U j)`. -/
noncomputable def rayleighEigenDiag {m l : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (U : Fin l → EuclideanSpace ℝ (Fin m)) : Matrix (Fin l) (Fin l) ℝ :=
  approxEigenDiag (fun j ↦ rayleighApprox A (U j))

/-- Definitional expansion of `rayleighEigenDiag`. -/
theorem rayleighEigenDiag_def {m l : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (U : Fin l → EuclideanSpace ℝ (Fin m)) :
    rayleighEigenDiag A U = Matrix.diagonal (fun j ↦ rayleighApprox A (U j)) :=
  rfl

/-- Entrywise evaluation of `rayleighEigenDiag`. -/
@[simp, grind =]
theorem rayleighEigenDiag_apply {m l : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (U : Fin l → EuclideanSpace ℝ (Fin m)) (i j : Fin l) :
    rayleighEigenDiag A U i j = if i = j then rayleighApprox A (U i) else 0 :=
  Matrix.diagonal_apply (fun j ↦ rayleighApprox A (U j)) i j

end IterateAssembly

/-! ### 2. Convergence Error Metrics and Rayleigh Minimality -/

section ErrorMetrics

open scoped Matrix.Norms.Frobenius in
/-- Relative Frobenius change `‖Λ^{k+1} - Λ^k‖_F / ‖Λ^k‖_F` of consecutive eigenvalue diagonal
approximations. Returns `0` when `lam = 0` by totalized division. -/
noncomputable def eigenvalueRelError {l : ℕ} (lamNext lam : Fin l → ℝ) : ℝ :=
  ‖Matrix.diagonal lamNext - Matrix.diagonal lam‖ / ‖Matrix.diagonal lam‖

open scoped Matrix.Norms.Frobenius in
/-- Definitional expansion of `eigenvalueRelError`. -/
theorem eigenvalueRelError_def {l : ℕ} (lamNext lam : Fin l → ℝ) :
    eigenvalueRelError lamNext lam =
      ‖Matrix.diagonal lamNext - Matrix.diagonal lam‖ / ‖Matrix.diagonal lam‖ :=
  rfl

open scoped Matrix.Norms.Frobenius in
/-- Representation of `eigenvalueRelError` in terms of `approxEigenDiag`. -/
theorem eigenvalueRelError_eq_approxEigenDiag {l : ℕ} (lamNext lam : Fin l → ℝ) :
    eigenvalueRelError lamNext lam =
      ‖approxEigenDiag lamNext - approxEigenDiag lam‖ / ‖approxEigenDiag lam‖ :=
  rfl

/-- The relative eigenvalue error `eigenvalueRelError` is always nonnegative. -/
theorem eigenvalueRelError_nonneg {l : ℕ} (lamNext lam : Fin l → ℝ) :
    0 ≤ eigenvalueRelError lamNext lam :=
  open scoped Matrix.Norms.Frobenius in div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- The relative eigenvalue error between identical eigenvalue vectors vanishes. -/
@[simp, grind =]
theorem eigenvalueRelError_self {l : ℕ} (lam : Fin l → ℝ) :
    eigenvalueRelError lam lam = 0 := by
  open scoped Matrix.Norms.Frobenius in
  simp [eigenvalueRelError_def]

/-- Totalized-division fallback: when the reference eigenvalue vector vanishes,
`eigenvalueRelError lamNext 0 = 0`. -/
@[simp, grind =]
theorem eigenvalueRelError_zero_right {l : ℕ} (lamNext : Fin l → ℝ) :
    eigenvalueRelError lamNext 0 = 0 := by
  open scoped Matrix.Norms.Frobenius in
  simp [eigenvalueRelError_def]

/-- Closed-form square-root formula for `eigenvalueRelError`. -/
theorem eigenvalueRelError_eq_sqrt_div_sqrt {l : ℕ} (lamNext lam : Fin l → ℝ) :
    eigenvalueRelError lamNext lam =
      Real.sqrt (∑ j : Fin l, (lamNext j - lam j) ^ 2) /
        Real.sqrt (∑ j : Fin l, lam j ^ 2) := by
  open scoped Matrix.Norms.Frobenius in
  rw [eigenvalueRelError_def, Matrix.diagonal_sub]
  have hnum : ‖Matrix.diagonal fun i ↦ lamNext i - lam i‖ =
      Real.sqrt (∑ j : Fin l, (lamNext j - lam j) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← approxEigenDiag_def, approxEigenDiag_norm_sq_eq_sum]
  have hden : ‖Matrix.diagonal lam‖ = Real.sqrt (∑ j : Fin l, lam j ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← approxEigenDiag_def, approxEigenDiag_norm_sq_eq_sum]
  rw [hnum, hden]

/-- Squared formula for `eigenvalueRelError` when at least one eigenvalue approximation in `lam`
is nonzero. -/
theorem eigenvalueRelError_sq_eq {l : ℕ} (lamNext lam : Fin l → ℝ)
    (hlam : ∃ j : Fin l, lam j ≠ 0) :
    eigenvalueRelError lamNext lam ^ 2 =
      (∑ j : Fin l, (lamNext j - lam j) ^ 2) / (∑ j : Fin l, lam j ^ 2) := by
  obtain ⟨j₀, hj₀⟩ := hlam
  have hden_pos : 0 < ∑ j : Fin l, lam j ^ 2 := by
    have hle := Finset.single_le_sum (f := fun j : Fin l ↦ lam j ^ 2)
      (fun j _ ↦ sq_nonneg (lam j)) (Finset.mem_univ j₀)
    exact (sq_pos_of_ne_zero hj₀).trans_le hle
  rw [eigenvalueRelError_eq_sqrt_div_sqrt, div_pow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt hden_pos.le]

/-- When at least one entry of `lam` is nonzero, `eigenvalueRelError lamNext lam = 0` if and only
if `lamNext = lam`. -/
theorem eigenvalueRelError_eq_zero_iff {l : ℕ} (lamNext lam : Fin l → ℝ)
    (hlam : ∃ j : Fin l, lam j ≠ 0) :
    eigenvalueRelError lamNext lam = 0 ↔ lamNext = lam := by
  open scoped Matrix.Norms.Frobenius in
  have hden_pos : 0 < ‖approxEigenDiag lam‖ := (approxEigenDiag_norm_pos_iff lam).mpr hlam
  rw [eigenvalueRelError_eq_approxEigenDiag, div_eq_zero_iff, or_iff_left hden_pos.ne',
    norm_eq_zero, sub_eq_zero, approxEigenDiag_def, approxEigenDiag_def]
  constructor
  · intro h
    ext j
    simpa only [Matrix.diagonal_apply_eq] using
      congrArg (fun M : Matrix (Fin l) (Fin l) ℝ ↦ M j j) h
  · intro h
    rw [h]

/-- **Cauchy-type convergence criterion for `eigenvalueRelError`**: if a sequence of eigenvalue
vectors `lamk k : Fin l → ℝ` converges to a nonzero limit `lamLim`, then consecutive relative
Frobenius errors `eigenvalueRelError (lamk (k + 1)) (lamk k)` converge to `0`. -/
theorem tendsto_eigenvalueRelError_zero {l : ℕ} (lamk : ℕ → Fin l → ℝ) (lamLim : Fin l → ℝ)
    (hlim : Filter.Tendsto lamk Filter.atTop (nhds lamLim)) (hne : lamLim ≠ 0) :
    Filter.Tendsto (fun k ↦ eigenvalueRelError (lamk (k + 1)) (lamk k))
      Filter.atTop (nhds 0) := by
  have hcoord : ∀ j : Fin l, Filter.Tendsto (fun k ↦ lamk k j) Filter.atTop (nhds (lamLim j)) :=
    fun j ↦ (tendsto_pi_nhds.mp hlim) j
  have hcoord_succ : ∀ j : Fin l,
      Filter.Tendsto (fun k ↦ lamk (k + 1) j) Filter.atTop (nhds (lamLim j)) :=
    fun j ↦ (hcoord j).comp (Filter.tendsto_add_atTop_nat 1)
  have hnum_sq : Filter.Tendsto (fun k ↦ ∑ j : Fin l, (lamk (k + 1) j - lamk k j) ^ 2)
      Filter.atTop (nhds 0) := by
    have hsum : Filter.Tendsto (fun k ↦ ∑ j : Fin l, (lamk (k + 1) j - lamk k j) ^ 2)
        Filter.atTop (nhds (∑ j : Fin l, (lamLim j - lamLim j) ^ 2)) :=
      tendsto_finset_sum_aux Finset.univ (fun j k ↦ (lamk (k + 1) j - lamk k j) ^ 2)
        (fun j ↦ (lamLim j - lamLim j) ^ 2)
        fun j _ ↦ ((hcoord_succ j).sub (hcoord j)).pow 2
    simpa only [sub_self, zero_pow two_ne_zero, Finset.sum_const_zero] using hsum
  have hnum : Filter.Tendsto
      (fun k ↦ Real.sqrt (∑ j : Fin l, (lamk (k + 1) j - lamk k j) ^ 2))
      Filter.atTop (nhds 0) := by
    simpa only [Real.sqrt_zero] using hnum_sq.sqrt
  have hden_sq : Filter.Tendsto (fun k ↦ ∑ j : Fin l, lamk k j ^ 2)
      Filter.atTop (nhds (∑ j : Fin l, lamLim j ^ 2)) :=
    tendsto_finset_sum_aux Finset.univ (fun j k ↦ lamk k j ^ 2) (fun j ↦ lamLim j ^ 2)
      fun j _ ↦ (hcoord j).pow 2
  have hden : Filter.Tendsto (fun k ↦ Real.sqrt (∑ j : Fin l, lamk k j ^ 2))
      Filter.atTop (nhds (Real.sqrt (∑ j : Fin l, lamLim j ^ 2))) :=
    hden_sq.sqrt
  have hden_lim_pos : 0 < Real.sqrt (∑ j : Fin l, lamLim j ^ 2) := by
    have hj : ∃ j₀ : Fin l, lamLim j₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨j₀, hj₀⟩ := hj
    refine Real.sqrt_pos.mpr ?_
    have hle := Finset.single_le_sum (f := fun j : Fin l ↦ lamLim j ^ 2)
      (fun j _ ↦ sq_nonneg (lamLim j)) (Finset.mem_univ j₀)
    exact (sq_pos_of_ne_zero hj₀).trans_le hle
  simp_rw [eigenvalueRelError_eq_sqrt_div_sqrt]
  change Filter.Tendsto
    ((fun k ↦ Real.sqrt (∑ j : Fin l, (lamk (k + 1) j - lamk k j) ^ 2)) /
      (fun k ↦ Real.sqrt (∑ j : Fin l, lamk k j ^ 2))) Filter.atTop (nhds 0)
  simpa only [zero_div] using hnum.div hden hden_lim_pos.ne'

open scoped Matrix.Norms.Frobenius in
/-- Residual Frobenius norm `‖A U - U Λ‖_F` measuring joint eigenvector and eigenvalue
approximation accuracy. -/
noncomputable def residualFrobError {m l : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (U : Fin l → EuclideanSpace ℝ (Fin m)) (lam : Fin l → ℝ) : ℝ :=
  ‖A * approxBasisMatrix U - approxBasisMatrix U * Matrix.diagonal lam‖

open scoped Matrix.Norms.Frobenius in
/-- Definitional expansion of `residualFrobError`. -/
theorem residualFrobError_def {m l : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (U : Fin l → EuclideanSpace ℝ (Fin m)) (lam : Fin l → ℝ) :
    residualFrobError A U lam =
      ‖A * approxBasisMatrix U - approxBasisMatrix U * Matrix.diagonal lam‖ :=
  rfl

open scoped Matrix.Norms.Frobenius in
/-- Representation of `residualFrobError` using `approxEigenDiag`. -/
theorem residualFrobError_eq_approxEigenDiag {m l : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (U : Fin l → EuclideanSpace ℝ (Fin m)) (lam : Fin l → ℝ) :
    residualFrobError A U lam =
      ‖A * approxBasisMatrix U - approxBasisMatrix U * approxEigenDiag lam‖ :=
  rfl

/-- Residual Frobenius norm `‖A U - U Λ_rayleigh‖_F` using Rayleigh quotients as eigenvalue
approximations. -/
noncomputable def rayleighResidualFrobError {m l : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (U : Fin l → EuclideanSpace ℝ (Fin m)) : ℝ :=
  residualFrobError A U (fun j ↦ rayleighApprox A (U j))

/-- Definitional expansion of `rayleighResidualFrobError`. -/
theorem rayleighResidualFrobError_def {m l : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (U : Fin l → EuclideanSpace ℝ (Fin m)) :
    rayleighResidualFrobError A U = residualFrobError A U (fun j ↦ rayleighApprox A (U j)) :=
  rfl

/-- The residual Frobenius error `residualFrobError` is always nonnegative. -/
theorem residualFrobError_nonneg {m l : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (U : Fin l → EuclideanSpace ℝ (Fin m)) (lam : Fin l → ℝ) :
    0 ≤ residualFrobError A U lam :=
  open scoped Matrix.Norms.Frobenius in norm_nonneg _

/-- Exact columnwise Pythagorean expansion: `‖A U - U Λ‖_F^2 = ∑ j, ‖A (U j) - lam j • U j‖^2`.
-/
theorem residualFrobError_sq_eq_sum {m l : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (U : Fin l → EuclideanSpace ℝ (Fin m)) (lam : Fin l → ℝ) :
    residualFrobError A U lam ^ 2 =
      ∑ j : Fin l, ‖A.toEuclideanLin (U j) - lam j • U j‖ ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [residualFrobError_def, frobenius_norm_sq_eq_sum_cols]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcol := congrFun (mul_diagonal_col A U lam j) i
  rw [Matrix.col_apply] at hcol
  rw [hcol, Real.norm_eq_abs, sq_abs]

/-- `residualFrobError A U lam = 0` if and only if every column satisfies
`A.toEuclideanLin (U j) = lam j • U j`. -/
theorem residualFrobError_eq_zero_iff {m l : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (U : Fin l → EuclideanSpace ℝ (Fin m)) (lam : Fin l → ℝ) :
    residualFrobError A U lam = 0 ↔ ∀ j : Fin l, A.toEuclideanLin (U j) = lam j • U j := by
  have hsq : residualFrobError A U lam = 0 ↔ residualFrobError A U lam ^ 2 = 0 := by
    constructor
    · intro h
      rw [h, zero_pow two_ne_zero]
    · intro h
      exact sq_eq_zero_iff.mp h
  rw [hsq, residualFrobError_sq_eq_sum,
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, true_implies, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- When all columns of `U` are nonzero, `residualFrobError A U lam = 0` if and only if each
`(lam j, U j)` is an eigenpair of `A`. -/
theorem residualFrobError_eq_zero_iff_isEigenpair {m l : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    {U : Fin l → EuclideanSpace ℝ (Fin m)} (hU : ∀ j : Fin l, U j ≠ 0) (lam : Fin l → ℝ) :
    residualFrobError A U lam = 0 ↔ ∀ j : Fin l, IsEigenpair A (lam j) (U j) := by
  rw [residualFrobError_eq_zero_iff]
  exact ⟨fun h j ↦ ⟨hU j, h j⟩, fun h j ↦ (h j).2⟩

/-- Each column residual norm `‖A (U j) - lam j • U j‖` is bounded above by the full matrix
residual Frobenius norm `residualFrobError A U lam`. -/
theorem norm_residual_le_residualFrobError {m l : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (U : Fin l → EuclideanSpace ℝ (Fin m)) (lam : Fin l → ℝ) (j : Fin l) :
    ‖A.toEuclideanLin (U j) - lam j • U j‖ ≤ residualFrobError A U lam := by
  have hsq : ‖A.toEuclideanLin (U j) - lam j • U j‖ ^ 2 ≤ residualFrobError A U lam ^ 2 := by
    rw [residualFrobError_sq_eq_sum]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖A.toEuclideanLin (U k) - lam k • U k‖)
      (Finset.mem_univ j)
  exact (sq_le_sq₀ (norm_nonneg _) (residualFrobError_nonneg A U lam)).1 hsq

/-- Positive-homogeneous scaling invariance of the Rayleigh quotient for nonzero scalars. -/
theorem rayleighApprox_smul {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    {c : ℝ} (hc : c ≠ 0) (v : EuclideanSpace ℝ (Fin m)) :
    rayleighApprox A (c • v) = rayleighApprox A v := by
  rw [rayleighApprox_def, rayleighApprox_def, map_smul, inner_smul_left, inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp only [RCLike.conj_to_real]
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  calc (c * (c * ⟪v, A.toEuclideanLin v⟫_ℝ)) / (c ^ 2 * ‖v‖ ^ 2)
      = (c ^ 2 * ⟪v, A.toEuclideanLin v⟫_ℝ) / (c ^ 2 * ‖v‖ ^ 2) := by ring
    _ = ⟪v, A.toEuclideanLin v⟫_ℝ / ‖v‖ ^ 2 := mul_div_mul_left _ _ hc2

/-- Normalization preserves the Rayleigh quotient unconditionally (including at `v = 0`). -/
theorem rayleighApprox_normalizeVec {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    rayleighApprox A (normalizeVec v) = rayleighApprox A v := by
  by_cases hv : v = 0
  · rw [hv, normalizeVec_zero]
  · rw [normalizeVec_def]
    exact rayleighApprox_smul A (inv_ne_zero (norm_ne_zero_iff.mpr hv)) v

/-- Orthogonal residual decomposition at any nonzero vector `u`:
`‖A u - μ u‖^2 = ‖A u - rayleighApprox A u • u‖^2 + (rayleighApprox A u - μ)^2 * ‖u‖^2`. -/
theorem norm_sq_sub_smul_eq_rayleigh_add {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ≠ 0) (μ : ℝ) :
    ‖A.toEuclideanLin u - μ • u‖ ^ 2 =
      ‖A.toEuclideanLin u - rayleighApprox A u • u‖ ^ 2 +
        (rayleighApprox A u - μ) ^ 2 * ‖u‖ ^ 2 := by
  set r : ℝ := rayleighApprox A u
  have hu_sq_ne : ‖u‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hu)).ne'
  have horth : ⟪A.toEuclideanLin u - r • u, (r - μ) • u⟫_ℝ = 0 := by
    rw [inner_smul_right, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_comm u (A.toEuclideanLin u), RCLike.conj_to_real]
    simp only [r, rayleighApprox_def]
    rw [div_mul_cancel₀ _ hu_sq_ne, sub_self, mul_zero]
  have hsplit : A.toEuclideanLin u - μ • u = (A.toEuclideanLin u - r • u) + (r - μ) • u := by
    rw [sub_smul]
    abel
  rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]

/-- For a unit vector `u` (`‖u‖ = 1`), the Rayleigh quotient error against any shift `μ` is at
most the residual norm `‖A u - μ u‖`. -/
theorem abs_rayleighApprox_sub_le_norm_residual {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    {u : EuclideanSpace ℝ (Fin m)} (hu : ‖u‖ = 1) (μ : ℝ) :
    |rayleighApprox A u - μ| ≤ ‖A.toEuclideanLin u - μ • u‖ := by
  have hne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
  have hdecomp := norm_sq_sub_smul_eq_rayleigh_add A hne μ
  rw [hu, one_pow, mul_one] at hdecomp
  have hsq : |rayleighApprox A u - μ| ^ 2 ≤ ‖A.toEuclideanLin u - μ • u‖ ^ 2 := by
    rw [sq_abs]
    linarith [sq_nonneg ‖A.toEuclideanLin u - rayleighApprox A u • u‖]
  exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).1 hsq

/-- For a unit vector `U j` (`‖U j‖ = 1`), `|rayleighApprox A (U j) - lam j|` is bounded above by
`residualFrobError A U lam`. -/
theorem abs_rayleighApprox_sub_le_residualFrobError {m l : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (U : Fin l → EuclideanSpace ℝ (Fin m)) (lam : Fin l → ℝ) {j : Fin l} (hj : ‖U j‖ = 1) :
    |rayleighApprox A (U j) - lam j| ≤ residualFrobError A U lam :=
  (abs_rayleighApprox_sub_le_norm_residual A hj (lam j)).trans
    (norm_residual_le_residualFrobError A U lam j)

/-- **Ritz / Rayleigh optimality for a single column**: for every vector `u` (including `u = 0`)
and every scalar `μ : ℝ`, the Rayleigh quotient `rayleighApprox A u` minimizes the squared
column residual `‖A u - μ • u‖^2`. -/
theorem rayleighApprox_minimizes_col_residual {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (μ : ℝ) :
    ‖A.toEuclideanLin u - rayleighApprox A u • u‖ ^ 2 ≤ ‖A.toEuclideanLin u - μ • u‖ ^ 2 := by
  by_cases hu : u = 0
  · simp [hu]
  · rw [norm_sq_sub_smul_eq_rayleigh_add A hu μ]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- **Global Ritz optimality of `rayleighResidualFrobError`**: replacing any eigenvalue diagonal
`lam` by the Rayleigh quotients `fun j ↦ rayleighApprox A (U j)` does not increase the Frobenius
residual error `‖A U - U Λ‖_F`. -/
theorem rayleighResidualFrobError_le_residualFrobError {m l : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (U : Fin l → EuclideanSpace ℝ (Fin m)) (lam : Fin l → ℝ) :
    rayleighResidualFrobError A U ≤ residualFrobError A U lam := by
  have hsq : rayleighResidualFrobError A U ^ 2 ≤ residualFrobError A U lam ^ 2 := by
    rw [rayleighResidualFrobError_def, residualFrobError_sq_eq_sum, residualFrobError_sq_eq_sum]
    exact Finset.sum_le_sum fun j _ ↦ rayleighApprox_minimizes_col_residual A (U j) (lam j)
  exact (sq_le_sq₀ (residualFrobError_nonneg _ _ _) (residualFrobError_nonneg _ _ _)).1 hsq

/-- For unit columns `∀ j, ‖U j‖ = 1`, the Frobenius distance between the Rayleigh diagonal
`rayleighEigenDiag A U` and any shift diagonal `approxEigenDiag lam` is bounded above by
`residualFrobError A U lam`. -/
theorem norm_rayleighEigenDiag_sub_approxEigenDiag_le {m l : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    {U : Fin l → EuclideanSpace ℝ (Fin m)} (hU : ∀ j : Fin l, ‖U j‖ = 1) (lam : Fin l → ℝ) :
    open scoped Matrix.Norms.Frobenius in
    ‖rayleighEigenDiag A U - approxEigenDiag lam‖ ≤ residualFrobError A U lam := by
  open scoped Matrix.Norms.Frobenius in
  have hsq : ‖rayleighEigenDiag A U - approxEigenDiag lam‖ ^ 2 ≤ residualFrobError A U lam ^ 2 := by
    rw [rayleighEigenDiag_def, approxEigenDiag_def, Matrix.diagonal_sub, ← approxEigenDiag_def,
      approxEigenDiag_norm_sq_eq_sum, residualFrobError_sq_eq_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h := abs_rayleighApprox_sub_le_norm_residual A (hU j) (lam j)
    have hsq' := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 h
    simpa only [sq_abs] using hsq'
  exact (sq_le_sq₀ (norm_nonneg _) (residualFrobError_nonneg A U lam)).1 hsq

end ErrorMetrics

/-! ### 3. Spectral Gap, Orthogonality, and Ritz Stability Bridges -/

section SpectralGapAndRitz

/-- **Un-divided Parlett gap bound from `residualFrobError`**: for a unit approximate eigenvector
`U j` (`‖U j‖ = 1`) of a real symmetric matrix `A`,
`hA.eigengap (lam j) idx * sin θ(U j, v_idx) ≤ residualFrobError A U lam`. -/
theorem eigengap_mul_sin_vecAngle_le_residualFrobError {m l : ℕ} [Nontrivial (Fin m)]
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian)
    (U : Fin l → EuclideanSpace ℝ (Fin m)) (lam : Fin l → ℝ)
    {j : Fin l} (hj : ‖U j‖ = 1) (idx : Fin m) :
    hA.eigengap (lam j) idx *
        Real.sin (Submodule.vecAngle ℝ (U j) (hA.eigenvectorBasis idx)) ≤
      residualFrobError A U lam :=
  (hA.eigengap_mul_sin_vecAngle_le hj (lam j) idx).trans
    (norm_residual_le_residualFrobError A U lam j)

/-- **Divided Parlett gap bound from `residualFrobError`**: when `0 < hA.eigengap (lam j) idx` and
`‖U j‖ = 1`, `sin θ(U j, v_idx) ≤ residualFrobError A U lam / hA.eigengap (lam j) idx`. -/
theorem sin_vecAngle_le_residualFrobError_div_eigengap {m l : ℕ} [Nontrivial (Fin m)]
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian)
    (U : Fin l → EuclideanSpace ℝ (Fin m)) (lam : Fin l → ℝ)
    {j : Fin l} (hj : ‖U j‖ = 1) (idx : Fin m) (hgap : 0 < hA.eigengap (lam j) idx) :
    Real.sin (Submodule.vecAngle ℝ (U j) (hA.eigenvectorBasis idx)) ≤
      residualFrobError A U lam / hA.eigengap (lam j) idx :=
  (hA.sin_vecAngle_le_norm_residual_div_eigengap hj (lam j) idx hgap).trans
    (div_le_div_of_nonneg_right (norm_residual_le_residualFrobError A U lam j) hgap.le)

/-- `InnerProductGeometry.angle` form of `sin_vecAngle_le_residualFrobError_div_eigengap`. -/
theorem sin_angle_le_residualFrobError_div_eigengap {m l : ℕ} [Nontrivial (Fin m)]
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian)
    (U : Fin l → EuclideanSpace ℝ (Fin m)) (lam : Fin l → ℝ)
    {j : Fin l} (hj : ‖U j‖ = 1) (idx : Fin m) (hgap : 0 < hA.eigengap (lam j) idx) :
    Real.sin (InnerProductGeometry.angle (U j) (hA.eigenvectorBasis idx)) ≤
      residualFrobError A U lam / hA.eigengap (lam j) idx :=
  (hA.sin_angle_le_norm_residual_div_eigengap hj (lam j) idx hgap).trans
    (div_le_div_of_nonneg_right (norm_residual_le_residualFrobError A U lam j) hgap.le)

/-- **Approximate eigenvector orthogonality from `residualFrobError`**: if `U j₁` and `U j₂` are
unit vectors approximating distinct eigenvectors `i₁ ≠ i₂` of `A` with positive spectral gaps,
their inner product satisfies
`|⟪U j₁, U j₂⟫| ≤ residualFrobError / gap₁ + residualFrobError / gap₂`. -/
theorem abs_inner_le_residualFrobError_of_eigengap {m l : ℕ} [Nontrivial (Fin m)]
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian)
    (U : Fin l → EuclideanSpace ℝ (Fin m)) (lam : Fin l → ℝ)
    {j₁ j₂ : Fin l} {i₁ i₂ : Fin m} (hi : i₁ ≠ i₂)
    (hj₁ : ‖U j₁‖ = 1) (hj₂ : ‖U j₂‖ = 1)
    (hgap₁ : 0 < hA.eigengap (lam j₁) i₁) (hgap₂ : 0 < hA.eigengap (lam j₂) i₂) :
    |⟪U j₁, U j₂⟫_ℝ| ≤
      residualFrobError A U lam / hA.eigengap (lam j₁) i₁ +
        residualFrobError A U lam / hA.eigengap (lam j₂) i₂ := by
  have h := hA.norm_inner_le_of_eigengap hi hj₁ hj₂ hgap₁ hgap₂
  rw [Real.norm_eq_abs] at h
  exact h.trans (add_le_add
    (div_le_div_of_nonneg_right (norm_residual_le_residualFrobError A U lam j₁) hgap₁.le)
    (div_le_div_of_nonneg_right (norm_residual_le_residualFrobError A U lam j₂) hgap₂.le))

/-- Multiplication on the left by `(approxBasisMatrix U)ᵀ` for an orthonormal family `U` does not
increase the Frobenius norm. -/
theorem frobenius_norm_transpose_approxBasisMatrix_mul_le {m l k : ℕ}
    {U : Fin l → EuclideanSpace ℝ (Fin m)} (hU : Orthonormal ℝ U)
    (R : Matrix (Fin m) (Fin k) ℝ) :
    open scoped Matrix.Norms.Frobenius in
    ‖(approxBasisMatrix U)ᵀ * R‖ ≤ ‖R‖ := by
  open scoped Matrix.Norms.Frobenius in
  have hsq : ‖(approxBasisMatrix U)ᵀ * R‖ ^ 2 ≤ ‖R‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_cols, frobenius_norm_sq_eq_sum_cols]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    let rj : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (R.col j)
    have hentry : ∀ i : Fin l, ((approxBasisMatrix U)ᵀ * R) i j = ⟪U i, rj⟫_ℝ := by
      intro i
      rw [Matrix.mul_apply, inner_eq_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rfl
    have hnorm_rj : ‖rj‖ ^ 2 = ∑ t : Fin m, R t j ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
      rfl
    simp_rw [hentry]
    rw [← hnorm_rj]
    exact sum_sq_inner_le_norm_sq_of_orthonormal hU rj
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- **Ritz-matrix residual bound**: when `U` is orthonormal, the Rayleigh–Ritz matrix
`Uᵀ A U` differs from `approxEigenDiag lam` in Frobenius norm by at most
`residualFrobError A U lam`. -/
theorem norm_ritzMatrix_sub_approxEigenDiag_le {m l : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) {U : Fin l → EuclideanSpace ℝ (Fin m)}
    (hU : Orthonormal ℝ U) (lam : Fin l → ℝ) :
    open scoped Matrix.Norms.Frobenius in
    ‖(approxBasisMatrix U)ᵀ * A * approxBasisMatrix U - approxEigenDiag lam‖ ≤
      residualFrobError A U lam := by
  open scoped Matrix.Norms.Frobenius in
  have hident :
      (approxBasisMatrix U)ᵀ * A * approxBasisMatrix U - approxEigenDiag lam =
        (approxBasisMatrix U)ᵀ *
          (A * approxBasisMatrix U - approxBasisMatrix U * Matrix.diagonal lam) := by
    calc (approxBasisMatrix U)ᵀ * A * approxBasisMatrix U - approxEigenDiag lam
        = (approxBasisMatrix U)ᵀ * (A * approxBasisMatrix U) -
            ((approxBasisMatrix U)ᵀ * approxBasisMatrix U) * Matrix.diagonal lam := by
          rw [transpose_approxBasisMatrix_mul_self_eq_one_of_orthonormal hU, Matrix.one_mul,
            Matrix.mul_assoc, approxEigenDiag_def]
      _ = (approxBasisMatrix U)ᵀ *
            (A * approxBasisMatrix U - approxBasisMatrix U * Matrix.diagonal lam) := by
          rw [Matrix.mul_sub, Matrix.mul_assoc]
  rw [hident, residualFrobError_def]
  exact frobenius_norm_transpose_approxBasisMatrix_mul_le hU _

/-- Entrywise squared sum bound for the Ritz matrix residual of an orthonormal family `U`:
`∑ i, ∑ j, (⟪U i, A (U j)⟫ - δ_{ij} lam j)^2 ≤ residualFrobError A U lam ^ 2`. -/
theorem sum_sq_ritz_sub_diagonal_le {m l : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) {U : Fin l → EuclideanSpace ℝ (Fin m)}
    (hU : Orthonormal ℝ U) (lam : Fin l → ℝ) :
    ∑ i : Fin l, ∑ j : Fin l,
        (⟪U i, A.toEuclideanLin (U j)⟫_ℝ - if i = j then lam j else 0) ^ 2 ≤
      residualFrobError A U lam ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  have hsq := (sq_le_sq₀ (norm_nonneg _) (residualFrobError_nonneg A U lam)).2
    (norm_ritzMatrix_sub_approxEigenDiag_le A hU lam)
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul] at hsq
  have hlhs : ∑ i : Fin l, ∑ j : Fin l,
      (⟪U i, A.toEuclideanLin (U j)⟫_ℝ - if i = j then lam j else 0) ^ 2 =
      ∑ i : Fin l, ∑ j : Fin l,
        ((approxBasisMatrix U)ᵀ * A * approxBasisMatrix U - approxEigenDiag lam) i j *
          ((approxBasisMatrix U)ᵀ * A * approxBasisMatrix U - approxEigenDiag lam) i j := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hentry :
        ((approxBasisMatrix U)ᵀ * A * approxBasisMatrix U) i j =
          ⟪U i, A.toEuclideanLin (U j)⟫_ℝ := by
      rw [Matrix.mul_assoc, Matrix.mul_apply, inner_eq_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hcol := congrFun (mul_approxBasisMatrix_col A U j) k
      rw [Matrix.col_apply] at hcol
      rw [Matrix.transpose_apply, approxBasisMatrix_apply, hcol]
    have hdiag : approxEigenDiag lam i j = if i = j then lam j else 0 := by
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    simp only [Matrix.sub_apply, hentry, hdiag, sq]
  exact hlhs.symm ▸ hsq

/-- For a real symmetric matrix `A`, the Rayleigh–Ritz matrix `Uᵀ * A * U` is real symmetric. -/
theorem isHermitian_ritzMatrix {m l : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (U : Fin l → EuclideanSpace ℝ (Fin m)) :
    ((approxBasisMatrix U)ᵀ * A * approxBasisMatrix U).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    ← Matrix.conjTranspose_eq_transpose_of_trivial A, hA.eq, Matrix.mul_assoc]

/-- **Hoffman–Wielandt Ritz eigenvalue perturbation bound**: for any real symmetric matrix `A`
and any orthonormal column family `U : Fin l → EuclideanSpace ℝ (Fin m)`, the squared Euclidean
distance between the decreasingly sorted eigenvalues of the `l × l` Ritz matrix `Uᵀ * A * U` and
those of `approxEigenDiag lam` is at most `residualFrobError A U lam ^ 2`. -/
theorem sum_sq_eigenvalues₀_ritzMatrix_sub_le {m l : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian)
    {U : Fin l → EuclideanSpace ℝ (Fin m)} (hU : Orthonormal ℝ U) (lam : Fin l → ℝ)
    (hRitz : ((approxBasisMatrix U)ᵀ * A * approxBasisMatrix U).IsHermitian :=
      isHermitian_ritzMatrix hA U)
    (hDiag : (approxEigenDiag lam).IsHermitian := Matrix.isHermitian_diagonal lam) :
    ∑ j : Fin (Fintype.card (Fin l)), (hRitz.eigenvalues₀ j - hDiag.eigenvalues₀ j) ^ 2 ≤
      residualFrobError A U lam ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  have hhw := hRitz.sum_sq_eigenvalues₀_sub_le_frobenius_norm_sub_sq hDiag
  have hbound := (sq_le_sq₀ (norm_nonneg _) (residualFrobError_nonneg A U lam)).2
    (norm_ritzMatrix_sub_approxEigenDiag_le A hU lam)
  exact hhw.trans hbound

end SpectralGapAndRitz

/-! ### 4. End-to-End Power Iteration Error Convergence -/

section PowerIterationConvergence

private lemma eigenvalues_le_eigenvalues₀_zero_aux {m : ℕ} [NeZero m]
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) (i : Fin m) :
    hA.eigenvalues i ≤ hA.eigenvalues₀ 0 := by
  have hle : hA.eigenvalues₀ ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i) ≤
      hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
    hA.eigenvalues₀_antitone (Fin.zero_le _)
  simpa [Matrix.IsHermitian.eigenvalues] using hle

private lemma norm_sq_toEuclideanLin_sub_smul_le_of_posSemidef {m : ℕ} [NeZero m]
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosSemidef) (y : EuclideanSpace ℝ (Fin m)) :
    ‖A.toEuclideanLin y - hA.isHermitian.eigenvalues₀ 0 • y‖ ^ 2 ≤
      (hA.isHermitian.eigenvalues₀ 0) ^ 2 * ‖y‖ ^ 2 := by
  set μ₀ : ℝ := hA.isHermitian.eigenvalues₀ 0
  set b := hA.isHermitian.eigenvectorBasis
  have hexpand : A.toEuclideanLin y - μ₀ • y =
      ∑ i : Fin m, ((hA.isHermitian.eigenvalues i - μ₀) * ⟪b i, y⟫_ℝ) • b i := by
    have hrepr : y = ∑ i : Fin m, ⟪b i, y⟫_ℝ • b i := by
      simpa only [OrthonormalBasis.repr_apply_apply] using (b.sum_repr' y).symm
    conv_lhs => rw [hrepr]
    rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hA.isHermitian.toEuclideanLin_eigenvectorBasis, RCLike.ofReal_real_eq_id,
      id_eq, smul_smul, smul_smul, ← sub_smul]
    congr 1
    ring
  have hnorm_sq : ‖A.toEuclideanLin y - μ₀ • y‖ ^ 2 =
      ∑ i : Fin m, (hA.isHermitian.eigenvalues i - μ₀) ^ 2 * ⟪b i, y⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hexpand, b.orthonormal.inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (starRingEnd ℝ) ((hA.isHermitian.eigenvalues i - μ₀) * ⟪b i, y⟫_ℝ) =
      (hA.isHermitian.eigenvalues i - μ₀) * ⟪b i, y⟫_ℝ from rfl]
    ring
  have hy_sq : ‖y‖ ^ 2 = ∑ i : Fin m, ⟪b i, y⟫_ℝ ^ 2 := by
    simpa only [OrthonormalBasis.repr_apply_apply, Real.norm_eq_abs, sq_abs] using
      (b.sum_sq_norm_inner_right y).symm
  rw [hnorm_sq, hy_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hlo : 0 ≤ hA.isHermitian.eigenvalues i := hA.eigenvalues_nonneg i
  have hhi : hA.isHermitian.eigenvalues i ≤ μ₀ :=
    eigenvalues_le_eigenvalues₀_zero_aux hA.isHermitian i
  have hcoeff : (hA.isHermitian.eigenvalues i - μ₀) ^ 2 ≤ μ₀ ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)

/-- **Quantitative geometric bound on `rayleighResidualFrobError` for single-vector power
iteration**: under the spectral-gap hypotheses of `rayleighApprox_pow_geometric_bound`, the
Frobenius residual of the single normalized power iterate decays geometrically at rate
`(μ_sub / μ₀) ^ k`. -/
theorem rayleighResidualFrobError_pow_le {m : ℕ} [NeZero m]
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosSemidef)
    {u₀ : EuclideanSpace ℝ (Fin m)}
    (hμ₀_pos : 0 < hA.isHermitian.eigenvalues₀ 0)
    (hu₀ : ∃ i : Fin m, hA.isHermitian.eigenvalues i = hA.isHermitian.eigenvalues₀ 0 ∧
      ⟪hA.isHermitian.eigenvectorBasis i, u₀⟫_ℝ ≠ 0)
    {μ_sub : ℝ} (hμ_sub_nn : 0 ≤ μ_sub)
    (hgap : ∀ i : Fin m, hA.isHermitian.eigenvalues i < hA.isHermitian.eigenvalues₀ 0 →
      hA.isHermitian.eigenvalues i ≤ μ_sub)
    (k : ℕ) :
    let μ₀ := hA.isHermitian.eigenvalues₀ 0
    let E_top := Module.End.eigenspace A.toEuclideanLin μ₀
    let U_k : Fin 1 → EuclideanSpace ℝ (Fin m) := fun _ ↦ normalizeVec ((A.toEuclideanLin ^ k) u₀)
    rayleighResidualFrobError A U_k ≤
      μ₀ * (‖u₀ - E_top.starProjection u₀‖ / ‖E_top.starProjection u₀‖) *
        (μ_sub / μ₀) ^ k := by
  dsimp only
  set μ₀ := hA.isHermitian.eigenvalues₀ 0
  set E_top := Module.End.eigenspace A.toEuclideanLin μ₀
  set w := normalizeVec ((A.toEuclideanLin ^ k) u₀)
  set U_k : Fin 1 → EuclideanSpace ℝ (Fin m) := fun _ ↦ w
  have hp_mem : E_top.starProjection w ∈ E_top := Submodule.starProjection_apply_mem _ _
  have hp_eig : A.toEuclideanLin (E_top.starProjection w) = μ₀ • E_top.starProjection w :=
    Module.End.mem_eigenspace_iff.mp hp_mem
  have hres_split : A.toEuclideanLin w - μ₀ • w =
      A.toEuclideanLin (w - E_top.starProjection w) - μ₀ • (w - E_top.starProjection w) := by
    rw [map_sub, smul_sub, hp_eig]
    abel
  have hsq_chain : rayleighResidualFrobError A U_k ^ 2 ≤
      (μ₀ * (‖u₀ - E_top.starProjection u₀‖ / ‖E_top.starProjection u₀‖) *
        (μ_sub / μ₀) ^ k) ^ 2 := by
    rw [rayleighResidualFrobError_def, residualFrobError_sq_eq_sum, Fin.sum_univ_one]
    calc ‖A.toEuclideanLin w - rayleighApprox A w • w‖ ^ 2
        ≤ ‖A.toEuclideanLin w - μ₀ • w‖ ^ 2 :=
          rayleighApprox_minimizes_col_residual A w μ₀
      _ = ‖A.toEuclideanLin (w - E_top.starProjection w) -
            μ₀ • (w - E_top.starProjection w)‖ ^ 2 := by rw [hres_split]
      _ ≤ μ₀ ^ 2 * ‖w - E_top.starProjection w‖ ^ 2 :=
          norm_sq_toEuclideanLin_sub_smul_le_of_posSemidef hA (w - E_top.starProjection w)
      _ ≤ μ₀ ^ 2 *
            ((‖u₀ - E_top.starProjection u₀‖ ^ 2 / ‖E_top.starProjection u₀‖ ^ 2) *
              (μ_sub / μ₀) ^ (2 * k)) :=
          mul_le_mul_of_nonneg_left
            (norm_sq_sub_starProjection_pow_le hA hμ₀_pos hu₀ hμ_sub_nn hgap k)
            (sq_nonneg _)
      _ = (μ₀ * (‖u₀ - E_top.starProjection u₀‖ / ‖E_top.starProjection u₀‖) *
            (μ_sub / μ₀) ^ k) ^ 2 := by
          rw [mul_pow, mul_pow, div_pow, div_pow, ← pow_mul, mul_comm k 2]
          ring
  exact (sq_le_sq₀ (residualFrobError_nonneg _ _ _) (by positivity)).1 hsq_chain

/-- **End-to-end PCA convergence error theorem**: for any feature matrix
`X : Matrix (Fin m) (Fin n) ℝ` (`m ≠ 0`) with nonzero top covariance eigenvalue
`0 < hA.eigenvalues₀ 0` and any starting vector `u₀` with nonzero projection onto the top
eigenspace of `A = covMatrix X`, the normalized single-vector power iterates `U_k` form
orthonormal `m × 1` frames whose consecutive eigenvalue relative errors `Error₁` and Rayleigh
residual Frobenius errors `Error₂` both converge to `0`. -/
theorem tendsto_errors_powerIteration {m n : ℕ} [NeZero m]
    (X : Matrix (Fin m) (Fin n) ℝ) (u₀ : EuclideanSpace ℝ (Fin m))
    (hA : (covMatrix X).IsHermitian := isHermitian_covMatrix X)
    (hμ₀_pos : 0 < hA.eigenvalues₀ 0)
    (hu₀ : ∃ i : Fin m, hA.eigenvalues i = hA.eigenvalues₀ 0 ∧
      ⟪hA.eigenvectorBasis i, u₀⟫_ℝ ≠ 0) :
    let A := covMatrix X
    let U_k : ℕ → Fin 1 → EuclideanSpace ℝ (Fin m) :=
      fun k _ ↦ normalizeVec ((A.toEuclideanLin ^ k) u₀)
    let lam_k : ℕ → Fin 1 → ℝ := fun k j ↦ rayleighApprox A (U_k k j)
    (∀ k : ℕ, Orthonormal ℝ (U_k k)) ∧
      Filter.Tendsto (fun k ↦ eigenvalueRelError (lam_k (k + 1)) (lam_k k))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ rayleighResidualFrobError A (U_k k))
        Filter.atTop (nhds 0) := by
  dsimp only
  set A : Matrix (Fin m) (Fin m) ℝ := covMatrix X
  have hPSD : A.PosSemidef := posSemidef_covMatrix X
  set U_k : ℕ → Fin 1 → EuclideanSpace ℝ (Fin m) :=
    fun k _ ↦ normalizeVec ((A.toEuclideanLin ^ k) u₀)
  set lam_k : ℕ → Fin 1 → ℝ := fun k j ↦ rayleighApprox A (U_k k j)
  obtain ⟨hne_all, htend_ray⟩ := tendsto_rayleighApprox_pow hPSD hμ₀_pos hu₀
  have horth : ∀ k : ℕ, Orthonormal ℝ (U_k k) := by
    intro k
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i; fin_cases j
    simp only [↓reduceIte, real_inner_self_eq_norm_sq, U_k,
      norm_normalizeVec_of_ne_zero (hne_all k), one_pow]
  have herr1 : Filter.Tendsto (fun k ↦ eigenvalueRelError (lam_k (k + 1)) (lam_k k))
      Filter.atTop (nhds 0) := by
    let lamLim : Fin 1 → ℝ := fun _ ↦ hPSD.isHermitian.eigenvalues₀ 0
    have hlam_tend : Filter.Tendsto lam_k Filter.atTop (nhds lamLim) := by
      rw [tendsto_pi_nhds]
      intro j
      fin_cases j
      have heq : (fun k ↦ lam_k k 0) = fun k ↦ rayleighApprox A ((A.toEuclideanLin ^ k) u₀) := by
        ext k
        exact rayleighApprox_normalizeVec A _
      rw [heq]
      exact htend_ray
    have hlam_ne : lamLim ≠ 0 := by
      intro h0
      have h0' : hPSD.isHermitian.eigenvalues₀ 0 = 0 := congrFun h0 0
      exact hμ₀_pos.ne' h0'
    exact tendsto_eigenvalueRelError_zero lam_k lamLim hlam_tend hlam_ne
  have herr2 : Filter.Tendsto (fun k ↦ rayleighResidualFrobError A (U_k k))
      Filter.atTop (nhds 0) := by
    set μ₀ := hPSD.isHermitian.eigenvalues₀ 0
    set E_top := Module.End.eigenspace A.toEuclideanLin μ₀
    set S_lt := Finset.univ.filter (fun i : Fin m ↦ hPSD.isHermitian.eigenvalues i < μ₀)
    have hsub_exists : ∃ μ_sub : ℝ, 0 ≤ μ_sub ∧ μ_sub < μ₀ ∧
        ∀ i : Fin m, hPSD.isHermitian.eigenvalues i < μ₀ →
          hPSD.isHermitian.eigenvalues i ≤ μ_sub := by
      by_cases hne : S_lt.Nonempty
      · refine ⟨S_lt.sup' hne hPSD.isHermitian.eigenvalues, ?_, ?_, ?_⟩
        · obtain ⟨i, _⟩ := hne
          exact (hPSD.eigenvalues_nonneg i).trans
            (Finset.le_sup' hPSD.isHermitian.eigenvalues ‹_›)
        · exact (Finset.sup'_lt_iff hne).mpr fun i hi ↦ (Finset.mem_filter.mp hi).2
        · intro i hi
          exact Finset.le_sup' hPSD.isHermitian.eigenvalues
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        refine ⟨0, le_rfl, hμ₀_pos, fun i hi ↦ ?_⟩
        have hmem : i ∈ S_lt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        rw [hne] at hmem
        exact absurd hmem (Finset.notMem_empty i)
    obtain ⟨μ_sub, hμ_sub_nn, hμ_sub_lt, hgap⟩ := hsub_exists
    set C : ℝ := μ₀ * (‖u₀ - E_top.starProjection u₀‖ / ‖E_top.starProjection u₀‖)
    have htend_pow : Filter.Tendsto (fun k : ℕ ↦ (μ_sub / μ₀) ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hμ_sub_nn hμ₀_pos.le)
        ((div_lt_one hμ₀_pos).mpr hμ_sub_lt)
    have htend_rhs : Filter.Tendsto (fun k : ℕ ↦ C * (μ_sub / μ₀) ^ k) Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using htend_pow.const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_rhs
      (fun k ↦ residualFrobError_nonneg _ _ _)
      (fun k ↦ rayleighResidualFrobError_pow_le hPSD hμ₀_pos hu₀ hμ_sub_nn hgap k)
  exact ⟨horth, herr1, herr2⟩

end PowerIterationConvergence

/-! ### 5. Non-Vacuity Benchmark Witness on `Fin 2 × Fin 4` -/

section Witness

/-- **Non-vacuity benchmark witness on `Fin 2 × Fin 4`**: for the centered data matrix
`X = !![2, -2, 0, 0; 0, 0, 1, -1]` with covariance `A = covMatrix X = diagonal ![8, 2]`:
1. The exact orthonormal eigenbasis `U_exact = ![e₀, e₁]` with `lam_exact = ![8, 2]` achieves
   zero residual `residualFrobError A U_exact lam_exact = 0` and zero relative eigenvalue change.
2. The rotated orthonormal frame `U_approx = ![![4 / 5, 3 / 5], ![-3 / 5, 4 / 5]]` has Rayleigh
   quotients `![146 / 25, 104 / 25]`, strictly positive residual
   `rayleighResidualFrobError A U_approx ^ 2 = 10368 / 625`, strictly positive relative eigenvalue
   error `eigenvalueRelError lam_exact lam_approx ^ 2 = 1458 / 8033`, strict Ritz minimality over
   `lam_exact`, and nontrivial spectral gap bound with `sin θ = 3 / 5 > 0`. -/
theorem convergenceErrors_finTwo_witness :
    let X : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![2, -2, 0, 0], ![0, 0, 1, -1]]
    let A : Matrix (Fin 2) (Fin 2) ℝ := covMatrix X
    let U_exact : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
    let lam_exact : Fin 2 → ℝ := ![8, 2]
    let U_approx : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![(4 / 5 : ℝ), 3 / 5], WithLp.toLp 2 ![(-3 / 5 : ℝ), 4 / 5]]
    let lam_approx : Fin 2 → ℝ := fun j ↦ rayleighApprox A (U_approx j)
    Orthonormal ℝ U_exact ∧
      residualFrobError A U_exact lam_exact = 0 ∧
      eigenvalueRelError lam_exact lam_exact = 0 ∧
      Orthonormal ℝ U_approx ∧
      lam_approx = ![(146 / 25 : ℝ), 104 / 25] ∧
      rayleighResidualFrobError A U_approx ^ 2 = 10368 / 625 ∧
      0 < rayleighResidualFrobError A U_approx ∧
      eigenvalueRelError lam_exact lam_approx ^ 2 = 1458 / 8033 ∧
      0 < eigenvalueRelError lam_exact lam_approx ∧
      rayleighResidualFrobError A U_approx < residualFrobError A U_approx lam_exact ∧
      ∃ (hA : A.IsHermitian) (i₀ : Fin 2),
        0 < hA.eigengap (lam_approx 0) i₀ ∧
        Real.sin (Submodule.vecAngle ℝ (U_approx 0) (hA.eigenvectorBasis i₀)) = 3 / 5 ∧
        Real.sin (Submodule.vecAngle ℝ (U_approx 0) (hA.eigenvectorBasis i₀)) ≤
          rayleighResidualFrobError A U_approx / hA.eigengap (lam_approx 0) i₀ := by
  dsimp only
  set X : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![2, -2, 0, 0], ![0, 0, 1, -1]]
  set A : Matrix (Fin 2) (Fin 2) ℝ := covMatrix X
  set U_exact : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
  set lam_exact : Fin 2 → ℝ := ![8, 2]
  set U_approx : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![(4 / 5 : ℝ), 3 / 5], WithLp.toLp 2 ![(-3 / 5 : ℝ), 4 / 5]]
  set lam_approx : Fin 2 → ℝ := fun j ↦ rayleighApprox A (U_approx j)
  have hcov : A = Matrix.diagonal ![(8 : ℝ), 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, covMatrix_apply, X, Fin.sum_univ_four] <;> norm_num
  have hU_exact_orth : Orthonormal ℝ U_exact := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [U_exact, inner_eq_dotProduct, dotProduct]
  have hres_exact : residualFrobError A U_exact lam_exact = 0 := by
    rw [residualFrobError_eq_zero_iff]
    intro j
    apply WithLp.ofLp_injective 2
    ext i
    rw [hcov]
    fin_cases j <;> fin_cases i <;>
      simp [U_exact, lam_exact, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have herr1_exact : eigenvalueRelError lam_exact lam_exact = 0 :=
    eigenvalueRelError_self lam_exact
  have hU_approx_orth : Orthonormal ℝ U_approx := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      (rw [inner_eq_dotProduct, dotProduct, Fin.sum_univ_two]; simp [U_approx]; norm_num)
  have hU_approx_norm : ∀ j : Fin 2, ‖U_approx j‖ = 1 :=
    fun j ↦ hU_approx_orth.1 j
  have hAU0 : A.toEuclideanLin (U_approx 0) = WithLp.toLp 2 ![(32 / 5 : ℝ), 6 / 5] := by
    apply WithLp.ofLp_injective 2
    ext i
    rw [hcov]
    fin_cases i <;>
      (simp [U_approx, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal];
        norm_num)
  have hAU1 : A.toEuclideanLin (U_approx 1) = WithLp.toLp 2 ![(-24 / 5 : ℝ), 8 / 5] := by
    apply WithLp.ofLp_injective 2
    ext i
    rw [hcov]
    fin_cases i <;>
      (simp [U_approx, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal];
        norm_num)
  have hlam0 : lam_approx 0 = 146 / 25 := by
    simp only [lam_approx, rayleighApprox_def, hU_approx_norm 0, one_pow, div_one, hAU0]
    rw [inner_eq_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [U_approx]; norm_num
  have hlam1 : lam_approx 1 = 104 / 25 := by
    simp only [lam_approx, rayleighApprox_def, hU_approx_norm 1, one_pow, div_one, hAU1]
    rw [inner_eq_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [U_approx]; norm_num
  have hlam_vec : lam_approx = ![(146 / 25 : ℝ), 104 / 25] := by
    ext j
    fin_cases j
    · exact hlam0
    · exact hlam1
  have hres_sq_approx : rayleighResidualFrobError A U_approx ^ 2 = 10368 / 625 := by
    rw [rayleighResidualFrobError_def, residualFrobError_sq_eq_sum, Fin.sum_univ_two,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    change (‖(A.toEuclideanLin (U_approx 0) - lam_approx 0 • U_approx 0) 0‖ ^ 2 +
        ‖(A.toEuclideanLin (U_approx 0) - lam_approx 0 • U_approx 0) 1‖ ^ 2) +
      (‖(A.toEuclideanLin (U_approx 1) - lam_approx 1 • U_approx 1) 0‖ ^ 2 +
        ‖(A.toEuclideanLin (U_approx 1) - lam_approx 1 • U_approx 1) 1‖ ^ 2) = 10368 / 625
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hAU0, hAU1, hlam0, hlam1]
    simp [U_approx]
    norm_num
  have hres_approx_pos : 0 < rayleighResidualFrobError A U_approx := by
    have hsq_pos : 0 < rayleighResidualFrobError A U_approx ^ 2 := by
      rw [hres_sq_approx]; norm_num
    exact lt_of_le_of_ne (residualFrobError_nonneg _ _ _) fun h0 ↦ by
      rw [← h0, zero_pow two_ne_zero] at hsq_pos
      exact lt_irrefl 0 hsq_pos
  have herr1_sq : eigenvalueRelError lam_exact lam_approx ^ 2 = 1458 / 8033 := by
    have hlam_ne : ∃ j : Fin 2, lam_approx j ≠ 0 := ⟨0, by rw [hlam0]; norm_num⟩
    rw [eigenvalueRelError_sq_eq lam_exact lam_approx hlam_ne, Fin.sum_univ_two, Fin.sum_univ_two,
      hlam0, hlam1]
    simp [lam_exact]
    norm_num
  have herr1_pos : 0 < eigenvalueRelError lam_exact lam_approx := by
    have hsq_pos : 0 < eigenvalueRelError lam_exact lam_approx ^ 2 := by
      rw [herr1_sq]; norm_num
    exact lt_of_le_of_ne (eigenvalueRelError_nonneg _ _) fun h0 ↦ by
      rw [← h0, zero_pow two_ne_zero] at hsq_pos
      exact lt_irrefl 0 hsq_pos
  have hritz_strict :
      rayleighResidualFrobError A U_approx < residualFrobError A U_approx lam_exact := by
    have hres_exact_lam_sq : residualFrobError A U_approx lam_exact ^ 2 = 648 / 25 := by
      rw [residualFrobError_sq_eq_sum, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hAU0, hAU1]
      simp [U_approx, lam_exact]
      norm_num
    have hsq_lt : rayleighResidualFrobError A U_approx ^ 2 <
        residualFrobError A U_approx lam_exact ^ 2 := by
      rw [hres_sq_approx, hres_exact_lam_sq]; norm_num
    exact (sq_lt_sq₀ (residualFrobError_nonneg _ _ _) (residualFrobError_nonneg _ _ _)).1 hsq_lt
  have hA : A.IsHermitian := isHermitian_covMatrix X
  have htrA : A.trace = 10 := by
    rw [hcov, Matrix.trace_diagonal, Fin.sum_univ_two]
    norm_num
  have hdetA : A.det = 16 := by
    rw [hcov, Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num
  have htr : hA.eigenvalues 0 + hA.eigenvalues 1 = 10 := by
    have h := hA.trace_eq_sum_eigenvalues
    rw [htrA, Fin.sum_univ_two] at h
    exact_mod_cast h.symm
  have hdet : hA.eigenvalues 0 * hA.eigenvalues 1 = 16 := by
    have h := hA.det_eq_prod_eigenvalues
    rw [hdetA, Fin.prod_univ_two] at h
    exact_mod_cast h.symm
  have hquad : (hA.eigenvalues 0 - 8) * (hA.eigenvalues 0 - 2) = 0 := by
    calc (hA.eigenvalues 0 - 8) * (hA.eigenvalues 0 - 2)
        = hA.eigenvalues 0 ^ 2 - 10 * hA.eigenvalues 0 + 16 := by ring
      _ = hA.eigenvalues 0 ^ 2 - (hA.eigenvalues 0 + hA.eigenvalues 1) * hA.eigenvalues 0 +
            hA.eigenvalues 0 * hA.eigenvalues 1 := by rw [htr, hdet]
      _ = 0 := by ring
  have heig_pair : ∃ i₀ i₁ : Fin 2, i₀ ≠ i₁ ∧ Finset.univ.erase i₀ = {i₁} ∧
      hA.eigenvalues i₀ = 8 ∧ hA.eigenvalues i₁ = 2 := by
    rcases mul_eq_zero.mp hquad with h8 | h2
    · have hl0 : hA.eigenvalues 0 = 8 := sub_eq_zero.mp h8
      exact ⟨0, 1, by decide, by decide, hl0, by linarith⟩
    · have hl0 : hA.eigenvalues 0 = 2 := sub_eq_zero.mp h2
      exact ⟨1, 0, by decide, by decide, by linarith, hl0⟩
  obtain ⟨i₀, i₁, hi01, herase, heig0, heig1⟩ := heig_pair
  have hgap_val : hA.eigengap (lam_approx 0) i₀ = 96 / 25 := by
    refine le_antisymm ?_ ?_
    · exact (hA.eigengap_le _ i₀ hi01.symm).trans_eq (by rw [heig1, hlam0]; norm_num)
    · rw [hA.le_eigengap_iff]
      intro j hj
      have hj_eq : j = i₁ := by
        have hj_mem : j ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
        rw [herase, Finset.mem_singleton] at hj_mem
        exact hj_mem
      rw [hj_eq, heig1, hlam0]
      norm_num
  have hgap_pos : 0 < hA.eigengap (lam_approx 0) i₀ := by
    rw [hgap_val]; norm_num
  have hsin_val :
      Real.sin (Submodule.vecAngle ℝ (U_approx 0) (hA.eigenvectorBasis i₀)) = 3 / 5 := by
    set b₀ := hA.eigenvectorBasis i₀
    have hb₀_eig : A.toEuclideanLin b₀ = (8 : ℝ) • b₀ := by
      have h := hA.toEuclideanLin_eigenvectorBasis i₀
      rw [heig0, RCLike.ofReal_real_eq_id, id_eq] at h
      exact h
    have hb₀1 : b₀ 1 = 0 := by
      have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hb₀_eig
      change (A *ᵥ b₀.ofLp) 1 = 8 * b₀ 1 at hc1
      rw [hcov, Matrix.mulVec_diagonal] at hc1
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc1
      linarith
    have hb₀_sq : b₀ 0 ^ 2 = 1 := by
      have hn : ‖b₀‖ ^ 2 = 1 := by rw [hA.eigenvectorBasis.norm_eq_one i₀, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hb₀1] at hn
      simpa [Real.norm_eq_abs, sq_abs] using hn
    have hproj : (Submodule.span ℝ {b₀}).starProjection (U_approx 0) =
        WithLp.toLp 2 ![(4 / 5 : ℝ), 0] := by
      rw [Submodule.starProjection_unit_singleton ℝ (hA.eigenvectorBasis.norm_eq_one i₀)]
      have hinner : ⟪b₀, U_approx 0⟫_ℝ = b₀ 0 * (4 / 5) := by
        rw [inner_eq_dotProduct, dotProduct, Fin.sum_univ_two, hb₀1]
        simp [U_approx]
      change ⟪b₀, U_approx 0⟫_ℝ • b₀ = WithLp.toLp 2 ![(4 / 5 : ℝ), 0]
      rw [hinner]
      apply WithLp.ofLp_injective 2
      ext i
      fin_cases i
      · change (b₀ 0 * (4 / 5)) * b₀ 0 = 4 / 5
        calc b₀ 0 * (4 / 5) * b₀ 0 = b₀ 0 ^ 2 * (4 / 5) := by ring
          _ = 4 / 5 := by rw [hb₀_sq, one_mul]
      · change (b₀ 0 * (4 / 5)) * b₀ 1 = 0
        rw [hb₀1, mul_zero]
    have hu0_ne : U_approx 0 ≠ 0 := by
      intro h0
      have hn := hU_approx_norm 0
      rw [h0, norm_zero] at hn
      exact zero_ne_one hn
    rw [Submodule.sin_vecAngle_eq ℝ hu0_ne (hA.eigenvectorBasis.orthonormal.ne_zero i₀),
      hU_approx_norm 0, div_one, hproj]
    have hdiff : U_approx 0 - WithLp.toLp 2 ![(4 / 5 : ℝ), 0] =
        WithLp.toLp 2 ![(0 : ℝ), 3 / 5] := by
      apply WithLp.ofLp_injective 2
      ext i
      fin_cases i <;> simp [U_approx]
    rw [hdiff]
    have hsq_diff : ‖WithLp.toLp 2 ![(0 : ℝ), (3 / 5 : ℝ)]‖ ^ 2 = (3 / 5 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1 hsq_diff
  have hgap_bound : Real.sin (Submodule.vecAngle ℝ (U_approx 0) (hA.eigenvectorBasis i₀)) ≤
      rayleighResidualFrobError A U_approx / hA.eigengap (lam_approx 0) i₀ :=
    sin_vecAngle_le_residualFrobError_div_eigengap hA U_approx
      (fun j ↦ rayleighApprox A (U_approx j)) (hU_approx_norm 0) i₀ hgap_pos
  exact ⟨hU_exact_orth, hres_exact, herr1_exact, hU_approx_orth, hlam_vec,
    hres_sq_approx, hres_approx_pos, herr1_sq, herr1_pos, hritz_strict,
    ⟨hA, i₀, hgap_pos, hsin_val, hgap_bound⟩⟩

end Witness

end Papers.arxiv_1602_08800
