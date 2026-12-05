module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly Bulgakov, "Iterative Aggregation
   Method for Solving Principal Component Analysis Problems", arXiv:1602.08800 (v1),
   https://arxiv.org/abs/1602.08800. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.Statistics.Clustering.KMeans
public import PaperLib.Statistics.Clustering.Standardization
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.SampleSecondMoment

import PaperLib.Analysis.Matrix.RayleighBound
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.HoffmanWielandt

/-!
# Data Centering, Covariance Matrices, PCA Optimality, and Cluster Aggregation

Formalization of the principal component analysis problem formulation and cluster-based
aggregation model from Vitaly Bulgakov, *Iterative Aggregation Method for Solving Principal
Component Analysis Problems* (`arXiv:1602.08800v1`), under standard Lean axioms.

## Main declarations

- **Section 2 (PCA problem formulation)**:
  - `Papers.arxiv_1602_08800.IsCenteredData`,
    `Papers.arxiv_1602_08800.isCenteredData_iff_sampleMean_row_eq_zero`: row-centering predicate
    and equivalence with vanishing empirical sample means on nonempty samples.
  - `Papers.arxiv_1602_08800.covMatrix`,
    `Papers.arxiv_1602_08800.isHermitian_covMatrix`,
    `Papers.arxiv_1602_08800.posSemidef_covMatrix`,
    `Papers.arxiv_1602_08800.covMatrix_eq_card_smul_sampleCovariance`,
    `Papers.arxiv_1602_08800.trace_covMatrix_eq_frobenius_sq`,
    `Papers.arxiv_1602_08800.eigenvalues₀_covMatrix_eq_sq_singularValues`: unnormalized
    covariance matrix `X * Xᵀ`, symmetry, positive semidefiniteness, scaling relation to
    `Matrix.sampleCovariance`, trace–Frobenius identity, and identification of ordered eigenvalues
    with squared singular values of `X`.
  - `Papers.arxiv_1602_08800.IsEigenpair`,
    `Papers.arxiv_1602_08800.isEigenpair_eigenvectorBasis`,
    `Papers.arxiv_1602_08800.eckart_young_pca_optimality`: matrix eigenpairs and the
    Eckart–Young low-rank optimality bridge via `Matrix.truncatedSVD`.
- **Section 3 (Aggregation model)**:
  - `Papers.arxiv_1602_08800.clusterCentroid`,
    `Papers.arxiv_1602_08800.clusterCentroid_eq_finset_centroid`,
    `Papers.arxiv_1602_08800.aggregatorMatrix`,
    `Papers.arxiv_1602_08800.aggDataMatrix`,
    `Papers.arxiv_1602_08800.aggDataMatrix_col_eq_clusterCentroid`,
    `Papers.arxiv_1602_08800.sum_card_smul_clusterCentroid_eq_zero_of_isCenteredData`: cluster
    centroids, aggregator matrix `R`, aggregated data matrix `X₀ = X * R`, and total-moment
    centering conservation.
  - `Papers.arxiv_1602_08800.aggCovMatrix`,
    `Papers.arxiv_1602_08800.aggCovMatrix_eq_mul_aggregator`,
    `Papers.arxiv_1602_08800.aggCovMatrix_mulVec_eq`,
    `Papers.arxiv_1602_08800.isHermitian_aggCovMatrix`,
    `Papers.arxiv_1602_08800.posSemidef_aggCovMatrix`,
    `Papers.arxiv_1602_08800.rank_aggCovMatrix_le`: aggregated covariance matrix `A₀ = X₀ * X₀ᵀ`,
    factored matrix-vector action, symmetry, positive semidefiniteness, and rank bound `≤ min m n₀`.
  - `Papers.arxiv_1602_08800.posSemidef_aggregator_mul_transpose`,
    `Papers.arxiv_1602_08800.aggregator_mul_transpose_le_one`,
    `Papers.arxiv_1602_08800.aggCovMatrix_le_covMatrix`,
    `Papers.arxiv_1602_08800.eigenvalues₀_aggCovMatrix_le`,
    `Papers.arxiv_1602_08800.trace_aggCovMatrix_le`,
    `Papers.arxiv_1602_08800.trace_aggCovMatrix_add_partitionWCSS_le_trace_covMatrix`,
    `Papers.arxiv_1602_08800.sum_sq_eigenvalues₀_covMatrix_sub_aggCovMatrix_le`: Loewner
    sandwich `0 ≤ R * Rᵀ ≤ 1` and `0 ≤ A₀ ≤ A`, ordered eigenvalue domination, trace and WCSS
    inequality, and Hoffman–Wielandt spectral stability.
  - `Papers.arxiv_1602_08800.clusterAggregation_fin2_fin4_witness`: concrete `2 × 4` centered
    benchmark with `3` clusters exhibiting exact diagonal covariance matrices, strict rank drop
    `1 < 2`, and Loewner domination.

## Source correspondence

From `aggregation_pca.tex` (`arXiv:1602.08800v1`):
- Section 2, compiled Eq. (1)–(2): `IsCenteredData`, `covMatrix`, `IsEigenpair`, and
  `eckart_young_pca_optimality`.
- Section 3, compiled Eq. (3)–(6): `clusterCentroid`, `aggregatorMatrix`, `aggDataMatrix`,
  `aggCovMatrix`, `aggCovMatrix_eq_mul_aggregator`, `aggCovMatrix_mulVec_eq`, Loewner and spectral
  comparison theorems, and `clusterAggregation_fin2_fin4_witness`.

## Formalization notes

See `README.md` (`## Formalization Notes`). None for Sections 2–3.
-/

@[expose] public section

open scoped Matrix MatrixOrder InnerProductSpace

namespace Papers.arxiv_1602_08800

/-! ### 1. Centered Data, Covariance Matrix, Eigenpairs, and Eckart–Young PCA Optimality -/

section CenteredAndCovariance

/-- Predicate asserting that every feature row of `X : Matrix (Fin m) (Fin n) ℝ` has sum zero,
representing data points centered around the origin. -/
def IsCenteredData {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ i : Fin m, ∑ j : Fin n, X i j = 0

/-- Definitional equality for `IsCenteredData`. -/
theorem isCenteredData_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    IsCenteredData X = (∀ i : Fin m, ∑ j : Fin n, X i j = 0) :=
  rfl

/-- Characterization of `IsCenteredData`. -/
@[simp, grind =]
theorem isCenteredData_iff {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    IsCenteredData X ↔ ∀ i : Fin m, ∑ j : Fin n, X i j = 0 :=
  Iff.rfl

/-- The zero data matrix is centered. -/
theorem isCenteredData_zero (m n : ℕ) : IsCenteredData (0 : Matrix (Fin m) (Fin n) ℝ) := by
  simp

/-- On nonempty sample sizes `[NeZero n]`, a data matrix is centered if and only if every row has
empirical sample mean zero. -/
theorem isCenteredData_iff_sampleMean_row_eq_zero {m n : ℕ} [NeZero n]
    (X : Matrix (Fin m) (Fin n) ℝ) :
    IsCenteredData X ↔ ∀ i : Fin m, ProbabilityTheory.sampleMean (X i) = 0 := by
  have hn : (Fintype.card (Fin n) : ℝ) ≠ 0 := by
    simpa only [Fintype.card_fin] using Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp only [isCenteredData_iff, ProbabilityTheory.sampleMean_apply, div_eq_zero_iff, hn,
    or_false]

/-- The unnormalized covariance (Gram) matrix `X * Xᵀ : Matrix (Fin m) (Fin m) ℝ` of an `m × n`
real data matrix `X` whose `n` columns are sample vectors in `ℝ^m`. -/
def covMatrix {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  X * Xᵀ

/-- Definitional formula for `covMatrix`. -/
theorem covMatrix_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    covMatrix X = X * Xᵀ :=
  rfl

/-- Entrywise formula for `covMatrix`. -/
@[simp, grind =]
theorem covMatrix_apply {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (i j : Fin m) :
    covMatrix X i j = ∑ k : Fin n, X i k * X j k := by
  simp [covMatrix_def, Matrix.mul_apply]

/-- Over `ℝ`, the covariance matrix `X * Xᵀ` coincides with `X * Xᴴ`. -/
theorem covMatrix_eq_mul_conjTranspose {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    covMatrix X = X * Xᴴ := by
  rw [covMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- The covariance matrix `covMatrix X` is real symmetric (`IsHermitian`). -/
theorem isHermitian_covMatrix {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    (covMatrix X).IsHermitian := by
  rw [covMatrix_eq_mul_conjTranspose]
  exact Matrix.isHermitian_mul_conjTranspose_self X

/-- The covariance matrix `covMatrix X` is positive semidefinite. -/
theorem posSemidef_covMatrix {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    (covMatrix X).PosSemidef := by
  rw [covMatrix_eq_mul_conjTranspose]
  exact Matrix.posSemidef_self_mul_conjTranspose X

/-- In the Loewner order, `0 ≤ covMatrix X`. -/
theorem covMatrix_nonneg {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ covMatrix X :=
  (posSemidef_covMatrix X).nonneg

/-- `covMatrix X` equals the sample size times `X.sampleCovariance` (including when `n = 0`,
where both sides vanish). -/
theorem covMatrix_eq_card_smul_sampleCovariance {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    covMatrix X = (Fintype.card (Fin n) : ℝ) • X.sampleCovariance := by
  rw [Matrix.sampleCovariance_def, covMatrix_eq_mul_conjTranspose, smul_smul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i j
    simp [Matrix.mul_apply]
  · have hcard : (Fintype.card (Fin n) : ℝ) ≠ 0 := by
      rw [Fintype.card_fin]
      exact Nat.cast_ne_zero.mpr hn.ne'
    rw [mul_one_div_cancel hcard, one_smul]

open scoped Matrix.Norms.Frobenius in
/-- The trace of `covMatrix X` equals the squared Frobenius norm of `X`. -/
theorem trace_covMatrix_eq_frobenius_sq {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    (covMatrix X).trace = ‖X‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.trace_mul_comm, ← covMatrix_eq_mul_conjTranspose]

/-- The composition `X.toEuclideanLin ∘ₗ LinearMap.adjoint X.toEuclideanLin` equals the Euclidean
operator of `covMatrix X`. -/
theorem toEuclideanLin_comp_adjoint_eq_covMatrix {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    X.toEuclideanLin ∘ₗ LinearMap.adjoint X.toEuclideanLin = (covMatrix X).toEuclideanLin := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Matrix.toEuclideanLin,
    ← Matrix.toLpLin_mul_same, ← covMatrix_eq_mul_conjTranspose]

/-- The decreasingly sorted eigenvalues of `covMatrix X` equal the squared singular values of
`X.toEuclideanLin`. -/
theorem eigenvalues₀_covMatrix_eq_sq_singularValues {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (hA : (covMatrix X).IsHermitian := isHermitian_covMatrix X)
    (i : Fin (Fintype.card (Fin m))) :
    hA.eigenvalues₀ i = ((Matrix.toEuclideanLin X).singularValues i) ^ 2 := by
  have hm : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = Fintype.card (Fin m) :=
    finrank_euclideanSpace
  have hsq := (Matrix.toEuclideanLin X).sq_singularValues_eq_eigenvalues_self_comp_adjoint hm
    (i := (i : ℕ)) i.isLt
  have hcongr := LinearMap.IsSymmetric.eigenvalues_congr
    (toEuclideanLin_comp_adjoint_eq_covMatrix X)
    (Matrix.toEuclideanLin X).isSymmetric_self_comp_adjoint
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA) hm
  rw [hsq, hcongr]
  rfl

/-- Every decreasingly sorted eigenvalue of `covMatrix X` is nonnegative. -/
theorem eigenvalues₀_covMatrix_nonneg {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (hA : (covMatrix X).IsHermitian := isHermitian_covMatrix X)
    (i : Fin (Fintype.card (Fin m))) :
    0 ≤ hA.eigenvalues₀ i := by
  rw [eigenvalues₀_covMatrix_eq_sq_singularValues X hA i]
  exact sq_nonneg _

/-- `Fin m`-indexed variant of `eigenvalues₀_covMatrix_eq_sq_singularValues`. -/
theorem eigenvalues₀_fin_covMatrix_eq_sq_singularValues {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (hA : (covMatrix X).IsHermitian := isHermitian_covMatrix X) (i : Fin m) :
    hA.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm i) =
      ((Matrix.toEuclideanLin X).singularValues i) ^ 2 := by
  simpa only [Fin.val_cast] using
    eigenvalues₀_covMatrix_eq_sq_singularValues X hA (Fin.cast (Fintype.card_fin m).symm i)

/-- For nonempty feature dimension `[NeZero m]`, the largest eigenvalue of `covMatrix X` is
bounded above by the trace of `covMatrix X`. -/
theorem principal_eigenvalue_covMatrix_le_trace {m n : ℕ} [NeZero m]
    (X : Matrix (Fin m) (Fin n) ℝ) (hA : (covMatrix X).IsHermitian := isHermitian_covMatrix X) :
    hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ (covMatrix X).trace :=
  (posSemidef_covMatrix X).eigenvalues₀_zero_le_trace

/-- For nonempty feature dimension `[NeZero m]`, the Rayleigh form of `covMatrix X` is bounded
above by the largest eigenvalue times squared Euclidean norm. -/
theorem rayleigh_covMatrix_le_eigenvalues₀_zero {m n : ℕ} [NeZero m]
    (X : Matrix (Fin m) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin m))
    (hA : (covMatrix X).IsHermitian := isHermitian_covMatrix X) :
    ⟪v, (covMatrix X).toEuclideanLin v⟫_ℝ ≤
      hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * ‖v‖ ^ 2 :=
  hA.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq v

end CenteredAndCovariance

section EigenpairsAndEckartYoung

/-- Predicate asserting that `(lam, phi)` is an eigenpair of `A : Matrix (Fin m) (Fin m) ℝ`,
meaning `phi ≠ 0` and `A.toEuclideanLin phi = lam • phi`. -/
def IsEigenpair {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (lam : ℝ)
    (phi : EuclideanSpace ℝ (Fin m)) : Prop :=
  phi ≠ 0 ∧ A.toEuclideanLin phi = lam • phi

/-- Definitional equality for `IsEigenpair`. -/
theorem isEigenpair_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (lam : ℝ)
    (phi : EuclideanSpace ℝ (Fin m)) :
    IsEigenpair A lam phi = (phi ≠ 0 ∧ A.toEuclideanLin phi = lam • phi) :=
  rfl

/-- Characterization of `IsEigenpair`. -/
@[simp, grind =]
theorem isEigenpair_iff {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (lam : ℝ)
    (phi : EuclideanSpace ℝ (Fin m)) :
    IsEigenpair A lam phi ↔ phi ≠ 0 ∧ A.toEuclideanLin phi = lam • phi :=
  Iff.rfl

/-- Every vector in the orthonormal eigenbasis `hA.eigenvectorBasis` of a real symmetric matrix
`A` forms an eigenpair with its corresponding eigenvalue `hA.eigenvalues k`. -/
theorem isEigenpair_eigenvectorBasis {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (k : Fin m) :
    IsEigenpair A (hA.eigenvalues k) (hA.eigenvectorBasis k) := by
  refine ⟨hA.eigenvectorBasis.orthonormal.ne_zero k, ?_⟩
  apply (WithLp.ofLp_injective 2)
  simpa only [Matrix.toLpLin_apply, WithLp.ofLp_smul] using hA.mulVec_eigenvectorBasis k

/-- The tail sum of squared singular values of `X` from index `k` onward equals the tail sum of
decreasingly sorted eigenvalues of `covMatrix X` from index `k` onward. -/
theorem sum_sq_singularValues_tail_eq_sum_eigenvalues₀_covMatrix {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (k : ℕ)
    (hA : (covMatrix X).IsHermitian := isHermitian_covMatrix X) :
    ∑ j ∈ Finset.univ.filter
        (fun j : Fin (min (Fintype.card (Fin n)) (Fintype.card (Fin m))) ↦ k ≤ (j : ℕ)),
      ((Matrix.toEuclideanLin X).singularValues j) ^ 2 =
    ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin m)) ↦ k ≤ (j : ℕ)),
      hA.eigenvalues₀ j := by
  have hle : min (Fintype.card (Fin n)) (Fintype.card (Fin m)) ≤ Fintype.card (Fin m) :=
    Nat.min_le_right _ _
  refine Finset.sum_bij_ne_zero (fun j _ _ ↦ Fin.castLE hle j) ?_ ?_ ?_ ?_
  · intro j hj _
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castLE] using hj
  · intro _ _ _ _ _ _ h
    exact Fin.castLE_injective hle h
  · intro i hi hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have him : (i : ℕ) < Fintype.card (Fin m) := i.isLt
    have hin : (i : ℕ) < Fintype.card (Fin n) := by
      by_contra hge
      rw [not_lt] at hge
      have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) ≤ (i : ℕ) := by
        simpa only [finrank_euclideanSpace] using hge
      have hsv : (Matrix.toEuclideanLin X).singularValues i = 0 :=
        LinearMap.singularValues_of_finrank_le _ hfin
      have heig := eigenvalues₀_covMatrix_eq_sq_singularValues X hA i
      rw [hsv, zero_pow two_ne_zero] at heig
      exact hne heig
    refine ⟨⟨i, lt_min hin him⟩, ?_, ?_, by ext; rfl⟩
    · simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hi
    · simpa only [← eigenvalues₀_covMatrix_eq_sq_singularValues X hA i] using hne
  · intro j _ _
    exact (eigenvalues₀_covMatrix_eq_sq_singularValues X hA (Fin.castLE hle j)).symm

/-- **Eckart–Young PCA optimality bridge**: for any `k : ℕ`, the rank-`k` truncated SVD
approximant `X.truncatedSVD k` has rank at most `k`, minimizes the Frobenius approximation error
among all matrices of rank at most `k`, attains exact squared Frobenius error equal to the tail sum
of covariance eigenvalues `∑_{j ≥ k} λ_j(covMatrix X)`, and achieves spectral operator norm error
equal to the `k`-th singular value of `X`. -/
theorem eckart_young_pca_optimality {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (k : ℕ)
    (hA : (covMatrix X).IsHermitian := isHermitian_covMatrix X) :
    (X.truncatedSVD k).rank ≤ k ∧
      (open scoped Matrix.Norms.Frobenius in
        ∀ B : Matrix (Fin m) (Fin n) ℝ, B.rank ≤ k →
          ‖X - X.truncatedSVD k‖ ^ 2 ≤ ‖X - B‖ ^ 2) ∧
      (open scoped Matrix.Norms.Frobenius in
        ‖X - X.truncatedSVD k‖ ^ 2 =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin m)) ↦ k ≤ (j : ℕ)),
            hA.eigenvalues₀ j) ∧
      (open scoped Matrix.Norms.L2Operator in
        ‖X - X.truncatedSVD k‖ = (Matrix.toEuclideanLin X).singularValues k) := by
  refine ⟨X.rank_truncatedSVD_le k, ?_, ?_, X.l2_opNorm_sub_truncatedSVD k⟩
  · intro B hB
    rw [X.frobenius_norm_sub_truncatedSVD_sq k]
    exact Matrix.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le X hB
  · rw [X.frobenius_norm_sub_truncatedSVD_sq k]
    exact sum_sq_singularValues_tail_eq_sum_eigenvalues₀_covMatrix X k hA

end EigenpairsAndEckartYoung

/-! ### 2. Cluster Centroids, Aggregator Matrix, and Aggregated Covariance Model -/

section AggregationModel

/-- Empirical centroid of the columns of `X : Matrix (Fin m) (Fin n) ℝ` indexed by a cluster
`C : Finset (Fin n)`, returning `0` on the empty cluster via totalized inversion. -/
noncomputable def clusterCentroid {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (C : Finset (Fin n)) :
    Fin m → ℝ :=
  ((C.card : ℝ)⁻¹) • ∑ i ∈ C, X.col i

/-- Definitional formula for `clusterCentroid`. -/
theorem clusterCentroid_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (C : Finset (Fin n)) :
    clusterCentroid X C = ((C.card : ℝ)⁻¹) • ∑ i ∈ C, X.col i :=
  rfl

/-- Coordinatewise evaluation of `clusterCentroid`. -/
@[simp, grind =]
theorem clusterCentroid_apply {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (C : Finset (Fin n))
    (r : Fin m) :
    clusterCentroid X C r = (C.card : ℝ)⁻¹ * ∑ i ∈ C, X r i := by
  simp [clusterCentroid_def, Finset.sum_apply]

/-- The cluster centroid of the empty cluster vanishes. -/
@[simp, grind =]
theorem clusterCentroid_empty {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    clusterCentroid X ∅ = 0 := by
  simp [clusterCentroid_def]

/-- For a nonempty cluster `C`, `clusterCentroid X C` coincides with Mathlib's affine centroid
`C.centroid ℝ (fun i r ↦ X r i)`. -/
theorem clusterCentroid_eq_finset_centroid {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {C : Finset (Fin n)} (hC : C.Nonempty) :
    clusterCentroid X C = C.centroid ℝ (fun i r ↦ X r i) := by
  rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
    (C.sum_centroidWeights_eq_one_of_nonempty ℝ hC)]
  simp only [Finset.centroidWeights_apply, ← Finset.smul_sum]
  rfl

/-- The aggregator matrix `R : Matrix (Fin n) (Fin n₀) ℝ` associated with a family of clusters
`K : Fin n₀ → Finset (Fin n)`, with entries `R i k = (K k).card⁻¹` when `i ∈ K k` and `0`
otherwise. -/
noncomputable def aggregatorMatrix {n n₀ : ℕ} (K : Fin n₀ → Finset (Fin n)) :
    Matrix (Fin n) (Fin n₀) ℝ :=
  Matrix.of fun i k ↦ if i ∈ K k then ((K k).card : ℝ)⁻¹ else 0

/-- Definitional formula for `aggregatorMatrix`. -/
theorem aggregatorMatrix_def {n n₀ : ℕ} (K : Fin n₀ → Finset (Fin n)) :
    aggregatorMatrix K = Matrix.of fun i k ↦ if i ∈ K k then ((K k).card : ℝ)⁻¹ else 0 :=
  rfl

/-- Entrywise evaluation of `aggregatorMatrix`. -/
@[simp, grind =]
theorem aggregatorMatrix_apply {n n₀ : ℕ} (K : Fin n₀ → Finset (Fin n)) (i : Fin n) (k : Fin n₀) :
    aggregatorMatrix K i k = if i ∈ K k then ((K k).card : ℝ)⁻¹ else 0 :=
  rfl

/-- The aggregated data matrix `X₀ = X * aggregatorMatrix K : Matrix (Fin m) (Fin n₀) ℝ`. -/
noncomputable def aggDataMatrix {m n n₀ : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (K : Fin n₀ → Finset (Fin n)) : Matrix (Fin m) (Fin n₀) ℝ :=
  X * aggregatorMatrix K

/-- Definitional formula for `aggDataMatrix`. -/
theorem aggDataMatrix_def {m n n₀ : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (K : Fin n₀ → Finset (Fin n)) :
    aggDataMatrix X K = X * aggregatorMatrix K :=
  rfl

/-- Entrywise formula for `aggDataMatrix`. -/
@[simp, grind =]
theorem aggDataMatrix_apply {m n n₀ : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (K : Fin n₀ → Finset (Fin n)) (r : Fin m) (k : Fin n₀) :
    aggDataMatrix X K r k = ((K k).card : ℝ)⁻¹ * ∑ i ∈ K k, X r i := by
  rw [aggDataMatrix_def, Matrix.mul_apply]
  simp_rw [aggregatorMatrix_apply, mul_ite, mul_zero]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_mul,
    mul_comm]

/-- Each column `k` of `aggDataMatrix X K` equals the cluster centroid `clusterCentroid X (K k)`.
-/
theorem aggDataMatrix_col_eq_clusterCentroid {m n n₀ : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (K : Fin n₀ → Finset (Fin n)) (k : Fin n₀) :
    (aggDataMatrix X K).col k = clusterCentroid X (K k) := by
  ext r
  simp

/-- For any cluster partition of `Finset.univ` across `Fin n₀` and any centered data matrix `X`, the
cluster-size-weighted sum of cluster centroids vanishes. -/
theorem sum_card_smul_clusterCentroid_eq_zero_of_isCenteredData {m n n₀ : ℕ}
    {X : Matrix (Fin m) (Fin n) ℝ} {K : Fin n₀ → Finset (Fin n)}
    (hK : ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ K)
    (hX : IsCenteredData X) :
    ∑ k : Fin n₀, ((K k).card : ℝ) • clusterCentroid X (K k) = 0 := by
  have hterm (k : Fin n₀) :
      ((K k).card : ℝ) • clusterCentroid X (K k) = ∑ i ∈ K k, X.col i := by
    by_cases hk : (K k).card = 0
    · rw [Finset.card_eq_zero.mp hk]
      simp
    · have hne : ((K k).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
      rw [clusterCentroid_def, smul_smul, mul_inv_cancel₀ hne, one_smul]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← hK.sum_biUnion (fun i ↦ X.col i)]
  ext r
  simpa only [Finset.sum_apply, Matrix.col_apply, Pi.zero_apply] using hX r

/-- The aggregated covariance matrix `A₀ = X₀ * X₀ᵀ : Matrix (Fin m) (Fin m) ℝ`. -/
noncomputable def aggCovMatrix {m n n₀ : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (K : Fin n₀ → Finset (Fin n)) : Matrix (Fin m) (Fin m) ℝ :=
  aggDataMatrix X K * (aggDataMatrix X K)ᵀ

/-- Definitional formula for `aggCovMatrix`. -/
theorem aggCovMatrix_def {m n n₀ : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (K : Fin n₀ → Finset (Fin n)) :
    aggCovMatrix X K = aggDataMatrix X K * (aggDataMatrix X K)ᵀ :=
  rfl

/-- `aggCovMatrix X K` equals the covariance matrix of `aggDataMatrix X K`. -/
theorem aggCovMatrix_eq_covMatrix {m n n₀ : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (K : Fin n₀ → Finset (Fin n)) :
    aggCovMatrix X K = covMatrix (aggDataMatrix X K) :=
  rfl

/-- Factored representation `A₀ = X * R * Rᵀ * Xᵀ`. -/
theorem aggCovMatrix_eq_mul_aggregator {m n n₀ : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (K : Fin n₀ → Finset (Fin n)) :
    aggCovMatrix X K = X * aggregatorMatrix K * (aggregatorMatrix K)ᵀ * Xᵀ := by
  rw [aggCovMatrix_def, aggDataMatrix_def, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Factored matrix-vector product identity `A₀ *ᵥ v = X₀ *ᵥ (X₀ᵀ *ᵥ v)`. -/
theorem aggCovMatrix_mulVec_eq {m n n₀ : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (K : Fin n₀ → Finset (Fin n)) (v : Fin m → ℝ) :
    aggCovMatrix X K *ᵥ v = aggDataMatrix X K *ᵥ ((aggDataMatrix X K)ᵀ *ᵥ v) := by
  rw [aggCovMatrix_def, Matrix.mulVec_mulVec]

/-- Factored Euclidean-space operator action `(aggCovMatrix X K).toEuclideanLin v =
(aggDataMatrix X K).toEuclideanLin ((aggDataMatrix X K)ᵀ.toEuclideanLin v)`. -/
theorem aggCovMatrix_toEuclideanLin_apply {m n n₀ : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (K : Fin n₀ → Finset (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    (aggCovMatrix X K).toEuclideanLin v =
      (aggDataMatrix X K).toEuclideanLin ((aggDataMatrix X K)ᵀ.toEuclideanLin v) := by
  rw [aggCovMatrix_def, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

/-- The aggregated covariance matrix `aggCovMatrix X K` is real symmetric (`IsHermitian`). -/
theorem isHermitian_aggCovMatrix {m n n₀ : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (K : Fin n₀ → Finset (Fin n)) :
    (aggCovMatrix X K).IsHermitian :=
  isHermitian_covMatrix (aggDataMatrix X K)

/-- The aggregated covariance matrix `aggCovMatrix X K` is positive semidefinite. -/
theorem posSemidef_aggCovMatrix {m n n₀ : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (K : Fin n₀ → Finset (Fin n)) :
    (aggCovMatrix X K).PosSemidef :=
  posSemidef_covMatrix (aggDataMatrix X K)

/-- In the Loewner order, `0 ≤ aggCovMatrix X K`. -/
theorem aggCovMatrix_nonneg {m n n₀ : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (K : Fin n₀ → Finset (Fin n)) :
    0 ≤ aggCovMatrix X K :=
  (posSemidef_aggCovMatrix X K).nonneg

/-- The rank of `aggCovMatrix X K` is bounded above by `min m n₀`. -/
theorem rank_aggCovMatrix_le {m n n₀ : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (K : Fin n₀ → Finset (Fin n)) :
    (aggCovMatrix X K).rank ≤ min m n₀ := by
  rw [aggCovMatrix_def]
  refine le_min ?_ ?_
  · calc (aggDataMatrix X K * (aggDataMatrix X K)ᵀ).rank
        ≤ (aggDataMatrix X K).rank := Matrix.rank_mul_le_left _ _
      _ ≤ Fintype.card (Fin m) := Matrix.rank_le_card_height _
      _ = m := Fintype.card_fin m
  · calc (aggDataMatrix X K * (aggDataMatrix X K)ᵀ).rank
        ≤ (aggDataMatrix X K).rank := Matrix.rank_mul_le_left _ _
      _ ≤ Fintype.card (Fin n₀) := Matrix.rank_le_card_width _
      _ = n₀ := Fintype.card_fin n₀

end AggregationModel

/-! ### 3. Loewner Domination, Eigenvalue Monotonicity, WCSS, and Hoffman–Wielandt Stability -/

section SpectralAndLoewner

/-- The Gram matrix `R * Rᵀ` of the aggregator matrix is positive semidefinite. -/
theorem posSemidef_aggregator_mul_transpose {n n₀ : ℕ} (K : Fin n₀ → Finset (Fin n)) :
    (aggregatorMatrix K * (aggregatorMatrix K)ᵀ).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial (aggregatorMatrix K)]
  exact Matrix.posSemidef_self_mul_conjTranspose (aggregatorMatrix K)

/-- In the Loewner order, `0 ≤ aggregatorMatrix K * (aggregatorMatrix K)ᵀ`. -/
theorem aggregator_mul_transpose_nonneg {n n₀ : ℕ} (K : Fin n₀ → Finset (Fin n)) :
    0 ≤ aggregatorMatrix K * (aggregatorMatrix K)ᵀ :=
  (posSemidef_aggregator_mul_transpose K).nonneg

/-- For any cluster partition `IsClusterPartition Finset.univ Finset.univ K`, the aggregator Gram
matrix satisfies `aggregatorMatrix K * (aggregatorMatrix K)ᵀ ≤ 1` in the Loewner order. -/
theorem aggregator_mul_transpose_le_one {n n₀ : ℕ} {K : Fin n₀ → Finset (Fin n)}
    (hK : ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ K) :
    aggregatorMatrix K * (aggregatorMatrix K)ᵀ ≤ 1 := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_one.sub (posSemidef_aggregator_mul_transpose K).isHermitian,
    fun y ↦ ?_⟩
  rw [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, sub_nonneg]
  have hquad : y ⬝ᵥ ((aggregatorMatrix K * (aggregatorMatrix K)ᵀ) *ᵥ y) =
      ∑ k : Fin n₀, (((K k).card : ℝ)⁻¹ * ∑ i ∈ K k, y i) ^ 2 := by
    have hmul : y ⬝ᵥ ((aggregatorMatrix K * (aggregatorMatrix K)ᵀ) *ᵥ y) =
        ((aggregatorMatrix K)ᵀ *ᵥ y) ⬝ᵥ ((aggregatorMatrix K)ᵀ *ᵥ y) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [hmul, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hentry : ((aggregatorMatrix K)ᵀ *ᵥ y) k =
        ((K k).card : ℝ)⁻¹ * ∑ i ∈ K k, y i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, aggregatorMatrix_apply,
        ite_mul, zero_mul]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
    rw [hentry, sq]
  have hterm (k : Fin n₀) :
      (((K k).card : ℝ)⁻¹ * ∑ i ∈ K k, y i) ^ 2 ≤ ∑ i ∈ K k, y i * y i := by
    by_cases hk : (K k).card = 0
    · rw [Finset.card_eq_zero.mp hk]
      simp
    · have hcard_ge : (1 : ℝ) ≤ (K k).card := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk)
      have hcard_pos : (0 : ℝ) < (K k).card := lt_of_lt_of_le one_pos hcard_ge
      have hcs : (∑ i ∈ K k, y i) ^ 2 ≤ ((K k).card : ℝ) * ∑ i ∈ K k, y i ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      have hdiv : (((K k).card : ℝ)⁻¹ * ∑ i ∈ K k, y i) ^ 2 ≤
          ((K k).card : ℝ)⁻¹ * ∑ i ∈ K k, y i ^ 2 := by
        refine le_of_mul_le_mul_right ?_ (sq_pos_of_pos hcard_pos)
        have hinv1 : ((K k).card : ℝ)⁻¹ ^ 2 * (K k).card ^ 2 = 1 := by
          field_simp [hcard_pos.ne']
        have hinv2 : ((K k).card : ℝ)⁻¹ * (K k).card ^ 2 = (K k).card := by
          field_simp [hcard_pos.ne']
        calc (((K k).card : ℝ)⁻¹ * ∑ i ∈ K k, y i) ^ 2 * (K k).card ^ 2
            = (((K k).card : ℝ)⁻¹ ^ 2 * (K k).card ^ 2) * (∑ i ∈ K k, y i) ^ 2 := by ring
          _ = (∑ i ∈ K k, y i) ^ 2 := by rw [hinv1, one_mul]
          _ ≤ (K k).card * ∑ i ∈ K k, y i ^ 2 := hcs
          _ = (((K k).card : ℝ)⁻¹ * ∑ i ∈ K k, y i ^ 2) * (K k).card ^ 2 := by
              rw [mul_right_comm, hinv2]
      have hinv_le : ((K k).card : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hcard_ge
      have hsum_nn : 0 ≤ ∑ i ∈ K k, y i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hle2 : ((K k).card : ℝ)⁻¹ * ∑ i ∈ K k, y i ^ 2 ≤ 1 * ∑ i ∈ K k, y i ^ 2 :=
        mul_le_mul_of_nonneg_right hinv_le hsum_nn
      simpa only [one_mul, sq] using hdiv.trans hle2
  rw [hquad]
  calc ∑ k : Fin n₀, (((K k).card : ℝ)⁻¹ * ∑ i ∈ K k, y i) ^ 2
      ≤ ∑ k : Fin n₀, ∑ i ∈ K k, y i * y i := Finset.sum_le_sum fun k _ ↦ hterm k
    _ = ∑ i : Fin n, y i * y i := (hK.sum_biUnion fun i ↦ y i * y i).symm

/-- For any cluster partition `IsClusterPartition Finset.univ Finset.univ K`, the aggregated
covariance matrix is Loewner-dominated by the original covariance matrix:
`aggCovMatrix X K ≤ covMatrix X`. -/
theorem aggCovMatrix_le_covMatrix {m n n₀ : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {K : Fin n₀ → Finset (Fin n)}
    (hK : ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ K) :
    aggCovMatrix X K ≤ covMatrix X := by
  rw [Matrix.le_iff]
  have hdiff : covMatrix X - aggCovMatrix X K =
      X * (1 - aggregatorMatrix K * (aggregatorMatrix K)ᵀ) * Xᴴ := by
    rw [covMatrix_def, aggCovMatrix_eq_mul_aggregator,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.mul_one,
      Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
  rw [hdiff]
  have hmid : (1 - aggregatorMatrix K * (aggregatorMatrix K)ᵀ).PosSemidef := by
    rw [← Matrix.le_iff]
    exact aggregator_mul_transpose_le_one hK
  exact hmid.mul_mul_conjTranspose_same X

/-- **Eigenvalue monotonicity under cluster aggregation**: for any cluster partition of
`Finset.univ`, every decreasingly sorted eigenvalue of `aggCovMatrix X K` is bounded above by the
corresponding eigenvalue of `covMatrix X`. -/
theorem eigenvalues₀_aggCovMatrix_le {m n n₀ : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {K : Fin n₀ → Finset (Fin n)}
    (hK : ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ K)
    (hA0 : (aggCovMatrix X K).IsHermitian := isHermitian_aggCovMatrix X K)
    (hA : (covMatrix X).IsHermitian := isHermitian_covMatrix X)
    (i : Fin (Fintype.card (Fin m))) :
    hA0.eigenvalues₀ i ≤ hA.eigenvalues₀ i := by
  have hdiff : (covMatrix X - aggCovMatrix X K).PosSemidef := by
    rw [← Matrix.le_iff]
    exact aggCovMatrix_le_covMatrix X hK
  have hform : ∀ v : EuclideanSpace ℝ (Fin m),
      ⟪(aggCovMatrix X K).toEuclideanLin v, v⟫_ℝ ≤ ⟪(covMatrix X).toEuclideanLin v, v⟫_ℝ := by
    intro v
    rw [← sub_nonneg, ← inner_sub_left, ← LinearMap.sub_apply, ← map_sub, real_inner_comm]
    have hdot : ⟪v, (covMatrix X - aggCovMatrix X K).toEuclideanLin v⟫_ℝ =
        star v.ofLp ⬝ᵥ ((covMatrix X - aggCovMatrix X K) *ᵥ v.ofLp) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, Matrix.toLpLin_apply]
    rw [hdot]
    exact hdiff.dotProduct_mulVec_nonneg v.ofLp
  exact LinearMap.IsSymmetric.eigenvalue_mono
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA0)
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA)
    finrank_euclideanSpace hform i

/-- Every decreasingly sorted eigenvalue of `aggCovMatrix X K` is nonnegative. -/
theorem eigenvalues₀_aggCovMatrix_nonneg {m n n₀ : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (K : Fin n₀ → Finset (Fin n))
    (hA0 : (aggCovMatrix X K).IsHermitian := isHermitian_aggCovMatrix X K)
    (i : Fin (Fintype.card (Fin m))) :
    0 ≤ hA0.eigenvalues₀ i :=
  eigenvalues₀_covMatrix_nonneg (aggDataMatrix X K) hA0 i

/-- `Fin m`-indexed variant of `eigenvalues₀_aggCovMatrix_le`. -/
theorem eigenvalues₀_fin_aggCovMatrix_le {m n n₀ : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {K : Fin n₀ → Finset (Fin n)}
    (hK : ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ K)
    (hA0 : (aggCovMatrix X K).IsHermitian := isHermitian_aggCovMatrix X K)
    (hA : (covMatrix X).IsHermitian := isHermitian_covMatrix X) (i : Fin m) :
    hA0.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm i) ≤
      hA.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm i) :=
  eigenvalues₀_aggCovMatrix_le X hK hA0 hA _

/-- For any cluster partition of `Finset.univ`, `(aggCovMatrix X K).trace ≤ (covMatrix X).trace`.
-/
theorem trace_aggCovMatrix_le {m n n₀ : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {K : Fin n₀ → Finset (Fin n)}
    (hK : ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ K) :
    (aggCovMatrix X K).trace ≤ (covMatrix X).trace := by
  have hdiff : (covMatrix X - aggCovMatrix X K).PosSemidef := by
    rw [← Matrix.le_iff]
    exact aggCovMatrix_le_covMatrix X hK
  have htr : 0 ≤ (covMatrix X - aggCovMatrix X K).trace := hdiff.trace_nonneg
  rw [Matrix.trace_sub, sub_nonneg] at htr
  exact htr

/-- **Trace–WCSS decomposition bound**: for any cluster partition of `Finset.univ`, the trace of
the aggregated covariance matrix plus the within-cluster sum of squared Euclidean distances around
the cluster centroids is at most the trace of the original covariance matrix. -/
theorem trace_aggCovMatrix_add_partitionWCSS_le_trace_covMatrix {m n n₀ : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) {K : Fin n₀ → Finset (Fin n)}
    (hK : ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ K) :
    (aggCovMatrix X K).trace +
        ProbabilityTheory.partitionWCSS Finset.univ K
          (fun i ↦ WithLp.toLp 2 (X.col i))
          (fun k ↦ WithLp.toLp 2 (clusterCentroid X (K k))) ≤
      (covMatrix X).trace := by
  let x : Fin n → EuclideanSpace ℝ (Fin m) := fun i ↦ WithLp.toLp 2 (X.col i)
  let c : Fin n₀ → EuclideanSpace ℝ (Fin m) := fun k ↦ WithLp.toLp 2 (clusterCentroid X (K k))
  have htrA : (covMatrix X).trace = ∑ i : Fin n, ‖x i‖ ^ 2 := by
    open scoped Matrix.Norms.Frobenius in
    rw [trace_covMatrix_eq_frobenius_sq, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [x, sq]
  have htrA0 : (aggCovMatrix X K).trace = ∑ k : Fin n₀, ‖c k‖ ^ 2 := by
    open scoped Matrix.Norms.Frobenius in
    rw [aggCovMatrix_eq_covMatrix, trace_covMatrix_eq_frobenius_sq, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
    simp only [c, clusterCentroid_apply, aggDataMatrix_apply]
  have hterm (k : Fin n₀) :
      ‖c k‖ ^ 2 + ProbabilityTheory.clusterWCSS (K k) x (c k) ≤ ∑ i ∈ K k, ‖x i‖ ^ 2 := by
    by_cases hk : (K k).Nonempty
    · have hc_eq : (K k).centroid ℝ x = c k := by
        have hcen := clusterCentroid_eq_finset_centroid X hk
        have hmap : (K k).centroid ℝ x =
            WithLp.toLp 2 ((K k).centroid ℝ (fun i r ↦ X r i)) := by
          rw [Finset.centroid_def, Finset.centroid_def,
            Finset.affineCombination_eq_linear_combination _ _ _
              ((K k).sum_centroidWeights_eq_one_of_nonempty ℝ hk),
            Finset.affineCombination_eq_linear_combination _ _ _
              ((K k).sum_centroidWeights_eq_one_of_nonempty ℝ hk)]
          ext r
          simp [x, Finset.centroidWeights_apply]
        rw [hmap, ← hcen]
      have hpyth := ProbabilityTheory.clusterWCSS_eq_centroid_add hk x 0
      rw [hc_eq, sub_zero] at hpyth
      have hw0 : ProbabilityTheory.clusterWCSS (K k) x 0 = ∑ i ∈ K k, ‖x i‖ ^ 2 := by
        simp [ProbabilityTheory.clusterWCSS_apply]
      have hcard_ge : (1 : ℝ) ≤ (K k).card := by exact_mod_cast hk.card_pos
      have hle : ‖c k‖ ^ 2 ≤ ((K k).card : ℝ) * ‖c k‖ ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) hcard_ge
      linarith
    · dsimp only [c]
      rw [Finset.not_nonempty_iff_eq_empty.mp hk]
      simp
  rw [htrA, hK.sum_biUnion (fun i ↦ ‖x i‖ ^ 2), htrA0, ProbabilityTheory.partitionWCSS_apply,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ ↦ hterm k

open scoped Matrix.Norms.Frobenius in
/-- **Hoffman–Wielandt spectral stability bound**: the squared Euclidean distance between the
decreasingly sorted spectra of `covMatrix X` and `aggCovMatrix X K` is bounded above by the squared
Frobenius norm `‖covMatrix X - aggCovMatrix X K‖ ^ 2`. -/
theorem sum_sq_eigenvalues₀_covMatrix_sub_aggCovMatrix_le {m n n₀ : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (K : Fin n₀ → Finset (Fin n))
    (hA : (covMatrix X).IsHermitian := isHermitian_covMatrix X)
    (hA0 : (aggCovMatrix X K).IsHermitian := isHermitian_aggCovMatrix X K) :
    ∑ i, (hA.eigenvalues₀ i - hA0.eigenvalues₀ i) ^ 2 ≤
      ‖covMatrix X - aggCovMatrix X K‖ ^ 2 :=
  hA.sum_sq_eigenvalues₀_sub_le_frobenius_norm_sub_sq hA0

end SpectralAndLoewner

/-! ### 4. Non-Vacuity Witness on `m = 2, n = 4, n₀ = 3` -/

section Witness

/-- Non-vacuity witness on `m = 2`, `n = 4`, `n₀ = 3`: the centered data matrix
`X = !![2, -2, 0, 0; 0, 0, 1, -1]` with cluster partition `K = ![{0}, {1}, {2, 3}]` satisfies
`IsCenteredData X`, `IsClusterPartition Finset.univ Finset.univ K`,
`covMatrix X = diagonal ![8, 2]`, `aggCovMatrix X K = diagonal ![8, 0]`, strict rank drop
`1 < 2`, and Loewner domination `0 ≤ aggCovMatrix X K ≤ covMatrix X`. -/
theorem clusterAggregation_fin2_fin4_witness :
    let X : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![2, -2, 0, 0], ![0, 0, 1, -1]]
    let K : Fin 3 → Finset (Fin 4) := ![{0}, {1}, {2, 3}]
    IsCenteredData X ∧
      ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ K ∧
      covMatrix X = Matrix.diagonal ![8, 2] ∧
      aggCovMatrix X K = Matrix.diagonal ![8, 0] ∧
      (aggCovMatrix X K).rank = 1 ∧
      (covMatrix X).rank = 2 ∧
      (aggCovMatrix X K).rank < (covMatrix X).rank ∧
      0 ≤ aggCovMatrix X K ∧
      aggCovMatrix X K ≤ covMatrix X := by
  dsimp only
  let X : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![2, -2, 0, 0], ![0, 0, 1, -1]]
  let K : Fin 3 → Finset (Fin 4) := ![{0}, {1}, {2, 3}]
  have hcent : IsCenteredData X := by
    intro i
    fin_cases i <;> simp [X, Fin.sum_univ_four]
  have hpart : ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ K := by
    rw [ProbabilityTheory.isClusterPartition_iff]
    refine ⟨?_, ?_⟩
    · ext j
      fin_cases j <;> simp [K, Fin.exists_fin_succ]
    · intro a _ b _ hab
      dsimp only [Function.onFun, K]
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide
  have hcov : covMatrix X = Matrix.diagonal ![8, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [covMatrix_apply, X, Fin.sum_univ_four] <;> norm_num
  have hagg : aggCovMatrix X K = Matrix.diagonal ![8, 0] := by
    have hX0 : aggDataMatrix X K = Matrix.of ![![2, -2, 0], ![0, 0, 0]] := by
      ext i k
      fin_cases i <;> fin_cases k <;> simp [aggDataMatrix_apply, X, K]
    rw [aggCovMatrix_def, hX0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hrankA0 : (aggCovMatrix X K).rank = 1 := by
    rw [hagg, Matrix.rank_diagonal]
    have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ ![(8 : ℝ), 0] i ≠ 0) = {0} := by
      ext i
      fin_cases i <;> simp
    rw [Fintype.card_subtype, hfilt, Finset.card_singleton]
  have hrankA : (covMatrix X).rank = 2 := by
    rw [hcov, Matrix.rank_diagonal]
    have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ ![(8 : ℝ), 2] i ≠ 0) = Finset.univ := by
      ext i
      fin_cases i <;> simp
    rw [Fintype.card_subtype, hfilt, Finset.card_fin]
  refine ⟨hcent, hpart, hcov, hagg, hrankA0, hrankA,
    by rw [hrankA0, hrankA]; exact Nat.one_lt_two,
    aggCovMatrix_nonneg X K, aggCovMatrix_le_covMatrix X hpart⟩

end Witness

end Papers.arxiv_1602_08800
