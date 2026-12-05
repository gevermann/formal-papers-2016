module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly Bulgakov, "Iterative Aggregation
   Method for Solving Principal Component Analysis Problems", arXiv:1602.08800 (v1),
   https://arxiv.org/abs/1602.08800. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.GapBound
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.Analysis.Matrix.RayleighBound
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Standard Power and Subspace Iteration, Spectral Expansion, and Rank-One Projectors

This module formalizes Section 4 (compiled Eq. (7)–(9)) of Vitaly Bulgakov's preprint
*Iterative Aggregation Method for Solving Principal Component Analysis Problems*
(`arXiv:1602.08800v1`) under standard Lean axioms.

## Main declarations

- **Power / subspace iteration (compiled Eq. (7))**:
  `rayleighApprox`, `rayleighApprox_def`, `rayleighApprox_eq_rayleighQuotient`,
  `rayleighApprox_nonneg_of_posSemidef`, `rayleighApprox_le_eigenvalues₀_zero`,
  `normalizeVec`, `normalizeVec_def`, `norm_normalizeVec_of_ne_zero`,
  `subspaceIterStep`, `subspaceIterStep_def`, `subspaceIter`, `orthonormal_subspaceIterStep`.
- **Power expansion and convergence (compiled Eq. (8), TeX label `7.1`)**:
  `pow_toEuclideanLin_eq_sum_eigenbasis`, `norm_sq_pow_toEuclideanLin_eq`,
  `rayleighApprox_pow_mono`, `pow_toEuclideanLin_ne_zero`,
  `rayleighApprox_pow_geometric_bound`, `norm_sq_sub_starProjection_pow_le`,
  `sin_vecAngle_pow_le`, `tendsto_rayleighApprox_pow`.
- **Rank-one orthogonal projectors (compiled Eq. (9), TeX label `8`)**:
  `rankOneProjector`, `rankOneProjector_def`, `rankOneProjector_apply`,
  `isHermitian_rankOneProjector`, `posSemidef_rankOneProjector`,
  `rankOneProjector_mul_self`, `rankOneProjector_mul_of_inner_eq_zero`,
  `rankOneProjector_mulVec`, `toEuclideanLin_rankOneProjector_eq_starProjection`,
  `rank_rankOneProjector_eq_one`.
- **Non-vacuity witnesses on `Fin 2`**:
  `powerIteration_finTwo_witness`, `subspaceIter_finTwo_witness`.

## Source correspondence

Corresponds to `aggregation_pca.tex` (`arXiv:1602.08800v1`), Section 4 (compiled equation
numbers):
- Eq. (7) (TeX label `7`): `rayleighApprox`, `normalizeVec`, `subspaceIterStep`, `subspaceIter`,
  `orthonormal_subspaceIterStep`.
- Eq. (8) (TeX label `7.1`): `pow_toEuclideanLin_eq_sum_eigenbasis`,
  `norm_sq_pow_toEuclideanLin_eq`, `rayleighApprox_pow_mono`,
  `rayleighApprox_pow_geometric_bound`, `norm_sq_sub_starProjection_pow_le`,
  `sin_vecAngle_pow_le`, `tendsto_rayleighApprox_pow`.
- Eq. (9) (TeX label `8`): `rankOneProjector`, `isHermitian_rankOneProjector`,
  `posSemidef_rankOneProjector`, `rankOneProjector_mul_self`,
  `rankOneProjector_mul_of_inner_eq_zero`, `rankOneProjector_mulVec`,
  `toEuclideanLin_rankOneProjector_eq_starProjection`, `rank_rankOneProjector_eq_one`.

## Formalization notes

In compiled Eq. (8) (TeX equation label `7.1`), the source displays `A^k u = ∑_k c_i λ_i^k φ_i`
with summation index `k` instead of `i`; `pow_toEuclideanLin_eq_sum_eigenbasis` sums over the
intended eigenbasis index `i`. See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_1602_08800

/-! ### Private Euclidean inner-product helpers -/

private lemma inner_eq_dotProduct {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) :
    ⟪x, y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma inner_toEuclideanLin_eq_dotProduct_mulVec {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (u v : EuclideanSpace ℝ (Fin m)) :
    ⟪u, A.toEuclideanLin v⟫_ℝ = u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  rw [inner_eq_dotProduct]
  rfl

private lemma eigenvalues_le_eigenvalues₀_zero {m : ℕ} [NeZero m]
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) (i : Fin m) :
    hA.eigenvalues i ≤ hA.eigenvalues₀ 0 := by
  have hle : hA.eigenvalues₀ ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i) ≤
      hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
    hA.eigenvalues₀_antitone (Fin.zero_le _)
  simpa [Matrix.IsHermitian.eigenvalues] using hle

/-! ### 1. Power and Subspace Iteration (Compiled Eq. (7)) -/

section SubspaceIteration

/-- The Rayleigh quotient approximation `⟪u, A u⟫ / ‖u‖^2` associated with a square real
matrix `A` and vector `u`. -/
noncomputable def rayleighApprox {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ⟪u, A.toEuclideanLin u⟫_ℝ / ‖u‖ ^ 2

/-- Definitional expansion of `rayleighApprox`. -/
theorem rayleighApprox_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    rayleighApprox A u = ⟪u, A.toEuclideanLin u⟫_ℝ / ‖u‖ ^ 2 :=
  rfl

/-- `rayleighApprox A u` agrees with Mathlib's `ContinuousLinearMap.rayleighQuotient` of the
Euclidean linear operator induced by `A`. -/
theorem rayleighApprox_eq_rayleighQuotient {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    rayleighApprox A u = A.toEuclideanLin.toContinuousLinearMap.rayleighQuotient u := by
  rw [rayleighApprox_def, ContinuousLinearMap.rayleighQuotient,
    ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, real_inner_comm]
  rfl

/-- For a positive-semidefinite matrix `A`, the Rayleigh quotient `rayleighApprox A u` is
nonnegative for every vector `u` (including `u = 0` by division totalization). -/
theorem rayleighApprox_nonneg_of_posSemidef {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosSemidef) (u : EuclideanSpace ℝ (Fin m)) :
    0 ≤ rayleighApprox A u := by
  rw [rayleighApprox_def]
  refine div_nonneg ?_ (sq_nonneg _)
  rw [inner_toEuclideanLin_eq_dotProduct_mulVec]
  simpa only [star_trivial, RCLike.re_to_real] using hA.re_dotProduct_nonneg u.ofLp

/-- For a real symmetric matrix `A` of positive dimension `m`, the Rayleigh quotient at any
nonzero vector `u` is bounded above by the largest eigenvalue `hA.eigenvalues₀ 0`. -/
theorem rayleighApprox_le_eigenvalues₀_zero {m : ℕ} [NeZero m]
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ≠ 0) :
    rayleighApprox A u ≤ hA.eigenvalues₀ 0 := by
  rw [rayleighApprox_def, div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hu))]
  exact hA.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq u

/-- Euclidean normalization `‖v‖⁻¹ • v` of a vector `v`. -/
noncomputable def normalizeVec {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  (‖v‖⁻¹ : ℝ) • v

/-- Definitional expansion of `normalizeVec`. -/
theorem normalizeVec_def {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    normalizeVec v = (‖v‖⁻¹ : ℝ) • v :=
  rfl

/-- Normalization of a zero vector yields zero. -/
@[simp, grind =]
theorem normalizeVec_zero {m : ℕ} :
    normalizeVec (0 : EuclideanSpace ℝ (Fin m)) = 0 := by
  simp [normalizeVec_def]

/-- Normalization of a nonzero vector has unit Euclidean norm. -/
theorem norm_normalizeVec_of_ne_zero {m : ℕ} {v : EuclideanSpace ℝ (Fin m)} (hv : v ≠ 0) :
    ‖normalizeVec v‖ = 1 := by
  rw [normalizeVec_def, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.2 (norm_nonneg v)), inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]

/-- A sequence of normalized vectors spans the same subspace as the unnormalized vectors. -/
theorem span_range_normalizeVec {m l : ℕ} (f : Fin l → EuclideanSpace ℝ (Fin m)) :
    Submodule.span ℝ (Set.range (fun i ↦ normalizeVec (f i))) =
      Submodule.span ℝ (Set.range f) := by
  refine Submodule.span_eq_span ?_ ?_
  · rintro _ ⟨i, rfl⟩
    change normalizeVec (f i) ∈ Submodule.span ℝ (Set.range f)
    rw [normalizeVec_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    by_cases hfi : f i = 0
    · rw [hfi]
      exact Submodule.zero_mem _
    · have hnorm : (‖f i‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 hfi
      have hvec : f i = ‖f i‖ • normalizeVec (f i) := by
        rw [normalizeVec_def, smul_smul, mul_inv_cancel₀ hnorm, one_smul]
      rw [hvec]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- One step of simultaneous subspace iteration: multiply each vector by `A`, normalize, and
orthonormalize via Gram–Schmidt. -/
noncomputable def subspaceIterStep {m l : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (U : Fin l → EuclideanSpace ℝ (Fin m)) : Fin l → EuclideanSpace ℝ (Fin m) :=
  InnerProductSpace.gramSchmidtNormed ℝ (fun i ↦ normalizeVec (A.toEuclideanLin (U i)))

/-- Definitional expansion of `subspaceIterStep`. -/
theorem subspaceIterStep_def {m l : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (U : Fin l → EuclideanSpace ℝ (Fin m)) :
    subspaceIterStep A U =
      InnerProductSpace.gramSchmidtNormed ℝ (fun i ↦ normalizeVec (A.toEuclideanLin (U i))) :=
  rfl

/-- `k`-step subspace iteration starting from initial tuple `U₀`. -/
noncomputable def subspaceIter {m l : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (U₀ : Fin l → EuclideanSpace ℝ (Fin m)) : ℕ → Fin l → EuclideanSpace ℝ (Fin m) :=
  Nat.rec U₀ (fun _ U ↦ subspaceIterStep A U)

/-- Base case `k = 0` of `subspaceIter`. -/
@[simp, grind =]
theorem subspaceIter_zero {m l : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (U₀ : Fin l → EuclideanSpace ℝ (Fin m)) :
    subspaceIter A U₀ 0 = U₀ :=
  rfl

/-- Recursive step `k + 1` of `subspaceIter`. -/
@[simp, grind =]
theorem subspaceIter_succ {m l : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (U₀ : Fin l → EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    subspaceIter A U₀ (k + 1) = subspaceIterStep A (subspaceIter A U₀ k) :=
  rfl

/-- Unconditionally, `subspaceIterStep A U` spans the same subspace as
`fun i ↦ A.toEuclideanLin (U i)`. -/
theorem span_subspaceIterStep {m l : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (U : Fin l → EuclideanSpace ℝ (Fin m)) :
    Submodule.span ℝ (Set.range (subspaceIterStep A U)) =
      Submodule.span ℝ (Set.range (fun i ↦ A.toEuclideanLin (U i))) := by
  rw [subspaceIterStep_def, InnerProductSpace.span_gramSchmidtNormed_range,
    InnerProductSpace.span_gramSchmidt, span_range_normalizeVec]

/-- When the normalized images `fun i ↦ normalizeVec (A.toEuclideanLin (U i))` are linearly
independent, one step of subspace iteration produces an orthonormal system with the same span
as `fun i ↦ A.toEuclideanLin (U i)`. -/
theorem orthonormal_subspaceIterStep {m l : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (U : Fin l → EuclideanSpace ℝ (Fin m))
    (hli : LinearIndependent ℝ (fun i ↦ normalizeVec (A.toEuclideanLin (U i)))) :
    Orthonormal ℝ (subspaceIterStep A U) ∧
      Submodule.span ℝ (Set.range (subspaceIterStep A U)) =
        Submodule.span ℝ (Set.range (fun i ↦ A.toEuclideanLin (U i))) :=
  ⟨InnerProductSpace.gramSchmidtNormed_orthonormal hli, span_subspaceIterStep A U⟩

end SubspaceIteration

/-! ### 2. Spectral Power Expansion, Monotonicity, and Convergence (Compiled Eq. (8)) -/

section PowerConvergence

/-- Spectral power expansion: for a real symmetric matrix `A` and any `k : ℕ`, applying
`A.toEuclideanLin ^ k` to `u` scales each eigenbasis component by `hA.eigenvalues i ^ k`. -/
theorem pow_toEuclideanLin_eq_sum_eigenbasis {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (k : ℕ) (u : EuclideanSpace ℝ (Fin m)) :
    (A.toEuclideanLin ^ k) u =
      ∑ i : Fin m,
        (⟪hA.eigenvectorBasis i, u⟫_ℝ * hA.eigenvalues i ^ k) • hA.eigenvectorBasis i := by
  induction k with
  | zero =>
    simp only [pow_zero, one_apply_eq_self, mul_one]
    have hrepr := hA.eigenvectorBasis.sum_repr' u
    simpa only [OrthonormalBasis.repr_apply_apply] using hrepr.symm
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hA.toEuclideanLin_eigenvectorBasis, smul_smul, RCLike.ofReal_real_eq_id,
      id_eq, pow_succ]
    ring_nf

/-- Squared norm of the `k`-th power iterate in the eigenbasis. -/
theorem norm_sq_pow_toEuclideanLin_eq {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (k : ℕ) (u : EuclideanSpace ℝ (Fin m)) :
    ‖(A.toEuclideanLin ^ k) u‖ ^ 2 =
      ∑ i : Fin m, ⟪hA.eigenvectorBasis i, u⟫_ℝ ^ 2 * hA.eigenvalues i ^ (2 * k) := by
  rw [← real_inner_self_eq_norm_sq, pow_toEuclideanLin_eq_sum_eigenbasis hA k u,
    hA.eigenvectorBasis.orthonormal.inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (starRingEnd ℝ) (⟪hA.eigenvectorBasis i, u⟫_ℝ * hA.eigenvalues i ^ k) =
    ⟪hA.eigenvectorBasis i, u⟫_ℝ * hA.eigenvalues i ^ k from rfl,
    show 2 * k = k + k by omega, pow_add]
  ring

private lemma inner_pow_toEuclideanLin_apply_eq {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (k : ℕ) (u : EuclideanSpace ℝ (Fin m)) :
    ⟪(A.toEuclideanLin ^ k) u, A.toEuclideanLin ((A.toEuclideanLin ^ k) u)⟫_ℝ =
      ∑ i : Fin m, ⟪hA.eigenvectorBasis i, u⟫_ℝ ^ 2 * hA.eigenvalues i ^ (2 * k + 1) := by
  rw [← mul_apply_eq_comp, ← pow_succ', pow_toEuclideanLin_eq_sum_eigenbasis hA k u,
    pow_toEuclideanLin_eq_sum_eigenbasis hA (k + 1) u,
    hA.eigenvectorBasis.orthonormal.inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (starRingEnd ℝ) (⟪hA.eigenvectorBasis i, u⟫_ℝ * hA.eigenvalues i ^ k) =
    ⟪hA.eigenvectorBasis i, u⟫_ℝ * hA.eigenvalues i ^ k from rfl,
    show 2 * k + 1 = k + (k + 1) by omega, pow_add]
  ring

private lemma sum_pairwise_sq_sub_mul_add_eq {m : ℕ} (w lam : Fin m → ℝ) :
    ∑ i : Fin m, ∑ j : Fin m, w i * w j * (lam i - lam j) ^ 2 * (lam i + lam j) =
      2 * ((∑ i : Fin m, w i * lam i ^ 3) * (∑ i : Fin m, w i) -
        (∑ i : Fin m, w i * lam i) * (∑ i : Fin m, w i * lam i ^ 2)) := by
  have hexp (i j : Fin m) :
      w i * w j * (lam i - lam j) ^ 2 * (lam i + lam j) =
        (w i * lam i ^ 3) * w j - (w i * lam i ^ 2) * (w j * lam j) -
          (w i * lam i) * (w j * lam j ^ 2) + w i * (w j * lam j ^ 3) := by
    ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  ring

/-- For a positive-semidefinite matrix `A`, the Rayleigh quotient is nondecreasing along power
iteration whenever the next iterate is nonzero. -/
theorem rayleighApprox_pow_mono {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosSemidef) {u : EuclideanSpace ℝ (Fin m)} {k : ℕ}
    (hk1 : (A.toEuclideanLin ^ (k + 1)) u ≠ 0) :
    rayleighApprox A ((A.toEuclideanLin ^ k) u) ≤
      rayleighApprox A ((A.toEuclideanLin ^ (k + 1)) u) := by
  have hk0 : (A.toEuclideanLin ^ k) u ≠ 0 := by
    intro h0
    apply hk1
    rw [pow_succ', mul_apply_eq_comp, h0, map_zero]
  let lam : Fin m → ℝ := hA.isHermitian.eigenvalues
  let w : Fin m → ℝ := fun i ↦ ⟪hA.isHermitian.eigenvectorBasis i, u⟫_ℝ ^ 2 * lam i ^ (2 * k)
  have hlam_nn : ∀ i, 0 ≤ lam i := fun i ↦ hA.eigenvalues_nonneg i
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦
    mul_nonneg (sq_nonneg _) (pow_nonneg (hlam_nn i) _)
  have hD0_eq : ‖(A.toEuclideanLin ^ k) u‖ ^ 2 = ∑ i : Fin m, w i :=
    norm_sq_pow_toEuclideanLin_eq hA.isHermitian k u
  have hD1_eq : ‖(A.toEuclideanLin ^ (k + 1)) u‖ ^ 2 = ∑ i : Fin m, w i * lam i ^ 2 := by
    rw [norm_sq_pow_toEuclideanLin_eq hA.isHermitian (k + 1) u]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [w]
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
    ring
  have hN0_eq : ⟪(A.toEuclideanLin ^ k) u, A.toEuclideanLin ((A.toEuclideanLin ^ k) u)⟫_ℝ =
      ∑ i : Fin m, w i * lam i := by
    rw [inner_pow_toEuclideanLin_apply_eq hA.isHermitian k u]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [w]
    rw [pow_succ]
    ring
  have hN1_eq : ⟪(A.toEuclideanLin ^ (k + 1)) u,
        A.toEuclideanLin ((A.toEuclideanLin ^ (k + 1)) u)⟫_ℝ =
      ∑ i : Fin m, w i * lam i ^ 3 := by
    rw [inner_pow_toEuclideanLin_apply_eq hA.isHermitian (k + 1) u]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [w]
    rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega, pow_add]
    ring
  have hD0_pos : 0 < ∑ i : Fin m, w i := by
    rw [← hD0_eq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hk0)
  have hD1_pos : 0 < ∑ i : Fin m, w i * lam i ^ 2 := by
    rw [← hD1_eq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hk1)
  have hpair_nn : 0 ≤ ∑ i : Fin m, ∑ j : Fin m,
      w i * w j * (lam i - lam j) ^ 2 * (lam i + lam j) := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    exact mul_nonneg (mul_nonneg (mul_nonneg (hw_nn i) (hw_nn j)) (sq_nonneg _))
      (add_nonneg (hlam_nn i) (hlam_nn j))
  rw [sum_pairwise_sq_sub_mul_add_eq] at hpair_nn
  rw [rayleighApprox_def, rayleighApprox_def, hN0_eq, hD0_eq, hN1_eq, hD1_eq,
    div_le_div_iff₀ hD0_pos hD1_pos]
  linarith

/-- If a PSD matrix `A` has positive largest eigenvalue `μ₀` and `u` has nonzero component along
some top eigenvector, then every power iterate `(A.toEuclideanLin ^ k) u` is nonzero. -/
theorem pow_toEuclideanLin_ne_zero {m : ℕ} [NeZero m] {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosSemidef) (hμ₀_pos : 0 < hA.isHermitian.eigenvalues₀ 0)
    {u : EuclideanSpace ℝ (Fin m)}
    (hu : ∃ i : Fin m, hA.isHermitian.eigenvalues i = hA.isHermitian.eigenvalues₀ 0 ∧
      ⟪hA.isHermitian.eigenvectorBasis i, u⟫_ℝ ≠ 0)
    (k : ℕ) :
    (A.toEuclideanLin ^ k) u ≠ 0 := by
  obtain ⟨i₀, hi₀_eig, hi₀_inner⟩ := hu
  have hterm_pos : 0 < ⟪hA.isHermitian.eigenvectorBasis i₀, u⟫_ℝ ^ 2 *
      hA.isHermitian.eigenvalues i₀ ^ (2 * k) := by
    rw [hi₀_eig]
    exact mul_pos (sq_pos_of_ne_zero hi₀_inner) (pow_pos hμ₀_pos _)
  have hsum_pos : 0 < ‖(A.toEuclideanLin ^ k) u‖ ^ 2 := by
    rw [norm_sq_pow_toEuclideanLin_eq hA.isHermitian k u]
    have hle := Finset.single_le_sum
      (f := fun i : Fin m ↦ ⟪hA.isHermitian.eigenvectorBasis i, u⟫_ℝ ^ 2 *
        hA.isHermitian.eigenvalues i ^ (2 * k))
      (fun i _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg (hA.eigenvalues_nonneg i) _))
      (Finset.mem_univ i₀)
    exact hterm_pos.trans_le hle
  exact norm_ne_zero_iff.mp fun h0 ↦ by simp [h0] at hsum_pos

private lemma starProjection_eigenspace_eq_sum {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) (μ₀ : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    (Module.End.eigenspace A.toEuclideanLin μ₀).starProjection u =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ hA.eigenvalues i = μ₀),
        ⟪hA.eigenvectorBasis i, u⟫_ℝ • hA.eigenvectorBasis i := by
  set E_top := Module.End.eigenspace A.toEuclideanLin μ₀
  set S_top := Finset.univ.filter (fun i : Fin m ↦ hA.eigenvalues i = μ₀)
  set S_sub := Finset.univ.filter (fun i : Fin m ↦ hA.eigenvalues i ≠ μ₀)
  set u_top := ∑ i ∈ S_top, ⟪hA.eigenvectorBasis i, u⟫_ℝ • hA.eigenvectorBasis i
  set u_perp := ∑ i ∈ S_sub, ⟪hA.eigenvectorBasis i, u⟫_ℝ • hA.eigenvectorBasis i
  have hu_top_mem : u_top ∈ E_top := by
    refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
    rw [Module.End.mem_eigenspace_iff, hA.toEuclideanLin_eigenvectorBasis,
      (Finset.mem_filter.mp hi).2, RCLike.ofReal_real_eq_id, id_eq]
  have hu_perp_orth : u_perp ∈ E_topᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    rw [Module.End.mem_eigenspace_iff] at hv
    simp only [u_perp, inner_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hne : hA.eigenvalues i ≠ μ₀ := (Finset.mem_filter.mp hi).2
    have hsymm : ⟪A.toEuclideanLin (hA.eigenvectorBasis i), v⟫_ℝ =
        ⟪hA.eigenvectorBasis i, A.toEuclideanLin v⟫_ℝ :=
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA) _ _
    rw [hA.toEuclideanLin_eigenvectorBasis, RCLike.ofReal_real_eq_id, id_eq, hv,
      inner_smul_left, inner_smul_right,
      show (starRingEnd ℝ) (hA.eigenvalues i) = hA.eigenvalues i from rfl] at hsymm
    have h0 : (hA.eigenvalues i - μ₀) * ⟪hA.eigenvectorBasis i, v⟫_ℝ = 0 := by linarith
    rcases mul_eq_zero.mp h0 with hlam | hbv
    · exact absurd (sub_eq_zero.mp hlam) hne
    · rw [inner_smul_right, real_inner_comm (hA.eigenvectorBasis i) v, hbv, mul_zero]
  have hu_split : u = u_top + u_perp := by
    have hrepr : u = ∑ i : Fin m, ⟪hA.eigenvectorBasis i, u⟫_ℝ • hA.eigenvectorBasis i := by
      simpa only [OrthonormalBasis.repr_apply_apply] using (hA.eigenvectorBasis.sum_repr' u).symm
    rw [hrepr, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin m ↦ hA.eigenvalues i = μ₀)]
  exact Submodule.eq_starProjection_of_mem_orthogonal' hu_top_mem hu_perp_orth hu_split

private lemma norm_sq_starProjection_eigenspace_eq {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) (μ₀ : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    ‖(Module.End.eigenspace A.toEuclideanLin μ₀).starProjection u‖ ^ 2 =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ hA.eigenvalues i = μ₀),
        ⟪hA.eigenvectorBasis i, u⟫_ℝ ^ 2 := by
  rw [starProjection_eigenspace_eq_sum hA μ₀ u, ← real_inner_self_eq_norm_sq]
  let f : Fin m → ℝ := fun i ↦ if hA.eigenvalues i = μ₀ then ⟪hA.eigenvectorBasis i, u⟫_ℝ else 0
  have hsum_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ hA.eigenvalues i = μ₀),
      ⟪hA.eigenvectorBasis i, u⟫_ℝ • hA.eigenvectorBasis i =
      ∑ i : Fin m, f i • hA.eigenvectorBasis i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi <;> simp [f, hi]
  rw [hsum_eq, hA.eigenvectorBasis.orthonormal.inner_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi <;> simp [f, hi, sq]

private lemma norm_sq_sub_starProjection_eigenspace_eq {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) (μ₀ : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    ‖u - (Module.End.eigenspace A.toEuclideanLin μ₀).starProjection u‖ ^ 2 =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ hA.eigenvalues i ≠ μ₀),
        ⟪hA.eigenvectorBasis i, u⟫_ℝ ^ 2 := by
  set E_top := Module.End.eigenspace A.toEuclideanLin μ₀
  have hpyth : ‖u‖ ^ 2 = ‖E_top.starProjection u‖ ^ 2 + ‖E_topᗮ.starProjection u‖ ^ 2 :=
    Submodule.norm_sq_eq_add_norm_sq_starProjection u E_top
  rw [Submodule.starProjection_orthogonal_val] at hpyth
  have hparseval : ‖u‖ ^ 2 = ∑ i : Fin m, ⟪hA.eigenvectorBasis i, u⟫_ℝ ^ 2 := by
    simpa only [OrthonormalBasis.repr_apply_apply, Real.norm_eq_abs, sq_abs] using
      (hA.eigenvectorBasis.sum_sq_norm_inner_right u).symm
  rw [hparseval, norm_sq_starProjection_eigenspace_eq hA μ₀ u,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m ↦ hA.eigenvalues i = μ₀)]
    at hpyth
  linarith

private lemma norm_sq_starProjection_eigenspace_pos {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) {μ₀ : ℝ}
    {u : EuclideanSpace ℝ (Fin m)}
    (hu : ∃ i : Fin m, hA.eigenvalues i = μ₀ ∧ ⟪hA.eigenvectorBasis i, u⟫_ℝ ≠ 0) :
    0 < ‖(Module.End.eigenspace A.toEuclideanLin μ₀).starProjection u‖ ^ 2 := by
  obtain ⟨i₀, hi₀_eig, hi₀_inner⟩ := hu
  rw [norm_sq_starProjection_eigenspace_eq hA μ₀ u]
  have hmem : i₀ ∈ Finset.univ.filter (fun i : Fin m ↦ hA.eigenvalues i = μ₀) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_eig⟩
  have hle := Finset.single_le_sum
    (f := fun i : Fin m ↦ ⟪hA.eigenvectorBasis i, u⟫_ℝ ^ 2)
    (fun i _ ↦ sq_nonneg _) hmem
  exact (sq_pos_of_ne_zero hi₀_inner).trans_le hle

private lemma starProjection_eigenspace_pow_eq {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) (μ₀ : ℝ)
    (k : ℕ) (u : EuclideanSpace ℝ (Fin m)) :
    (Module.End.eigenspace A.toEuclideanLin μ₀).starProjection ((A.toEuclideanLin ^ k) u) =
      μ₀ ^ k • (Module.End.eigenspace A.toEuclideanLin μ₀).starProjection u := by
  rw [starProjection_eigenspace_eq_sum hA μ₀, starProjection_eigenspace_eq_sum hA μ₀,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have heig : hA.eigenvalues i = μ₀ := (Finset.mem_filter.mp hi).2
  have hinner : ⟪hA.eigenvectorBasis i, (A.toEuclideanLin ^ k) u⟫_ℝ =
      ⟪hA.eigenvectorBasis i, u⟫_ℝ * μ₀ ^ k := by
    rw [pow_toEuclideanLin_eq_sum_eigenbasis hA k u, inner_sum]
    rw [Finset.sum_eq_single i]
    · rw [inner_smul_right, hA.eigenvectorBasis.inner_eq_one, mul_one, heig]
    · intro j _ hji
      rw [inner_smul_right, hA.eigenvectorBasis.inner_eq_zero hji.symm, mul_zero]
    · intro hi_univ
      exact absurd (Finset.mem_univ i) hi_univ
  rw [hinner, smul_smul, mul_comm (μ₀ ^ k)]

private lemma norm_sq_pow_eigenspace_decomp {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) (μ₀ : ℝ)
    (k : ℕ) (u : EuclideanSpace ℝ (Fin m)) :
    ‖(A.toEuclideanLin ^ k) u‖ ^ 2 =
      ‖(Module.End.eigenspace A.toEuclideanLin μ₀).starProjection u‖ ^ 2 * μ₀ ^ (2 * k) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ hA.eigenvalues i ≠ μ₀),
          ⟪hA.eigenvectorBasis i, u⟫_ℝ ^ 2 * hA.eigenvalues i ^ (2 * k) := by
  rw [norm_sq_pow_toEuclideanLin_eq hA k u,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m ↦ hA.eigenvalues i = μ₀),
    norm_sq_starProjection_eigenspace_eq hA μ₀ u, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [(Finset.mem_filter.mp hi).2]

private lemma norm_sq_starProjection_mul_pow_le_norm_sq_pow {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosSemidef) (μ₀ : ℝ)
    (k : ℕ) (u : EuclideanSpace ℝ (Fin m)) :
    ‖(Module.End.eigenspace A.toEuclideanLin μ₀).starProjection u‖ ^ 2 * μ₀ ^ (2 * k) ≤
      ‖(A.toEuclideanLin ^ k) u‖ ^ 2 := by
  rw [norm_sq_pow_eigenspace_decomp hA.isHermitian μ₀ k u]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ ?_)
  exact mul_nonneg (sq_nonneg _) (pow_nonneg (hA.eigenvalues_nonneg i) _)

/-- **Geometric convergence bound for Rayleigh quotients under power iteration**: if `A` is
positive semidefinite with largest eigenvalue `μ₀ > 0`, `u` has nonzero projection onto the
`μ₀`-eigenspace `E_top`, and all eigenvalues strictly below `μ₀` are bounded above by
`μ_sub ≥ 0`, then
`0 ≤ μ₀ - rayleighApprox A ((A.toEuclideanLin ^ k) u) ≤
  μ₀ * (‖u - E_top.starProjection u‖ ^ 2 / ‖E_top.starProjection u‖ ^ 2) * (μ_sub / μ₀) ^ (2 * k)`.
-/
theorem rayleighApprox_pow_geometric_bound {m : ℕ} [NeZero m]
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosSemidef)
    {u : EuclideanSpace ℝ (Fin m)}
    (hμ₀_pos : 0 < hA.isHermitian.eigenvalues₀ 0)
    (hu : ∃ i : Fin m, hA.isHermitian.eigenvalues i = hA.isHermitian.eigenvalues₀ 0 ∧
      ⟪hA.isHermitian.eigenvectorBasis i, u⟫_ℝ ≠ 0)
    {μ_sub : ℝ} (hμ_sub_nn : 0 ≤ μ_sub)
    (hgap : ∀ i : Fin m, hA.isHermitian.eigenvalues i < hA.isHermitian.eigenvalues₀ 0 →
      hA.isHermitian.eigenvalues i ≤ μ_sub)
    (k : ℕ) :
    let μ₀ := hA.isHermitian.eigenvalues₀ 0
    let E_top := Module.End.eigenspace A.toEuclideanLin μ₀
    0 ≤ μ₀ - rayleighApprox A ((A.toEuclideanLin ^ k) u) ∧
      μ₀ - rayleighApprox A ((A.toEuclideanLin ^ k) u) ≤
        μ₀ * (‖u - E_top.starProjection u‖ ^ 2 / ‖E_top.starProjection u‖ ^ 2) *
          (μ_sub / μ₀) ^ (2 * k) := by
  dsimp only
  set μ₀ := hA.isHermitian.eigenvalues₀ 0
  set E_top := Module.End.eigenspace A.toEuclideanLin μ₀
  set v := (A.toEuclideanLin ^ k) u
  have hv_ne : v ≠ 0 := pow_toEuclideanLin_ne_zero hA hμ₀_pos hu k
  have hv_norm_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  have hlo : 0 ≤ μ₀ - rayleighApprox A v :=
    sub_nonneg.mpr (rayleighApprox_le_eigenvalues₀_zero hA.isHermitian hv_ne)
  refine ⟨hlo, ?_⟩
  have htop_pos : 0 < ‖E_top.starProjection u‖ ^ 2 :=
    norm_sq_starProjection_eigenspace_pos hA.isHermitian hu
  have hden_ge : ‖E_top.starProjection u‖ ^ 2 * μ₀ ^ (2 * k) ≤ ‖v‖ ^ 2 :=
    norm_sq_starProjection_mul_pow_le_norm_sq_pow hA μ₀ k u
  have hnum_eq : μ₀ * ‖v‖ ^ 2 - ⟪v, A.toEuclideanLin v⟫_ℝ =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ hA.isHermitian.eigenvalues i ≠ μ₀),
        ⟪hA.isHermitian.eigenvectorBasis i, u⟫_ℝ ^ 2 *
          hA.isHermitian.eigenvalues i ^ (2 * k) * (μ₀ - hA.isHermitian.eigenvalues i) := by
    rw [norm_sq_pow_toEuclideanLin_eq hA.isHermitian k u,
      inner_pow_toEuclideanLin_apply_eq hA.isHermitian k u, Finset.mul_sum,
      ← Finset.sum_sub_distrib,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin m ↦ hA.isHermitian.eigenvalues i = μ₀)]
    have hzero_top :
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ hA.isHermitian.eigenvalues i = μ₀),
          (μ₀ * (⟪hA.isHermitian.eigenvectorBasis i, u⟫_ℝ ^ 2 *
              hA.isHermitian.eigenvalues i ^ (2 * k)) -
            ⟪hA.isHermitian.eigenvectorBasis i, u⟫_ℝ ^ 2 *
              hA.isHermitian.eigenvalues i ^ (2 * k + 1)) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [(Finset.mem_filter.mp hi).2, pow_succ]
      ring
    rw [hzero_top, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ]; ring
  have hnum_le : μ₀ * ‖v‖ ^ 2 - ⟪v, A.toEuclideanLin v⟫_ℝ ≤
      μ₀ * μ_sub ^ (2 * k) * ‖u - E_top.starProjection u‖ ^ 2 := by
    rw [hnum_eq, norm_sq_sub_starProjection_eigenspace_eq hA.isHermitian μ₀ u, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hne : hA.isHermitian.eigenvalues i ≠ μ₀ := (Finset.mem_filter.mp hi).2
    have hlt : hA.isHermitian.eigenvalues i < μ₀ :=
      lt_of_le_of_ne (eigenvalues_le_eigenvalues₀_zero hA.isHermitian i) hne
    have hpow_le : hA.isHermitian.eigenvalues i ^ (2 * k) ≤ μ_sub ^ (2 * k) :=
      pow_le_pow_left₀ (hA.eigenvalues_nonneg i) (hgap i hlt) (2 * k)
    have hprod_le : hA.isHermitian.eigenvalues i ^ (2 * k) * (μ₀ - hA.isHermitian.eigenvalues i) ≤
        μ_sub ^ (2 * k) * μ₀ :=
      mul_le_mul hpow_le (by linarith [hA.eigenvalues_nonneg i]) (sub_nonneg.mpr hlt.le)
        (pow_nonneg hμ_sub_nn _)
    calc
      ⟪hA.isHermitian.eigenvectorBasis i, u⟫_ℝ ^ 2 *
          hA.isHermitian.eigenvalues i ^ (2 * k) * (μ₀ - hA.isHermitian.eigenvalues i)
          = ⟪hA.isHermitian.eigenvectorBasis i, u⟫_ℝ ^ 2 *
              (hA.isHermitian.eigenvalues i ^ (2 * k) * (μ₀ - hA.isHermitian.eigenvalues i)) := by
            ring
      _ ≤ ⟪hA.isHermitian.eigenvectorBasis i, u⟫_ℝ ^ 2 * (μ_sub ^ (2 * k) * μ₀) :=
            mul_le_mul_of_nonneg_left hprod_le (sq_nonneg _)
      _ = μ₀ * μ_sub ^ (2 * k) * ⟪hA.isHermitian.eigenvectorBasis i, u⟫_ℝ ^ 2 := by ring
  have hden_pos : 0 < ‖E_top.starProjection u‖ ^ 2 * μ₀ ^ (2 * k) :=
    mul_pos htop_pos (pow_pos hμ₀_pos _)
  have hsub_eq : μ₀ - rayleighApprox A v =
      (μ₀ * ‖v‖ ^ 2 - ⟪v, A.toEuclideanLin v⟫_ℝ) / ‖v‖ ^ 2 := by
    rw [rayleighApprox_def]; field_simp [hv_norm_pos.ne']
  calc
    μ₀ - rayleighApprox A v
        = (μ₀ * ‖v‖ ^ 2 - ⟪v, A.toEuclideanLin v⟫_ℝ) / ‖v‖ ^ 2 := hsub_eq
    _ ≤ (μ₀ * μ_sub ^ (2 * k) * ‖u - E_top.starProjection u‖ ^ 2) / ‖v‖ ^ 2 :=
        div_le_div_of_nonneg_right hnum_le hv_norm_pos.le
    _ ≤ (μ₀ * μ_sub ^ (2 * k) * ‖u - E_top.starProjection u‖ ^ 2) /
          (‖E_top.starProjection u‖ ^ 2 * μ₀ ^ (2 * k)) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
    _ = μ₀ * (‖u - E_top.starProjection u‖ ^ 2 / ‖E_top.starProjection u‖ ^ 2) *
          (μ_sub / μ₀) ^ (2 * k) := by
        rw [div_pow]; field_simp [hμ₀_pos.ne', htop_pos.ne']

/-- **Geometric convergence bound for the squared orthogonal residual to the top eigenspace**:
under the hypotheses of `rayleighApprox_pow_geometric_bound`, the normalized iterate
`w_k = normalizeVec ((A.toEuclideanLin ^ k) u)` satisfies
`‖w_k - E_top.starProjection w_k‖ ^ 2 ≤
  (‖u - E_top.starProjection u‖ ^ 2 / ‖E_top.starProjection u‖ ^ 2) * (μ_sub / μ₀) ^ (2 * k)`. -/
theorem norm_sq_sub_starProjection_pow_le {m : ℕ} [NeZero m]
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosSemidef)
    {u : EuclideanSpace ℝ (Fin m)}
    (hμ₀_pos : 0 < hA.isHermitian.eigenvalues₀ 0)
    (hu : ∃ i : Fin m, hA.isHermitian.eigenvalues i = hA.isHermitian.eigenvalues₀ 0 ∧
      ⟪hA.isHermitian.eigenvectorBasis i, u⟫_ℝ ≠ 0)
    {μ_sub : ℝ} (hμ_sub_nn : 0 ≤ μ_sub)
    (hgap : ∀ i : Fin m, hA.isHermitian.eigenvalues i < hA.isHermitian.eigenvalues₀ 0 →
      hA.isHermitian.eigenvalues i ≤ μ_sub)
    (k : ℕ) :
    let μ₀ := hA.isHermitian.eigenvalues₀ 0
    let E_top := Module.End.eigenspace A.toEuclideanLin μ₀
    let w := normalizeVec ((A.toEuclideanLin ^ k) u)
    ‖w - E_top.starProjection w‖ ^ 2 ≤
      (‖u - E_top.starProjection u‖ ^ 2 / ‖E_top.starProjection u‖ ^ 2) *
        (μ_sub / μ₀) ^ (2 * k) := by
  dsimp only
  set μ₀ := hA.isHermitian.eigenvalues₀ 0
  set E_top := Module.End.eigenspace A.toEuclideanLin μ₀
  set v := (A.toEuclideanLin ^ k) u
  set w := normalizeVec v
  have hv_ne : v ≠ 0 := pow_toEuclideanLin_ne_zero hA hμ₀_pos hu k
  have hv_norm_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  have htop_pos : 0 < ‖E_top.starProjection u‖ ^ 2 :=
    norm_sq_starProjection_eigenspace_pos hA.isHermitian hu
  have hw_sub : ‖w - E_top.starProjection w‖ ^ 2 = ‖v - E_top.starProjection v‖ ^ 2 / ‖v‖ ^ 2 := by
    have hlin : w - E_top.starProjection w = (‖v‖⁻¹ : ℝ) • (v - E_top.starProjection v) := by
      simp only [w, normalizeVec_def, map_smul, smul_sub]
    rw [hlin, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (norm_nonneg v)),
      mul_pow, inv_pow, div_eq_inv_mul, mul_comm]
  have hv_perp_eq : ‖v - E_top.starProjection v‖ ^ 2 =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ hA.isHermitian.eigenvalues i ≠ μ₀),
        ⟪hA.isHermitian.eigenvectorBasis i, u⟫_ℝ ^ 2 * hA.isHermitian.eigenvalues i ^ (2 * k) := by
    have hpyth : ‖v‖ ^ 2 = ‖E_top.starProjection v‖ ^ 2 + ‖v - E_top.starProjection v‖ ^ 2 := by
      simpa only [Submodule.starProjection_orthogonal_val] using
        Submodule.norm_sq_eq_add_norm_sq_starProjection v E_top
    have hproj_norm :
        ‖E_top.starProjection v‖ ^ 2 = ‖E_top.starProjection u‖ ^ 2 * μ₀ ^ (2 * k) := by
      rw [starProjection_eigenspace_pow_eq hA.isHermitian μ₀ k u, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs, ← pow_mul, mul_comm k 2, mul_comm]
    rw [norm_sq_pow_eigenspace_decomp hA.isHermitian μ₀ k u, hproj_norm] at hpyth
    linarith
  have hv_perp_le : ‖v - E_top.starProjection v‖ ^ 2 ≤
      μ_sub ^ (2 * k) * ‖u - E_top.starProjection u‖ ^ 2 := by
    rw [hv_perp_eq, norm_sq_sub_starProjection_eigenspace_eq hA.isHermitian μ₀ u, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hne : hA.isHermitian.eigenvalues i ≠ μ₀ := (Finset.mem_filter.mp hi).2
    have hlt : hA.isHermitian.eigenvalues i < μ₀ :=
      lt_of_le_of_ne (eigenvalues_le_eigenvalues₀_zero hA.isHermitian i) hne
    have hpow_le : hA.isHermitian.eigenvalues i ^ (2 * k) ≤ μ_sub ^ (2 * k) :=
      pow_le_pow_left₀ (hA.eigenvalues_nonneg i) (hgap i hlt) (2 * k)
    calc
      ⟪hA.isHermitian.eigenvectorBasis i, u⟫_ℝ ^ 2 * hA.isHermitian.eigenvalues i ^ (2 * k)
          ≤ ⟪hA.isHermitian.eigenvectorBasis i, u⟫_ℝ ^ 2 * μ_sub ^ (2 * k) :=
            mul_le_mul_of_nonneg_left hpow_le (sq_nonneg _)
      _ = μ_sub ^ (2 * k) * ⟪hA.isHermitian.eigenvectorBasis i, u⟫_ℝ ^ 2 := by ring
  have hden_ge : ‖E_top.starProjection u‖ ^ 2 * μ₀ ^ (2 * k) ≤ ‖v‖ ^ 2 :=
    norm_sq_starProjection_mul_pow_le_norm_sq_pow hA μ₀ k u
  have hden_pos : 0 < ‖E_top.starProjection u‖ ^ 2 * μ₀ ^ (2 * k) :=
    mul_pos htop_pos (pow_pos hμ₀_pos _)
  calc
    ‖w - E_top.starProjection w‖ ^ 2
        = ‖v - E_top.starProjection v‖ ^ 2 / ‖v‖ ^ 2 := hw_sub
    _ ≤ (μ_sub ^ (2 * k) * ‖u - E_top.starProjection u‖ ^ 2) / ‖v‖ ^ 2 :=
        div_le_div_of_nonneg_right hv_perp_le hv_norm_pos.le
    _ ≤ (μ_sub ^ (2 * k) * ‖u - E_top.starProjection u‖ ^ 2) /
          (‖E_top.starProjection u‖ ^ 2 * μ₀ ^ (2 * k)) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
    _ = (‖u - E_top.starProjection u‖ ^ 2 / ‖E_top.starProjection u‖ ^ 2) *
          (μ_sub / μ₀) ^ (2 * k) := by rw [div_pow]; field_simp [hμ₀_pos.ne', htop_pos.ne']

/-- **Geometric sine convergence to the projected top eigenvector**: under the hypotheses of
`rayleighApprox_pow_geometric_bound`, the sine of the angle between `(A.toEuclideanLin ^ k) u`
and `E_top.starProjection u` decays at rate `(μ_sub / μ₀) ^ k`. -/
theorem sin_vecAngle_pow_le {m : ℕ} [NeZero m]
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosSemidef)
    {u : EuclideanSpace ℝ (Fin m)}
    (hμ₀_pos : 0 < hA.isHermitian.eigenvalues₀ 0)
    (hu : ∃ i : Fin m, hA.isHermitian.eigenvalues i = hA.isHermitian.eigenvalues₀ 0 ∧
      ⟪hA.isHermitian.eigenvectorBasis i, u⟫_ℝ ≠ 0)
    {μ_sub : ℝ} (hμ_sub_nn : 0 ≤ μ_sub)
    (hgap : ∀ i : Fin m, hA.isHermitian.eigenvalues i < hA.isHermitian.eigenvalues₀ 0 →
      hA.isHermitian.eigenvalues i ≤ μ_sub)
    (k : ℕ) :
    let μ₀ := hA.isHermitian.eigenvalues₀ 0
    let E_top := Module.End.eigenspace A.toEuclideanLin μ₀
    Real.sin (Submodule.vecAngle ℝ ((A.toEuclideanLin ^ k) u) (E_top.starProjection u)) ≤
      (‖u - E_top.starProjection u‖ / ‖E_top.starProjection u‖) * (μ_sub / μ₀) ^ k := by
  dsimp only
  set μ₀ := hA.isHermitian.eigenvalues₀ 0
  set E_top := Module.End.eigenspace A.toEuclideanLin μ₀
  set v := (A.toEuclideanLin ^ k) u
  have hv_ne : v ≠ 0 := pow_toEuclideanLin_ne_zero hA hμ₀_pos hu k
  have htop_pos : 0 < ‖E_top.starProjection u‖ := by
    have hsq : 0 < ‖E_top.starProjection u‖ ^ 2 :=
      norm_sq_starProjection_eigenspace_pos hA.isHermitian hu
    exact norm_pos_iff.mpr (fun h0 ↦ by simp [h0] at hsq)
  have htop_ne : E_top.starProjection u ≠ 0 := norm_pos_iff.mp htop_pos
  have hproj_span : (Submodule.span ℝ {E_top.starProjection u}).starProjection v =
      E_top.starProjection v := by
    have hmem : E_top.starProjection v ∈ Submodule.span ℝ {E_top.starProjection u} := by
      rw [starProjection_eigenspace_pow_eq hA.isHermitian μ₀ k u]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    have horth : v - E_top.starProjection v ∈ (Submodule.span ℝ {E_top.starProjection u})ᗮ := by
      have hle : Submodule.span ℝ {E_top.starProjection u} ≤ E_top :=
        Submodule.span_le.mpr
          (Set.singleton_subset_iff.mpr (Submodule.starProjection_apply_mem _ _))
      exact Submodule.orthogonal_le hle (Submodule.sub_starProjection_mem_orthogonal v)
    exact Submodule.eq_starProjection_of_mem_orthogonal hmem horth
  have hsin_eq : Real.sin (Submodule.vecAngle ℝ v (E_top.starProjection u)) =
      ‖normalizeVec v - E_top.starProjection (normalizeVec v)‖ := by
    rw [Submodule.sin_vecAngle_eq ℝ hv_ne htop_ne, hproj_span]
    have hlin : normalizeVec v - E_top.starProjection (normalizeVec v) =
        (‖v‖⁻¹ : ℝ) • (v - E_top.starProjection v) := by
      simp only [normalizeVec_def, map_smul, smul_sub]
    rw [hlin, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (norm_nonneg v)),
      inv_mul_eq_div]
  rw [hsin_eq]
  have hsq_bound : ‖normalizeVec v - E_top.starProjection (normalizeVec v)‖ ^ 2 ≤
      (‖u - E_top.starProjection u‖ ^ 2 / ‖E_top.starProjection u‖ ^ 2) *
        (μ_sub / μ₀) ^ (2 * k) :=
    norm_sq_sub_starProjection_pow_le hA hμ₀_pos hu hμ_sub_nn hgap k
  have hrhs_eq : (‖u - E_top.starProjection u‖ ^ 2 / ‖E_top.starProjection u‖ ^ 2) *
      (μ_sub / μ₀) ^ (2 * k) =
      ((‖u - E_top.starProjection u‖ / ‖E_top.starProjection u‖) * (μ_sub / μ₀) ^ k) ^ 2 := by
    rw [mul_pow, div_pow, ← pow_mul, mul_comm k 2]
    ring
  have hsq_bound' : ‖normalizeVec v - E_top.starProjection (normalizeVec v)‖ ^ 2 ≤
      ((‖u - E_top.starProjection u‖ / ‖E_top.starProjection u‖) * (μ_sub / μ₀) ^ k) ^ 2 :=
    hsq_bound.trans_eq hrhs_eq
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq_bound'

/-- **Power iteration convergence**: for a positive-semidefinite matrix `A` on `Fin m` (`m ≠ 0`)
with largest eigenvalue `μ₀ > 0` and initial vector `u` having nonzero projection onto the
`μ₀`-eigenspace, every power iterate `(A.toEuclideanLin ^ k) u` is nonzero and its Rayleigh
quotient converges to `μ₀`. -/
theorem tendsto_rayleighApprox_pow {m : ℕ} [NeZero m]
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosSemidef)
    {u : EuclideanSpace ℝ (Fin m)}
    (hμ₀_pos : 0 < hA.isHermitian.eigenvalues₀ 0)
    (hu : ∃ i : Fin m, hA.isHermitian.eigenvalues i = hA.isHermitian.eigenvalues₀ 0 ∧
      ⟪hA.isHermitian.eigenvectorBasis i, u⟫_ℝ ≠ 0) :
    (∀ k : ℕ, (A.toEuclideanLin ^ k) u ≠ 0) ∧
      Filter.Tendsto (fun k ↦ rayleighApprox A ((A.toEuclideanLin ^ k) u))
        Filter.atTop (nhds (hA.isHermitian.eigenvalues₀ 0)) := by
  refine ⟨fun k ↦ pow_toEuclideanLin_ne_zero hA hμ₀_pos hu k, ?_⟩
  set μ₀ := hA.isHermitian.eigenvalues₀ 0
  set E_top := Module.End.eigenspace A.toEuclideanLin μ₀
  set S_lt := Finset.univ.filter (fun i : Fin m ↦ hA.isHermitian.eigenvalues i < μ₀)
  have hsub_exists : ∃ μ_sub : ℝ, 0 ≤ μ_sub ∧ μ_sub < μ₀ ∧
      ∀ i : Fin m, hA.isHermitian.eigenvalues i < μ₀ → hA.isHermitian.eigenvalues i ≤ μ_sub := by
    by_cases hne : S_lt.Nonempty
    · refine ⟨S_lt.sup' hne hA.isHermitian.eigenvalues, ?_, ?_, ?_⟩
      · obtain ⟨i, _⟩ := hne
        exact (hA.eigenvalues_nonneg i).trans (Finset.le_sup' hA.isHermitian.eigenvalues ‹_›)
      · exact (Finset.sup'_lt_iff hne).mpr fun i hi ↦ (Finset.mem_filter.mp hi).2
      · intro i hi
        exact Finset.le_sup' hA.isHermitian.eigenvalues
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨0, le_rfl, hμ₀_pos, fun i hi ↦ ?_⟩
      have hmem : i ∈ S_lt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      rw [hne] at hmem
      exact absurd hmem (Finset.notMem_empty i)
  obtain ⟨μ_sub, hμ_sub_nn, hμ_sub_lt, hgap⟩ := hsub_exists
  set C : ℝ := μ₀ * (‖u - E_top.starProjection u‖ ^ 2 / ‖E_top.starProjection u‖ ^ 2)
  have htend_pow : Filter.Tendsto (fun k : ℕ ↦ (μ_sub / μ₀) ^ (2 * k)) Filter.atTop (nhds 0) := by
    have hlt1 : (μ_sub / μ₀) ^ 2 < 1 := by
      have hq_nn : 0 ≤ μ_sub / μ₀ := div_nonneg hμ_sub_nn hμ₀_pos.le
      have hq_lt : μ_sub / μ₀ < 1 := (div_lt_one hμ₀_pos).mpr hμ_sub_lt
      nlinarith
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) hlt1
    simpa only [← pow_mul, mul_comm] using hpow
  have htend_rhs : Filter.Tendsto (fun k : ℕ ↦ C * (μ_sub / μ₀) ^ (2 * k))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using htend_pow.const_mul C
  have htend_diff :
      Filter.Tendsto (fun k ↦ μ₀ - rayleighApprox A ((A.toEuclideanLin ^ k) u))
        Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_rhs ?_ ?_
    · intro k
      exact (rayleighApprox_pow_geometric_bound hA hμ₀_pos hu hμ_sub_nn hgap k).1
    · intro k
      exact (rayleighApprox_pow_geometric_bound hA hμ₀_pos hu hμ_sub_nn hgap k).2
  have hsub := tendsto_const_nhds (x := μ₀) |>.sub htend_diff
  simpa only [sub_sub_cancel, sub_zero] using hsub

end PowerConvergence

/-! ### 3. Rank-One Orthogonal Projectors (Compiled Eq. (9)) -/

section RankOneProjector

/-- Rank-one outer-product matrix `q qᵀ` associated with a vector `q : EuclideanSpace ℝ (Fin m)`. -/
def rankOneProjector {m : ℕ} (q : EuclideanSpace ℝ (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.vecMulVec q.ofLp q.ofLp

/-- Definitional expansion of `rankOneProjector`. -/
theorem rankOneProjector_def {m : ℕ} (q : EuclideanSpace ℝ (Fin m)) :
    rankOneProjector q = Matrix.vecMulVec q.ofLp q.ofLp :=
  rfl

/-- Entrywise formula for `rankOneProjector`. -/
@[simp, grind =]
theorem rankOneProjector_apply {m : ℕ} (q : EuclideanSpace ℝ (Fin m)) (i j : Fin m) :
    rankOneProjector q i j = q i * q j :=
  rfl

/-- `rankOneProjector q` is real symmetric (`IsHermitian`). -/
theorem isHermitian_rankOneProjector {m : ℕ} (q : EuclideanSpace ℝ (Fin m)) :
    (rankOneProjector q).IsHermitian := by
  ext i j
  simp [rankOneProjector_apply, mul_comm]

/-- `rankOneProjector q` is positive semidefinite. -/
theorem posSemidef_rankOneProjector {m : ℕ} (q : EuclideanSpace ℝ (Fin m)) :
    (rankOneProjector q).PosSemidef := by
  have hfact : rankOneProjector q =
      Matrix.replicateCol Unit q.ofLp * (Matrix.replicateCol Unit q.ofLp)ᴴ := by
    ext i j
    simp [Matrix.mul_apply, rankOneProjector_apply]
  rw [hfact]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- Product of two rank-one projectors `rankOneProjector q₁ * rankOneProjector q₂`. -/
theorem rankOneProjector_mul {m : ℕ} (q₁ q₂ : EuclideanSpace ℝ (Fin m)) :
    rankOneProjector q₁ * rankOneProjector q₂ =
      ⟪q₁, q₂⟫_ℝ • Matrix.vecMulVec q₁.ofLp q₂.ofLp := by
  rw [rankOneProjector_def, rankOneProjector_def, Matrix.vecMulVec_mul_vecMulVec,
    ← inner_eq_dotProduct, Matrix.vecMulVec_smul]

/-- For a unit vector `q`, `rankOneProjector q` is idempotent: `P * P = P`. -/
theorem rankOneProjector_mul_self {m : ℕ} {q : EuclideanSpace ℝ (Fin m)} (hq : ‖q‖ = 1) :
    rankOneProjector q * rankOneProjector q = rankOneProjector q := by
  rw [rankOneProjector_mul, real_inner_self_eq_norm_sq, hq, one_pow, one_smul,
    ← rankOneProjector_def]

/-- Orthogonal vectors `q₁, q₂` produce annihilating rank-one projectors `P₁ * P₂ = 0`. -/
theorem rankOneProjector_mul_of_inner_eq_zero {m : ℕ} {q₁ q₂ : EuclideanSpace ℝ (Fin m)}
    (h12 : ⟪q₁, q₂⟫_ℝ = 0) :
    rankOneProjector q₁ * rankOneProjector q₂ = 0 := by
  rw [rankOneProjector_mul, h12, zero_smul]

/-- Action of `(rankOneProjector q).toEuclideanLin` on a vector `v`. -/
theorem rankOneProjector_mulVec {m : ℕ} (q v : EuclideanSpace ℝ (Fin m)) :
    (rankOneProjector q).toEuclideanLin v = ⟪q, v⟫_ℝ • q := by
  apply WithLp.ofLp_injective 2
  change rankOneProjector q *ᵥ v.ofLp = ⟪q, v⟫_ℝ • q.ofLp
  rw [rankOneProjector_def, Matrix.vecMulVec_mulVec, op_smul_eq_smul, ← inner_eq_dotProduct]

/-- For a unit vector `q`, the Euclidean operator induced by `rankOneProjector q` coincides with
the orthogonal projection onto `ℝ ∙ q`. -/
theorem toEuclideanLin_rankOneProjector_eq_starProjection {m : ℕ}
    {q : EuclideanSpace ℝ (Fin m)} (hq : ‖q‖ = 1) :
    (rankOneProjector q).toEuclideanLin =
      ((Submodule.span ℝ {q}).starProjection :
        EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :=
  LinearMap.ext fun v ↦
    (rankOneProjector_mulVec q v).trans (Submodule.starProjection_unit_singleton ℝ hq v).symm

/-- Any nonzero vector `q` defines a rank-one projector of matrix rank `1`. -/
theorem rank_rankOneProjector_eq_one {m : ℕ} {q : EuclideanSpace ℝ (Fin m)} (hq : q ≠ 0) :
    (rankOneProjector q).rank = 1 := by
  have hle : (rankOneProjector q).rank ≤ 1 := Matrix.rank_vecMulVec_le q.ofLp q.ofLp
  have hq_norm_pos : 0 < ‖q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hq)
  have hmem : q.ofLp ∈ LinearMap.range (rankOneProjector q).mulVecLin := by
    refine ⟨(‖q‖ ^ 2)⁻¹ • q.ofLp, ?_⟩
    change rankOneProjector q *ᵥ ((‖q‖ ^ 2)⁻¹ • q.ofLp) = q.ofLp
    rw [Matrix.mulVec_smul, rankOneProjector_def, Matrix.vecMulVec_mulVec,
      op_smul_eq_smul, ← inner_eq_dotProduct, real_inner_self_eq_norm_sq,
      smul_smul, inv_mul_cancel₀ hq_norm_pos.ne', one_smul]
  have hne0 : (⟨q.ofLp, hmem⟩ : LinearMap.range (rankOneProjector q).mulVecLin) ≠ 0 := by
    intro h0
    apply hq
    exact WithLp.ofLp_injective 2 (by simpa using congrArg Subtype.val h0)
  have hpos : 0 < (rankOneProjector q).rank :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨q.ofLp, hmem⟩, hne0⟩
  omega

end RankOneProjector

/-! ### 4. Non-Vacuity Witnesses on `Fin 2` -/

section Witnesses

/-- **Non-vacuity witness on `Fin 2`**: for the diagonal positive-semidefinite matrix
`A = Matrix.diagonal ![4, 1]` and initial vector `u = WithLp.toLp 2 ![1, 1]`, the Rayleigh
quotient increases strictly from `5 / 2` to `65 / 17` at the first power iteration step, while
`q = EuclideanSpace.single 0 1` and `q₂ = EuclideanSpace.single 1 1` yield idempotent rank-1
orthogonal projectors satisfying `P₀ * P₀ = P₀`, `P₀.rank = 1`, and `P₀ * P₁ = 0`. -/
theorem powerIteration_finTwo_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(4 : ℝ), 1]
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1]
    let q₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let q₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    A.PosSemidef ∧
      rayleighApprox A ((A.toEuclideanLin ^ 0) u) = 5 / 2 ∧
      rayleighApprox A ((A.toEuclideanLin ^ 1) u) = 65 / 17 ∧
      rayleighApprox A ((A.toEuclideanLin ^ 0) u) < rayleighApprox A ((A.toEuclideanLin ^ 1) u) ∧
      rankOneProjector q₀ * rankOneProjector q₀ = rankOneProjector q₀ ∧
      (rankOneProjector q₀).rank = 1 ∧
      rankOneProjector q₀ * rankOneProjector q₁ = 0 := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(4 : ℝ), 1]
  set u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1]
  set q₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  set q₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hA : A.PosSemidef := Matrix.PosSemidef.diagonal (fun i ↦ by fin_cases i <;> norm_num)
  have hAu : A.toEuclideanLin u = WithLp.toLp 2 ![(4 : ℝ), 1] := by
    ext i
    fin_cases i <;> simp [A, u, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hA2u : A.toEuclideanLin (A.toEuclideanLin u) = WithLp.toLp 2 ![(16 : ℝ), 1] := by
    rw [hAu]
    ext i
    fin_cases i <;>
      simp [A, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]; norm_num
  have hnorm0 : ‖u‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [u]; norm_num
  have hinner0 : ⟪u, A.toEuclideanLin u⟫_ℝ = 5 := by
    rw [hAu, inner_eq_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [u]; norm_num
  have hr0 : rayleighApprox A ((A.toEuclideanLin ^ 0) u) = 5 / 2 := by
    rw [pow_zero, one_apply_eq_self, rayleighApprox_def, hinner0, hnorm0]
  have hnorm1 : ‖A.toEuclideanLin u‖ ^ 2 = 17 := by
    rw [hAu, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp; norm_num
  have hinner1 : ⟪A.toEuclideanLin u, A.toEuclideanLin (A.toEuclideanLin u)⟫_ℝ = 65 := by
    rw [hA2u, hAu, inner_eq_dotProduct, dotProduct, Fin.sum_univ_two]
    simp; norm_num
  have hr1 : rayleighApprox A ((A.toEuclideanLin ^ 1) u) = 65 / 17 := by
    rw [pow_one, rayleighApprox_def, hinner1, hnorm1]
  have hq₀_norm : ‖q₀‖ = 1 := by simp [q₀]
  have hq₀_ne : q₀ ≠ 0 := by simp [q₀]
  have h01 : ⟪q₀, q₁⟫_ℝ = 0 := by
    rw [inner_eq_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [q₀, q₁]
  refine ⟨hA, hr0, hr1, by rw [hr0, hr1]; norm_num,
    rankOneProjector_mul_self hq₀_norm, rank_rankOneProjector_eq_one hq₀_ne,
    rankOneProjector_mul_of_inner_eq_zero h01⟩

/-- **Subspace iteration non-vacuity witness on `Fin 2`**: starting from the linearly independent
pair `![![1, 1], ![1, -1]]` and `A = Matrix.diagonal ![4, 1]`, one step of `subspaceIterStep`
yields an orthonormal pair spanning `ℝ^2`. -/
theorem subspaceIter_finTwo_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(4 : ℝ), 1]
    let U₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![(1 : ℝ), 1], WithLp.toLp 2 ![(1 : ℝ), -1]]
    Orthonormal ℝ (subspaceIter A U₀ 1) ∧
      Submodule.span ℝ (Set.range (subspaceIter A U₀ 1)) = ⊤ := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(4 : ℝ), 1]
  set U₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![(1 : ℝ), 1], WithLp.toLp 2 ![(1 : ℝ), -1]]
  have hAU₀0 : A.toEuclideanLin (U₀ 0) = WithLp.toLp 2 ![(4 : ℝ), 1] := by
    ext i; fin_cases i <;>
      simp [A, U₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hAU₀1 : A.toEuclideanLin (U₀ 1) = WithLp.toLp 2 ![(4 : ℝ), -1] := by
    ext i; fin_cases i <;>
      simp [A, U₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hli_A : LinearIndependent ℝ (fun i ↦ A.toEuclideanLin (U₀ i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
    have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
    simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.zero_apply, hAU₀0, hAU₀1, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc0 hc1
    fin_cases i <;> dsimp <;> linarith
  have hli_norm : LinearIndependent ℝ (fun i ↦ normalizeVec (A.toEuclideanLin (U₀ i))) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hc' : ∑ j : Fin 2, (c j * ‖A.toEuclideanLin (U₀ j)‖⁻¹) • A.toEuclideanLin (U₀ j) = 0 := by
      simpa [normalizeVec_def, smul_smul] using hc
    have hcoeff := (Fintype.linearIndependent_iff.mp hli_A) _ hc' i
    exact (mul_eq_zero.mp hcoeff).resolve_right
      (inv_ne_zero (norm_ne_zero_iff.mpr (hli_A.ne_zero i)))
  obtain ⟨horth, hspan⟩ := orthonormal_subspaceIterStep A U₀ hli_norm
  refine ⟨horth, ?_⟩
  rw [subspaceIter_succ, subspaceIter_zero, hspan, eq_top_iff]
  intro x _
  have hx : x = ((x 0 + 4 * x 1) / 8) • A.toEuclideanLin (U₀ 0) +
      ((x 0 - 4 * x 1) / 8) • A.toEuclideanLin (U₀ 1) := by
    ext i; rw [hAU₀0, hAU₀1]; fin_cases i <;> simp <;> ring
  rw [hx]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

end Witnesses

end Papers.arxiv_1602_08800
