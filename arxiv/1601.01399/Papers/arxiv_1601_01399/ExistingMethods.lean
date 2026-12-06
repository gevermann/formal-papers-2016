module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaohang Yu, Zefeng Yu, Yi Xu, and Yisheng
   Song, "An adaptive gradient method for computing generalized tensor eigenpairs",
   arXiv:1601.01399v1 (Gradient_methods.tex), https://arxiv.org/abs/1601.01399. Original paper
   copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.LinearAlgebra.StructuredTensor.Eigenvalue
public import PaperLib.LinearAlgebra.StructuredTensor.Positivity

/-!
# Existing Gradient and Power Methods for Generalized Tensor Eigenpairs

Formalization of Section 2 (together with the Rayleigh Hessian formula from Section 1) of
Gaohang Yu, Zefeng Yu, Yi Xu, and Yisheng Song, *"An adaptive gradient method for computing
generalized tensor eigenpairs"*, `arXiv:1601.01399v1` (`Gradient_methods.tex`).

## Main declarations

All declarations below live in `namespace Papers.arxiv_1601_01399`:

* Unit sphere normalization: `sphereProj` (`sphereProj_def`, `sphereProj_apply`,
  `sphereProj_zero`, `sphereProj_mem_l2UnitSphere`, `sphereProj_eq_self_of_mem_l2UnitSphere`,
  `sphereProj_smul_pos`).
* Algorithm 1 (S-HOPM): `shopmStep`, `shopmIter`, `shopmEigenvalue`,
  `shopmStep_eq_proj_grad_step`, `shopmStep_eq_proj_true_grad_step`,
  `shopmStep_eq_proj_paper_grad_step`, `shopm_fderiv_homogForm_apply`,
  `shopm_grad_coeff_discrepancy`, `shopmStep_eq_self_of_isZEigenpair`,
  `shopmIter_eq_const_of_isZEigenpair`.
* Algorithm 2 (GEAP): `geapSymmOuterProd`, `geapHessian`, `geapShift`, `geapRawStep`,
  `geapStep`, `geapIter`, `geapEigenvalue`, `geapShift_add_smul_one_posDef`,
  `geapStep_mem_l2UnitSphere`, `geapRawStep_of_stationary`, `geapStep_fixed_of_stationary`.
* Section 2.2 curvilinear parametrization (SSPM): `curvilinearCurve`,
  `curvilinearCurve_mem_l2UnitSphere`, `curvilinearCurve_mem_span`,
  `mem_l2UnitSphere_inter_span_iff`, `curvilinearCurve_inv_norm`,
  `curvilinearCurve_vecContract_inv_norm`, `curvilinearCurve_eq_sphereProj_add_smul`,
  `add_smul_not_mem_l2UnitSphere_of_ne_zero`,
  `not_mem_l2UnitSphere_curvilinearCurve_of_dotProduct_ne_zero`,
  `curvilinearCurve_sspm_counterexample`, `curvilinearCurve_dotProduct_tangentGrad_eq_zero`,
  `curvilinearCurve_tangentGrad_mem_l2UnitSphere`.

## Source correspondence

Formalizes `Gradient_methods.tex` (`arXiv:1601.01399v1`):
* Section 1 unnumbered Rayleigh Hessian display (lines 155–162) and tangent orthogonality
  (Eq. (7), lines 164–167): `geapSymmOuterProd`, `geapHessian`,
  `curvilinearCurve_dotProduct_tangentGrad_eq_zero`.
* Section 2.1 Algorithm 1 (S-HOPM, Eq. (8), lines 188–210): `shopmStep`, `shopmIter`,
  `shopmEigenvalue`, `shopmStep_eq_proj_grad_step`, `shopmStep_eq_self_of_isZEigenpair`,
  `shopm_grad_coeff_discrepancy`.
* Section 2.1 Algorithm 2 (GEAP, lines 212–221): `geapShift`, `geapRawStep`, `geapStep`,
  `geapIter`, `geapEigenvalue`, `geapShift_add_smul_one_posDef`, `geapRawStep_of_stationary`,
  `geapStep_fixed_of_stationary`.
* Section 2.2 2D subspace curvilinear parametrization (Eq. (9), lines 234–241): `curvilinearCurve`,
  `curvilinearCurve_mem_l2UnitSphere`, `mem_l2UnitSphere_inter_span_iff`,
  `curvilinearCurve_inv_norm`, `curvilinearCurve_eq_sphereProj_add_smul`,
  `curvilinearCurve_sspm_counterexample`.

## Formalization notes

Three statement discrepancies in Section 2 of `Gradient_methods.tex` (`arXiv:1601.01399v1`) are
documented and verified here:
1. Line 209 writes `g(x_k) = \nabla f(x_k) = (1/m) \mathcal{A} x_k^{m-1}` for
   `f(x) = \mathcal{A} x^m`, whereas the true gradient is `m \mathcal{A} x_k^{m-1}`
   (`shopm_grad_coeff_discrepancy`); both normalize identically (`shopmStep_eq_proj_grad_step`).
2. Lines 237–238 claim `x(\alpha) = \sqrt{1 - \alpha^2 \|g_k\|^2} x_k + \alpha g_k` parametrizes
   `\mathbb{S}^{n-1} \cap \mathrm{span}\{x_k, g_k\}` for `g_k = \mathcal{A} x_k^{m-1}`, which
   fails unit norm whenever `x_k \cdot g_k \ne 0` (`curvilinearCurve_sspm_counterexample`) and
   requires `x_k \cdot g_k = 0` (`curvilinearCurve_mem_l2UnitSphere`,
   `mem_l2UnitSphere_inter_span_iff`, satisfied by the tangent-plane gradient in Eq. (6)).
3. Line 241 writes `x(\alpha) = x_k + \sigma g_k` without dividing by `\|x_k + \sigma g_k\|`
   (`curvilinearCurve_eq_sphereProj_add_smul`, `add_smul_not_mem_l2UnitSphere_of_ne_zero`).
-/

public section

open scoped Matrix
open CubicTensor

namespace Papers.arxiv_1601_01399

/-! ### Private Euclidean and spectral helpers -/

private lemma dot_self_eq_sum_sq {n : ℕ} (x : Fin n → ℝ) :
    x ⬝ᵥ x = ∑ i : Fin n, x i ^ 2 := by simp [dotProduct, sq]

private lemma dot_self_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ x := by
  rw [dot_self_eq_sum_sq]; exact Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)

private lemma exists_coord_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) :
    ∃ i : Fin n, x i ≠ 0 := by
  by_contra hall; push Not at hall; exact hx (funext hall)

private lemma dot_self_pos_of_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  rw [dot_self_eq_sum_sq]; obtain ⟨i, hi⟩ := exists_coord_ne_zero hx
  exact Finset.sum_pos' (fun j _ ↦ sq_nonneg (x j)) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

private lemma minEigenvalue_smul_one {n : ℕ} [Nonempty (Fin n)] (c : ℝ) :
    ((Matrix.isHermitian_one : (1 : Matrix (Fin n) (Fin n) ℝ).IsHermitian).smul
      (IsSelfAdjoint.all c)).minEigenvalue = c := by
  have hC : (c • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian :=
    Matrix.isHermitian_one.smul (IsSelfAdjoint.all c)
  obtain ⟨i, hi⟩ := hC.isLeast_range_eigenvalues_minEigenvalue.1
  have hv := hC.mulVec_eigenvectorBasis i
  have hne : (hC.eigenvectorBasis i).ofLp ≠ 0 := fun h0 ↦ by
    have hn := hC.eigenvectorBasis.norm_eq_one i
    rw [show hC.eigenvectorBasis i = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at hn
    exact zero_ne_one hn
  have hmul : (c • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (hC.eigenvectorBasis i).ofLp =
      c • (hC.eigenvectorBasis i).ofLp := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hmul] at hv
  exact hi.symm.trans (smul_left_injective ℝ hne hv).symm

/-! ### Section 1: Euclidean unit-sphere projection -/

section SphereProj

variable {n : ℕ}

/-- Projection of a vector onto the Euclidean unit sphere `l2UnitSphere n` (yielding `0` at `0`). -/
@[expose] noncomputable def sphereProj (x : Fin n → ℝ) : Fin n → ℝ :=
  (Real.sqrt (x ⬝ᵥ x))⁻¹ • x

theorem sphereProj_def (x : Fin n → ℝ) :
    sphereProj x = (Real.sqrt (x ⬝ᵥ x))⁻¹ • x := rfl

@[simp, grind =] theorem sphereProj_apply (x : Fin n → ℝ) (i : Fin n) :
    sphereProj x i = (Real.sqrt (x ⬝ᵥ x))⁻¹ * x i := rfl

@[simp, grind =] theorem sphereProj_zero : sphereProj (0 : Fin n → ℝ) = 0 := by
  funext i; simp [sphereProj_apply]

/-- Normalization of any nonzero vector lies on `l2UnitSphere n`. -/
theorem sphereProj_mem_l2UnitSphere {x : Fin n → ℝ} (hx : x ≠ 0) :
    sphereProj x ∈ l2UnitSphere n := by
  have hpos : 0 < x ⬝ᵥ x := dot_self_pos_of_ne_zero hx
  rw [mem_l2UnitSphere_iff, sphereProj_def, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, smul_eq_mul]
  have hmul : (Real.sqrt (x ⬝ᵥ x))⁻¹ * ((Real.sqrt (x ⬝ᵥ x))⁻¹ * (x ⬝ᵥ x)) =
      (Real.sqrt (x ⬝ᵥ x) ^ 2)⁻¹ * (x ⬝ᵥ x) := by ring
  rw [hmul, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-- Normalization of a nonzero vector is nonzero. -/
theorem sphereProj_ne_zero {x : Fin n → ℝ} (hx : x ≠ 0) : sphereProj x ≠ 0 :=
  ne_zero_of_mem_l2UnitSphere (sphereProj_mem_l2UnitSphere hx)

/-- `sphereProj` fixes every vector already on `l2UnitSphere n`. -/
theorem sphereProj_eq_self_of_mem_l2UnitSphere {x : Fin n → ℝ} (hx : x ∈ l2UnitSphere n) :
    sphereProj x = x := by
  rw [sphereProj_def, mem_l2UnitSphere_iff.mp hx, Real.sqrt_one, inv_one, one_smul]

/-- `sphereProj` is invariant under positive scalar multiplication. -/
theorem sphereProj_smul_pos {c : ℝ} (hc : 0 < c) (x : Fin n → ℝ) :
    sphereProj (c • x) = sphereProj x := by
  have hdot : (c • x) ⬝ᵥ (c • x) = c ^ 2 * (x ⬝ᵥ x) := by
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
  funext i; simp only [sphereProj_apply, Pi.smul_apply, smul_eq_mul]
  rw [hdot, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, mul_inv, mul_assoc,
    mul_left_comm c⁻¹ _, inv_mul_cancel_left₀ hc.ne']

/-- Negating a positively scaled direction under negative scaling. -/
theorem sphereProj_smul_neg {c : ℝ} (hc : c < 0) (x : Fin n → ℝ) :
    sphereProj (c • x) = -sphereProj x := by
  have hdot : (c • x) ⬝ᵥ (c • x) = c ^ 2 * (x ⬝ᵥ x) := by
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
  funext i; simp only [sphereProj_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  rw [hdot, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, abs_of_neg hc, mul_inv, inv_neg,
    neg_mul, neg_mul, mul_assoc, mul_left_comm c⁻¹ _, inv_mul_cancel_left₀ hc.ne]

end SphereProj

/-! ### Section 2: Algorithm 1 — Symmetric Higher-Order Power Method (S-HOPM) -/

section SHOPM

variable {m n : ℕ}

/-- One iteration of the symmetric higher-order power method (S-HOPM): normalize `A x^{m-1}`. -/
@[expose] noncomputable def shopmStep (A : CubicTensor m n ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  sphereProj (A.vecContract x)

theorem shopmStep_def (A : CubicTensor m n ℝ) (x : Fin n → ℝ) :
    shopmStep A x = sphereProj (A.vecContract x) := rfl

@[simp, grind =] theorem shopmStep_apply (A : CubicTensor m n ℝ) (x : Fin n → ℝ) (i : Fin n) :
    shopmStep A x i = sphereProj (A.vecContract x) i := rfl

/-- The `k`-th iterate of S-HOPM starting from `x₀`. -/
@[expose] noncomputable def shopmIter (A : CubicTensor m n ℝ) (x₀ : Fin n → ℝ)
    (k : ℕ) : Fin n → ℝ :=
  (shopmStep A)^[k] x₀

theorem shopmIter_def (A : CubicTensor m n ℝ) (x₀ : Fin n → ℝ) (k : ℕ) :
    shopmIter A x₀ k = (shopmStep A)^[k] x₀ := rfl

@[simp, grind =] theorem shopmIter_zero (A : CubicTensor m n ℝ) (x₀ : Fin n → ℝ) :
    shopmIter A x₀ 0 = x₀ := rfl

@[simp, grind =] theorem shopmIter_succ (A : CubicTensor m n ℝ) (x₀ : Fin n → ℝ) (k : ℕ) :
    shopmIter A x₀ (k + 1) = shopmStep A (shopmIter A x₀ k) :=
  Function.iterate_succ_apply' (shopmStep A) k x₀

/-- The Rayleigh-value estimate `A x_k^m` at step `k` of S-HOPM. -/
@[expose] noncomputable def shopmEigenvalue (A : CubicTensor m n ℝ) (x₀ : Fin n → ℝ) (k : ℕ) : ℝ :=
  A.homogForm (shopmIter A x₀ k)

theorem shopmEigenvalue_def (A : CubicTensor m n ℝ) (x₀ : Fin n → ℝ) (k : ℕ) :
    shopmEigenvalue A x₀ k = A.homogForm (shopmIter A x₀ k) := rfl

@[simp, grind =] theorem shopmEigenvalue_zero (A : CubicTensor m n ℝ) (x₀ : Fin n → ℝ) :
    shopmEigenvalue A x₀ 0 = A.homogForm x₀ := rfl

@[simp, grind =] theorem shopmEigenvalue_succ (A : CubicTensor m n ℝ) (x₀ : Fin n → ℝ)
    (k : ℕ) :
    shopmEigenvalue A x₀ (k + 1) = A.homogForm (shopmStep A (shopmIter A x₀ k)) := by
  simp [shopmEigenvalue_def]

/-- One S-HOPM step produces a unit vector whenever `A.vecContract x ≠ 0`. -/
theorem shopmStep_mem_l2UnitSphere {A : CubicTensor m n ℝ} {x : Fin n → ℝ}
    (hx : A.vecContract x ≠ 0) : shopmStep A x ∈ l2UnitSphere n :=
  sphereProj_mem_l2UnitSphere hx

/-- Every S-HOPM iterate remains on `l2UnitSphere n` when `A.vecContract` is nonvanishing on
the sphere. -/
theorem shopmIter_mem_l2UnitSphere {A : CubicTensor m n ℝ} {x₀ : Fin n → ℝ}
    (hx₀ : x₀ ∈ l2UnitSphere n) (hnonzero : ∀ x ∈ l2UnitSphere n, A.vecContract x ≠ 0)
    (k : ℕ) : shopmIter A x₀ k ∈ l2UnitSphere n := by
  induction k with
  | zero => simpa using hx₀
  | succ k ih => simpa using shopmStep_mem_l2UnitSphere (hnonzero _ ih)

/-- **Projected-gradient reformulation of S-HOPM**: for any positive scalar `c > 0`, taking
`g = c • A.vecContract x` and `d = g - x` yields `x + d = c • A.vecContract x` whose unit
normalization equals `shopmStep A x`. -/
theorem shopmStep_eq_proj_grad_step (A : CubicTensor m n ℝ) (x : Fin n → ℝ) {c : ℝ}
    (hc : 0 < c) :
    let g := c • A.vecContract x
    let d := g - x
    x + d = c • A.vecContract x ∧ sphereProj (x + d) = shopmStep A x := by
  refine ⟨add_sub_cancel x _, ?_⟩
  rw [add_sub_cancel, shopmStep_def, sphereProj_smul_pos hc]

/-- Projected-gradient reformulation of S-HOPM using the true gradient `m • A.vecContract x` of
`A.homogForm` (`0 < m`). -/
theorem shopmStep_eq_proj_true_grad_step (hm : 0 < m) (A : CubicTensor m n ℝ) (x : Fin n → ℝ) :
    let g := (m : ℝ) • A.vecContract x
    let d := g - x
    sphereProj (x + d) = shopmStep A x :=
  (shopmStep_eq_proj_grad_step A x (Nat.cast_pos.mpr hm)).2

/-- Projected-gradient reformulation of S-HOPM using the paper's stated scaling
`(1 / m) • A.vecContract x` (`0 < m`). -/
theorem shopmStep_eq_proj_paper_grad_step (hm : 0 < m) (A : CubicTensor m n ℝ) (x : Fin n → ℝ) :
    let g := ((1 : ℝ) / m) • A.vecContract x
    let d := g - x
    sphereProj (x + d) = shopmStep A x :=
  (shopmStep_eq_proj_grad_step A x (one_div_pos.mpr (Nat.cast_pos.mpr hm))).2

/-- Exact Fréchet derivative evaluation of `A.homogForm` for symmetric `A` of order `m ≥ 1`. -/
theorem shopm_fderiv_homogForm_apply (hm : 1 ≤ m) {A : CubicTensor m n ℝ} (hA : A.IsSymmetric)
    (x v : Fin n → ℝ) : fderiv ℝ A.homogForm x v = (m : ℝ) * (A.vecContract x ⬝ᵥ v) := by
  rw [(hA.hasFDerivAt_homogForm hm x).fderiv, homogFormFDeriv_apply]

/-- For symmetric `A` of order `m ≥ 2` and `A.homogForm x ≠ 0`, the true Fréchet derivative along
`x` differs from `(1 / m) * (A.vecContract x ⬝ᵥ x)`. -/
theorem shopm_fderiv_homogForm_ne_paper_grad (hm : 2 ≤ m) {A : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) {x : Fin n → ℝ} (hx : A.homogForm x ≠ 0) :
    fderiv ℝ A.homogForm x x ≠ (1 / (m : ℝ)) * (A.vecContract x ⬝ᵥ x) := by
  rw [shopm_fderiv_homogForm_apply (by omega) hA, dotProduct_comm,
    dotProduct_vecContract (by omega)]
  intro heq
  have hcoeff : (m : ℝ) = 1 / (m : ℝ) := mul_right_cancel₀ hx heq
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (1 : ℝ) / m < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  linarith

/-- Explicit witness of the S-HOPM gradient coefficient discrepancy at order `m = 4`: the true
directional derivative `fderiv ℝ (identity 4 2).homogForm ![1, 0] ![1, 0]` is `4`, whereas the
paper's `1 / m` coefficient formula gives `1 / 4`. -/
theorem shopm_grad_coeff_discrepancy :
    fderiv ℝ (identity 4 2 : CubicTensor 4 2 ℝ).homogForm ![1, 0] ![1, 0] = 4 ∧
      (1 / 4 : ℝ) * ((identity 4 2 : CubicTensor 4 2 ℝ).vecContract ![1, 0] ⬝ᵥ ![1, 0]) = 1 / 4 ∧
      fderiv ℝ (identity 4 2 : CubicTensor 4 2 ℝ).homogForm ![1, 0] ![1, 0] ≠
        (1 / 4 : ℝ) * ((identity 4 2 : CubicTensor 4 2 ℝ).vecContract ![1, 0] ⬝ᵥ ![1, 0]) := by
  have hsymm : (identity 4 2 : CubicTensor 4 2 ℝ).IsSymmetric :=
    (isDiagonal_identity 4 2).isSymmetric
  have hdot : (identity 4 2 : CubicTensor 4 2 ℝ).vecContract ![1, 0] ⬝ᵥ ![1, 0] = 1 := by
    rw [dotProduct_comm, dotProduct_vecContract (by decide), identity_def,
      homogForm_diagonal (by decide)]
    simp [Fin.sum_univ_two]
  have hf : fderiv ℝ (identity 4 2 : CubicTensor 4 2 ℝ).homogForm ![1, 0] ![1, 0] = 4 := by
    rw [shopm_fderiv_homogForm_apply (by decide) hsymm, hdot]; norm_num
  refine ⟨hf, by rw [hdot]; norm_num, ?_⟩
  rw [hf, hdot]; norm_num

/-- Every Z-eigenpair with positive eigenvalue `lam > 0` is a fixed point of `shopmStep`. -/
theorem shopmStep_eq_self_of_isZEigenpair {A : CubicTensor m n ℝ} {lam : ℝ} {x : Fin n → ℝ}
    (hlam : 0 < lam) (hx : A.IsZEigenpair lam x) : shopmStep A x = x := by
  rw [shopmStep_def, hx.vecContract_eq, sphereProj_smul_pos hlam,
    sphereProj_eq_self_of_mem_l2UnitSphere hx.mem_l2UnitSphere]

/-- S-HOPM iterates starting at a Z-eigenvector with `lam > 0` are constant. -/
theorem shopmIter_eq_const_of_isZEigenpair {A : CubicTensor m n ℝ} {lam : ℝ} {x₀ : Fin n → ℝ}
    (hlam : 0 < lam) (hx₀ : A.IsZEigenpair lam x₀) (k : ℕ) : shopmIter A x₀ k = x₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [shopmIter_succ, ih, shopmStep_eq_self_of_isZEigenpair hlam hx₀]

/-- S-HOPM eigenvalue estimates starting at a Z-eigenvector with `lam > 0` (`0 < m`) equal
`lam` identically. -/
theorem shopmEigenvalue_eq_of_isZEigenpair (hm : 0 < m) {A : CubicTensor m n ℝ} {lam : ℝ}
    {x₀ : Fin n → ℝ} (hlam : 0 < lam) (hx₀ : A.IsZEigenpair lam x₀) (k : ℕ) :
    shopmEigenvalue A x₀ k = lam := by
  rw [shopmEigenvalue_def, shopmIter_eq_const_of_isZEigenpair hlam hx₀ k, hx₀.homogForm_eq hm]

/-- At a Z-eigenpair with negative eigenvalue `lam < 0`, `shopmStep` flips the sign of `x`,
showing sharpness of `0 < lam` in `shopmStep_eq_self_of_isZEigenpair`. -/
theorem shopmStep_eq_neg_of_isZEigenpair_neg {A : CubicTensor m n ℝ} {lam : ℝ} {x : Fin n → ℝ}
    (hlam : lam < 0) (hx : A.IsZEigenpair lam x) : shopmStep A x = -x := by
  rw [shopmStep_def, hx.vecContract_eq, sphereProj_smul_neg hlam,
    sphereProj_eq_self_of_mem_l2UnitSphere hx.mem_l2UnitSphere]

end SHOPM

/-! ### Section 3: Algorithm 2 — GEAP Method (Kolda–Mayo 2014) -/

section GEAP

variable {n : ℕ}

/-- Symmetric outer product `u ∘ v = u vᵀ + v uᵀ` entering the Rayleigh-quotient Hessian. -/
@[expose] def geapSymmOuterProd (u v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ u i * v j + v i * u j

theorem geapSymmOuterProd_def (u v : Fin n → ℝ) :
    geapSymmOuterProd u v = Matrix.of fun i j ↦ u i * v j + v i * u j := rfl

@[simp, grind =] theorem geapSymmOuterProd_apply (u v : Fin n → ℝ) (i j : Fin n) :
    geapSymmOuterProd u v i j = u i * v j + v i * u j := rfl

/-- `geapSymmOuterProd u v` is always a symmetric matrix. -/
theorem isSymm_geapSymmOuterProd (u v : Fin n → ℝ) : (geapSymmOuterProd u v).IsSymm := by
  ext i j; simp [Matrix.transpose_apply]; ring

/-- `geapSymmOuterProd u v` is always Hermitian. -/
theorem isHermitian_geapSymmOuterProd (u v : Fin n → ℝ) :
    (geapSymmOuterProd u v).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_geapSymmOuterProd u v)

/-- Hessian matrix `H(x)` of the generalized Rayleigh quotient `f(x) = A x^m / B x^m`. -/
@[expose] noncomputable def geapHessian (m : ℕ) (A B : CubicTensor m n ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ((m : ℝ) * ((m : ℝ) - 1) / B.homogForm x) • A.matContract x -
    (1 / (B.homogForm x) ^ 2) •
      (((m : ℝ) * ((m : ℝ) - 1) * A.homogForm x) • B.matContract x +
        ((m : ℝ) ^ 2) • geapSymmOuterProd (A.vecContract x) (B.vecContract x)) +
    (((m : ℝ) ^ 2 * A.homogForm x) / (B.homogForm x) ^ 3) •
      geapSymmOuterProd (B.vecContract x) (B.vecContract x)

theorem geapHessian_def (m : ℕ) (A B : CubicTensor m n ℝ) (x : Fin n → ℝ) :
    geapHessian m A B x =
      ((m : ℝ) * ((m : ℝ) - 1) / B.homogForm x) • A.matContract x -
        (1 / (B.homogForm x) ^ 2) •
          (((m : ℝ) * ((m : ℝ) - 1) * A.homogForm x) • B.matContract x +
            ((m : ℝ) ^ 2) • geapSymmOuterProd (A.vecContract x) (B.vecContract x)) +
        (((m : ℝ) ^ 2 * A.homogForm x) / (B.homogForm x) ^ 3) •
          geapSymmOuterProd (B.vecContract x) (B.vecContract x) := rfl

@[simp, grind =] theorem geapHessian_apply (m : ℕ) (A B : CubicTensor m n ℝ) (x : Fin n → ℝ)
    (i j : Fin n) :
    geapHessian m A B x i j =
      ((m : ℝ) * ((m : ℝ) - 1) / B.homogForm x) * A.matContract x i j -
        (1 / (B.homogForm x) ^ 2) *
          (((m : ℝ) * ((m : ℝ) - 1) * A.homogForm x) * B.matContract x i j +
            ((m : ℝ) ^ 2) * geapSymmOuterProd (A.vecContract x) (B.vecContract x) i j) +
        (((m : ℝ) ^ 2 * A.homogForm x) / (B.homogForm x) ^ 3) *
          geapSymmOuterProd (B.vecContract x) (B.vecContract x) i j := rfl

/-- When `A` and `B` are symmetric tensors, `geapHessian m A B x` is a symmetric matrix. -/
theorem isSymm_geapHessian (m : ℕ) {A B : CubicTensor m n ℝ} (hA : A.IsSymmetric)
    (hB : B.IsSymmetric) (x : Fin n → ℝ) : (geapHessian m A B x).IsSymm := by
  have hAs := (hA.isSymm_matContract x).apply
  have hBs := (hB.isSymm_matContract x).apply
  have hAB := (isSymm_geapSymmOuterProd (A.vecContract x) (B.vecContract x)).apply
  have hBB := (isSymm_geapSymmOuterProd (B.vecContract x) (B.vecContract x)).apply
  ext i j; simp only [Matrix.transpose_apply, geapHessian_apply]
  rw [hAs j i, hBs j i, hAB j i, hBB j i]

/-- When `A` and `B` are symmetric tensors, `geapHessian m A B x` is Hermitian. -/
theorem isHermitian_geapHessian (m : ℕ) {A B : CubicTensor m n ℝ} (hA : A.IsSymmetric)
    (hB : B.IsSymmetric) (x : Fin n → ℝ) : (geapHessian m A B x).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_geapHessian m hA hB x)

/-- Adaptive shift `α_k = β max(0, (τ - λ_min(β H)) / m)` in Algorithm 2 (GEAP). -/
@[expose] noncomputable def geapShift [Nonempty (Fin n)] (m : ℕ) (β τ : ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsHermitian) : ℝ :=
  β * max 0 ((τ - (hH.smul (IsSelfAdjoint.all β)).minEigenvalue) / (m : ℝ))

theorem geapShift_def [Nonempty (Fin n)] (m : ℕ) (β τ : ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.IsHermitian) :
    geapShift m β τ H hH =
      β * max 0 ((τ - (hH.smul (IsSelfAdjoint.all β)).minEigenvalue) / (m : ℝ)) := rfl

/-- When `β ^ 2 = 1`, `β * geapShift m β τ H hH` equals the nonnegative shift magnitude
`max 0 ((τ - λ_min(β H)) / m)`. -/
theorem mul_geapShift_eq [Nonempty (Fin n)] (m : ℕ) {β : ℝ} (hβ : β ^ 2 = 1) (τ : ℝ)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian) :
    β * geapShift m β τ H hH =
      max 0 ((τ - (hH.smul (IsSelfAdjoint.all β)).minEigenvalue) / (m : ℝ)) := by
  rw [geapShift_def, ← mul_assoc, ← sq, hβ, one_mul]

/-- When `0 < m` and `λ_min(β H) ≥ τ`, the GEAP shift vanishes (`α_k = 0`). -/
theorem geapShift_eq_zero_of_le [Nonempty (Fin n)] {m : ℕ} (hm : 0 < m) (β τ : ℝ)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian)
    (hle : τ ≤ (hH.smul (IsSelfAdjoint.all β)).minEigenvalue) :
    geapShift m β τ H hH = 0 := by
  have hdiv : (τ - (hH.smul (IsSelfAdjoint.all β)).minEigenvalue) / (m : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (Nat.cast_pos.mpr hm).le
  rw [geapShift_def, max_eq_left hdiv, mul_zero]

/-- Quantitative lower bound on the minimum eigenvalue of the shifted matrix
`β • H + (m * (β * α)) • 1` under the GEAP shift rule (`0 < m`, `β ^ 2 = 1`). -/
theorem le_minEigenvalue_geapShift_add_smul_one [Nonempty (Fin n)] {m : ℕ} (hm : 0 < m)
    {β : ℝ} (hβ : β ^ 2 = 1) (τ : ℝ) {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian) :
    τ ≤ ((hH.smul (IsSelfAdjoint.all β)).add
      ((Matrix.isHermitian_one : (1 : Matrix (Fin n) (Fin n) ℝ).IsHermitian).smul
        (IsSelfAdjoint.all ((m : ℝ) * (β * geapShift m β τ H hH))))).minEigenvalue := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let hβH := hH.smul (IsSelfAdjoint.all β)
  let c : ℝ := (m : ℝ) * (β * geapShift m β τ H hH)
  have hc_eq : c = max 0 (τ - hβH.minEigenvalue) := by
    dsimp [c]; rw [mul_geapShift_eq m hβ τ hH]
    rw [mul_max_of_nonneg _ _ hm_pos.le, mul_zero, mul_div_cancel₀ _ hm_pos.ne']
  have hadd := hβH.le_minEigenvalue_add
    ((Matrix.isHermitian_one : (1 : Matrix (Fin n) (Fin n) ℝ).IsHermitian).smul
      (IsSelfAdjoint.all c))
  rw [minEigenvalue_smul_one] at hadd
  have htau : τ ≤ hβH.minEigenvalue + c := by
    rw [hc_eq]; linarith [le_max_right (0 : ℝ) (τ - hβH.minEigenvalue)]
  exact htau.trans hadd

/-- **Motivating positive-definiteness theorem for GEAP (Algorithm 2, step 4)**: for `β ∈ {1, -1}`
(`β ^ 2 = 1`), order `m > 0`, and tolerance `τ > 0`, the shifted Hessian
`β • H + (m * (β * α)) • 1` is positive definite. -/
theorem geapShift_add_smul_one_posDef [Nonempty (Fin n)] {m : ℕ} (hm : 0 < m) {β τ : ℝ}
    (hβ : β ^ 2 = 1) (hτ : 0 < τ) {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian) :
    (β • H + ((m : ℝ) * (β * geapShift m β τ H hH)) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
  ((hH.smul (IsSelfAdjoint.all β)).add
    ((Matrix.isHermitian_one : (1 : Matrix (Fin n) (Fin n) ℝ).IsHermitian).smul
      (IsSelfAdjoint.all ((m : ℝ) * (β * geapShift m β τ H hH))))).posDef_iff_minEigenvalue_pos.mpr
    (hτ.trans_le (le_minEigenvalue_geapShift_add_smul_one hm hβ τ hH))

/-- Unnormalized GEAP update vector `β (A x^{m-1} - λ B x^{m-1} + (α + λ) (B x^m) x)`. -/
@[expose] def geapRawStep {m : ℕ} (A B : CubicTensor m n ℝ) (β α lam : ℝ) (x : Fin n → ℝ) :
    Fin n → ℝ :=
  β • (A.vecContract x - lam • B.vecContract x + ((α + lam) * B.homogForm x) • x)

theorem geapRawStep_def {m : ℕ} (A B : CubicTensor m n ℝ) (β α lam : ℝ) (x : Fin n → ℝ) :
    geapRawStep A B β α lam x =
      β • (A.vecContract x - lam • B.vecContract x + ((α + lam) * B.homogForm x) • x) := rfl

@[simp, grind =] theorem geapRawStep_apply {m : ℕ} (A B : CubicTensor m n ℝ) (β α lam : ℝ)
    (x : Fin n → ℝ) (i : Fin n) :
    geapRawStep A B β α lam x i =
      β * (A.vecContract x i - lam * B.vecContract x i +
        (α + lam) * B.homogForm x * x i) := rfl

/-- Inner product of `x ∈ l2UnitSphere n` with `geapRawStep` at the Rayleigh quotient
`λ = A x^m / B x^m`. -/
theorem dotProduct_geapRawStep {m : ℕ} (hm : 0 < m) (A B : CubicTensor m n ℝ) (β α : ℝ)
    {x : Fin n → ℝ} (hx : x ∈ l2UnitSphere n) (hBx : B.homogForm x ≠ 0) :
    x ⬝ᵥ geapRawStep A B β α (A.homogForm x / B.homogForm x) x =
      β * (α * B.homogForm x + A.homogForm x) := by
  rw [geapRawStep_def, dotProduct_smul, dotProduct_add, dotProduct_sub, dotProduct_smul,
    dotProduct_smul, dotProduct_vecContract hm, dotProduct_vecContract hm,
    mem_l2UnitSphere_iff.mp hx, smul_eq_mul, smul_eq_mul]
  field_simp [hBx]; ring

/-- One normalized step of Algorithm 2 (GEAP). -/
@[expose] noncomputable def geapStep (m : ℕ) (A B : CubicTensor m n ℝ) (hA : A.IsSymmetric)
    (hB : B.IsSymmetric) (β τ : ℝ) (hn : 0 < n) (x : Fin n → ℝ) : Fin n → ℝ :=
  sphereProj (geapRawStep A B β
    (@geapShift n (Fin.pos_iff_nonempty.mp hn) m β τ (geapHessian m A B x)
      (isHermitian_geapHessian m hA hB x))
    (A.homogForm x / B.homogForm x) x)

theorem geapStep_def (m : ℕ) (A B : CubicTensor m n ℝ) (hA : A.IsSymmetric)
    (hB : B.IsSymmetric) (β τ : ℝ) (hn : 0 < n) (x : Fin n → ℝ) :
    geapStep m A B hA hB β τ hn x =
      sphereProj (geapRawStep A B β
        (@geapShift n (Fin.pos_iff_nonempty.mp hn) m β τ (geapHessian m A B x)
          (isHermitian_geapHessian m hA hB x))
        (A.homogForm x / B.homogForm x) x) := rfl

@[simp, grind =] theorem geapStep_apply (m : ℕ) (A B : CubicTensor m n ℝ) (hA : A.IsSymmetric)
    (hB : B.IsSymmetric) (β τ : ℝ) (hn : 0 < n) (x : Fin n → ℝ) (i : Fin n) :
    geapStep m A B hA hB β τ hn x i =
      sphereProj (geapRawStep A B β
        (@geapShift n (Fin.pos_iff_nonempty.mp hn) m β τ (geapHessian m A B x)
          (isHermitian_geapHessian m hA hB x))
        (A.homogForm x / B.homogForm x) x) i := rfl

/-- The `k`-th iterate of GEAP starting from `x₀`. -/
@[expose] noncomputable def geapIter (m : ℕ) (A B : CubicTensor m n ℝ) (hA : A.IsSymmetric)
    (hB : B.IsSymmetric) (β τ : ℝ) (hn : 0 < n) (x₀ : Fin n → ℝ) (k : ℕ) : Fin n → ℝ :=
  (geapStep m A B hA hB β τ hn)^[k] x₀

theorem geapIter_def (m : ℕ) (A B : CubicTensor m n ℝ) (hA : A.IsSymmetric)
    (hB : B.IsSymmetric) (β τ : ℝ) (hn : 0 < n) (x₀ : Fin n → ℝ) (k : ℕ) :
    geapIter m A B hA hB β τ hn x₀ k = (geapStep m A B hA hB β τ hn)^[k] x₀ := rfl

@[simp, grind =] theorem geapIter_zero (m : ℕ) (A B : CubicTensor m n ℝ) (hA : A.IsSymmetric)
    (hB : B.IsSymmetric) (β τ : ℝ) (hn : 0 < n) (x₀ : Fin n → ℝ) :
    geapIter m A B hA hB β τ hn x₀ 0 = x₀ := rfl

@[simp, grind =] theorem geapIter_succ (m : ℕ) (A B : CubicTensor m n ℝ) (hA : A.IsSymmetric)
    (hB : B.IsSymmetric) (β τ : ℝ) (hn : 0 < n) (x₀ : Fin n → ℝ) (k : ℕ) :
    geapIter m A B hA hB β τ hn x₀ (k + 1) =
      geapStep m A B hA hB β τ hn (geapIter m A B hA hB β τ hn x₀ k) :=
  Function.iterate_succ_apply' (geapStep m A B hA hB β τ hn) k x₀

/-- The generalized Rayleigh quotient `A x_k^m / B x_k^m` at step `k` of GEAP. -/
@[expose] noncomputable def geapEigenvalue (m : ℕ) (A B : CubicTensor m n ℝ) (hA : A.IsSymmetric)
    (hB : B.IsSymmetric) (β τ : ℝ) (hn : 0 < n) (x₀ : Fin n → ℝ) (k : ℕ) : ℝ :=
  A.homogForm (geapIter m A B hA hB β τ hn x₀ k) /
    B.homogForm (geapIter m A B hA hB β τ hn x₀ k)

theorem geapEigenvalue_def (m : ℕ) (A B : CubicTensor m n ℝ) (hA : A.IsSymmetric)
    (hB : B.IsSymmetric) (β τ : ℝ) (hn : 0 < n) (x₀ : Fin n → ℝ) (k : ℕ) :
    geapEigenvalue m A B hA hB β τ hn x₀ k =
      A.homogForm (geapIter m A B hA hB β τ hn x₀ k) /
        B.homogForm (geapIter m A B hA hB β τ hn x₀ k) := rfl

@[simp, grind =] theorem geapEigenvalue_zero (m : ℕ) (A B : CubicTensor m n ℝ)
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (β τ : ℝ) (hn : 0 < n) (x₀ : Fin n → ℝ) :
    geapEigenvalue m A B hA hB β τ hn x₀ 0 = A.homogForm x₀ / B.homogForm x₀ := rfl

@[simp, grind =] theorem geapEigenvalue_succ (m : ℕ) (A B : CubicTensor m n ℝ)
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (β τ : ℝ) (hn : 0 < n) (x₀ : Fin n → ℝ)
    (k : ℕ) :
    geapEigenvalue m A B hA hB β τ hn x₀ (k + 1) =
      A.homogForm (geapStep m A B hA hB β τ hn (geapIter m A B hA hB β τ hn x₀ k)) /
        B.homogForm (geapStep m A B hA hB β τ hn (geapIter m A B hA hB β τ hn x₀ k)) := by
  simp [geapEigenvalue_def]

/-- A GEAP step yields a unit vector whenever its raw step vector is nonzero. -/
theorem geapStep_mem_l2UnitSphere {m : ℕ} {A B : CubicTensor m n ℝ} (hA : A.IsSymmetric)
    (hB : B.IsSymmetric) {β τ : ℝ} (hn : 0 < n) {x : Fin n → ℝ}
    (hraw : geapRawStep A B β
        (@geapShift n (Fin.pos_iff_nonempty.mp hn) m β τ (geapHessian m A B x)
          (isHermitian_geapHessian m hA hB x))
        (A.homogForm x / B.homogForm x) x ≠ 0) :
    geapStep m A B hA hB β τ hn x ∈ l2UnitSphere n := by
  rw [geapStep_def]; exact sphereProj_mem_l2UnitSphere hraw

/-- At a generalized eigenpair `A.vecContract x = lam • B.vecContract x`, the unnormalized GEAP
update reduces to a scalar multiple of `x`. -/
theorem geapRawStep_of_stationary {m : ℕ} {A B : CubicTensor m n ℝ} {β α lam : ℝ}
    {x : Fin n → ℝ} (heig : A.vecContract x = lam • B.vecContract x) :
    geapRawStep A B β α lam x = (β * (α + lam) * B.homogForm x) • x := by
  rw [geapRawStep_def, heig, sub_self, zero_add, smul_smul, mul_assoc]

/-- Every stationary generalized eigenpair on `l2UnitSphere n` with positive step scalar
`0 < β * (α + lam) * B.homogForm x` is a fixed point of `geapStep`. -/
theorem geapStep_fixed_of_stationary {m : ℕ} (hm : 0 < m) (hn : 0 < n)
    {A B : CubicTensor m n ℝ} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    {β τ lam : ℝ} {x : Fin n → ℝ} (hx : x ∈ l2UnitSphere n)
    (heig : A.vecContract x = lam • B.vecContract x)
    (hpos : 0 < β * (@geapShift n (Fin.pos_iff_nonempty.mp hn) m β τ (geapHessian m A B x)
      (isHermitian_geapHessian m hA hB x) + lam) * B.homogForm x) :
    geapStep m A B hA hB β τ hn x = x := by
  have hBne : B.homogForm x ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
  have hlam : A.homogForm x / B.homogForm x = lam := by
    rw [← dotProduct_vecContract hm, heig, dotProduct_smul, smul_eq_mul,
      dotProduct_vecContract hm, mul_div_cancel_right₀ _ hBne]
  rw [geapStep_def, hlam, geapRawStep_of_stationary heig, sphereProj_smul_pos hpos,
    sphereProj_eq_self_of_mem_l2UnitSphere hx]

/-- GEAP iterates starting at a stationary unit generalized eigenpair with positive shift scalar
remain constant. -/
theorem geapIter_eq_const_of_stationary {m : ℕ} (hm : 0 < m) (hn : 0 < n)
    {A B : CubicTensor m n ℝ} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    {β τ lam : ℝ} {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ l2UnitSphere n)
    (heig : A.vecContract x₀ = lam • B.vecContract x₀)
    (hpos : 0 < β * (@geapShift n (Fin.pos_iff_nonempty.mp hn) m β τ (geapHessian m A B x₀)
      (isHermitian_geapHessian m hA hB x₀) + lam) * B.homogForm x₀)
    (k : ℕ) : geapIter m A B hA hB β τ hn x₀ k = x₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [geapIter_succ, ih, geapStep_fixed_of_stationary hm hn hA hB hx₀ heig hpos]

/-- Positive definiteness of `B` guarantees `B.homogForm x > 0` on `l2UnitSphere n`, avoiding
division by zero in GEAP steps. -/
theorem geap_pos_homogForm_of_isPosDef {m : ℕ} {B : CubicTensor m n ℝ}
    (hB : B.IsPosDef) {x : Fin n → ℝ} (hx : x ∈ l2UnitSphere n) : 0 < B.homogForm x :=
  hB x (ne_zero_of_mem_l2UnitSphere hx)

end GEAP

/-! ### Section 4: Section 2.2 — Curvilinear Parametrization and SSPM 2D Subproblem -/

section Curvilinear

variable {n : ℕ}

/-- Curvilinear arc `x(α) = √(1 - α² ‖g‖²) x + α g` on `span {x, g}`. -/
@[expose] noncomputable def curvilinearCurve (x g : Fin n → ℝ) (α : ℝ) : Fin n → ℝ :=
  Real.sqrt (1 - α ^ 2 * (g ⬝ᵥ g)) • x + α • g

theorem curvilinearCurve_def (x g : Fin n → ℝ) (α : ℝ) :
    curvilinearCurve x g α = Real.sqrt (1 - α ^ 2 * (g ⬝ᵥ g)) • x + α • g := rfl

@[simp, grind =] theorem curvilinearCurve_apply (x g : Fin n → ℝ) (α : ℝ) (i : Fin n) :
    curvilinearCurve x g α i = Real.sqrt (1 - α ^ 2 * (g ⬝ᵥ g)) * x i + α * g i := rfl

@[simp, grind =] theorem curvilinearCurve_zero (x g : Fin n → ℝ) :
    curvilinearCurve x g 0 = x := by
  funext i; simp [curvilinearCurve_apply]

/-- Every point on `curvilinearCurve x g α` lies in `Submodule.span ℝ {x, g}`. -/
theorem curvilinearCurve_mem_span (x g : Fin n → ℝ) (α : ℝ) :
    curvilinearCurve x g α ∈ Submodule.span ℝ {x, g} :=
  Submodule.mem_span_pair.mpr ⟨Real.sqrt (1 - α ^ 2 * (g ⬝ᵥ g)), α, rfl⟩

/-- Exact squared Euclidean norm along `curvilinearCurve x g α` for `x ∈ l2UnitSphere n` and
`α ^ 2 * (g ⬝ᵥ g) ≤ 1`. -/
theorem dotProduct_curvilinearCurve_self {x g : Fin n → ℝ} {α : ℝ}
    (hx : x ∈ l2UnitSphere n) (hα : α ^ 2 * (g ⬝ᵥ g) ≤ 1) :
    curvilinearCurve x g α ⬝ᵥ curvilinearCurve x g α =
      1 + 2 * α * Real.sqrt (1 - α ^ 2 * (g ⬝ᵥ g)) * (x ⬝ᵥ g) := by
  rw [curvilinearCurve_def, dotProduct_add, add_dotProduct, add_dotProduct,
    dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct,
    dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct,
    mem_l2UnitSphere_iff.mp hx, dotProduct_comm g x]
  simp only [smul_eq_mul]
  rw [← mul_assoc (Real.sqrt _), ← sq, Real.sq_sqrt (sub_nonneg.mpr hα)]
  ring

/-- When `x ∈ l2UnitSphere n` and `x ⬝ᵥ g = 0`, `curvilinearCurve x g α` stays on
`l2UnitSphere n` for all `α ^ 2 * (g ⬝ᵥ g) ≤ 1`. -/
theorem curvilinearCurve_mem_l2UnitSphere {x g : Fin n → ℝ} {α : ℝ}
    (hx : x ∈ l2UnitSphere n) (horth : x ⬝ᵥ g = 0) (hα : α ^ 2 * (g ⬝ᵥ g) ≤ 1) :
    curvilinearCurve x g α ∈ l2UnitSphere n := by
  rw [mem_l2UnitSphere_iff, dotProduct_curvilinearCurve_self hx hα, horth, mul_zero, add_zero]

/-- Under `x ∈ l2UnitSphere n` and `x ⬝ᵥ g = 0`, the projection of `curvilinearCurve x g α` onto
`x` is `√(1 - α² ‖g‖²)`. -/
theorem dotProduct_left_curvilinearCurve {x g : Fin n → ℝ} (hx : x ∈ l2UnitSphere n)
    (horth : x ⬝ᵥ g = 0) (α : ℝ) :
    x ⬝ᵥ curvilinearCurve x g α = Real.sqrt (1 - α ^ 2 * (g ⬝ᵥ g)) := by
  rw [curvilinearCurve_def, dotProduct_add, dotProduct_smul, dotProduct_smul,
    mem_l2UnitSphere_iff.mp hx, horth, smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero]

/-- Under `x ⬝ᵥ g = 0`, the first-order gain along `curvilinearCurve x g α` satisfies
`g ⬝ᵥ (curvilinearCurve x g α - x) = α * (g ⬝ᵥ g)` (line 286). -/
theorem dotProduct_curvilinearCurve_sub {x g : Fin n → ℝ} (horth : x ⬝ᵥ g = 0) (α : ℝ) :
    g ⬝ᵥ (curvilinearCurve x g α - x) = α * (g ⬝ᵥ g) := by
  rw [curvilinearCurve_def, dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul,
    dotProduct_comm g x, horth, smul_eq_mul, smul_eq_mul, mul_zero, zero_add, sub_zero]

/-- Characterization of the upper hemisphere of `l2UnitSphere n ∩ span ℝ {x, g}` under
orthogonality `x ⬝ᵥ g = 0`. -/
theorem mem_l2UnitSphere_inter_span_iff {x g y : Fin n → ℝ} (hx : x ∈ l2UnitSphere n)
    (horth : x ⬝ᵥ g = 0) :
    (y ∈ l2UnitSphere n ∧ y ∈ Submodule.span ℝ {x, g} ∧ 0 ≤ x ⬝ᵥ y) ↔
      ∃ α : ℝ, α ^ 2 * (g ⬝ᵥ g) ≤ 1 ∧ y = curvilinearCurve x g α := by
  constructor
  · rintro ⟨hy, hspan, hnonneg⟩
    obtain ⟨c, α, rfl⟩ := Submodule.mem_span_pair.mp hspan
    have hc_eq : x ⬝ᵥ (c • x + α • g) = c := by
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, mem_l2UnitSphere_iff.mp hx, horth,
        smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero]
    have hc_nonneg : 0 ≤ c := hc_eq ▸ hnonneg
    have hnorm : c ^ 2 + α ^ 2 * (g ⬝ᵥ g) = 1 := by
      have hdot := mem_l2UnitSphere_iff.mp hy
      rw [dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_smul, smul_dotProduct,
        dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct,
        dotProduct_smul, smul_dotProduct, mem_l2UnitSphere_iff.mp hx, dotProduct_comm g x,
        horth] at hdot
      simp only [smul_eq_mul] at hdot
      linarith
    have hα : α ^ 2 * (g ⬝ᵥ g) ≤ 1 := by nlinarith [sq_nonneg c]
    have hc_sqrt : c = Real.sqrt (1 - α ^ 2 * (g ⬝ᵥ g)) := by
      rw [show 1 - α ^ 2 * (g ⬝ᵥ g) = c ^ 2 by linarith, Real.sqrt_sq hc_nonneg]
    exact ⟨α, hα, by rw [curvilinearCurve_def, hc_sqrt]⟩
  · rintro ⟨α, hα, rfl⟩
    refine ⟨curvilinearCurve_mem_l2UnitSphere hx horth hα, curvilinearCurve_mem_span x g α, ?_⟩
    rw [dotProduct_left_curvilinearCurve hx horth α]
    exact Real.sqrt_nonneg _

/-- At the endpoint `α = (Real.sqrt (g ⬝ᵥ g))⁻¹` with `g ≠ 0`, `curvilinearCurve` reduces to the
sphere normalization `sphereProj g`. -/
theorem curvilinearCurve_inv_norm (x : Fin n → ℝ) {g : Fin n → ℝ} (hg : g ≠ 0) :
    curvilinearCurve x g (Real.sqrt (g ⬝ᵥ g))⁻¹ = sphereProj g := by
  have hpos : 0 < g ⬝ᵥ g := dot_self_pos_of_ne_zero hg
  rw [curvilinearCurve_def, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne', sub_self,
    Real.sqrt_zero, zero_smul, zero_add, sphereProj_def]

/-- Taking `g = A.vecContract x` (when nonzero) at `α = ‖A.vecContract x‖⁻¹` reduces
`curvilinearCurve` to the S-HOPM iterate `shopmStep A x`. -/
theorem curvilinearCurve_vecContract_inv_norm {m : ℕ} {A : CubicTensor m n ℝ} {x : Fin n → ℝ}
    (hAx : A.vecContract x ≠ 0) :
    curvilinearCurve x (A.vecContract x) (Real.sqrt (A.vecContract x ⬝ᵥ A.vecContract x))⁻¹ =
      shopmStep A x :=
  (curvilinearCurve_inv_norm x hAx).trans (shopmStep_def A x).symm

/-- **Projective reparametrization (line 241)**: when `x ∈ l2UnitSphere n`, `x ⬝ᵥ g = 0`, and
`α ^ 2 * (g ⬝ᵥ g) < 1`, setting `σ = α / √(1 - α² ‖g‖²)` gives
`curvilinearCurve x g α = sphereProj (x + σ • g)`. -/
theorem curvilinearCurve_eq_sphereProj_add_smul {x g : Fin n → ℝ} {α : ℝ}
    (hx : x ∈ l2UnitSphere n) (horth : x ⬝ᵥ g = 0) (hα : α ^ 2 * (g ⬝ᵥ g) < 1) :
    curvilinearCurve x g α =
      sphereProj (x + (α / Real.sqrt (1 - α ^ 2 * (g ⬝ᵥ g))) • g) := by
  set c : ℝ := Real.sqrt (1 - α ^ 2 * (g ⬝ᵥ g))
  have hc : 0 < c := Real.sqrt_pos.mpr (sub_pos.mpr hα)
  have hlin : x + (α / c) • g = c⁻¹ • curvilinearCurve x g α := by
    rw [curvilinearCurve_def, smul_add, smul_smul, inv_mul_cancel₀ hc.ne', one_smul, smul_smul,
      inv_mul_eq_div]
  rw [hlin, sphereProj_smul_pos (inv_pos.mpr hc),
    sphereProj_eq_self_of_mem_l2UnitSphere (curvilinearCurve_mem_l2UnitSphere hx horth hα.le)]

/-- Line 241's unnormalized expression `x + σ • g` does not lie on `l2UnitSphere n` whenever
`g ≠ 0` and `α ≠ 0` (`α ^ 2 * (g ⬝ᵥ g) < 1`). -/
theorem add_smul_not_mem_l2UnitSphere_of_ne_zero {x g : Fin n → ℝ} {α : ℝ}
    (hx : x ∈ l2UnitSphere n) (horth : x ⬝ᵥ g = 0) (hg : g ≠ 0) (hα0 : α ≠ 0)
    (hα : α ^ 2 * (g ⬝ᵥ g) < 1) :
    let σ := α / Real.sqrt (1 - α ^ 2 * (g ⬝ᵥ g))
    x + σ • g ∉ l2UnitSphere n ∧ x + σ • g ≠ curvilinearCurve x g α := by
  have hgpos : 0 < g ⬝ᵥ g := dot_self_pos_of_ne_zero hg
  have h1pos : 0 < 1 - α ^ 2 * (g ⬝ᵥ g) := sub_pos.mpr hα
  set σ := α / Real.sqrt (1 - α ^ 2 * (g ⬝ᵥ g))
  have hdot : (x + σ • g) ⬝ᵥ (x + σ • g) = 1 + σ ^ 2 * (g ⬝ᵥ g) := by
    rw [dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_smul, smul_dotProduct,
      dotProduct_smul, smul_dotProduct, mem_l2UnitSphere_iff.mp hx, dotProduct_comm g x, horth]
    simp only [smul_eq_mul]; ring
  have hσne : σ ≠ 0 := div_ne_zero hα0 (Real.sqrt_pos.mpr h1pos).ne'
  have hgt : 1 < (x + σ • g) ⬝ᵥ (x + σ • g) := by
    rw [hdot]; linarith [mul_pos (sq_pos_of_ne_zero hσne) hgpos]
  have hnot : x + σ • g ∉ l2UnitSphere n := by
    rw [mem_l2UnitSphere_iff]; exact hgt.ne'
  refine ⟨hnot, fun heq ↦ hnot ?_⟩
  rw [heq]; exact curvilinearCurve_mem_l2UnitSphere hx horth hα.le

/-- **Failure of unit-norm preservation without orthogonality (§2.2, lines 237–238)**: when
`x ∈ l2UnitSphere n` and `x ⬝ᵥ g ≠ 0`, `curvilinearCurve x g α` leaves `l2UnitSphere n` for every
`α ≠ 0` with `α ^ 2 * (g ⬝ᵥ g) < 1`. -/
theorem not_mem_l2UnitSphere_curvilinearCurve_of_dotProduct_ne_zero {x g : Fin n → ℝ} {α : ℝ}
    (hx : x ∈ l2UnitSphere n) (hxg : x ⬝ᵥ g ≠ 0) (hα0 : α ≠ 0)
    (hα : α ^ 2 * (g ⬝ᵥ g) < 1) :
    curvilinearCurve x g α ∉ l2UnitSphere n := by
  rw [mem_l2UnitSphere_iff, dotProduct_curvilinearCurve_self hx hα.le]
  have hsqrt : Real.sqrt (1 - α ^ 2 * (g ⬝ᵥ g)) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hα)).ne'
  have hprod : 2 * α * Real.sqrt (1 - α ^ 2 * (g ⬝ᵥ g)) * (x ⬝ᵥ g) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hα0) hsqrt) hxg
  exact fun h ↦ hprod (by linarith)

/-- For SSPM choice `g = A.vecContract x` (`0 < m`), `curvilinearCurve x g α` fails unit norm
whenever `A.homogForm x ≠ 0`, `α ≠ 0`, and `α ^ 2 * (g ⬝ᵥ g) < 1`. -/
theorem not_mem_l2UnitSphere_curvilinearCurve_vecContract {m : ℕ} (hm : 0 < m)
    {A : CubicTensor m n ℝ} {x : Fin n → ℝ} (hx : x ∈ l2UnitSphere n)
    (hAx : A.homogForm x ≠ 0) {α : ℝ} (hα0 : α ≠ 0)
    (hα : α ^ 2 * (A.vecContract x ⬝ᵥ A.vecContract x) < 1) :
    curvilinearCurve x (A.vecContract x) α ∉ l2UnitSphere n := by
  refine not_mem_l2UnitSphere_curvilinearCurve_of_dotProduct_ne_zero hx ?_ hα0 hα
  rwa [dotProduct_vecContract hm]

/-- Explicit counterexample to lines 237–238 for `g_k = A x_k^{m-1}`: on `A = identity 4 2`,
`x = ![1, 0]`, `g = A.vecContract x = ![1, 0]`, and `α = 1 / 2`, we have `α^2 ‖g‖^2 = 1 / 4 < 1`,
yet `curvilinearCurve x g (1 / 2) = ![(√3 + 1) / 2, 0] ∉ l2UnitSphere 2`. -/
theorem curvilinearCurve_sspm_counterexample :
    let A : CubicTensor 4 2 ℝ := identity 4 2
    let x : Fin 2 → ℝ := ![1, 0]
    let g : Fin 2 → ℝ := A.vecContract x
    x ∈ l2UnitSphere 2 ∧ g = ![1, 0] ∧ (1 / 2 : ℝ) ^ 2 * (g ⬝ᵥ g) < 1 ∧
      curvilinearCurve x g (1 / 2) = ![(Real.sqrt 3 + 1) / 2, 0] ∧
      curvilinearCurve x g (1 / 2) ∉ l2UnitSphere 2 := by
  dsimp only
  have hx : (![(1 : ℝ), 0] : Fin 2 → ℝ) ∈ l2UnitSphere 2 := by
    rw [mem_l2UnitSphere_iff]; norm_num [dotProduct, Fin.sum_univ_two]
  have hg : (identity 4 2 : CubicTensor 4 2 ℝ).vecContract ![1, 0] = ![1, 0] := by
    funext i; rw [vecContract_identity (by decide), powVec_apply]
    fin_cases i <;> norm_num
  have hgg : (identity 4 2 : CubicTensor 4 2 ℝ).vecContract ![1, 0] ⬝ᵥ
      (identity 4 2 : CubicTensor 4 2 ℝ).vecContract ![1, 0] = 1 := by
    rw [hg]; norm_num [dotProduct, Fin.sum_univ_two]
  have hlt : (1 / 2 : ℝ) ^ 2 * ((identity 4 2 : CubicTensor 4 2 ℝ).vecContract ![1, 0] ⬝ᵥ
      (identity 4 2 : CubicTensor 4 2 ℝ).vecContract ![1, 0]) < 1 := by
    rw [hgg]; norm_num
  have hval : curvilinearCurve ![1, 0]
      ((identity 4 2 : CubicTensor 4 2 ℝ).vecContract ![1, 0]) (1 / 2) =
      ![(Real.sqrt 3 + 1) / 2, 0] := by
    rw [hg]; funext i
    rw [curvilinearCurve_apply, show (1 : ℝ) - (1 / 2 : ℝ) ^ 2 * (![(1 : ℝ), 0] ⬝ᵥ ![1, 0]) =
      3 / 4 by norm_num [dotProduct, Fin.sum_univ_two]]
    have hsq : Real.sqrt (3 / 4 : ℝ) = Real.sqrt 3 / 2 := by
      rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    fin_cases i <;> simp [hsq]; ring
  have hnot : curvilinearCurve ![1, 0]
      ((identity 4 2 : CubicTensor 4 2 ℝ).vecContract ![1, 0]) (1 / 2) ∉ l2UnitSphere 2 := by
    refine not_mem_l2UnitSphere_curvilinearCurve_of_dotProduct_ne_zero hx ?_ (by norm_num) hlt
    rw [hg]; norm_num [dotProduct, Fin.sum_univ_two]
  exact ⟨hx, hg, hlt, hval, hnot⟩

/-- Tangent-plane orthogonality (Eq. (7), line 166): the normalized Rayleigh gradient
`(m / B x^m) (A x^{m-1} - (A x^m / B x^m) B x^{m-1})` is always orthogonal to `x` whenever
`0 < m` and `B x^m ≠ 0`. -/
theorem curvilinearCurve_dotProduct_tangentGrad_eq_zero {m : ℕ} (hm : 0 < m)
    (A B : CubicTensor m n ℝ) {x : Fin n → ℝ} (hBx : B.homogForm x ≠ 0) :
    x ⬝ᵥ (((m : ℝ) / B.homogForm x) •
      (A.vecContract x - (A.homogForm x / B.homogForm x) • B.vecContract x)) = 0 := by
  rw [dotProduct_smul, dotProduct_sub, dotProduct_smul, dotProduct_vecContract hm,
    dotProduct_vecContract hm, smul_eq_mul, smul_eq_mul, div_mul_cancel₀ _ hBx, sub_self,
    mul_zero]

/-- Using the tangent-plane gradient from Eq. (6), `curvilinearCurve` remains on `l2UnitSphere n`
for every `α ^ 2 * ‖g‖^2 ≤ 1`. -/
theorem curvilinearCurve_tangentGrad_mem_l2UnitSphere {m : ℕ} (hm : 0 < m)
    (A B : CubicTensor m n ℝ) {x : Fin n → ℝ} (hx : x ∈ l2UnitSphere n)
    (hBx : B.homogForm x ≠ 0) {α : ℝ}
    (hα : let g := ((m : ℝ) / B.homogForm x) •
        (A.vecContract x - (A.homogForm x / B.homogForm x) • B.vecContract x)
      α ^ 2 * (g ⬝ᵥ g) ≤ 1) :
    curvilinearCurve x (((m : ℝ) / B.homogForm x) •
      (A.vecContract x - (A.homogForm x / B.homogForm x) • B.vecContract x)) α ∈
      l2UnitSphere n :=
  curvilinearCurve_mem_l2UnitSphere hx
    (curvilinearCurve_dotProduct_tangentGrad_eq_zero hm A B hBx) hα

end Curvilinear

/-! ### Section 5: Non-vacuity witnesses on `Fin 2` for S-HOPM and GEAP -/

section Witnesses

/-- Concrete `Fin 2` witness for S-HOPM: `shopmStep` fixes the positive Z-eigenpair `(2, ![0, 1])`
of `diagonal ![1, 2]` and flips the negative Z-eigenpair `(-1, ![1, 0])` of `-(identity 4 2)`. -/
theorem shopm_witness_fin_two :
    shopmStep (diagonal (m := 4) ![(1 : ℝ), 2]) ![0, 1] = ![0, 1] ∧
      shopmStep (-(identity 4 2 : CubicTensor 4 2 ℝ)) ![1, 0] = -(![1, 0] : Fin 2 → ℝ) := by
  have h1 : (diagonal (m := 4) ![(1 : ℝ), 2]).IsZEigenpair 2 ![0, 1] := isZEigenpair_diagonal_e1
  have h2 : (-(identity 4 2 : CubicTensor 4 2 ℝ)).IsZEigenpair (-1) ![1, 0] := by
    rw [isZEigenpair_iff]; refine ⟨by norm_num [dotProduct, Fin.sum_univ_two], ?_⟩
    funext i; rw [vecContract_neg, vecContract_identity (by decide), Pi.neg_apply, powVec_apply]
    fin_cases i <;> norm_num
  exact ⟨shopmStep_eq_self_of_isZEigenpair (by norm_num) h1,
    shopmStep_eq_neg_of_isZEigenpair_neg (by norm_num) h2⟩

/-- Concrete `Fin 2` non-vacuity and fixed-point witness for GEAP on `diagonal ![2, 1]` and
`identity 4 2` at `x = ![1, 0]` (`β = 1`, `τ = 1`), verifying both `geapShift_add_smul_one_posDef`
and `geapStep_fixed_of_stationary`. -/
theorem geap_witness_fin_two :
    let A : CubicTensor 4 2 ℝ := diagonal (m := 4) ![2, 1]
    let B : CubicTensor 4 2 ℝ := identity 4 2
    let x : Fin 2 → ℝ := ![1, 0]
    let hA : A.IsSymmetric := (isDiagonal_diagonal _).isSymmetric
    let hB : B.IsSymmetric := (isDiagonal_identity 4 2).isSymmetric
    let H := geapHessian 4 A B x
    let hH := isHermitian_geapHessian 4 hA hB x
    let α := geapShift 4 1 1 H hH
    x ∈ l2UnitSphere 2 ∧ A.vecContract x = (2 : ℝ) • B.vecContract x ∧
      ((1 : ℝ) • H + ((4 : ℝ) * (1 * α)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef ∧
      geapStep 4 A B hA hB 1 1 (by decide) x = x := by
  dsimp only
  have hA : (diagonal (m := 4) ![(2 : ℝ), 1]).IsSymmetric := (isDiagonal_diagonal _).isSymmetric
  have hB : (identity 4 2 : CubicTensor 4 2 ℝ).IsSymmetric := (isDiagonal_identity 4 2).isSymmetric
  have hx : (![(1 : ℝ), 0] : Fin 2 → ℝ) ∈ l2UnitSphere 2 := by
    rw [mem_l2UnitSphere_iff]; norm_num [dotProduct, Fin.sum_univ_two]
  have hvecA : (diagonal (m := 4) ![(2 : ℝ), 1]).vecContract ![1, 0] = ![2, 0] := by
    funext i; rw [vecContract_diagonal (by decide)]; fin_cases i <;> norm_num
  have hvecB : (identity 4 2 : CubicTensor 4 2 ℝ).vecContract ![1, 0] = ![1, 0] := by
    funext i; rw [vecContract_identity (by decide), powVec_apply]; fin_cases i <;> norm_num
  have heig : (diagonal (m := 4) ![(2 : ℝ), 1]).vecContract ![1, 0] =
      (2 : ℝ) • (identity 4 2 : CubicTensor 4 2 ℝ).vecContract ![1, 0] := by
    rw [hvecA, hvecB]; funext i; fin_cases i <;> norm_num
  have hBval : (identity 4 2 : CubicTensor 4 2 ℝ).homogForm ![1, 0] = 1 := by
    rw [identity_def, homogForm_diagonal (by decide)]; simp [Fin.sum_univ_two]
  have hH := isHermitian_geapHessian 4 hA hB ![1, 0]
  have hpd := geapShift_add_smul_one_posDef (m := 4) (by decide) (by norm_num : (1 : ℝ) ^ 2 = 1)
    (by norm_num : (0 : ℝ) < 1) hH
  have hαnn : 0 ≤ geapShift 4 1 1 (geapHessian 4 (diagonal (m := 4) ![2, 1]) (identity 4 2) ![1, 0])
      hH := by
    rw [← one_mul (geapShift 4 1 1 _ hH), mul_geapShift_eq 4 (by norm_num : (1 : ℝ) ^ 2 = 1) 1 hH]
    exact le_max_left _ _
  have hpos : 0 < (1 : ℝ) * (geapShift 4 1 1 (geapHessian 4 (diagonal (m := 4) ![2, 1])
      (identity 4 2) ![1, 0]) hH + 2) *
      (identity 4 2 : CubicTensor 4 2 ℝ).homogForm ![1, 0] := by
    rw [hBval]; linarith
  exact ⟨hx, heig, hpd, geapStep_fixed_of_stationary (by decide) (by decide) hA hB hx heig hpos⟩

end Witnesses

end Papers.arxiv_1601_01399
