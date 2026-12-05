module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Gaohang Yu, Yisheng Song, Yi Xu, and Zefeng Yu, "Spectral projected gradient
methods for generalized tensor eigenvalue complementarity problem",
arXiv:1601.01738v1 (2016-01-07), https://arxiv.org/abs/1601.01738v1.
Original paper copyright (c) 2016 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 at https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, theorems, examples, and proofs
translated and formalized in Lean 4; no endorsement by or affiliation with
the original authors is implied. See README.md. -/

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Papers.arxiv_1601_01738.SphereProjectionGeometry
public import Papers.arxiv_1601_01738.TEiCP

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Rayleigh Quotient and Logarithmic Merit Optimization Reformulations of TEiCP

Formalization of Section 2 (lines 174–248) of Yu–Song–Xu–Yu (`arXiv:1601.01738v1`):

1. **Rayleigh quotient `(3)`–`(5)` and Hessian**: `rayleigh`,
   `rayleighGrad` (`(4)`), `rayleighHessian` (unnumbered Hessian display,
   `lines 187–191`), tangent orthogonality `x ⬝ᵥ g(x) = 0` (`(5)`), and exact Fréchet derivatives
   and Euclidean gradients/Hessians for symmetric tensors.
2. **KKT equivalence & Proposition 2 (`lines 174–214`)**: `rayleighNLP`,
   `rayleighNLP_hasLICQ` (LICQ holds at every point of `nonnegUnitSphere n`), the
   Lagrange multiplier identity `μ = 0` and `v = -g(x)`, exact equivalence between KKT points of
   `(3)` and normalized TEiCP solutions, local-max necessity, and equivalence with vanishing
   projected-gradient step `nonnegProjGradStep`.
3. **Extreme Pareto eigenvalues & Proposition 3 (`lines 219–225`)**: sharp repaired statement
   `isGreatest_teicpEigenvalueSet_sSup_rayleigh` under `B.IsStrictlyCopositive`, lower-bound and
   negated-problem identities for `sInf`, plus compiling counterexamples showing why
   copositivity alone fails for `λ_TCP^max` and why `λ_TCP^min = min λ(x)` fails even when `B`
   is positive definite.
4. **Logarithmic merit optimization `(6)`–`(7)` and Hessian (`lines 229–248`)**:
   `logMerit`, `logMeritGrad` (`(7)`), `logMeritHessian`
   (unnumbered Hessian display, `lines 241–246`), exact gradient and Hessian calculus, and
   KKT/TEiCP equivalence when `A` and `B` are symmetric strictly copositive.

## Source correspondence

* `ProjectedGradientmethods.tex` (Section 2, lines 174–248):
  - Eq. `(3)` and Proposition 2 -> `rayleigh`, `rayleighNLP`,
    `isKKTPoint_rayleighNLP_iff_isTEiCPSolution`, `isTEiCPSolution_of_isLocalMaxOn_rayleigh`.
  - Eqs. `(4)`–`(5)` and unnumbered Hessian display ->
    `rayleighGrad`, `rayleighHessian`, `rayleighGrad_dotProduct_self`,
    `IsSymmetric.hasFDerivAt_rayleigh`, `IsSymmetric.hasFDerivAt_rayleighGrad`.
  - Proposition 3 (`lines 219–225`) -> `isGreatest_teicpEigenvalueSet_sSup_rayleigh`,
    `sInf_rayleigh_le_of_mem_teicpEigenvalueSet`, `exists_prop3_copositive_counterexample`,
    `exists_prop3_min_counterexample`.
  - Eqs. `(6)`–`(7)` and Hessian display -> `logMerit`, `logMeritGrad`, `logMeritHessian`,
    `IsSymmetric.hasFDerivAt_logMerit`, `IsSymmetric.hasFDerivAt_logMeritGrad`,
    `isKKTPoint_logMeritNLP_iff_isTEiCPSolution`.

## Formalization Notes

* **Lines 219–225 (Proposition 3)**:
  1. The hypothesis assumes `B` is merely copositive instead of strictly copositive;
     `exists_prop3_copositive_counterexample` exhibits symmetric `A = diag(1, 1)`, `B = diag(1, 0)`
     of order `4` in dimension `2` where `B` is copositive, `1` is the greatest Pareto eigenvalue,
     yet `rayleigh A B` is unbounded above on `nonnegUnitSphere 2 ∩ {B x^4 > 0}`.
  2. The conclusion claims `λ_TCP^min = min_{x ∈ S_+^{n-1}} λ(x)`;
     `exists_prop3_min_counterexample` exhibits symmetric `A = !![1, 3; 3, 2]`, `B = I_2` (`B`
     positive definite) where `min_{x ∈ S_+^1} λ(x) = 1`, while every Pareto eigenvalue exceeds `4`
     (in fact `teicpEigenvalueSet A B = {(3 + √37) / 2}`).
-/

@[expose] public section

open Filter Set
open scoped Matrix Topology InnerProductSpace Gradient

open CubicTensor

namespace Papers.arxiv_1601_01738

/-! ### Section 1: Bundled Linear Maps, Symmetric Outer Product, and Rayleigh Quotient -/

section Helpers

/-- Bundled continuous linear functional `v ↦ u ⬝ᵥ v` on `Fin n → ℝ`. -/
noncomputable def dotCLM {n : ℕ} (u : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin n, (u i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i

theorem dotCLM_def {n : ℕ} (u : Fin n → ℝ) :
    dotCLM u =
      ∑ i : Fin n, (u i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i := rfl

@[simp, grind =] theorem dotCLM_apply {n : ℕ} (u v : Fin n → ℝ) :
    dotCLM u v = u ⬝ᵥ v := by
  simp [dotCLM, dotProduct]

/-- Bundled continuous linear map `v ↦ M *ᵥ v` on `Fin n → ℝ`. -/
noncomputable def matrixCLM {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ∑ j : Fin n,
    (M i j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j

theorem matrixCLM_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    matrixCLM M = ContinuousLinearMap.pi fun i ↦ ∑ j : Fin n,
      (M i j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j := rfl

@[simp, grind =] theorem matrixCLM_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    matrixCLM M v = M *ᵥ v := by
  funext i
  simp [matrixCLM, Matrix.mulVec, dotProduct]

private lemma hasFDerivAt_ofLp {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp)
      (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap x :=
  (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.hasFDerivAt

private lemma hasGradientAt_of_hasFDerivAt_dotCLM {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} {u : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : HasFDerivAt f (dotCLM u) x.ofLp) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ f y.ofLp) (WithLp.toLp 2 u) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcomp := hf.comp x (hasFDerivAt_ofLp x)
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, dotCLM_apply,
    InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    RCLike.conj_to_real, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change u i * v.ofLp i = v.ofLp i * u i
  exact mul_comm _ _

private lemma hasGradientAt_norm_sq_sub_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2 - 1) ((2 : ℝ) • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := ((hasFDerivAt_id x).norm_sq).sub_const (1 : ℝ)
  refine h.congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply]

private lemma hasGradientAt_coord_euclidean {n : ℕ} (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp j)
      (EuclideanSpace.single j (1 : ℝ)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h : (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp j) =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
        (EuclideanSpace.single j (1 : ℝ)) := by
    ext y
    simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  rw [h]
  exact ContinuousLinearMap.hasFDerivAt _

private lemma hasGradientAt_neg' {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g x : EuclideanSpace ℝ (Fin n)} (hf : HasGradientAt f g x) :
    HasGradientAt (fun y ↦ -f y) (-g) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_neg]
  exact (hasGradientAt_iff_hasFDerivAt.mp hf).neg

end Helpers

/-! ### Section 2: Symmetric Outer Product, Rayleigh `(3)`, Gradient `(4)`, and Hessian -/

section RayleighCalculus
variable {m n : ℕ}

/-- Symmetric rank-2 outer product `u ∘ v = u vᵀ + v uᵀ`. -/
def symOuter (u v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ u i * v j + v i * u j

theorem symOuter_def (u v : Fin n → ℝ) :
    symOuter u v = Matrix.of fun i j ↦ u i * v j + v i * u j := rfl

@[simp, grind =] theorem symOuter_apply (u v : Fin n → ℝ) (i j : Fin n) :
    symOuter u v i j = u i * v j + v i * u j := rfl

/-- Commutativity of the symmetric rank-2 outer product `symOuter`. -/
theorem symOuter_comm (u v : Fin n → ℝ) : symOuter u v = symOuter v u := by
  ext i j; simp [add_comm]

/-- Symmetry of the matrix `symOuter u v`. -/
theorem isSymm_symOuter (u v : Fin n → ℝ) : (symOuter u v).IsSymm := by
  ext i j; simp [Matrix.transpose_apply, mul_comm, add_comm]

/-- Action of `symOuter u v` on a vector `w`: `(v ⬝ᵥ w) • u + (u ⬝ᵥ w) • v`. -/
theorem symOuter_mulVec (u v w : Fin n → ℝ) :
    symOuter u v *ᵥ w = (v ⬝ᵥ w) • u + (u ⬝ᵥ w) • v := by
  funext i
  simp only [Matrix.mulVec, dotProduct, symOuter_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    add_mul, Finset.sum_add_distrib]
  congr 1 <;>
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- The generalized Rayleigh quotient `λ(x) = A x^m / B x^m` (totalized to `0` when `B x^m = 0`). -/
noncomputable def rayleigh (A B : CubicTensor m n ℝ) (x : Fin n → ℝ) : ℝ :=
  A.homogForm x / B.homogForm x

theorem rayleigh_def (A B : CubicTensor m n ℝ) (x : Fin n → ℝ) :
    rayleigh A B x = A.homogForm x / B.homogForm x := rfl

@[simp, grind =] theorem rayleigh_apply (A B : CubicTensor m n ℝ) (x : Fin n → ℝ) :
    rayleigh A B x = A.homogForm x / B.homogForm x := rfl

/-- Scale invariance of the generalized Rayleigh quotient along rays `t • x` (`t ≠ 0`). -/
theorem rayleigh_smul (A B : CubicTensor m n ℝ) {t : ℝ} (ht : t ≠ 0) (x : Fin n → ℝ) :
    rayleigh A B (t • x) = rayleigh A B x := by
  rw [rayleigh_def, rayleigh_def, homogForm_smul, homogForm_smul]
  have hpow : t ^ m ≠ 0 := pow_ne_zero m ht
  field_simp [hpow]

/-- Continuity of `rayleigh A B` on `{x | B.homogForm x ≠ 0}`. -/
theorem continuousOn_rayleigh (A B : CubicTensor m n ℝ) :
    ContinuousOn (rayleigh A B) {x | B.homogForm x ≠ 0} :=
  (A.continuous_homogForm.continuousOn).div (B.continuous_homogForm.continuousOn) fun _ hx ↦ hx

/-- Continuity of `x ↦ rayleigh A B x.ofLp` on
`{x : EuclideanSpace ℝ (Fin n) | B.homogForm x.ofLp ≠ 0}`. -/
theorem continuousOn_rayleigh_euclidean (A B : CubicTensor m n ℝ) :
    ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦ rayleigh A B x.ofLp)
      {x | B.homogForm x.ofLp ≠ 0} :=
  (continuousOn_rayleigh A B).comp (EuclideanSpace.equiv (Fin n) ℝ).continuous.continuousOn
    fun _ hx ↦ hx

/-- Exact gradient of `rayleigh A B`:
`g(x) = (m / B x^m) • (A x^{m-1} - λ(x) • B x^{m-1})`. -/
noncomputable def rayleighGrad (A B : CubicTensor m n ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  ((m : ℝ) / B.homogForm x) • (A.vecContract x - rayleigh A B x • B.vecContract x)

theorem rayleighGrad_def (A B : CubicTensor m n ℝ) (x : Fin n → ℝ) :
    rayleighGrad A B x =
      ((m : ℝ) / B.homogForm x) • (A.vecContract x - rayleigh A B x • B.vecContract x) := rfl

@[simp, grind =] theorem rayleighGrad_apply (A B : CubicTensor m n ℝ) (x : Fin n → ℝ) (i : Fin n) :
    rayleighGrad A B x i =
      ((m : ℝ) / B.homogForm x) *
        (A.vecContract x i - rayleigh A B x * B.vecContract x i) := rfl

/-- Tangent orthogonality of `rayleighGrad`: `x ⬝ᵥ rayleighGrad A B x = 0` whenever
`0 < m` and `B.homogForm x ≠ 0`. -/
theorem rayleighGrad_dotProduct_self (hm : 0 < m) (A B : CubicTensor m n ℝ) {x : Fin n → ℝ}
    (hBx : B.homogForm x ≠ 0) : x ⬝ᵥ rayleighGrad A B x = 0 := by
  rw [rayleighGrad_def, dotProduct_smul, smul_eq_mul, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    dotProduct_vecContract hm, dotProduct_vecContract hm, rayleigh_def]
  field_simp [hBx]
  ring

/-- Euclidean inner-product tangent orthogonality of `rayleighGrad`:
`inner ℝ x (WithLp.toLp 2 (rayleighGrad A B x.ofLp)) = 0`. -/
theorem inner_rayleighGrad_self_euclidean (hm : 0 < m) (A B : CubicTensor m n ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hBx : B.homogForm x.ofLp ≠ 0) :
    inner ℝ x (WithLp.toLp 2 (rayleighGrad A B x.ofLp)) = 0 := by
  rw [PiLp.inner_apply]
  have hdot := rayleighGrad_dotProduct_self hm A B hBx
  simpa [dotProduct, RCLike.inner_apply, RCLike.conj_to_real, mul_comm] using hdot

/-- Continuity of `rayleighGrad A B` on `{x | B.homogForm x ≠ 0}`. -/
theorem continuousOn_rayleighGrad (A B : CubicTensor m n ℝ) :
    ContinuousOn (rayleighGrad A B) {x | B.homogForm x ≠ 0} :=
  (continuousOn_const.div B.continuous_homogForm.continuousOn fun _ hx ↦ hx).smul
    (A.continuous_vecContract.continuousOn.sub
      ((continuousOn_rayleigh A B).smul B.continuous_vecContract.continuousOn))

/-- Exact Fréchet derivative of `rayleigh A B` at `x` when `1 ≤ m`, `A` and `B` are symmetric,
and `B.homogForm x ≠ 0`. -/
theorem IsSymmetric.hasFDerivAt_rayleigh (hm : 1 ≤ m) {A B : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) {x : Fin n → ℝ} (hBx : B.homogForm x ≠ 0) :
    HasFDerivAt (rayleigh A B) (dotCLM (rayleighGrad A B x)) x := by
  have hAx_d := hA.hasFDerivAt_homogForm hm x
  have hBx_d := hB.hasFDerivAt_homogForm hm x
  have hq : HasFDerivAt (fun y ↦ A.homogForm y * (B.homogForm y)⁻¹) _ x :=
    hAx_d.mul ((hasDerivAt_inv hBx).comp_hasFDerivAt x hBx_d)
  have hfun : (fun y ↦ A.homogForm y * (B.homogForm y)⁻¹) = rayleigh A B :=
    funext fun y ↦ (div_eq_mul_inv _ _).symm
  rw [hfun] at hq
  refine hq.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul, homogFormFDeriv_apply, dotCLM_apply,
    rayleighGrad_def, smul_dotProduct, sub_dotProduct, rayleigh_def]
  field_simp [hBx]
  ring

/-- Exact Euclidean gradient of `y ↦ rayleigh A B y.ofLp` at `x`. -/
theorem IsSymmetric.hasGradientAt_rayleigh_euclidean (hm : 1 ≤ m) {A B : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) {x : EuclideanSpace ℝ (Fin n)}
    (hBx : B.homogForm x.ofLp ≠ 0) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ rayleigh A B y.ofLp)
      (WithLp.toLp 2 (rayleighGrad A B x.ofLp)) x :=
  hasGradientAt_of_hasFDerivAt_dotCLM (IsSymmetric.hasFDerivAt_rayleigh hm hA hB hBx)

/-- Differentiability of `y ↦ rayleigh A B y.ofLp` on `EuclideanSpace ℝ (Fin n)` when `B x^m ≠ 0`.
-/
theorem IsSymmetric.differentiableAt_rayleigh_euclidean (hm : 1 ≤ m) {A B : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) {x : EuclideanSpace ℝ (Fin n)}
    (hBx : B.homogForm x.ofLp ≠ 0) :
    DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ rayleigh A B y.ofLp) x :=
  (IsSymmetric.hasGradientAt_rayleigh_euclidean hm hA hB hBx).differentiableAt

/-- Exact Hessian matrix of `rayleigh A B`:
`m(m-1) A x^{m-2} / B x^m - (m(m-1)(A x^m) B x^{m-2} + m^2 (A x^{m-1} ∘ B x^{m-1})) / (B x^m)^2`
`+ m^2 (A x^m) (B x^{m-1} ∘ B x^{m-1}) / (B x^m)^3`. -/
noncomputable def rayleighHessian (A B : CubicTensor m n ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (((m : ℝ) * ((m : ℝ) - 1)) / B.homogForm x) • A.matContract x -
    ((B.homogForm x ^ 2)⁻¹ •
      ((((m : ℝ) * ((m : ℝ) - 1) * A.homogForm x) • B.matContract x) +
        ((m : ℝ) ^ 2) • symOuter (A.vecContract x) (B.vecContract x))) +
    (((m : ℝ) ^ 2 * A.homogForm x) / (B.homogForm x ^ 3)) •
      symOuter (B.vecContract x) (B.vecContract x)

theorem rayleighHessian_def (A B : CubicTensor m n ℝ) (x : Fin n → ℝ) :
    rayleighHessian A B x =
      (((m : ℝ) * ((m : ℝ) - 1)) / B.homogForm x) • A.matContract x -
        ((B.homogForm x ^ 2)⁻¹ •
          ((((m : ℝ) * ((m : ℝ) - 1) * A.homogForm x) • B.matContract x) +
            ((m : ℝ) ^ 2) • symOuter (A.vecContract x) (B.vecContract x))) +
        (((m : ℝ) ^ 2 * A.homogForm x) / (B.homogForm x ^ 3)) •
          symOuter (B.vecContract x) (B.vecContract x) := rfl

/-- Symmetry of the Hessian matrix `rayleighHessian A B x` when `A` and `B` are symmetric. -/
theorem IsSymmetric.isSymm_rayleighHessian {A B : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (x : Fin n → ℝ) :
    (rayleighHessian A B x).IsSymm := by
  rw [rayleighHessian_def]
  exact (((hA.isSymm_matContract x).smul _).sub
    ((((hB.isSymm_matContract x).smul _).add
      ((isSymm_symOuter _ _).smul _)).smul _)).add
    ((isSymm_symOuter _ _).smul _)

/-- Exact Fréchet derivative of `rayleighGrad A B` (giving `rayleighHessian A B x`) when
`2 ≤ m`, `A` and `B` are symmetric, and `B.homogForm x ≠ 0`. -/
theorem IsSymmetric.hasFDerivAt_rayleighGrad (hm : 2 ≤ m) {A B : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) {x : Fin n → ℝ} (hBx : B.homogForm x ≠ 0) :
    HasFDerivAt (rayleighGrad A B) (matrixCLM (rayleighHessian A B x)) x := by
  have hm1 : 1 ≤ m := by omega
  have hBx_d := hB.hasFDerivAt_homogForm hm1 x
  have hAu_d := hA.hasFDerivAt_vecContract hm x
  have hBw_d := hB.hasFDerivAt_vecContract hm x
  have hlam_d := IsSymmetric.hasFDerivAt_rayleigh hm1 hA hB hBx
  have hinv_d : HasFDerivAt (fun y ↦ (m : ℝ) * (B.homogForm y)⁻¹) _ x :=
    ((hasDerivAt_inv hBx).comp_hasFDerivAt x hBx_d).const_mul (m : ℝ)
  have hsub_d : HasFDerivAt (fun y ↦ A.vecContract y - rayleigh A B y • B.vecContract y) _ x :=
    hAu_d.sub (hlam_d.smul hBw_d)
  have hgrad_d := hinv_d.smul hsub_d
  have heq_fun : ((fun y ↦ (m : ℝ) * (B.homogForm y)⁻¹) •
      fun y ↦ A.vecContract y - rayleigh A B y • B.vecContract y) = rayleighGrad A B :=
    funext fun y ↦ by simp [rayleighGrad_def, div_eq_mul_inv]
  rw [heq_fun] at hgrad_d
  refine hgrad_d.congr_fderiv ?_
  ext v i
  simp only [sub_apply, smul_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    vecContractFDeriv_apply, homogFormFDeriv_apply, dotCLM_apply, matrixCLM_apply,
    rayleighHessian_def, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    symOuter_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    rayleighGrad_def, rayleigh_def, smul_dotProduct, sub_dotProduct]
  field_simp [hBx]
  ring

end RayleighCalculus

/-! ### Section 2: KKT Reformulation `(3)` and Proposition 2 (`lines 174–214`) -/

section Proposition2

/-- The Rayleigh-quotient nonlinear program in minimization form:
minimize `-rayleigh A B x.ofLp` subject to `‖x‖^2 - 1 = 0` and `0 ≤ x.ofLp j`. -/
noncomputable def rayleighNLP {m n : ℕ} (A B : CubicTensor m n ℝ) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin n)) Unit (Fin n) where
  obj x := -rayleigh A B x.ofLp
  eqCon _ x := ‖x‖ ^ 2 - 1
  ineqCon j x := x.ofLp j

/-- The feasible set of `rayleighNLP A B` is `nonnegUnitSphere n`. -/
theorem rayleighNLP_feasibleSet_eq {m n : ℕ} (A B : CubicTensor m n ℝ) :
    (rayleighNLP A B).feasibleSet = nonnegUnitSphere n := by
  ext x
  simp only [Optimization.NonlinearProgram.mem_feasibleSet_iff,
    Optimization.NonlinearProgram.isFeasible_iff, rayleighNLP, sub_eq_zero,
    mem_nonnegUnitSphere_iff]
  constructor
  · rintro ⟨heq, hineq⟩
    have h1 : ‖x‖ ^ 2 = 1 := heq ()
    exact ⟨hineq, by nlinarith [norm_nonneg x]⟩
  · rintro ⟨hineq, hnorm⟩
    exact ⟨fun _ ↦ by rw [hnorm, one_pow], hineq⟩

/-- LICQ holds at every feasible point `x ∈ nonnegUnitSphere n` of `rayleighNLP A B`. -/
theorem rayleighNLP_hasLICQ {m n : ℕ} (A B : CubicTensor m n ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ nonnegUnitSphere n) :
    (rayleighNLP A B).HasLICQ x := by
  rw [Optimization.NonlinearProgram.hasLICQ_iff_gradient]
  have hEq_grad : ∇ ((rayleighNLP A B).eqCon ()) x = (2 : ℝ) • x :=
    (hasGradientAt_norm_sq_sub_one x).gradient
  have hIneq_grad : ∀ j : Fin n, ∇ ((rayleighNLP A B).ineqCon j) x =
      EuclideanSpace.single j (1 : ℝ) := fun j ↦
    (hasGradientAt_coord_euclidean j x).gradient
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hxne : x ≠ 0 := ne_zero_of_mem_nonnegUnitSphere hx
  have hpos : ∃ i₀ : Fin n, x.ofLp i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hxne (PiLp.ext fun i ↦ hall i)
  obtain ⟨i₀, hi₀⟩ := hpos
  have heval_i₀ := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i₀) hc
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hEq_grad, hIneq_grad,
    Fintype.sum_unique, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_apply, PiLp.single_apply, WithLp.ofLp_zero,
    Pi.zero_apply] at heval_i₀
  have hzero_active : ∑ j : {j : Fin n // (rayleighNLP A B).ineqCon j x = 0},
      c (Sum.inr j) * (if i₀ = j.1 then (1 : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj : j.1 ≠ i₀ := fun heq ↦ hi₀ (by simpa [rayleighNLP, heq] using j.2)
    simp [Ne.symm hj]
  rw [hzero_active, add_zero] at heval_i₀
  have hc_inl : c (Sum.inl ()) = 0 := by
    rcases mul_eq_zero.mp heval_i₀ with hc0 | h2x
    · exact hc0
    · exfalso; exact hi₀ (by linarith)
  intro k
  cases k with
  | inl u => cases u; exact hc_inl
  | inr j =>
    have heval_j := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp j.1) hc
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hEq_grad, hIneq_grad,
      Fintype.sum_unique, hc_inl, zero_smul, zero_add, WithLp.ofLp_smul, WithLp.ofLp_sum,
      Pi.smul_apply, smul_eq_mul, Finset.sum_apply, PiLp.single_apply, WithLp.ofLp_zero,
      Pi.zero_apply] at heval_j
    rw [Finset.sum_eq_single j] at heval_j
    · simpa using heval_j
    · intro j' _ hj'
      have hne : j.1 ≠ j'.1 := fun h ↦ hj' (Subtype.ext h.symm)
      simp [hne]
    · intro hjmem; exact absurd (Finset.mem_univ j) hjmem

/-- At any KKT point `(x, μ, v)` of `rayleighNLP A B` with `1 ≤ m`, `A, B` symmetric, and
`B.homogForm x.ofLp ≠ 0`, the sphere multiplier vanishes (`μ () = 0`) and `v = -rayleighGrad`. -/
theorem rayleighNLP_multipliers_eq {m n : ℕ} (hm : 1 ≤ m) {A B : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) {x : EuclideanSpace ℝ (Fin n)} {μ : Unit → ℝ}
    {v : Fin n → ℝ} (hkkt : (rayleighNLP A B).IsKKTPoint x μ v)
    (hBx : B.homogForm x.ofLp ≠ 0) :
    μ () = 0 ∧ ∀ j : Fin n, v j = -rayleighGrad A B x.ofLp j := by
  have hx_mem : x ∈ nonnegUnitSphere n := by
    rw [← rayleighNLP_feasibleSet_eq A B]; exact hkkt.1
  have hgrad_obj : ∇ (rayleighNLP A B).obj x = -WithLp.toLp 2 (rayleighGrad A B x.ofLp) :=
    (hasGradientAt_neg' (IsSymmetric.hasGradientAt_rayleigh_euclidean hm hA hB hBx)).gradient
  have hgrad_eq : ∇ ((rayleighNLP A B).eqCon ()) x = (2 : ℝ) • x :=
    (hasGradientAt_norm_sq_sub_one x).gradient
  have hgrad_ineq : ∀ j : Fin n, ∇ ((rayleighNLP A B).ineqCon j) x =
      EuclideanSpace.single j (1 : ℝ) := fun j ↦
    (hasGradientAt_coord_euclidean j x).gradient
  have hstat := (((rayleighNLP A B).isKKTPoint_iff_gradient x μ v).mp hkkt).2.2.2
  rw [hgrad_obj, Fintype.sum_unique, hgrad_eq] at hstat
  simp_rw [hgrad_ineq] at hstat
  have hsum_v : (∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ)) = WithLp.toLp 2 v := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hsum_v] at hstat
  have hinner_x : inner ℝ x (-WithLp.toLp 2 (rayleighGrad A B x.ofLp) -
      μ () • (2 : ℝ) • x - WithLp.toLp 2 v) = 0 := by
    rw [hstat, inner_zero_right]
  have hx_orth : inner ℝ x (WithLp.toLp 2 (rayleighGrad A B x.ofLp)) = 0 :=
    inner_rayleighGrad_self_euclidean hm A B hBx
  have hx_v : inner ℝ x (WithLp.toLp 2 v) = 0 := by
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [RCLike.inner_apply, RCLike.conj_to_real]
    have hcs := hkkt.compl_slackness j
    simpa [rayleighNLP, mul_comm] using hcs
  have hx_norm : inner ℝ x x = 1 := by
    rw [real_inner_self_eq_norm_sq, (mem_nonnegUnitSphere_iff.mp hx_mem).2, one_pow]
  rw [inner_sub_right, inner_sub_right, inner_neg_right, hx_orth, neg_zero, zero_sub,
    real_inner_smul_right, real_inner_smul_right, hx_norm, mul_one, hx_v, sub_zero] at hinner_x
  have hμ : μ () = 0 := by linarith
  have hv_eq : WithLp.toLp 2 v = -WithLp.toLp 2 (rayleighGrad A B x.ofLp) := by
    rw [hμ, zero_smul, sub_zero, sub_eq_zero] at hstat
    exact hstat.symm
  refine ⟨hμ, fun j ↦ ?_⟩
  have hj := congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp j) hv_eq
  simpa using hj

/-- When `1 ≤ m`, `A` and `B` are symmetric, `0 < B x^m`, and `x ∈ nonnegUnitSphere n`,
`x` is a KKT point of `rayleighNLP A B` iff `(rayleigh A B x.ofLp, x.ofLp)` solves
`TEiCP(A, B)`. -/
theorem isKKTPoint_rayleighNLP_iff_isTEiCPSolution {m n : ℕ} (hm : 1 ≤ m)
    {A B : CubicTensor m n ℝ} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ nonnegUnitSphere n)
    (hBx : 0 < B.homogForm x.ofLp) :
    (∃ (μ : Unit → ℝ) (v : Fin n → ℝ), (rayleighNLP A B).IsKKTPoint x μ v) ↔
      IsTEiCPSolution A B (rayleigh A B x.ofLp) x.ofLp := by
  have hx_feas : (rayleighNLP A B).IsFeasible x := by
    rw [← Optimization.NonlinearProgram.mem_feasibleSet_iff, rayleighNLP_feasibleSet_eq]
    exact hx
  have hxne : x.ofLp ≠ 0 := fun h0 ↦
    (ne_zero_of_mem_nonnegUnitSphere hx) (PiLp.ext fun i ↦ congrFun h0 i)
  have hxnn : ∀ i, 0 ≤ x.ofLp i := (mem_nonnegUnitSphere_iff.mp hx).1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hc_pos : 0 < (m : ℝ) / B.homogForm x.ofLp := div_pos hm_pos hBx
  constructor
  · rintro ⟨μ, v, hkkt⟩
    obtain ⟨_, hv⟩ := rayleighNLP_multipliers_eq hm hA hB hkkt hBx.ne'
    have hdual_nn : ∀ i, 0 ≤
        (rayleigh A B x.ofLp • B.vecContract x.ofLp - A.vecContract x.ofLp) i := by
      intro i
      have hvi : 0 ≤ v i := hkkt.2.1 i
      rw [hv i, rayleighGrad_apply] at hvi
      have heq : -((m : ℝ) / B.homogForm x.ofLp *
          (A.vecContract x.ofLp i - rayleigh A B x.ofLp * B.vecContract x.ofLp i)) =
          ((m : ℝ) / B.homogForm x.ofLp) *
            (rayleigh A B x.ofLp • B.vecContract x.ofLp - A.vecContract x.ofLp) i := by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [heq] at hvi
      exact nonneg_of_mul_nonneg_right hvi hc_pos
    have hdot : x.ofLp ⬝ᵥ
        (rayleigh A B x.ofLp • B.vecContract x.ofLp - A.vecContract x.ofLp) = 0 := by
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_vecContract hm,
        dotProduct_vecContract hm, rayleigh_def]
      field_simp [hBx.ne']
      ring
    exact ⟨hxne, hxnn, hdual_nn, hdot⟩
  · intro hsol
    let μ : Unit → ℝ := fun _ ↦ 0
    let v : Fin n → ℝ := fun j ↦ -rayleighGrad A B x.ofLp j
    refine ⟨μ, v, ?_⟩
    rw [(rayleighNLP A B).isKKTPoint_iff_gradient]
    have hgrad_obj : ∇ (rayleighNLP A B).obj x = -WithLp.toLp 2 (rayleighGrad A B x.ofLp) :=
      (hasGradientAt_neg' (IsSymmetric.hasGradientAt_rayleigh_euclidean hm hA hB hBx.ne')).gradient
    have hgrad_ineq : ∀ j : Fin n, ∇ ((rayleighNLP A B).ineqCon j) x =
        EuclideanSpace.single j (1 : ℝ) := fun j ↦
      (hasGradientAt_coord_euclidean j x).gradient
    refine ⟨hx_feas, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
    · dsimp only [v]
      rw [rayleighGrad_apply]
      have hmul : -((m : ℝ) / B.homogForm x.ofLp *
          (A.vecContract x.ofLp j - rayleigh A B x.ofLp * B.vecContract x.ofLp j)) =
          ((m : ℝ) / B.homogForm x.ofLp) *
            (rayleigh A B x.ofLp • B.vecContract x.ofLp - A.vecContract x.ofLp) j := by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hmul]
      exact mul_nonneg hc_pos.le (hsol.dual_nonneg j)
    · dsimp only [v, rayleighNLP]
      rw [rayleighGrad_apply]
      have hmul0 := hsol.mul_eq_zero j
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hmul0
      calc -((m : ℝ) / B.homogForm x.ofLp *
            (A.vecContract x.ofLp j - rayleigh A B x.ofLp * B.vecContract x.ofLp j)) * x.ofLp j
          = ((m : ℝ) / B.homogForm x.ofLp) *
              (x.ofLp j *
                (rayleigh A B x.ofLp * B.vecContract x.ofLp j - A.vecContract x.ofLp j)) := by
            ring
        _ = 0 := by rw [hmul0, mul_zero]
    · rw [hgrad_obj, Fintype.sum_unique]
      simp_rw [hgrad_ineq]
      have hsum_v : (∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ)) = WithLp.toLp 2 v := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      rw [hsum_v]
      dsimp only [μ, v]
      ext i
      simp

/-- Local maximizer necessity: every local maximizer `x` of `rayleigh A B ·.ofLp` on
`nonnegUnitSphere n` yields a KKT point of `rayleighNLP A B` and a TEiCP solution
`IsTEiCPSolution A B (rayleigh A B x.ofLp) x.ofLp`. -/
theorem isTEiCPSolution_of_isLocalMaxOn_rayleigh {m n : ℕ} (hm : 1 ≤ m)
    {A B : CubicTensor m n ℝ} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ nonnegUnitSphere n)
    (hBx : 0 < B.homogForm x.ofLp)
    (hmax : IsLocalMaxOn (fun y : EuclideanSpace ℝ (Fin n) ↦ rayleigh A B y.ofLp)
      (nonnegUnitSphere n) x) :
    IsTEiCPSolution A B (rayleigh A B x.ofLp) x.ofLp := by
  have hx_feas : (rayleighNLP A B).IsFeasible x := by
    rw [← Optimization.NonlinearProgram.mem_feasibleSet_iff, rayleighNLP_feasibleSet_eq]
    exact hx
  have hmin : IsLocalMinOn (rayleighNLP A B).obj (rayleighNLP A B).feasibleSet x := by
    rw [rayleighNLP_feasibleSet_eq]
    exact hmax.neg
  have hObj : DifferentiableAt ℝ (rayleighNLP A B).obj x :=
    (IsSymmetric.differentiableAt_rayleigh_euclidean hm hA hB hBx.ne').neg
  have hEq : ∀ i : Unit, ContDiffAt ℝ 1 ((rayleighNLP A B).eqCon i) x := fun _ ↦
    ((contDiff_id.norm_sq ℝ).sub contDiff_const).contDiffAt
  have hIneq : ∀ j : Fin n, ContDiffAt ℝ 1 ((rayleighNLP A B).ineqCon j) x := fun j ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).comp
      (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap).contDiff.contDiffAt
  obtain ⟨μ, v, hkkt⟩ := (rayleighNLP A B).exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ
    hx_feas hmin hObj hEq hIneq (rayleighNLP_hasLICQ A B hx)
  exact (isKKTPoint_rayleighNLP_iff_isTEiCPSolution hm hA hB hx hBx).mp ⟨μ, v, hkkt⟩

/-- Stationarity equivalence: for `x ∈ nonnegUnitSphere n`, `0 < β`,
`1 ≤ m`, and `0 < B.homogForm x.ofLp`, the projected-gradient step `d_β(x)` vanishes iff
`(rayleigh A B x.ofLp, x.ofLp)` solves `TEiCP(A, B)`. -/
theorem nonnegProjGradStep_rayleighGrad_eq_zero_iff_isTEiCPSolution {m n : ℕ} (hm : 1 ≤ m)
    (A B : CubicTensor m n ℝ) {x : EuclideanSpace ℝ (Fin n)} {β : ℝ}
    (hx : x ∈ nonnegUnitSphere n) (hβ : 0 < β) (hBx : 0 < B.homogForm x.ofLp) :
    nonnegProjGradStep x (WithLp.toLp 2 (rayleighGrad A B x.ofLp)) β = 0 ↔
      IsTEiCPSolution A B (rayleigh A B x.ofLp) x.ofLp := by
  have hxg : inner ℝ x (WithLp.toLp 2 (rayleighGrad A B x.ofLp)) = 0 :=
    inner_rayleighGrad_self_euclidean hm A B hBx.ne'
  rw [nonnegProjGradStep_eq_zero_iff_isNCPSolution hx hβ hxg,
    Complementarity.isNCPSolution_iff_dotProduct_eq_zero]
  have hxne : x.ofLp ≠ 0 := fun h0 ↦
    (ne_zero_of_mem_nonnegUnitSphere hx) (PiLp.ext fun i ↦ congrFun h0 i)
  have hxnn : ∀ i, 0 ≤ x.ofLp i := (mem_nonnegUnitSphere_iff.mp hx).1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hc_pos : 0 < (m : ℝ) / B.homogForm x.ofLp := div_pos hm_pos hBx
  have hscale : -(rayleighGrad A B x.ofLp) =
      ((m : ℝ) / B.homogForm x.ofLp) •
        (rayleigh A B x.ofLp • B.vecContract x.ofLp - A.vecContract x.ofLp) := by
    funext i
    simp only [Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, rayleighGrad_apply]
    ring
  rw [hscale]
  constructor
  · rintro ⟨_, hdual_sc, hdot_sc⟩
    refine ⟨hxne, hxnn, fun i ↦ ?_, ?_⟩
    · have hi := hdual_sc i
      rw [Pi.smul_apply, smul_eq_mul] at hi
      exact nonneg_of_mul_nonneg_right hi hc_pos
    · rw [dotProduct_smul, smul_eq_mul] at hdot_sc
      exact (mul_eq_zero.mp hdot_sc).resolve_left hc_pos.ne'
  · intro hsol
    refine ⟨hxnn, fun i ↦ ?_, ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg hc_pos.le (hsol.dual_nonneg i)
    · rw [dotProduct_smul, smul_eq_mul, hsol.dotProduct_eq_zero, mul_zero]

end Proposition2

/-! ### Section 3: Proposition 3 (Repaired Extreme Eigenvalue Theorem and Counterexamples) -/

section Proposition3

/-- Global maximizer attainment of `rayleigh A B` on `nonnegUnitSphere n` when `0 < n` and
`B` is strictly copositive. -/
theorem exists_isMaxOn_rayleigh_nonnegUnitSphere {m n : ℕ} (hn : 0 < n)
    (A B : CubicTensor m n ℝ) (hB : B.IsStrictlyCopositive) :
    ∃ x ∈ nonnegUnitSphere n,
      IsMaxOn (fun y : EuclideanSpace ℝ (Fin n) ↦ rayleigh A B y.ofLp)
        (nonnegUnitSphere n) x := by
  have hcomp : IsCompact (nonnegUnitSphere n) := isCompact_nonnegUnitSphere n
  have hne : (nonnegUnitSphere n).Nonempty := nonempty_nonnegUnitSphere hn
  have hcont : ContinuousOn (fun y : EuclideanSpace ℝ (Fin n) ↦ rayleigh A B y.ofLp)
      (nonnegUnitSphere n) := by
    refine (continuousOn_rayleigh_euclidean A B).mono fun y hy ↦ ?_
    have hynn : ∀ i, 0 ≤ y.ofLp i := (mem_nonnegUnitSphere_iff.mp hy).1
    have hyne : y.ofLp ≠ 0 := fun h0 ↦
      (ne_zero_of_mem_nonnegUnitSphere hy) (PiLp.ext fun i ↦ congrFun h0 i)
    exact (hB y.ofLp hynn hyne).ne'
  exact hcomp.exists_isMaxOn hne hcont

/-- Global minimizer attainment of `rayleigh A B` on `nonnegUnitSphere n` when `0 < n` and
`B` is strictly copositive. -/
theorem exists_isMinOn_rayleigh_nonnegUnitSphere {m n : ℕ} (hn : 0 < n)
    (A B : CubicTensor m n ℝ) (hB : B.IsStrictlyCopositive) :
    ∃ x ∈ nonnegUnitSphere n,
      IsMinOn (fun y : EuclideanSpace ℝ (Fin n) ↦ rayleigh A B y.ofLp)
        (nonnegUnitSphere n) x := by
  have hcomp : IsCompact (nonnegUnitSphere n) := isCompact_nonnegUnitSphere n
  have hne : (nonnegUnitSphere n).Nonempty := nonempty_nonnegUnitSphere hn
  have hcont : ContinuousOn (fun y : EuclideanSpace ℝ (Fin n) ↦ rayleigh A B y.ofLp)
      (nonnegUnitSphere n) := by
    refine (continuousOn_rayleigh_euclidean A B).mono fun y hy ↦ ?_
    have hynn : ∀ i, 0 ≤ y.ofLp i := (mem_nonnegUnitSphere_iff.mp hy).1
    have hyne : y.ofLp ≠ 0 := fun h0 ↦
      (ne_zero_of_mem_nonnegUnitSphere hy) (PiLp.ext fun i ↦ congrFun h0 i)
    exact (hB y.ofLp hynn hyne).ne'
  exact hcomp.exists_isMinOn hne hcont

/-- Greatest Pareto eigenvalue characterization: when `1 ≤ m`, `0 < n`, `A` and `B` are
symmetric, and `B` is strictly copositive, the largest Pareto eigenvalue equals
`sSup {rayleigh A B x.ofLp | x ∈ nonnegUnitSphere n}`. -/
theorem isGreatest_teicpEigenvalueSet_sSup_rayleigh {m n : ℕ} (hm : 1 ≤ m) (hn : 0 < n)
    {A B : CubicTensor m n ℝ} (hA : A.IsSymmetric) (hB_sym : B.IsSymmetric)
    (hB_sc : B.IsStrictlyCopositive) :
    IsGreatest (teicpEigenvalueSet A B)
      (sSup ((fun y : EuclideanSpace ℝ (Fin n) ↦ rayleigh A B y.ofLp) ''
        nonnegUnitSphere n)) := by
  obtain ⟨xmax, hxmax_mem, hxmax⟩ := exists_isMaxOn_rayleigh_nonnegUnitSphere hn A B hB_sc
  have hsup_eq : sSup ((fun y : EuclideanSpace ℝ (Fin n) ↦ rayleigh A B y.ofLp) ''
      nonnegUnitSphere n) = rayleigh A B xmax.ofLp := by
    refine le_antisymm ?_ (le_csSup ⟨rayleigh A B xmax.ofLp, by
      rintro _ ⟨y, hy, rfl⟩; exact hxmax hy⟩ ⟨xmax, hxmax_mem, rfl⟩)
    refine csSup_le ⟨rayleigh A B xmax.ofLp, ⟨xmax, hxmax_mem, rfl⟩⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hxmax hy
  rw [hsup_eq]
  have hB_pos : 0 < B.homogForm xmax.ofLp :=
    hB_sc xmax.ofLp (mem_nonnegUnitSphere_iff.mp hxmax_mem).1
      (fun h0 ↦ (ne_zero_of_mem_nonnegUnitSphere hxmax_mem)
        (PiLp.ext fun i ↦ congrFun h0 i))
  have hsol : IsTEiCPSolution A B (rayleigh A B xmax.ofLp) xmax.ofLp :=
    isTEiCPSolution_of_isLocalMaxOn_rayleigh hm hA hB_sym hxmax_mem hB_pos
      (hxmax.isLocalMaxOn)
  refine ⟨⟨xmax.ofLp, hsol⟩, fun lam hlam ↦ ?_⟩
  obtain ⟨x, hx_sol⟩ := hlam
  have hnorm_pos : 0 < ‖WithLp.toLp 2 x‖ := norm_pos_iff.mpr fun h0 ↦
    hx_sol.ne_zero (funext fun i ↦ congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp i) h0)
  let u : EuclideanSpace ℝ (Fin n) := (‖WithLp.toLp 2 x‖)⁻¹ • WithLp.toLp 2 x
  have hu_mem : u ∈ nonnegUnitSphere n := by
    rw [mem_nonnegUnitSphere_iff]
    refine ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hnorm_pos.le) (hx_sol.nonneg i), ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']
  have hBx_pos : 0 < B.homogForm x := hB_sc x hx_sol.nonneg hx_sol.ne_zero
  have hlam_eq : lam = rayleigh A B u.ofLp := by
    rw [hx_sol.eq_div_of_homogForm_ne_zero hm hBx_pos.ne', ← rayleigh_def]
    exact (rayleigh_smul A B (inv_ne_zero hnorm_pos.ne') x).symm
  rw [hlam_eq]
  exact hxmax hu_mem

/-- Lower bound on Pareto eigenvalues: when `1 ≤ m`, `0 < n`, and `B` is strictly
copositive, every Pareto eigenvalue `lam ∈ teicpEigenvalueSet A B` satisfies
`sInf {rayleigh A B x.ofLp | x ∈ nonnegUnitSphere n} ≤ lam`. -/
theorem sInf_rayleigh_le_of_mem_teicpEigenvalueSet {m n : ℕ} (hm : 1 ≤ m) (hn : 0 < n)
    (A B : CubicTensor m n ℝ) (hB_sc : B.IsStrictlyCopositive) {lam : ℝ}
    (hlam : lam ∈ teicpEigenvalueSet A B) :
    sInf ((fun y : EuclideanSpace ℝ (Fin n) ↦ rayleigh A B y.ofLp) ''
      nonnegUnitSphere n) ≤ lam := by
  obtain ⟨xmin, hxmin_mem, hxmin⟩ := exists_isMinOn_rayleigh_nonnegUnitSphere hn A B hB_sc
  have hinf_eq : sInf ((fun y : EuclideanSpace ℝ (Fin n) ↦ rayleigh A B y.ofLp) ''
      nonnegUnitSphere n) = rayleigh A B xmin.ofLp := by
    refine le_antisymm (csInf_le ⟨rayleigh A B xmin.ofLp, by
      rintro _ ⟨y, hy, rfl⟩; exact hxmin hy⟩ ⟨xmin, hxmin_mem, rfl⟩) ?_
    refine le_csInf ⟨rayleigh A B xmin.ofLp, ⟨xmin, hxmin_mem, rfl⟩⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hxmin hy
  rw [hinf_eq]
  obtain ⟨x, hx_sol⟩ := hlam
  have hnorm_pos : 0 < ‖WithLp.toLp 2 x‖ := norm_pos_iff.mpr fun h0 ↦
    hx_sol.ne_zero (funext fun i ↦ congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp i) h0)
  let u : EuclideanSpace ℝ (Fin n) := (‖WithLp.toLp 2 x‖)⁻¹ • WithLp.toLp 2 x
  have hu_mem : u ∈ nonnegUnitSphere n := by
    rw [mem_nonnegUnitSphere_iff]
    refine ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hnorm_pos.le) (hx_sol.nonneg i), ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']
  have hBx_pos : 0 < B.homogForm x := hB_sc x hx_sol.nonneg hx_sol.ne_zero
  have hlam_eq : lam = rayleigh A B u.ofLp := by
    rw [hx_sol.eq_div_of_homogForm_ne_zero hm hBx_pos.ne', ← rayleigh_def]
    exact (rayleigh_smul A B (inv_ne_zero hnorm_pos.ne') x).symm
  rw [hlam_eq]
  exact hxmin hu_mem

/-- Negated-problem identity for the minimum Rayleigh quotient:
`sInf {rayleigh A B x.ofLp | x ∈ nonnegUnitSphere n} =`
`-sSup {rayleigh (-A) B x.ofLp | x ∈ nonnegUnitSphere n}`, and `-sInf ...` is the greatest
Pareto eigenvalue of `(-A, B)`. -/
theorem isGreatest_teicpEigenvalueSet_neg_sInf_rayleigh {m n : ℕ} (hm : 1 ≤ m) (hn : 0 < n)
    {A B : CubicTensor m n ℝ} (hA : A.IsSymmetric) (hB_sym : B.IsSymmetric)
    (hB_sc : B.IsStrictlyCopositive) :
    IsGreatest (teicpEigenvalueSet (-A) B)
      (-(sInf ((fun y : EuclideanSpace ℝ (Fin n) ↦ rayleigh A B y.ofLp) ''
        nonnegUnitSphere n))) := by
  let S : Set ℝ :=
    (fun y : EuclideanSpace ℝ (Fin n) ↦ rayleigh A B y.ofLp) '' nonnegUnitSphere n
  let T : Set ℝ :=
    (fun y : EuclideanSpace ℝ (Fin n) ↦ rayleigh (-A) B y.ofLp) '' nonnegUnitSphere n
  obtain ⟨xmin, hxmin_mem, hxmin⟩ := exists_isMinOn_rayleigh_nonnegUnitSphere hn A B hB_sc
  have hS_ne : S.Nonempty := ⟨rayleigh A B xmin.ofLp, xmin, hxmin_mem, rfl⟩
  have hS_bdd : BddBelow S := ⟨rayleigh A B xmin.ofLp, by rintro _ ⟨y, hy, rfl⟩; exact hxmin hy⟩
  have hT_eq : ∀ y : EuclideanSpace ℝ (Fin n), rayleigh (-A) B y.ofLp = -rayleigh A B y.ofLp :=
    fun y ↦ by simp [homogForm_neg, neg_div]
  have hT_ne : T.Nonempty := ⟨rayleigh (-A) B xmin.ofLp, xmin, hxmin_mem, rfl⟩
  have hT_bdd : BddAbove T := ⟨-rayleigh A B xmin.ofLp, by
    rintro z hz
    rcases hz with ⟨y, hy, rfl⟩
    dsimp only
    rw [hT_eq y]
    exact neg_le_neg (hxmin hy)⟩
  have hneg_sup : -sInf S = sSup T := by
    refine le_antisymm ?_ ?_
    · rw [neg_le]
      refine le_csInf hS_ne ?_
      rintro z hz
      rcases hz with ⟨y, hy, rfl⟩
      dsimp only
      rw [neg_le, ← hT_eq y]
      exact le_csSup hT_bdd ⟨y, hy, rfl⟩
    · refine csSup_le hT_ne ?_
      rintro z hz
      rcases hz with ⟨y, hy, rfl⟩
      dsimp only
      rw [hT_eq y, neg_le_neg_iff]
      exact csInf_le hS_bdd ⟨y, hy, rfl⟩
  rw [show -(sInf ((fun y : EuclideanSpace ℝ (Fin n) ↦ rayleigh A B y.ofLp) ''
      nonnegUnitSphere n)) = sSup T from hneg_sup]
  exact isGreatest_teicpEigenvalueSet_sSup_rayleigh hm hn (isSymmetric_neg hA) hB_sym hB_sc

/-- Counterexample for merely copositive `B`: when `B` is copositive (not strictly
copositive), the greatest Pareto eigenvalue can be finite (`1`) while `rayleigh A B` is
unbounded above on `nonnegUnitSphere 2 ∩ {B x^4 > 0}` (witness: `m = 4, n = 2`,
`A = diagonal ![1, 1]`, `B = diagonal ![1, 0]`). -/
theorem exists_prop3_copositive_counterexample :
    ∃ (A B : CubicTensor 4 2 ℝ),
      A.IsSymmetric ∧ B.IsSymmetric ∧ B.IsCopositive ∧
      IsGreatest (teicpEigenvalueSet A B) 1 ∧
      ∀ M : ℝ, ∃ x ∈ nonnegUnitSphere 2,
        0 < B.homogForm x.ofLp ∧ M < rayleigh A B x.ofLp := by
  let A : CubicTensor 4 2 ℝ := diagonal ![1, 1]
  let B : CubicTensor 4 2 ℝ := diagonal ![1, 0]
  have hA : A.IsSymmetric := (isDiagonal_diagonal _).isSymmetric
  have hB : B.IsSymmetric := (isDiagonal_diagonal _).isSymmetric
  have hB_cop : B.IsCopositive := by
    rw [isCopositive_iff]
    intro x _
    rw [homogForm_diagonal (by decide), Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, one_mul, zero_mul, add_zero]
    positivity
  have h1_mem : (1 : ℝ) ∈ teicpEigenvalueSet A B := by
    refine ⟨![1, 0], ?_⟩
    have hvecA : A.vecContract ![1, 0] = ![1, 0] := by
      funext i; rw [vecContract_diagonal (by decide)]; fin_cases i <;> norm_num
    have hvecB : B.vecContract ![1, 0] = ![1, 0] := by
      funext i; rw [vecContract_diagonal (by decide)]; fin_cases i <;> norm_num
    refine ⟨fun h ↦ by simpa using congrFun h 0, fun i ↦ by fin_cases i <;> norm_num,
      fun i ↦ ?_, ?_⟩
    · rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hvecB, hvecA]
      fin_cases i <;> norm_num
    · rw [hvecB, hvecA]
      simp [dotProduct]
  have hle1 : ∀ lam ∈ teicpEigenvalueSet A B, lam ≤ 1 := by
    rintro lam ⟨x, hx⟩
    have hx_pos : x 0 ≠ 0 := by
      intro hx0
      have hx1 : x 1 ≠ 0 := fun h1 ↦ hx.ne_zero (funext fun i ↦ by fin_cases i <;> simp [hx0, h1])
      have hx1_pos : 0 < x 1 := lt_of_le_of_ne (hx.nonneg 1) hx1.symm
      have hd1 := hx.dual_nonneg 1
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vecContract_diagonal (by decide),
        vecContract_diagonal (by decide)] at hd1
      change 0 ≤ lam * ((![(1 : ℝ), 0]) 1 * x 1 ^ 3) - (![(1 : ℝ), 1]) 1 * x 1 ^ 3 at hd1
      norm_num at hd1
      have hpow : 0 < x 1 ^ 3 := pow_pos hx1_pos 3
      linarith
    have hmul0 := hx.mul_eq_zero 0
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vecContract_diagonal (by decide),
      vecContract_diagonal (by decide)] at hmul0
    change x 0 * (lam * ((![(1 : ℝ), 0]) 0 * x 0 ^ 3) - (![(1 : ℝ), 1]) 0 * x 0 ^ 3) = 0 at hmul0
    simp only [Matrix.cons_val_zero, Fin.isValue, one_mul] at hmul0
    have hres0 : lam * x 0 ^ 3 - x 0 ^ 3 = 0 := (mul_eq_zero.mp hmul0).resolve_left hx_pos
    have hpow0 : x 0 ^ 3 ≠ 0 := pow_ne_zero 3 hx_pos
    have hlam : (lam - 1) * x 0 ^ 3 = 0 := by linarith
    exact le_of_eq (sub_eq_zero.mp ((mul_eq_zero.mp hlam).resolve_right hpow0))
  refine ⟨A, B, hA, hB, hB_cop, ⟨h1_mem, hle1⟩, fun M ↦ ?_⟩
  let N : ℕ := Nat.ceil (max M 1) + 1
  have hM_lt_N : M < N := by
    have h1 : max M 1 ≤ Nat.ceil (max M 1) := Nat.le_ceil _
    have h2 : M ≤ max M 1 := le_max_left M 1
    have h3 : (Nat.ceil (max M 1) : ℝ) < N := by push_cast [N]; linarith
    linarith
  let r : ℝ := Real.sqrt (1 + (N : ℝ) ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  let x : EuclideanSpace ℝ (Fin 2) := !₂[1 / r, (N : ℝ) / r]
  have hx_mem : x ∈ nonnegUnitSphere 2 := by
    rw [mem_nonnegUnitSphere_iff]
    refine ⟨fun i ↦ by fin_cases i <;> dsimp [x] <;> positivity, ?_⟩
    have hsq : ‖x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      rw [div_pow, div_pow, ← add_div, show r ^ 2 = 1 + (N : ℝ) ^ 2 from
        Real.sq_sqrt (by positivity), one_pow]
      field_simp [show (1 + (N : ℝ) ^ 2) ≠ 0 by positivity]
    nlinarith [norm_nonneg x]
  have hBx : B.homogForm x.ofLp = (1 / r) ^ 4 := by
    rw [homogForm_diagonal (by decide), Fin.sum_univ_two]
    simp [x, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hAx : A.homogForm x.ofLp = (1 / r) ^ 4 + ((N : ℝ) / r) ^ 4 := by
    rw [homogForm_diagonal (by decide), Fin.sum_univ_two]
    simp [x, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hBx_pos : 0 < B.homogForm x.ofLp := by rw [hBx]; positivity
  have hray : rayleigh A B x.ofLp = 1 + (N : ℝ) ^ 4 := by
    rw [rayleigh_def, hAx, hBx]
    have hr4 : (1 / r) ^ 4 ≠ 0 := by positivity
    rw [add_div, div_self hr4]
    have hdiv : ((N : ℝ) / r) ^ 4 / (1 / r) ^ 4 = (N : ℝ) ^ 4 := by
      field_simp [hr_pos.ne']
    rw [hdiv]
  have h1le : (1 : ℝ) ≤ N := by push_cast [N]; linarith
  have hN_le_N2 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hN2_le_N4 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 4 := by nlinarith [sq_nonneg (N : ℝ)]
  exact ⟨x, hx_mem, hBx_pos, by linarith⟩

/-- Counterexample for minimum Pareto eigenvalues: `min_{x ∈ S_+^{n-1}} λ(x)` can be
strictly smaller than every Pareto eigenvalue even when `m = 2`, `A` is symmetric, and
`B = identity 2 2` is positive definite (`A = ofMatrix !![1, 3; 3, 2]` achieves minimum `1`,
whereas `∀ lam ∈ teicpEigenvalueSet A B, 4 < lam`). -/
theorem exists_prop3_min_counterexample :
    ∃ (A B : CubicTensor 2 2 ℝ),
      A.IsSymmetric ∧ B.IsSymmetric ∧ B.IsPosDef ∧
      (∀ x ∈ nonnegUnitSphere 2, 1 ≤ rayleigh A B x.ofLp) ∧
      (∃ x ∈ nonnegUnitSphere 2, rayleigh A B x.ofLp = 1) ∧
      (teicpEigenvalueSet A B).Nonempty ∧
      (∀ lam ∈ teicpEigenvalueSet A B, 4 < lam) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![1, 3; 3, 2]
  let A : CubicTensor 2 2 ℝ := ofMatrix M
  let B : CubicTensor 2 2 ℝ := identity 2 2
  have hM_symm : M.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have hA : A.IsSymmetric := (isSymmetric_ofMatrix_iff M).mpr hM_symm
  have hB : B.IsSymmetric := (isDiagonal_identity 2 2).isSymmetric
  have hB_pd : B.IsPosDef := by
    rw [isPosDef_iff]
    intro x hx
    change (diagonal (m := 2) (fun _ : Fin 2 ↦ (1 : ℝ))).homogForm x > 0
    rw [homogForm_diagonal (by decide), Fin.sum_univ_two]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hall; push Not at hall
      exact hx (funext fun i ↦ by fin_cases i <;> simp [hall.1, hall.2])
    rcases hne with h0 | h1
    · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
      have : 0 ≤ x 1 ^ 2 := sq_nonneg _
      linarith
    · have : 0 ≤ x 0 ^ 2 := sq_nonneg _
      have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
      linarith
  have hAx_formula : ∀ x : Fin 2 → ℝ, A.homogForm x = x 0 ^ 2 + 6 * x 0 * x 1 + 2 * x 1 ^ 2 := by
    intro x
    rw [← dotProduct_vecContract (by decide), vecContract_two_eq_mulVec, toMatrix_ofMatrix]
    simp [M, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  have hBx_formula : ∀ x : Fin 2 → ℝ, B.homogForm x = x 0 ^ 2 + x 1 ^ 2 := by
    intro x
    change (diagonal (m := 2) (fun _ : Fin 2 ↦ (1 : ℝ))).homogForm x = x 0 ^ 2 + x 1 ^ 2
    rw [homogForm_diagonal (by decide), Fin.sum_univ_two]
    simp
  have hAvec_formula : ∀ x : Fin 2 → ℝ,
      A.vecContract x = ![x 0 + 3 * x 1, 3 * x 0 + 2 * x 1] := by
    intro x
    rw [vecContract_two_eq_mulVec, toMatrix_ofMatrix]
    ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hBvec_formula : ∀ x : Fin 2 → ℝ, B.vecContract x = x := by
    intro x
    funext i
    change (diagonal (m := 2) (fun _ : Fin 2 ↦ (1 : ℝ))).vecContract x i = x i
    rw [vecContract_diagonal (by decide)]
    simp
  have hge1 : ∀ x ∈ nonnegUnitSphere 2, 1 ≤ rayleigh A B x.ofLp := by
    intro x hx
    obtain ⟨hnn, hnorm⟩ := mem_nonnegUnitSphere_iff.mp hx
    have hsq : x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 = 1 := by
      have h1 : ‖x‖ ^ 2 = 1 := by rw [hnorm, one_pow]
      rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h1
    rw [rayleigh_def, hAx_formula, hBx_formula, hsq, div_one]
    have h0 := hnn 0; have h1 := hnn 1
    nlinarith [sq_nonneg (x.ofLp 1)]
  have hex1 : ∃ x ∈ nonnegUnitSphere 2, rayleigh A B x.ofLp = 1 := by
    let x : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    have hx_mem : x ∈ nonnegUnitSphere 2 := by
      rw [mem_nonnegUnitSphere_iff]
      refine ⟨fun i ↦ by fin_cases i <;> norm_num [x], ?_⟩
      have hsq : ‖x‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [x]
      nlinarith [norm_nonneg x]
    refine ⟨x, hx_mem, ?_⟩
    rw [rayleigh_def, hAx_formula, hBx_formula]
    norm_num [x]
  let lam0 : ℝ := (3 + Real.sqrt 37) / 2
  have hsqrt : 6 < Real.sqrt 37 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlam0_quad : lam0 ^ 2 - 3 * lam0 - 7 = 0 := by
    dsimp [lam0]
    have hsq : Real.sqrt 37 ^ 2 = 37 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hlam0_gt2 : 2 < lam0 := by dsimp [lam0]; linarith
  let x0 : Fin 2 → ℝ := ![3, lam0 - 1]
  have hmem0 : lam0 ∈ teicpEigenvalueSet A B := by
    refine ⟨x0, fun h ↦ by simpa [x0] using congrFun h 0,
      fun i ↦ by fin_cases i <;> dsimp [x0] <;> linarith, fun i ↦ ?_, ?_⟩
    · rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hBvec_formula, hAvec_formula]
      fin_cases i
      · simp [x0]; linarith
      · simp [x0]; nlinarith [hlam0_quad]
    · rw [hBvec_formula, hAvec_formula]
      simp only [x0, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.isValue, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [hlam0_quad]
  have hgt4 : ∀ lam ∈ teicpEigenvalueSet A B, 4 < lam := by
    rintro lam ⟨x, hx⟩
    have hx0_pos : 0 < x 0 := by
      by_contra hle
      have hx0 : x 0 = 0 := le_antisymm (not_lt.mp hle) (hx.nonneg 0)
      have hx1 : x 1 ≠ 0 := fun h1 ↦ hx.ne_zero (funext fun i ↦ by fin_cases i <;> simp [hx0, h1])
      have hx1_pos : 0 < x 1 := lt_of_le_of_ne (hx.nonneg 1) hx1.symm
      have hd0 := hx.dual_nonneg 0
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hBvec_formula, hAvec_formula] at hd0
      simp only [hx0, mul_zero, zero_add, Matrix.cons_val_zero, Fin.isValue, zero_sub] at hd0
      linarith
    have hx1_pos : 0 < x 1 := by
      by_contra hle
      have hx1 : x 1 = 0 := le_antisymm (not_lt.mp hle) (hx.nonneg 1)
      have hd1 := hx.dual_nonneg 1
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hBvec_formula, hAvec_formula] at hd1
      simp [hx1] at hd1
      linarith
    have hm0 := hx.mul_eq_zero 0
    have hm1 := hx.mul_eq_zero 1
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hBvec_formula, hAvec_formula] at hm0 hm1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at hm0 hm1
    have eq0 : lam * x 0 - (x 0 + 3 * x 1) = 0 := (mul_eq_zero.mp hm0).resolve_left hx0_pos.ne'
    have eq1 : lam * x 1 - (3 * x 0 + 2 * x 1) = 0 := (mul_eq_zero.mp hm1).resolve_left hx1_pos.ne'
    have hlam_gt2 : 2 < lam := by nlinarith
    have hquad : (lam ^ 2 - 3 * lam - 7) * x 0 = 0 := by
      calc (lam ^ 2 - 3 * lam - 7) * x 0
          = (lam - 2) * (lam * x 0 - (x 0 + 3 * x 1)) +
              3 * (lam * x 1 - (3 * x 0 + 2 * x 1)) := by ring
        _ = 0 := by rw [eq0, eq1, mul_zero, mul_zero, add_zero]
    have hq0 : lam ^ 2 - 3 * lam - 7 = 0 := (mul_eq_zero.mp hquad).resolve_right hx0_pos.ne'
    nlinarith
  exact ⟨A, B, hA, hB, hB_pd, hge1, hex1, ⟨lam0, hmem0⟩, hgt4⟩

end Proposition3

/-! ### Section 4: Logarithmic Merit `(6)`–`(7)` and Hessian (`lines 229–248`) -/

section LogarithmicMerit
variable {m n : ℕ}

/-- Logarithmic merit function:
`f(x) = ln(A x^m) - ln(B x^m)`. -/
noncomputable def logMerit (A B : CubicTensor m n ℝ) (x : Fin n → ℝ) : ℝ :=
  Real.log (A.homogForm x) - Real.log (B.homogForm x)

theorem logMerit_def (A B : CubicTensor m n ℝ) (x : Fin n → ℝ) :
    logMerit A B x = Real.log (A.homogForm x) - Real.log (B.homogForm x) := rfl

@[simp, grind =] theorem logMerit_apply (A B : CubicTensor m n ℝ) (x : Fin n → ℝ) :
    logMerit A B x = Real.log (A.homogForm x) - Real.log (B.homogForm x) := rfl

/-- Exact gradient of `logMerit A B`:
`g(x) = (m / A x^m) • A x^{m-1} - (m / B x^m) • B x^{m-1}`. -/
noncomputable def logMeritGrad (A B : CubicTensor m n ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  ((m : ℝ) / A.homogForm x) • A.vecContract x -
    ((m : ℝ) / B.homogForm x) • B.vecContract x

theorem logMeritGrad_def (A B : CubicTensor m n ℝ) (x : Fin n → ℝ) :
    logMeritGrad A B x =
      ((m : ℝ) / A.homogForm x) • A.vecContract x -
        ((m : ℝ) / B.homogForm x) • B.vecContract x := rfl

@[simp, grind =] theorem logMeritGrad_apply (A B : CubicTensor m n ℝ) (x : Fin n → ℝ) (i : Fin n) :
    logMeritGrad A B x i =
      ((m : ℝ) / A.homogForm x) * A.vecContract x i -
        ((m : ℝ) / B.homogForm x) * B.vecContract x i := rfl

/-- Tangent orthogonality for the logarithmic merit gradient: `x ⬝ᵥ logMeritGrad A B x = 0`. -/
theorem logMeritGrad_dotProduct_self (hm : 0 < m) (A B : CubicTensor m n ℝ) {x : Fin n → ℝ}
    (hAx : A.homogForm x ≠ 0) (hBx : B.homogForm x ≠ 0) :
    x ⬝ᵥ logMeritGrad A B x = 0 := by
  rw [logMeritGrad_def, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_vecContract hm, dotProduct_vecContract hm]
  field_simp [hAx, hBx]
  ring

/-- Relation between `logMeritGrad` and `rayleighGrad`:
`logMeritGrad A B x = (rayleigh A B x)⁻¹ • rayleighGrad A B x` when `A x^m ≠ 0`, `B x^m ≠ 0`. -/
theorem logMeritGrad_eq_inv_rayleigh_smul_rayleighGrad (A B : CubicTensor m n ℝ) {x : Fin n → ℝ}
    (hAx : A.homogForm x ≠ 0) (hBx : B.homogForm x ≠ 0) :
    logMeritGrad A B x = (rayleigh A B x)⁻¹ • rayleighGrad A B x := by
  funext i
  simp only [logMeritGrad_apply, Pi.smul_apply, smul_eq_mul, rayleighGrad_apply, rayleigh_def]
  field_simp [hAx, hBx]

/-- Exact Fréchet derivative of `logMerit A B` at `x` when `1 ≤ m`, `A` and `B` are symmetric,
`A.homogForm x ≠ 0`, and `B.homogForm x ≠ 0`. -/
theorem IsSymmetric.hasFDerivAt_logMerit (hm : 1 ≤ m) {A B : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) {x : Fin n → ℝ}
    (hAx : A.homogForm x ≠ 0) (hBx : B.homogForm x ≠ 0) :
    HasFDerivAt (logMerit A B) (dotCLM (logMeritGrad A B x)) x := by
  have hdA : HasFDerivAt (fun y ↦ Real.log (A.homogForm y)) _ x :=
    (Real.hasDerivAt_log hAx).comp_hasFDerivAt x (hA.hasFDerivAt_homogForm hm x)
  have hdB : HasFDerivAt (fun y ↦ Real.log (B.homogForm y)) _ x :=
    (Real.hasDerivAt_log hBx).comp_hasFDerivAt x (hB.hasFDerivAt_homogForm hm x)
  refine (hdA.sub hdB).congr_fderiv ?_
  ext v
  simp only [sub_apply, smul_apply, smul_eq_mul, homogFormFDeriv_apply,
    dotCLM_apply, logMeritGrad_def, sub_dotProduct, smul_dotProduct]
  ring

/-- Exact Euclidean gradient of `y ↦ logMerit A B y.ofLp` at `x`. -/
theorem IsSymmetric.hasGradientAt_logMerit_euclidean (hm : 1 ≤ m) {A B : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) {x : EuclideanSpace ℝ (Fin n)}
    (hAx : A.homogForm x.ofLp ≠ 0) (hBx : B.homogForm x.ofLp ≠ 0) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ logMerit A B y.ofLp)
      (WithLp.toLp 2 (logMeritGrad A B x.ofLp)) x :=
  hasGradientAt_of_hasFDerivAt_dotCLM (IsSymmetric.hasFDerivAt_logMerit hm hA hB hAx hBx)

/-- Rank-1 outer product `u uᵀ`. -/
def outerSelf (u : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ u i * u j

@[simp, grind =] theorem outerSelf_apply (u : Fin n → ℝ) (i j : Fin n) :
    outerSelf u i j = u i * u j := rfl

/-- Symmetry of the rank-1 outer product `outerSelf u`. -/
theorem isSymm_outerSelf (u : Fin n → ℝ) : (outerSelf u).IsSymm := by
  ext i j; simp [Matrix.transpose_apply, mul_comm]

/-- Action of `outerSelf u` on a vector `v`: `(u ⬝ᵥ v) • u`. -/
theorem outerSelf_mulVec (u v : Fin n → ℝ) : outerSelf u *ᵥ v = (u ⬝ᵥ v) • u := by
  funext i
  simp only [Matrix.mulVec, dotProduct, outerSelf_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact Hessian matrix of `logMerit A B`. -/
noncomputable def logMeritHessian (A B : CubicTensor m n ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (((m : ℝ) * ((m : ℝ) - 1)) / A.homogForm x) • A.matContract x -
    (((m : ℝ) * ((m : ℝ) - 1)) / B.homogForm x) • B.matContract x +
    (((m : ℝ) ^ 2) / (B.homogForm x ^ 2)) • outerSelf (B.vecContract x) -
    (((m : ℝ) ^ 2) / (A.homogForm x ^ 2)) • outerSelf (A.vecContract x)

theorem logMeritHessian_def (A B : CubicTensor m n ℝ) (x : Fin n → ℝ) :
    logMeritHessian A B x =
      (((m : ℝ) * ((m : ℝ) - 1)) / A.homogForm x) • A.matContract x -
        (((m : ℝ) * ((m : ℝ) - 1)) / B.homogForm x) • B.matContract x +
        (((m : ℝ) ^ 2) / (B.homogForm x ^ 2)) • outerSelf (B.vecContract x) -
        (((m : ℝ) ^ 2) / (A.homogForm x ^ 2)) • outerSelf (A.vecContract x) := rfl

/-- Symmetry of `logMeritHessian A B x` when `A` and `B` are symmetric. -/
theorem IsSymmetric.isSymm_logMeritHessian {A B : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (x : Fin n → ℝ) :
    (logMeritHessian A B x).IsSymm := by
  rw [logMeritHessian_def]
  exact ((((hA.isSymm_matContract x).smul _).sub
    ((hB.isSymm_matContract x).smul _)).add
    ((isSymm_outerSelf _).smul _)).sub ((isSymm_outerSelf _).smul _)

/-- Exact Fréchet derivative of `logMeritGrad A B` (giving `logMeritHessian A B x`) when
`2 ≤ m`, `A` and `B` are symmetric, `A.homogForm x ≠ 0`, and `B.homogForm x ≠ 0`. -/
theorem IsSymmetric.hasFDerivAt_logMeritGrad (hm : 2 ≤ m) {A B : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) {x : Fin n → ℝ}
    (hAx : A.homogForm x ≠ 0) (hBx : B.homogForm x ≠ 0) :
    HasFDerivAt (logMeritGrad A B) (matrixCLM (logMeritHessian A B x)) x := by
  have hm1 : 1 ≤ m := by omega
  have hAx_d := hA.hasFDerivAt_homogForm hm1 x
  have hBx_d := hB.hasFDerivAt_homogForm hm1 x
  have hAu_d := hA.hasFDerivAt_vecContract hm x
  have hBw_d := hB.hasFDerivAt_vecContract hm x
  have hcA_d : HasFDerivAt (fun y ↦ (m : ℝ) * (A.homogForm y)⁻¹) _ x :=
    ((hasDerivAt_inv hAx).comp_hasFDerivAt x hAx_d).const_mul (m : ℝ)
  have hcB_d : HasFDerivAt (fun y ↦ (m : ℝ) * (B.homogForm y)⁻¹) _ x :=
    ((hasDerivAt_inv hBx).comp_hasFDerivAt x hBx_d).const_mul (m : ℝ)
  have htermA := hcA_d.smul hAu_d
  have htermB := hcB_d.smul hBw_d
  have hsub := htermA.sub htermB
  have heq : ((fun y ↦ (m : ℝ) * (A.homogForm y)⁻¹) • A.vecContract -
      (fun y ↦ (m : ℝ) * (B.homogForm y)⁻¹) • B.vecContract) = logMeritGrad A B :=
    funext fun y ↦ by simp [logMeritGrad_def, div_eq_mul_inv]
  rw [heq] at hsub
  refine hsub.congr_fderiv ?_
  ext v i
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    vecContractFDeriv_apply, homogFormFDeriv_apply, matrixCLM_apply, logMeritHessian_def,
    Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, outerSelf_mulVec, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hAx, hBx]
  ring

/-- The logarithmic merit nonlinear program in minimization form. -/
noncomputable def logMeritNLP {m n : ℕ} (A B : CubicTensor m n ℝ) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin n)) Unit (Fin n) where
  obj x := -logMerit A B x.ofLp
  eqCon _ x := ‖x‖ ^ 2 - 1
  ineqCon j x := x.ofLp j

/-- The feasible set of `logMeritNLP A B` is `nonnegUnitSphere n`. -/
theorem logMeritNLP_feasibleSet_eq {m n : ℕ} (A B : CubicTensor m n ℝ) :
    (logMeritNLP A B).feasibleSet = nonnegUnitSphere n := by
  ext x
  simp only [Optimization.NonlinearProgram.mem_feasibleSet_iff,
    Optimization.NonlinearProgram.isFeasible_iff, logMeritNLP, sub_eq_zero,
    mem_nonnegUnitSphere_iff]
  constructor
  · rintro ⟨heq, hineq⟩; exact ⟨hineq, by nlinarith [norm_nonneg x, heq ()]⟩
  · rintro ⟨hineq, hnorm⟩; exact ⟨fun _ ↦ by rw [hnorm, one_pow], hineq⟩

/-- KKT/TEiCP equivalence for `logMeritNLP A B` when `A` and `B` are symmetric and
`0 < A x^m`, `0 < B x^m` at `x ∈ nonnegUnitSphere n`. -/
theorem isKKTPoint_logMeritNLP_iff_isTEiCPSolution {m n : ℕ} (hm : 1 ≤ m)
    {A B : CubicTensor m n ℝ} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ nonnegUnitSphere n)
    (hAx : 0 < A.homogForm x.ofLp) (hBx : 0 < B.homogForm x.ofLp) :
    (∃ (μ : Unit → ℝ) (v : Fin n → ℝ), (logMeritNLP A B).IsKKTPoint x μ v) ↔
      IsTEiCPSolution A B (rayleigh A B x.ofLp) x.ofLp := by
  have hx_feas : (logMeritNLP A B).IsFeasible x := by
    rw [← Optimization.NonlinearProgram.mem_feasibleSet_iff, logMeritNLP_feasibleSet_eq]
    exact hx
  have hxne : x.ofLp ≠ 0 := fun h0 ↦
    (ne_zero_of_mem_nonnegUnitSphere hx) (PiLp.ext fun i ↦ congrFun h0 i)
  have hxnn : ∀ i, 0 ≤ x.ofLp i := (mem_nonnegUnitSphere_iff.mp hx).1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hc_pos : 0 < (m : ℝ) / A.homogForm x.ofLp := div_pos hm_pos hAx
  have hgrad_obj : ∇ (logMeritNLP A B).obj x = -WithLp.toLp 2 (logMeritGrad A B x.ofLp) :=
    (hasGradientAt_neg'
      (IsSymmetric.hasGradientAt_logMerit_euclidean hm hA hB hAx.ne' hBx.ne')).gradient
  have hgrad_eq : ∇ ((logMeritNLP A B).eqCon ()) x = (2 : ℝ) • x :=
    (hasGradientAt_norm_sq_sub_one x).gradient
  have hgrad_ineq : ∀ j : Fin n, ∇ ((logMeritNLP A B).ineqCon j) x =
      EuclideanSpace.single j (1 : ℝ) := fun j ↦
    (hasGradientAt_coord_euclidean j x).gradient
  have hscale : -(logMeritGrad A B x.ofLp) =
      ((m : ℝ) / A.homogForm x.ofLp) •
        (rayleigh A B x.ofLp • B.vecContract x.ofLp - A.vecContract x.ofLp) := by
    funext i
    simp only [Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, logMeritGrad_apply,
      rayleigh_def]
    field_simp [hAx.ne', hBx.ne']
    ring
  constructor
  · rintro ⟨μ, v, hkkt⟩
    have hstat := (((logMeritNLP A B).isKKTPoint_iff_gradient x μ v).mp hkkt).2.2.2
    rw [hgrad_obj, Fintype.sum_unique, hgrad_eq] at hstat
    simp_rw [hgrad_ineq] at hstat
    have hsum_v : (∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ)) = WithLp.toLp 2 v := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [hsum_v] at hstat
    have hinner_x : inner ℝ x (-WithLp.toLp 2 (logMeritGrad A B x.ofLp) -
        μ () • (2 : ℝ) • x - WithLp.toLp 2 v) = 0 := by rw [hstat, inner_zero_right]
    have hx_orth : inner ℝ x (WithLp.toLp 2 (logMeritGrad A B x.ofLp)) = 0 := by
      rw [PiLp.inner_apply]
      simpa [dotProduct, RCLike.inner_apply, RCLike.conj_to_real, mul_comm] using
        logMeritGrad_dotProduct_self hm A B hAx.ne' hBx.ne'
    have hx_v : inner ℝ x (WithLp.toLp 2 v) = 0 := by
      rw [PiLp.inner_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp only [RCLike.inner_apply, RCLike.conj_to_real]
      simpa [logMeritNLP, mul_comm] using hkkt.compl_slackness j
    have hx_norm : inner ℝ x x = 1 := by
      rw [real_inner_self_eq_norm_sq, (mem_nonnegUnitSphere_iff.mp hx).2, one_pow]
    rw [inner_sub_right, inner_sub_right, inner_neg_right, hx_orth, neg_zero, zero_sub,
      real_inner_smul_right, real_inner_smul_right, hx_norm, mul_one, hx_v, sub_zero] at hinner_x
    have hμ : μ () = 0 := by linarith
    have hv_eq : v = -logMeritGrad A B x.ofLp := by
      rw [hμ, zero_smul, sub_zero, sub_eq_zero] at hstat
      funext j
      simpa using (congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp j) hstat).symm
    have hdual_nn : ∀ i, 0 ≤
        (rayleigh A B x.ofLp • B.vecContract x.ofLp - A.vecContract x.ofLp) i := by
      intro i
      have hvi : 0 ≤ v i := hkkt.2.1 i
      rw [hv_eq, hscale, Pi.smul_apply, smul_eq_mul] at hvi
      exact nonneg_of_mul_nonneg_right hvi hc_pos
    have hdot : x.ofLp ⬝ᵥ
        (rayleigh A B x.ofLp • B.vecContract x.ofLp - A.vecContract x.ofLp) = 0 := by
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_vecContract hm,
        dotProduct_vecContract hm, rayleigh_def]
      field_simp [hBx.ne']
      ring
    exact ⟨hxne, hxnn, hdual_nn, hdot⟩
  · intro hsol
    let μ : Unit → ℝ := fun _ ↦ 0
    let v : Fin n → ℝ := -logMeritGrad A B x.ofLp
    refine ⟨μ, v, ?_⟩
    rw [(logMeritNLP A B).isKKTPoint_iff_gradient]
    refine ⟨hx_feas, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
    · dsimp only [v]
      rw [hscale, Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg hc_pos.le (hsol.dual_nonneg j)
    · dsimp only [v, logMeritNLP]
      rw [hscale, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_comm _ (x.ofLp j)]
      have hm0 := hsol.mul_eq_zero j
      rw [hm0, mul_zero]
    · rw [hgrad_obj, Fintype.sum_unique]
      simp_rw [hgrad_ineq]
      have hsum_v : (∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ)) = WithLp.toLp 2 v := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      rw [hsum_v]
      simp [μ, v]

end LogarithmicMerit

/-! ### Section 5: Non-Vacuity Witness Connecting KKT, Rayleigh Gradient, and TEiCP -/

section Witness

/-- Concrete non-vacuity witness on `CubicTensor 4 2 ℝ` (`A` symmetric non-diagonal,
`B = cpzIdentityTensor 4 2` positive definite, `x = !₂[1, 0] ∈ nonnegUnitSphere 2`):
`x` is a KKT point of `rayleighNLP A B` with `rayleigh A B x.ofLp = 3` and
`rayleighGrad A B x.ofLp = ![0, -4]`. -/
theorem exists_rayleighNLP_kkt_witness_fin2 :
    ∃ (A B : CubicTensor 4 2 ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      A.IsSymmetric ∧ B.IsSymmetric ∧ B.IsPosDef ∧
      x ∈ nonnegUnitSphere 2 ∧
      rayleigh A B x.ofLp = 3 ∧
      (∃ μ v, (rayleighNLP A B).IsKKTPoint x μ v) ∧
      IsTEiCPSolution A B (rayleigh A B x.ofLp) x.ofLp := by
  let A : CubicTensor 4 2 ℝ :=
    fun idx ↦ if countModeIdx idx 0 = 4 then 3 else if countModeIdx idx 0 = 3 then -1 else 0
  let B : CubicTensor 4 2 ℝ := cpzIdentityTensor 4 2
  let x : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hA : A.IsSymmetric := fun π idx ↦ by simp [A]
  have hB : B.IsSymmetric := isSymmetric_cpzIdentityTensor 4 2
  have hB_pd : B.IsPosDef := isPosDef_cpzIdentityTensor (by decide) (by decide)
  have hx_mem : x ∈ nonnegUnitSphere 2 := by
    rw [mem_nonnegUnitSphere_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [x], ?_⟩
    have hsq : ‖x‖ ^ 2 = 1 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [x]
    nlinarith [norm_nonneg x]
  have hx0_ne : x.ofLp ≠ 0 := fun h0 ↦
    (ne_zero_of_mem_nonnegUnitSphere hx_mem) (PiLp.ext fun i ↦ congrFun h0 i)
  have hBx_pos : 0 < B.homogForm x.ofLp := hB_pd x.ofLp hx0_ne
  have hBx_eq : B.homogForm x.ofLp = 1 := by
    rw [homogForm_cpzIdentityTensor (by decide)]
    simp [x, dotProduct, Fin.sum_univ_two]
  have hBvec : B.vecContract x.ofLp = x.ofLp := by
    rw [vecContract_cpzIdentityTensor (by decide) (by decide)]
    simp [x, dotProduct, Fin.sum_univ_two]
  have hAvec : A.vecContract x.ofLp = ![3, -1] := by
    funext i
    rw [vecContract_apply_of_pos (by decide)]
    let idx0 : Fin 4 → Fin 2 := fun k ↦ if k = 0 then i else 0
    rw [Finset.sum_eq_single idx0]
    · have hprod : ∏ k ∈ Finset.univ.erase (0 : Fin 4), x.ofLp (idx0 k) = 1 :=
        Finset.prod_eq_one fun k hk ↦ by
          have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
          simp [idx0, hk0, x]
      simp only [Fin.zero_eta, idx0, ↓reduceIte, hprod, mul_one]
      fin_cases i
      · simp [A]
      · have hcnt : countModeIdx (fun k : Fin 4 ↦ if k = 0 then (1 : Fin 2) else 0) 0 = 3 := by
          rw [countModeIdx_def]; simp [Fin.sum_univ_four]
        simp [A, hcnt]
    · intro idx _ hne
      by_cases hi0 : idx 0 = i
      · have hk : ∃ k : Fin 4, k ≠ 0 ∧ idx k = 1 := by
          by_contra hall; push Not at hall; apply hne; funext k
          by_cases hk0 : k = 0
          · subst hk0; simp [idx0, hi0]
          · have h1 : idx k ≠ 1 := fun h ↦ hall k hk0 h
            have h0 : idx k = 0 := by omega
            simp [idx0, hk0, h0]
        obtain ⟨k, hk0, hk1⟩ := hk
        have hprod0 : ∏ l ∈ Finset.univ.erase (0 : Fin 4), x.ofLp (idx l) = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hk0, Finset.mem_univ k⟩) (by simp [hk1, x])
        simp [hi0, hprod0]
      · simp [hi0]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hAx_eq : A.homogForm x.ofLp = 3 := by
    rw [← dotProduct_vecContract (by decide), hAvec]
    simp [x, dotProduct, Fin.sum_univ_two]
  have hray : rayleigh A B x.ofLp = 3 := by rw [rayleigh_def, hAx_eq, hBx_eq, div_one]
  have hsol : IsTEiCPSolution A B (rayleigh A B x.ofLp) x.ofLp := by
    rw [hray]
    refine ⟨hx0_ne, (mem_nonnegUnitSphere_iff.mp hx_mem).1, fun i ↦ ?_, ?_⟩
    · rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hBvec, hAvec]
      fin_cases i <;> norm_num [x]
    · rw [hBvec, hAvec]
      simp [x, dotProduct, Fin.sum_univ_two]
  have hkkt : ∃ μ v, (rayleighNLP A B).IsKKTPoint x μ v :=
    (isKKTPoint_rayleighNLP_iff_isTEiCPSolution (by decide) hA hB hx_mem hBx_pos).mpr hsol
  exact ⟨A, B, x, hA, hB, hB_pd, hx_mem, hray, hkkt, hsol⟩

end Witness

end Papers.arxiv_1601_01738
