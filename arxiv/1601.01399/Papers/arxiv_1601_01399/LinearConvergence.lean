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

public import Papers.arxiv_1601_01399.GlobalConvergence
public import PaperLib.Analysis.Matrix.HermitianInverse

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lagrangian KKT Characterization, Second-Order Sufficient Condition, and Linear Convergence

Formalization of the remainder of Section 3 (Lagrangian formulation, KKT multiplier vanishing,
Euler Hessian null-vector identity, Second-Order Sufficient Condition Eq. (17), tangent-space
reduced negative Hessian eigenvalue bounds, Taylor remainder estimates, and Theorem 3 Q-linear
convergence rate of Algorithm 3) of Gaohang Yu, Zefeng Yu, Yi Xu, and Yisheng Song,
*"An adaptive gradient method for computing generalized tensor eigenpairs"*, `arXiv:1601.01399v1`
(`Gradient_methods.tex`, lines 339–410).

## Main declarations

* Lagrangian & KKT characterization: `sphereConstraint`, `sphereConstraint_def`,
  `sphereConstraint_apply`, `rayleighLagrangian`, `rayleighLagrangian_def`,
  `rayleighLagrangian_apply`, `hasFDerivAt_rayleighLagrangian`, `kkt_multiplier_eq_zero`,
  `rayleighHessian_mulVec_self`, `rayleighHessian_mulVec_self_of_rayleighGrad_eq_zero`.
* Second-order sufficient condition and tangent-space reduction: `SecondOrderSufficientCond`,
  `secondOrderSufficientCond_def`, `secondOrderSufficientCond_iff`, `IsTangentBasis`,
  `isTangentBasis_def`, `isTangentBasis_iff`, `exists_isTangentBasis`, `reducedNegHessian`,
  `reducedNegHessian_def`, `reducedNegHessian_apply`, `isSymm_reducedNegHessian`,
  `isHermitian_reducedNegHessian`, `posDef_reducedNegHessian`,
  `minEigenvalue_reducedNegHessian_pos`, `minEigenvalue_mul_dotProduct_le_neg_hessian`,
  `minEigenvalue_mul_neg_hessian_le_l2Norm_mulVec_sq`.
* Tangent projection and Taylor remainder estimates: `tangentProj`, `tangentProj_def`,
  `tangentProj_apply`, `dotProduct_self_tangentProj_eq_zero`,
  `dotProduct_sub_self_of_mem_l2UnitSphere`, `sub_eq_tangentProj_sub_smul`,
  `l2Norm_tangentProj_sq_eq`, `rayleighHessian_mulVec_sub_eq_tangentProj`,
  `dotProduct_sub_rayleighHessian_sub_eq_tangentProj`,
  `exists_local_taylor_bounds_rayleighQuot_and_rayleighGrad`.
* Theorem 3 Q-linear convergence rate: `linear_convergence_ag`.

## Source correspondence

* `Gradient_methods.tex` (`arXiv:1601.01399v1`, Section 3):
  - Reformulated spherical problem Eq. (16) and Lagrangian KKT characterization (lines 339–345):
    `sphereConstraint`, `rayleighLagrangian`, `hasFDerivAt_rayleighLagrangian`,
    `kkt_multiplier_eq_zero`, `rayleighHessian_mulVec_self`,
    `rayleighHessian_mulVec_self_of_rayleighGrad_eq_zero`.
  - Second-Order Sufficient Condition Eq. (17) (lines 346–349):
    `SecondOrderSufficientCond`.
  - Tangent basis reduction and smallest-eigenvalue lower bounds Eq. (19) (lines 385–398):
    `IsTangentBasis`, `exists_isTangentBasis`, `reducedNegHessian`, `isSymm_reducedNegHessian`,
    `isHermitian_reducedNegHessian`, `posDef_reducedNegHessian`,
    `minEigenvalue_reducedNegHessian_pos`, `minEigenvalue_mul_dotProduct_le_neg_hessian`,
    `minEigenvalue_mul_neg_hessian_le_l2Norm_mulVec_sq`.
  - Tangent projection and Taylor remainder bounds (lines 359–384): `tangentProj`,
    `dotProduct_self_tangentProj_eq_zero`, `dotProduct_sub_self_of_mem_l2UnitSphere`,
    `sub_eq_tangentProj_sub_smul`, `l2Norm_tangentProj_sq_eq`,
    `exists_local_taylor_bounds_rayleighQuot_and_rayleighGrad`.
  - Theorem 3 and Eq. (18) (lines 352–409): `linear_convergence_ag`.

## Formalization notes

* `Gradient_methods.tex` (`arXiv:1601.01399v1`, Section 3):
  - Line 344 omits the factor of `2` from `\nabla c(x) = 2x` and `\nabla^2 c(x) = 2 I_n` when
    writing `\nabla_x L(x,\mu) = \nabla f(x) - \mu x` and
    `\nabla_x^2 L(x,\mu) = \nabla^2 f(x) - \mu I_n`; the corrected expressions are
    `\nabla f(x) - 2 \mu x` and `\nabla^2 f(x) - 2 \mu I_n` (while `\mu^* = 0` at KKT points
    remains unchanged).
  - Lines 350–354 and 385 state that Theorem 2 yields convergence `x_k → x^*` and analyze the
    quotient `(f(x^*) - f(x_{k+1})) / (f(x^*) - f(x_k))` via an `(n - 1)`-dimensional tangent
    basis. `linear_convergence_ag` states the required convergence `hconv : Tendsto x atTop
    (nhds x_star)`, eventual non-termination `hne : ∀ᶠ k in atTop, x k ≠ x_star`, and ambient
    dimension `hn : 2 ≤ n` hypotheses explicitly.
  - Lines 360–363 write `v_k = x_k - x^* - ((x_k - x^*)^T \nabla c(x^*)) \nabla c(x^*)` with
    `\nabla c(x^*) = 2 x^*` (giving a coefficient of `4` instead of `1`) and assert
    `v_k \in \mathbb{S}^{n-1}`; the orthogonal projection onto `(x^*)^\perp` for
    `x^* \in \mathbb{S}^{n-1}` is `v_k = (x_k - x^*) - ((x_k - x^*)^T x^*) x^*`, which satisfies
    `\|v_k\|^2 = \|x_k - x^*\|^2 - \frac{1}{4}\|x_k - x^*\|^4`
    (so `v_k / \|v_k\| \in \mathbb{S}^{n-1}` for `v_k \ne 0`).
  - Lines 357 (Eq. (18)) and 397–406 (Eq. (19)) write `\lim_{k \to \infty}` instead of
    `\limsup_{k \to \infty}` / `\liminf_{k \to \infty}` for the quotient ratios and conclude
    `\le 1 - 2 c \lambda_{n-1} \le 1` in line 406, where strict inequality
    `1 - 2 c \lambda_{n-1} < 1` holds from `c > 0` and `\lambda_{n-1} > 0`.
-/

public section

open scoped Matrix
open CubicTensor Filter MeasureTheory

namespace Papers.arxiv_1601_01399

/-! ### Private analytic and linear-algebra helpers -/

private lemma lc_dot_self_eq_sum_sq {n : ℕ} (x : Fin n → ℝ) :
    x ⬝ᵥ x = ∑ i : Fin n, x i ^ 2 := by
  simp [dotProduct, sq]

private lemma lc_hasFDerivAt_dot_self {n : ℕ} (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ ↦ y ⬝ᵥ y) (dotCLM ((2 : ℝ) • x)) x := by
  have hterm : ∀ i : Fin n, HasFDerivAt (fun y : Fin n → ℝ ↦ y i ^ 2)
      ((2 * x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) x := by
    intro i
    have hp : HasFDerivAt (fun y : Fin n → ℝ ↦ y i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt
    rw [show (fun y : Fin n → ℝ ↦ y i ^ 2) = fun y ↦ y i * y i from funext fun y ↦ sq (y i)]
    refine (hp.mul hp).congr_fderiv ?_
    ext w
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  have hsum : HasFDerivAt (fun y : Fin n → ℝ ↦ ∑ i : Fin n, y i ^ 2) _ x :=
    HasFDerivAt.fun_sum fun i _ ↦ hterm i
  rw [show (fun y : Fin n → ℝ ↦ ∑ i : Fin n, y i ^ 2) = fun y ↦ y ⬝ᵥ y from
    funext fun y ↦ (lc_dot_self_eq_sum_sq y).symm] at hsum
  refine hsum.congr_fderiv ?_
  ext v
  simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply,
    dotCLM_apply, Pi.smul_apply, dotProduct, smul_eq_mul]

private lemma lc_continuousOn_finset_sum {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} {t : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma lc_contDiff_finset_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ ⊤ (f i)) :
    ContDiff ℝ ⊤ (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma lc_dotProduct_mulVec_smul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (c : ℝ) (v : Fin n → ℝ) :
    (c • v) ⬝ᵥ (M *ᵥ (c • v)) = c ^ 2 * (v ⬝ᵥ (M *ᵥ v)) := by
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

private lemma lc_exists_lipschitz_rayleighHessian_near {m n : ℕ}
    (A B : CubicTensor m n ℝ) (hBpos : B.IsPosDef)
    {x_star : Fin n → ℝ} (hx_star : x_star ∈ l2UnitSphere n) :
    ∃ r₀ L_H : ℝ, 0 < r₀ ∧ 0 < L_H ∧
      (∀ y : Fin n → ℝ, l2Norm (y - x_star) ≤ r₀ → B.homogForm y ≠ 0) ∧
      (∀ y : Fin n → ℝ, l2Norm (y - x_star) ≤ r₀ → ∀ w : Fin n → ℝ,
        l2Norm ((rayleighHessian A B y - rayleighHessian A B x_star) *ᵥ w) ≤
          L_H * l2Norm (y - x_star) * l2Norm w) := by
  have hx_B : B.homogForm x_star ≠ 0 :=
    (hBpos x_star (ne_zero_of_mem_l2UnitSphere hx_star)).ne'
  let openU : Set (EuclideanSpace ℝ (Fin n)) := {z | B.homogForm z.ofLp ≠ 0}
  have hopenU : IsOpen openU :=
    isOpen_ne.preimage ((continuous_homogForm B).comp
      (EuclideanSpace.equiv (Fin n) ℝ).continuous)
  have hx_memU : WithLp.toLp 2 x_star ∈ openU := hx_B
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (hopenU.mem_nhds hx_memU)
  let H_entry : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i j z ↦ rayleighHessian A B z.ofLp i j
  have hcont_entry : ∀ i j, ContDiffOn ℝ ⊤ (H_entry i j) openU := by
    intro i j
    let eIn : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ) :=
      (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap
    have hcoord : ∀ k : Fin n, ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp k) :=
      fun k ↦ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).comp eIn).contDiff
    have hA_hom : ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin n) ↦ A.homogForm z.ofLp) :=
      (contDiff_homogForm A).comp eIn.contDiff
    have hB_hom : ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin n) ↦ B.homogForm z.ofLp) :=
      (contDiff_homogForm B).comp eIn.contDiff
    have hA_vec : ∀ k, ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin n) ↦ A.vecContract z.ofLp k) :=
      fun k ↦ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).contDiff).comp
        ((contDiff_vecContract A).comp eIn.contDiff)
    have hB_vec : ∀ k, ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin n) ↦ B.vecContract z.ofLp k) :=
      fun k ↦ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).contDiff).comp
        ((contDiff_vecContract B).comp eIn.contDiff)
    have hmat_cd : ∀ (T : CubicTensor m n ℝ),
        ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin n) ↦ T.matContract z.ofLp i j) := by
      intro T
      by_cases hm2 : 2 ≤ m
      · have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ T.matContract z.ofLp i j) =
            fun z ↦ ∑ idx : Fin m → Fin n,
              if idx ⟨0, Nat.zero_lt_two.trans_le hm2⟩ = i ∧ idx ⟨1, hm2⟩ = j then
                T idx * ∏ k ∈ (Finset.univ.erase ⟨0, Nat.zero_lt_two.trans_le hm2⟩).erase ⟨1, hm2⟩,
                  z.ofLp (idx k)
              else 0 := by
          funext z
          exact matContract_apply_of_two_le hm2 T z.ofLp i j
        rw [heq]
        refine ContDiff.sum fun idx _ ↦ ?_
        split_ifs
        · exact contDiff_const.mul (lc_contDiff_finset_prod _ fun k _ ↦ hcoord (idx k))
        · exact contDiff_const
      · have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ T.matContract z.ofLp i j) = fun _ ↦ 0 := by
          funext z
          simp [matContract_apply, hm2]
        rw [heq]
        exact contDiff_const
    have hfun : H_entry i j = fun z ↦
        (((m : ℝ) * ((m : ℝ) - 1)) / B.homogForm z.ofLp) * A.matContract z.ofLp i j -
          ((((m : ℝ) * ((m : ℝ) - 1)) * A.homogForm z.ofLp / B.homogForm z.ofLp ^ 2) *
              B.matContract z.ofLp i j +
            (((m : ℝ) ^ 2) / B.homogForm z.ofLp ^ 2) *
              (A.vecContract z.ofLp i * B.vecContract z.ofLp j +
                B.vecContract z.ofLp i * A.vecContract z.ofLp j)) +
          (((m : ℝ) ^ 2 * A.homogForm z.ofLp) / B.homogForm z.ofLp ^ 3) *
            (B.vecContract z.ofLp i * B.vecContract z.ofLp j +
              B.vecContract z.ofLp i * B.vecContract z.ofLp j) :=
      funext fun z ↦ rayleighHessian_apply A B z.ofLp i j
    rw [hfun]
    have ht1 :=
      ((contDiff_const (c := (m : ℝ) * ((m : ℝ) - 1))).contDiffOn.div hB_hom.contDiffOn
        fun _ (hz : _ ∈ openU) ↦ hz).mul (hmat_cd A).contDiffOn
    have ht2 := (((contDiff_const (c := (m : ℝ) * ((m : ℝ) - 1))).mul hA_hom).contDiffOn.div
      (hB_hom.pow 2).contDiffOn fun _ (hz : _ ∈ openU) ↦ pow_ne_zero 2 hz).mul
      (hmat_cd B).contDiffOn
    have ht3 :=
      ((contDiff_const (c := (m : ℝ) ^ 2)).contDiffOn.div (hB_hom.pow 2).contDiffOn
        fun _ (hz : _ ∈ openU) ↦ pow_ne_zero 2 hz).mul
        (((hA_vec i).mul (hB_vec j)).add ((hB_vec i).mul (hA_vec j))).contDiffOn
    have ht4 := (((contDiff_const (c := (m : ℝ) ^ 2)).mul hA_hom).contDiffOn.div
      (hB_hom.pow 3).contDiffOn fun _ (hz : _ ∈ openU) ↦ pow_ne_zero 3 hz).mul
      (((hB_vec i).mul (hB_vec j)).add ((hB_vec i).mul (hB_vec j))).contDiffOn
    exact (ht1.sub (ht2.add ht3)).add ht4
  have hcomp : IsCompact (Metric.closedBall (WithLp.toLp 2 x_star) r₀) :=
    isCompact_closedBall _ _
  have hex_lip : ∀ p : Fin n × Fin n, ∃ K : NNReal,
      LipschitzOnWith K (H_entry p.1 p.2) (Metric.closedBall (WithLp.toLp 2 x_star) r₀) := by
    intro p
    have hloc : LocallyLipschitzOn (Metric.closedBall (WithLp.toLp 2 x_star) r₀)
        (H_entry p.1 p.2) := by
      intro z hz
      have hcdAt : ContDiffAt ℝ 1 (H_entry p.1 p.2) z :=
        ((hcont_entry p.1 p.2).contDiffAt (hopenU.mem_nhds (hr₀_sub hz))).of_le (by simp)
      obtain ⟨K, t, ht, hlip⟩ := hcdAt.exists_lipschitzOnWith
      exact ⟨K, t, nhdsWithin_le_nhds ht, hlip⟩
    exact hloc.exists_lipschitzOnWith_of_compact hcomp
  choose K hK using hex_lip
  let Kmax : ℝ := ∑ p : Fin n × Fin n, (K p : ℝ)
  have hKmax_nonneg : 0 ≤ Kmax := Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _
  have hball_of_le : ∀ y : Fin n → ℝ, l2Norm (y - x_star) ≤ r₀ →
      WithLp.toLp 2 y ∈ Metric.closedBall (WithLp.toLp 2 x_star) r₀ := fun y hy ↦ by
    rwa [Metric.mem_closedBall, dist_eq_norm, ← WithLp.toLp_sub, ← l2Norm_def]
  refine ⟨r₀, Real.sqrt n * Kmax + 1, hr₀_pos, by positivity,
    fun y hy ↦ hr₀_sub (hball_of_le y hy), fun y hy w ↦ ?_⟩
  have hdist_yx : dist (WithLp.toLp 2 y) (WithLp.toLp 2 x_star) = l2Norm (y - x_star) := by
    rw [dist_eq_norm, ← WithLp.toLp_sub, l2Norm_def]
  have hnorm_le : ‖(rayleighHessian A B y - rayleighHessian A B x_star) *ᵥ w‖ ≤
      Kmax * l2Norm (y - x_star) * l2Norm w := by
    rw [pi_norm_le_iff_of_nonneg
      (mul_nonneg (mul_nonneg hKmax_nonneg (l2Norm_nonneg _)) (l2Norm_nonneg _))]
    intro i
    simp only [Matrix.mulVec, Matrix.sub_apply, dotProduct, Real.norm_eq_abs]
    calc |∑ j : Fin n, (rayleighHessian A B y i j - rayleighHessian A B x_star i j) * w j|
        ≤ ∑ j : Fin n, |(rayleighHessian A B y i j - rayleighHessian A B x_star i j) * w j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, |rayleighHessian A B y i j - rayleighHessian A B x_star i j| * |w j| := by
          simp_rw [abs_mul]
      _ ≤ ∑ j : Fin n, ((K (i, j) : ℝ) * l2Norm (y - x_star)) * l2Norm w := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hlip_ij : |rayleighHessian A B y i j - rayleighHessian A B x_star i j| ≤
              (K (i, j) : ℝ) * l2Norm (y - x_star) := by
            have hd := (hK (i, j)).dist_le_mul (WithLp.toLp 2 y) (hball_of_le y hy)
              (WithLp.toLp 2 x_star) (Metric.mem_closedBall_self hr₀_pos.le)
            simpa only [Real.dist_eq, H_entry, hdist_yx] using hd
          exact mul_le_mul hlip_ij (coord_abs_le_l2Norm w j) (abs_nonneg _)
            (mul_nonneg (NNReal.coe_nonneg _) (l2Norm_nonneg _))
      _ = (∑ j : Fin n, (K (i, j) : ℝ)) * l2Norm (y - x_star) * l2Norm w := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
      _ ≤ Kmax * l2Norm (y - x_star) * l2Norm w := by
          have hsum_le : ∑ j : Fin n, (K (i, j) : ℝ) ≤ Kmax := by
            dsimp [Kmax]; rw [Fintype.sum_prod_type]
            exact Finset.single_le_sum (f := fun a : Fin n ↦ ∑ b : Fin n, (K (a, b) : ℝ))
              (fun a _ ↦ Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _) (Finset.mem_univ i)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hsum_le (l2Norm_nonneg _)) (l2Norm_nonneg _)
  have hnn : 0 ≤ l2Norm (y - x_star) * l2Norm w :=
    mul_nonneg (l2Norm_nonneg _) (l2Norm_nonneg _)
  calc l2Norm ((rayleighHessian A B y - rayleighHessian A B x_star) *ᵥ w)
      ≤ Real.sqrt n * ‖(rayleighHessian A B y - rayleighHessian A B x_star) *ᵥ w‖ :=
        l2Norm_le_sqrt_card_mul_norm _
    _ ≤ Real.sqrt n * (Kmax * l2Norm (y - x_star) * l2Norm w) :=
        mul_le_mul_of_nonneg_left hnorm_le (Real.sqrt_nonneg _)
    _ ≤ (Real.sqrt n * Kmax + 1) * l2Norm (y - x_star) * l2Norm w := by nlinarith

/-! ### Section 1: Lagrangian, KKT multiplier, and Euler Hessian identity -/

section LagrangianAndKKT

/-- Spherical equality constraint `c(x) = x ⬝ᵥ x - 1` (Eq. (16), line 341). -/
@[expose] def sphereConstraint {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  x ⬝ᵥ x - 1

theorem sphereConstraint_def {n : ℕ} (x : Fin n → ℝ) :
    sphereConstraint x = x ⬝ᵥ x - 1 := rfl

@[simp, grind =] theorem sphereConstraint_apply {n : ℕ} (x : Fin n → ℝ) :
    sphereConstraint x = x ⬝ᵥ x - 1 := rfl

/-- Lagrangian function `L(x, μ) = f(x) - μ (x ⬝ᵥ x - 1)` for the spherical Rayleigh quotient
maximization problem (line 343). -/
@[expose] noncomputable def rayleighLagrangian {m n : ℕ} (A B : CubicTensor m n ℝ)
    (x : Fin n → ℝ) (μ : ℝ) : ℝ :=
  rayleighQuot A B x - μ * sphereConstraint x

theorem rayleighLagrangian_def {m n : ℕ} (A B : CubicTensor m n ℝ)
    (x : Fin n → ℝ) (μ : ℝ) :
    rayleighLagrangian A B x μ = rayleighQuot A B x - μ * sphereConstraint x := rfl

@[simp, grind =] theorem rayleighLagrangian_apply {m n : ℕ} (A B : CubicTensor m n ℝ)
    (x : Fin n → ℝ) (μ : ℝ) :
    rayleighLagrangian A B x μ = rayleighQuot A B x - μ * sphereConstraint x := rfl

/-- Fréchet derivative of `y ↦ rayleighLagrangian A B y μ` at `x`:
`∇_x L(x, μ) = rayleighGrad A B x - (2 * μ) • x`. -/
theorem hasFDerivAt_rayleighLagrangian {m n : ℕ} (hm : 1 ≤ m) {A B : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) {x : Fin n → ℝ} (hx : B.homogForm x ≠ 0)
    (μ : ℝ) :
    HasFDerivAt (fun y ↦ rayleighLagrangian A B y μ)
      (dotCLM (rayleighGrad A B x - (2 * μ) • x)) x := by
  have hf := hasFDerivAt_rayleighQuot hm hA hB hx
  have hc : HasFDerivAt sphereConstraint (dotCLM ((2 : ℝ) • x)) x := by
    rw [show sphereConstraint = fun y : Fin n → ℝ ↦ y ⬝ᵥ y - 1 from
      funext sphereConstraint_def]
    simpa using (lc_hasFDerivAt_dot_self x).sub_const (1 : ℝ)
  refine (hf.sub (hc.const_mul μ)).congr_fderiv ?_
  ext v
  simp only [_root_.sub_apply, _root_.smul_apply, dotCLM_apply, sub_dotProduct, smul_dotProduct,
    smul_eq_mul]
  ring

/-- At any KKT point `(x, μ)` on `l2UnitSphere n` (`∇_x L(x, μ) = 0`), the Lagrange multiplier
vanishes (`μ = 0`) and `rayleighGrad A B x = 0` (line 345). -/
theorem kkt_multiplier_eq_zero {m n : ℕ} (hm : 0 < m) (A B : CubicTensor m n ℝ)
    {x : Fin n → ℝ} (hx : x ∈ l2UnitSphere n) {μ : ℝ}
    (hkkt : rayleighGrad A B x - (2 * μ) • x = 0) :
    μ = 0 ∧ rayleighGrad A B x = 0 := by
  have hg_eq : rayleighGrad A B x = (2 * μ) • x := sub_eq_zero.mp hkkt
  have hdot : x ⬝ᵥ rayleighGrad A B x = 0 := dotProduct_self_rayleighGrad hm A B x
  rw [hg_eq, dotProduct_smul, mem_l2UnitSphere_iff.mp hx, smul_eq_mul, mul_one] at hdot
  have hμ : μ = 0 := by linarith
  refine ⟨hμ, ?_⟩
  rw [hg_eq, hμ, mul_zero, zero_smul]

/-- Euler homogeneity identity for the Rayleigh quotient Hessian:
`rayleighHessian A B x *ᵥ x = -rayleighGrad A B x` whenever `1 ≤ m` and `B.homogForm x ≠ 0`. -/
theorem rayleighHessian_mulVec_self {m n : ℕ} (hm : 1 ≤ m) (A B : CubicTensor m n ℝ)
    {x : Fin n → ℝ} (hx : B.homogForm x ≠ 0) :
    rayleighHessian A B x *ᵥ x = -rayleighGrad A B x := by
  have hm0 : 0 < m := by omega
  have hA_dot : A.vecContract x ⬝ᵥ x = A.homogForm x := by
    rw [dotProduct_comm]
    exact dotProduct_vecContract hm0 A x
  have hB_dot : B.vecContract x ⬝ᵥ x = B.homogForm x := by
    rw [dotProduct_comm]
    exact dotProduct_vecContract hm0 B x
  have hA_mat : ((m : ℝ) * ((m : ℝ) - 1)) • (A.matContract x *ᵥ x) =
      ((m : ℝ) * ((m : ℝ) - 1)) • A.vecContract x := by
    by_cases hm2 : 2 ≤ m
    · rw [mulVec_matContract hm2]
    · have hm1 : m = 1 := by omega
      subst hm1
      simp
  have hB_mat : ((m : ℝ) * ((m : ℝ) - 1)) • (B.matContract x *ᵥ x) =
      ((m : ℝ) * ((m : ℝ) - 1)) • B.vecContract x := by
    by_cases hm2 : 2 ≤ m
    · rw [mulVec_matContract hm2]
    · have hm1 : m = 1 := by omega
      subst hm1
      simp
  funext i
  have hAi := congrFun hA_mat i
  have hBi := congrFun hB_mat i
  simp only [Pi.smul_apply, smul_eq_mul] at hAi hBi
  rw [rayleighHessian_def, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    mulVec_symmOuterProd, mulVec_symmOuterProd, hA_dot, hB_dot]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, rayleighGrad_apply,
    rayleighQuot_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, hAi]
  conv_lhs =>
    rw [show (m : ℝ) * ((m : ℝ) - 1) * A.homogForm x / B.homogForm x ^ 2 *
        (B.matContract x *ᵥ x) i =
      (A.homogForm x / B.homogForm x ^ 2) *
        ((m : ℝ) * ((m : ℝ) - 1) * (B.matContract x *ᵥ x) i) by ring, hBi]
  field_simp [hx]
  ring

/-- At any stationary point `rayleighGrad A B x = 0` (`1 ≤ m`, `B.homogForm x ≠ 0`), `x` lies in
the kernel of `rayleighHessian A B x`. -/
theorem rayleighHessian_mulVec_self_of_rayleighGrad_eq_zero {m n : ℕ} (hm : 1 ≤ m)
    (A B : CubicTensor m n ℝ) {x : Fin n → ℝ} (hx : B.homogForm x ≠ 0)
    (hg : rayleighGrad A B x = 0) :
    rayleighHessian A B x *ᵥ x = 0 := by
  rw [rayleighHessian_mulVec_self hm A B hx, hg, neg_zero]

end LagrangianAndKKT

/-! ### Section 2: Second-order sufficient condition and tangent-space reduction -/

section SecondOrderCondition

/-- Second-order sufficient condition (Eq. (17), lines 346–348) for `x_star` to
be a strict spherical maximizer of `rayleighQuot A B`: `x_star ∈ l2UnitSphere n`,
`rayleighGrad A B x_star = 0`, and `v ⬝ᵥ (rayleighHessian A B x_star *ᵥ v) < 0` for all unit
tangent vectors `v ∈ l2UnitSphere n` with `x_star ⬝ᵥ v = 0`. -/
@[expose] def SecondOrderSufficientCond {m n : ℕ} (A B : CubicTensor m n ℝ) (x_star : Fin n → ℝ) :
    Prop :=
  x_star ∈ l2UnitSphere n ∧
    rayleighGrad A B x_star = 0 ∧
    ∀ v ∈ l2UnitSphere n, x_star ⬝ᵥ v = 0 → v ⬝ᵥ (rayleighHessian A B x_star *ᵥ v) < 0

theorem secondOrderSufficientCond_def {m n : ℕ} (A B : CubicTensor m n ℝ) (x_star : Fin n → ℝ) :
    SecondOrderSufficientCond A B x_star =
      (x_star ∈ l2UnitSphere n ∧
        rayleighGrad A B x_star = 0 ∧
        ∀ v ∈ l2UnitSphere n, x_star ⬝ᵥ v = 0 → v ⬝ᵥ (rayleighHessian A B x_star *ᵥ v) < 0) := rfl

@[simp, grind =] theorem secondOrderSufficientCond_iff {m n : ℕ} (A B : CubicTensor m n ℝ)
    (x_star : Fin n → ℝ) :
    SecondOrderSufficientCond A B x_star ↔
      x_star ∈ l2UnitSphere n ∧
        rayleighGrad A B x_star = 0 ∧
        ∀ v ∈ l2UnitSphere n, x_star ⬝ᵥ v = 0 → v ⬝ᵥ (rayleighHessian A B x_star *ᵥ v) < 0 :=
  Iff.rfl

private lemma lc_dotProduct_mulVec_quad_neg_of_soc {m n : ℕ}
    {A B : CubicTensor m n ℝ} {x_star : Fin n → ℝ}
    (hsoc : SecondOrderSufficientCond A B x_star)
    {v : Fin n → ℝ} (horth : x_star ⬝ᵥ v = 0) (hv : v ≠ 0) :
    v ⬝ᵥ (rayleighHessian A B x_star *ᵥ v) < 0 := by
  rcases hsoc with ⟨_, _, hneg⟩
  have hnorm_pos : 0 < l2Norm v := l2Norm_pos_iff.mpr hv
  let u : Fin n → ℝ := (l2Norm v)⁻¹ • v
  have hu_sph : u ∈ l2UnitSphere n := l2Norm_inv_smul_mem_l2UnitSphere hv
  have hu_orth : x_star ⬝ᵥ u = 0 := by
    simp only [u, dotProduct_smul, smul_eq_mul, horth, mul_zero]
  have hu_neg : u ⬝ᵥ (rayleighHessian A B x_star *ᵥ u) < 0 := hneg u hu_sph hu_orth
  have hv_eq : v = l2Norm v • u := by
    simp only [u, smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
  rw [hv_eq, lc_dotProduct_mulVec_smul]
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos hnorm_pos) hu_neg

/-- An orthonormal basis matrix `U : Matrix (Fin n) (Fin (n - 1)) ℝ` for the tangent hyperplane
`{v | x_star ⬝ᵥ v = 0}` at `x_star` (line 385). -/
@[expose] def IsTangentBasis {n : ℕ} (x_star : Fin n → ℝ) (U : Matrix (Fin n) (Fin (n - 1)) ℝ) :
    Prop :=
  Uᵀ * U = 1 ∧ ∀ j : Fin (n - 1), x_star ⬝ᵥ (fun i ↦ U i j) = 0

theorem isTangentBasis_def {n : ℕ} (x_star : Fin n → ℝ) (U : Matrix (Fin n) (Fin (n - 1)) ℝ) :
    IsTangentBasis x_star U =
      (Uᵀ * U = 1 ∧ ∀ j : Fin (n - 1), x_star ⬝ᵥ (fun i ↦ U i j) = 0) := rfl

@[simp, grind =] theorem isTangentBasis_iff {n : ℕ} (x_star : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin (n - 1)) ℝ) :
    IsTangentBasis x_star U ↔
      Uᵀ * U = 1 ∧ ∀ j : Fin (n - 1), x_star ⬝ᵥ (fun i ↦ U i j) = 0 := Iff.rfl

/-- Every unit vector `x_star ∈ l2UnitSphere n` admits an orthonormal tangent basis matrix
`U : Matrix (Fin n) (Fin (n - 1)) ℝ`. -/
theorem exists_isTangentBasis {n : ℕ} {x_star : Fin n → ℝ} (hx : x_star ∈ l2UnitSphere n) :
    ∃ U : Matrix (Fin n) (Fin (n - 1)) ℝ, IsTangentBasis x_star U := by
  by_cases hn : n = 0
  · subst hn
    exact absurd (Subsingleton.elim x_star 0) (ne_zero_of_mem_l2UnitSphere hx)
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    let idx0 : Fin n := ⟨0, hn_pos⟩
    let v0 : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x_star
    have hv0_norm : ‖v0‖ = 1 := by
      simpa [v0, l2Norm_def] using mem_l2UnitSphere_iff_l2Norm.mp hx
    let v : Fin n → EuclideanSpace ℝ (Fin n) := fun _ ↦ v0
    have horth : Orthonormal ℝ (({idx0} : Set (Fin n)).domRestrict v) := by
      rw [orthonormal_iff_ite]
      intro a b
      have ha : a.1 = idx0 := a.2
      have hb : b.1 = idx0 := b.2
      have hab : a = b := Subtype.ext (ha.trans hb.symm)
      subst hab
      simp [v, hv0_norm]
    obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
      ((finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).trans (Fintype.card_fin n).symm) horth
    let U : Matrix (Fin n) (Fin (n - 1)) ℝ :=
      Matrix.of fun i (j : Fin (n - 1)) ↦ (b ⟨j.1 + 1, by omega⟩).ofLp i
    refine ⟨U, ?_, ?_⟩
    · ext j₁ j₂
      simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply, Matrix.one_apply]
      have hinner : inner ℝ (b ⟨j₁.1 + 1, by omega⟩) (b ⟨j₂.1 + 1, by omega⟩) =
          ∑ i : Fin n, (b ⟨j₁.1 + 1, by omega⟩).ofLp i * (b ⟨j₂.1 + 1, by omega⟩).ofLp i := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
        rfl
      rw [← hinner, orthonormal_iff_ite.mp b.orthonormal]
      by_cases hj : j₁ = j₂
      · subst hj; simp
      · have hne : (⟨j₁.1 + 1, by omega⟩ : Fin n) ≠ ⟨j₂.1 + 1, by omega⟩ := by
          intro h; apply hj; ext; exact Nat.succ.inj (Fin.mk.inj h)
        simp [hj, hne]
    · intro j
      have hb0 : b idx0 = v0 := hb idx0 (Set.mem_singleton idx0)
      have hinner : inner ℝ (b idx0) (b ⟨j.1 + 1, by omega⟩) =
          x_star ⬝ᵥ (fun i ↦ U i j) := by
        rw [hb0, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
        rfl
      rw [← hinner, orthonormal_iff_ite.mp b.orthonormal]
      have hne : idx0 ≠ (⟨j.1 + 1, by omega⟩ : Fin n) := by
        intro h; have := Fin.mk.inj h; omega
      simp [hne]

/-- The reduced negative Hessian `-Uᵀ H(x_*) U` on the `(n - 1)`-dimensional tangent space
(line 385). -/
@[expose] noncomputable def reducedNegHessian {m n : ℕ} (A B : CubicTensor m n ℝ)
    (x_star : Fin n → ℝ) (U : Matrix (Fin n) (Fin (n - 1)) ℝ) :
    Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
  -(Uᵀ * rayleighHessian A B x_star * U)

theorem reducedNegHessian_def {m n : ℕ} (A B : CubicTensor m n ℝ)
    (x_star : Fin n → ℝ) (U : Matrix (Fin n) (Fin (n - 1)) ℝ) :
    reducedNegHessian A B x_star U = -(Uᵀ * rayleighHessian A B x_star * U) := rfl

@[simp, grind =] theorem reducedNegHessian_apply {m n : ℕ} (A B : CubicTensor m n ℝ)
    (x_star : Fin n → ℝ) (U : Matrix (Fin n) (Fin (n - 1)) ℝ) (i j : Fin (n - 1)) :
    reducedNegHessian A B x_star U i j = -(Uᵀ * rayleighHessian A B x_star * U) i j := rfl

/-- Symmetry of `reducedNegHessian A B x_star U` when `A` and `B` are symmetric. -/
theorem isSymm_reducedNegHessian {m n : ℕ} {A B : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (x_star : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin (n - 1)) ℝ) :
    (reducedNegHessian A B x_star U).IsSymm := by
  rw [reducedNegHessian_def, Matrix.IsSymm, Matrix.transpose_neg, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, (isSymm_rayleighHessian hA hB x_star).eq,
    Matrix.mul_assoc]

/-- Hermitianness of `reducedNegHessian A B x_star U` when `A` and `B` are symmetric. -/
theorem isHermitian_reducedNegHessian {m n : ℕ} {A B : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (x_star : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin (n - 1)) ℝ) :
    (reducedNegHessian A B x_star U).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_reducedNegHessian hA hB x_star U)

private lemma lc_dotProduct_mulVec_reducedNegHessian {m n : ℕ}
    (A B : CubicTensor m n ℝ) (x_star : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin (n - 1)) ℝ) (w : Fin (n - 1) → ℝ) :
    w ⬝ᵥ (reducedNegHessian A B x_star U *ᵥ w) =
      -((U *ᵥ w) ⬝ᵥ (rayleighHessian A B x_star *ᵥ (U *ᵥ w))) := by
  rw [reducedNegHessian_def, Matrix.neg_mulVec, dotProduct_neg, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

private lemma lc_dotProduct_self_mulVec_tangentBasis {n : ℕ} {x_star : Fin n → ℝ}
    {U : Matrix (Fin n) (Fin (n - 1)) ℝ} (hU : IsTangentBasis x_star U)
    (w : Fin (n - 1) → ℝ) :
    x_star ⬝ᵥ (U *ᵥ w) = 0 := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  have hj : ∑ i : Fin n, x_star i * U i j = 0 := hU.2 j
  rw [hj, zero_mul]

private lemma lc_mulVec_dotProduct_self_tangentBasis {n : ℕ} {x_star : Fin n → ℝ}
    {U : Matrix (Fin n) (Fin (n - 1)) ℝ} (hU : IsTangentBasis x_star U)
    (w : Fin (n - 1) → ℝ) :
    (U *ᵥ w) ⬝ᵥ (U *ᵥ w) = w ⬝ᵥ w := by
  have h1 : (U *ᵥ w) ᵥ* U = Uᵀ *ᵥ (U *ᵥ w) := by
    ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  rw [Matrix.dotProduct_mulVec, h1, Matrix.mulVec_mulVec, hU.1, Matrix.one_mulVec]

private lemma lc_tangentBasis_reconstruct {n : ℕ} {x_star : Fin n → ℝ}
    (hx_star : x_star ∈ l2UnitSphere n) {U : Matrix (Fin n) (Fin (n - 1)) ℝ}
    (hU : IsTangentBasis x_star U) {v : Fin n → ℝ} (horth : x_star ⬝ᵥ v = 0) :
    U *ᵥ (Uᵀ *ᵥ v) = v := by
  by_cases hn : n = 0
  · subst hn
    exact Subsingleton.elim _ _
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    let idx0 : Fin n := ⟨0, hn_pos⟩
    let _ : Nonempty (Fin n) := ⟨idx0⟩
    let f : Fin n → EuclideanSpace ℝ (Fin n) := fun k ↦
      if hk : k.1 = 0 then WithLp.toLp 2 x_star
      else WithLp.toLp 2 (fun i ↦ U i ⟨k.1 - 1, by omega⟩)
    have hf_orth : Orthonormal ℝ f := by
      rw [orthonormal_iff_ite]
      intro k₁ k₂
      by_cases hk1 : k₁.1 = 0 <;> by_cases hk2 : k₂.1 = 0
      · have hk12 : k₁ = k₂ := Fin.ext (hk1.trans hk2.symm)
        subst hk12
        simp only [f, hk1, ↓reduceDIte, ↓reduceIte, real_inner_self_eq_norm_sq]
        have h1 : ‖WithLp.toLp 2 x_star‖ = 1 := by
          simpa [l2Norm_def] using mem_l2UnitSphere_iff_l2Norm.mp hx_star
        rw [h1, one_pow]
      · have hk12 : k₁ ≠ k₂ := fun h ↦ hk2 (h ▸ hk1)
        simp only [f, hk1, hk2, ↓reduceDIte, hk12, ↓reduceIte,
          EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
        exact hU.2 ⟨k₂.1 - 1, by omega⟩
      · have hk12 : k₁ ≠ k₂ := fun h ↦ hk1 (h ▸ hk2)
        simp only [f, hk1, hk2, ↓reduceDIte, hk12, ↓reduceIte,
          EuclideanSpace.inner_toLp_toLp, star_trivial]
        exact hU.2 ⟨k₁.1 - 1, by omega⟩
      · simp only [f, hk1, hk2, ↓reduceDIte, EuclideanSpace.inner_toLp_toLp, star_trivial]
        have hdot : (fun i ↦ U i ⟨k₂.1 - 1, by omega⟩) ⬝ᵥ (fun i ↦ U i ⟨k₁.1 - 1, by omega⟩) =
            (Uᵀ * U) ⟨k₁.1 - 1, by omega⟩ ⟨k₂.1 - 1, by omega⟩ := by
          simp [Matrix.mul_apply, dotProduct, mul_comm]
        rw [hdot, hU.1, Matrix.one_apply]
        by_cases hk12 : k₁ = k₂
        · subst hk12; simp
        · have hj12 : (⟨k₁.1 - 1, by omega⟩ : Fin (n - 1)) ≠ ⟨k₂.1 - 1, by omega⟩ := by
            intro h; apply hk12; ext
            have := Fin.mk.inj h
            omega
          simp [hk12, hj12]
    let b0 := basisOfOrthonormalOfCardEqFinrank hf_orth
      ((Fintype.card_fin n).trans (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)
    let b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
      b0.toOrthonormalBasis (by rwa [coe_basisOfOrthonormalOfCardEqFinrank])
    have hb_eq : ∀ k : Fin n, b k = f k := fun k ↦ by
      rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
    have hsum := b.sum_repr (WithLp.toLp 2 v)
    funext i
    have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp i) hsum
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      OrthonormalBasis.repr_apply_apply] at hcoord
    simp_rw [hb_eq] at hcoord
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx0)] at hcoord
    have h0_term : inner ℝ (f idx0) (WithLp.toLp 2 v) * (f idx0).ofLp i = 0 := by
      have h0 : idx0.1 = 0 := rfl
      simp only [f, h0, ↓reduceDIte, EuclideanSpace.inner_toLp_toLp, star_trivial,
        dotProduct_comm, horth, zero_mul]
    rw [h0_term, zero_add] at hcoord
    rw [← hcoord]
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct]
    refine Finset.sum_bij (fun (j : Fin (n - 1)) _ ↦ (⟨j.1 + 1, by omega⟩ : Fin n))
      (fun j _ ↦ Finset.mem_erase.mpr
        ⟨by intro h; have := Fin.mk.inj h; simp at this, Finset.mem_univ _⟩)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (Nat.succ.inj (Fin.mk.inj h)))
      (fun k hk ↦
        have hklt : k.1 < n := k.2
        have hk0 : k.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
        ⟨⟨k.1 - 1, by omega⟩, Finset.mem_univ _, by
          ext; dsimp; exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk0)⟩)
      (fun j _ ↦ ?_)
    have hj_ne : (⟨j.1 + 1, by omega⟩ : Fin n).1 ≠ 0 := Nat.succ_ne_zero j.1
    simp only [f, hj_ne, ↓reduceDIte, Nat.add_sub_cancel,
      EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ by ring

private lemma lc_dotProduct_transpose_mulVec_le {n : ℕ} {x_star : Fin n → ℝ}
    {U : Matrix (Fin n) (Fin (n - 1)) ℝ} (hU : IsTangentBasis x_star U)
    (z : Fin n → ℝ) :
    (Uᵀ *ᵥ z) ⬝ᵥ (Uᵀ *ᵥ z) ≤ z ⬝ᵥ z := by
  let p : Fin n → ℝ := U *ᵥ (Uᵀ *ᵥ z)
  have hp_orth : (z - p) ⬝ᵥ p = 0 := by
    rw [sub_dotProduct]
    have h1 : z ⬝ᵥ p = (Uᵀ *ᵥ z) ⬝ᵥ (Uᵀ *ᵥ z) := by
      dsimp [p]
      rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose (A := Uᵀ) (x := z),
        Matrix.transpose_transpose]
    have h2 : p ⬝ᵥ p = (Uᵀ *ᵥ z) ⬝ᵥ (Uᵀ *ᵥ z) :=
      lc_mulVec_dotProduct_self_tangentBasis hU (Uᵀ *ᵥ z)
    linarith
  have hnonneg : 0 ≤ (z - p) ⬝ᵥ (z - p) := by
    rw [← l2Norm_sq]
    exact sq_nonneg _
  have hpyth : z ⬝ᵥ z = (z - p) ⬝ᵥ (z - p) + p ⬝ᵥ p := by
    have hsub : (z - p) ⬝ᵥ (z - p) = z ⬝ᵥ z - 2 * ((z - p) ⬝ᵥ p) - p ⬝ᵥ p := by
      simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm p z]
      ring
    linarith
  have hp_eq : p ⬝ᵥ p = (Uᵀ *ᵥ z) ⬝ᵥ (Uᵀ *ᵥ z) :=
    lc_mulVec_dotProduct_self_tangentBasis hU (Uᵀ *ᵥ z)
  linarith

/-- Positive definiteness of `reducedNegHessian A B x_star U` under `SecondOrderSufficientCond`
and `IsTangentBasis`. -/
theorem posDef_reducedNegHessian {m n : ℕ} {A B : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) {x_star : Fin n → ℝ}
    (hsoc : SecondOrderSufficientCond A B x_star)
    {U : Matrix (Fin n) (Fin (n - 1)) ℝ} (hU : IsTangentBasis x_star U) :
    (reducedNegHessian A B x_star U).PosDef := by
  rw [Matrix.PosDef]
  refine ⟨isHermitian_reducedNegHessian hA hB x_star U, fun w hw ↦ ?_⟩
  simp only [star_trivial]
  let w' : Fin (n - 1) → ℝ := w
  have hsum_eq :
      (w.sum fun i xi ↦ w.sum fun j xj ↦ xi * reducedNegHessian A B x_star U i j * xj) =
        w' ⬝ᵥ (reducedNegHessian A B x_star U *ᵥ w') := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun j _ ↦ by dsimp [w']; ring
  rw [hsum_eq, lc_dotProduct_mulVec_reducedNegHessian]
  have hw' : w' ≠ 0 := fun h ↦ hw (DFunLike.coe_injective h)
  have hUw_ne : U *ᵥ w' ≠ 0 := by
    intro h0
    apply hw'
    have h1 := congrArg (Uᵀ *ᵥ ·) h0
    rw [Matrix.mulVec_mulVec, hU.1, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact h1
  exact neg_pos.mpr
    (lc_dotProduct_mulVec_quad_neg_of_soc hsoc
      (lc_dotProduct_self_mulVec_tangentBasis hU w') hUw_ne)

/-- Strict positivity of the smallest eigenvalue `lam_min` of `reducedNegHessian A B x_star U`
when `2 ≤ n`. -/
theorem minEigenvalue_reducedNegHessian_pos {m n : ℕ} (hn : 2 ≤ n)
    {A B : CubicTensor m n ℝ} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    {x_star : Fin n → ℝ} (hsoc : SecondOrderSufficientCond A B x_star)
    {U : Matrix (Fin n) (Fin (n - 1)) ℝ} (hU : IsTangentBasis x_star U) :
    0 < @Matrix.IsHermitian.minEigenvalue ℝ (Fin (n - 1)) _ _ _ ⟨⟨0, by omega⟩⟩ _
      (isHermitian_reducedNegHessian hA hB x_star U) := by
  let _ : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  exact (posDef_reducedNegHessian hA hB hsoc hU).minEigenvalue_pos

/-- Coercivity lower bound `lam_min * (v ⬝ᵥ v) ≤ -(v ⬝ᵥ (rayleighHessian A B x_star *ᵥ v))`
for every tangent vector `v` (`x_star ⬝ᵥ v = 0`). -/
theorem minEigenvalue_mul_dotProduct_le_neg_hessian {m n : ℕ} (hn : 2 ≤ n)
    {A B : CubicTensor m n ℝ} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    {x_star : Fin n → ℝ} (hx_star : x_star ∈ l2UnitSphere n)
    {U : Matrix (Fin n) (Fin (n - 1)) ℝ} (hU : IsTangentBasis x_star U)
    {v : Fin n → ℝ} (horth : x_star ⬝ᵥ v = 0) :
    let lam_min := @Matrix.IsHermitian.minEigenvalue ℝ (Fin (n - 1)) _ _ _ ⟨⟨0, by omega⟩⟩ _
      (isHermitian_reducedNegHessian hA hB x_star U)
    lam_min * (v ⬝ᵥ v) ≤ -(v ⬝ᵥ (rayleighHessian A B x_star *ᵥ v)) := by
  let _ : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  intro lam_min
  let w : Fin (n - 1) → ℝ := Uᵀ *ᵥ v
  have hv_eq : U *ᵥ w = v := lc_tangentBasis_reconstruct hx_star hU horth
  have hw_dot : w ⬝ᵥ w = v ⬝ᵥ v := by
    rw [← hv_eq]
    exact (lc_mulVec_dotProduct_self_tangentBasis hU w).symm
  have hquad : -(v ⬝ᵥ (rayleighHessian A B x_star *ᵥ v)) =
      w ⬝ᵥ (reducedNegHessian A B x_star U *ᵥ w) := by
    rw [← hv_eq, lc_dotProduct_mulVec_reducedNegHessian]
  rw [hquad, ← hw_dot]
  exact (isHermitian_reducedNegHessian hA hB x_star U).minEigenvalue_mul_dotProduct_le w

/-- Tangent-space Rayleigh ratio bound (lines 388–394):
`lam_min * (-(v ⬝ᵥ (rayleighHessian A B x_star *ᵥ v))) ≤
l2Norm (rayleighHessian A B x_star *ᵥ v) ^ 2`
for every tangent vector `v` (`x_star ⬝ᵥ v = 0`). -/
theorem minEigenvalue_mul_neg_hessian_le_l2Norm_mulVec_sq {m n : ℕ} (hn : 2 ≤ n)
    {A B : CubicTensor m n ℝ} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    {x_star : Fin n → ℝ} (hsoc : SecondOrderSufficientCond A B x_star)
    {U : Matrix (Fin n) (Fin (n - 1)) ℝ} (hU : IsTangentBasis x_star U)
    {v : Fin n → ℝ} (horth : x_star ⬝ᵥ v = 0) :
    let lam_min := @Matrix.IsHermitian.minEigenvalue ℝ (Fin (n - 1)) _ _ _ ⟨⟨0, by omega⟩⟩ _
      (isHermitian_reducedNegHessian hA hB x_star U)
    lam_min * (-(v ⬝ᵥ (rayleighHessian A B x_star *ᵥ v))) ≤
      l2Norm (rayleighHessian A B x_star *ᵥ v) ^ 2 := by
  let _ : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  intro lam_min
  let w : Fin (n - 1) → ℝ := Uᵀ *ᵥ v
  have hv_eq : U *ᵥ w = v := lc_tangentBasis_reconstruct hsoc.1 hU horth
  have hw_dot : w ⬝ᵥ w = v ⬝ᵥ v := by
    rw [← hv_eq]
    exact (lc_mulVec_dotProduct_self_tangentBasis hU w).symm
  let M := reducedNegHessian A B x_star U
  have hM_quad : -(v ⬝ᵥ (rayleighHessian A B x_star *ᵥ v)) = w ⬝ᵥ (M *ᵥ w) := by
    rw [← hv_eq, lc_dotProduct_mulVec_reducedNegHessian]
  have hlam_pos : 0 < lam_min := minEigenvalue_reducedNegHessian_pos hn hA hB hsoc hU
  have hlam_w : lam_min * (w ⬝ᵥ w) ≤ w ⬝ᵥ (M *ᵥ w) :=
    (isHermitian_reducedNegHessian hA hB x_star U).minEigenvalue_mul_dotProduct_le w
  have hquad_nonneg : 0 ≤ w ⬝ᵥ (M *ᵥ w) :=
    le_trans (mul_nonneg hlam_pos.le (by rw [← l2Norm_sq]; exact sq_nonneg _)) hlam_w
  let z : Fin n → ℝ := rayleighHessian A B x_star *ᵥ v
  let y : Fin (n - 1) → ℝ := Uᵀ *ᵥ z
  have hy_eq : y = -(M *ᵥ w) := by
    dsimp [y, z, M]
    rw [← hv_eq, reducedNegHessian_def, Matrix.neg_mulVec, neg_neg, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hy_dot_le : y ⬝ᵥ y ≤ z ⬝ᵥ z := lc_dotProduct_transpose_mulVec_le hU z
  have hcs_sq : (w ⬝ᵥ (M *ᵥ w)) ^ 2 ≤ (y ⬝ᵥ y) * (w ⬝ᵥ w) := by
    have hdot_eq : w ⬝ᵥ (M *ᵥ w) = (-y) ⬝ᵥ w := by
      rw [hy_eq, neg_neg, dotProduct_comm]
    have habs : |(-y) ⬝ᵥ w| ≤ l2Norm (-y) * l2Norm w := abs_dotProduct_le_l2Norm_mul _ _
    rw [l2Norm_neg] at habs
    have hsq : (|(-y) ⬝ᵥ w|) ^ 2 ≤ (l2Norm y * l2Norm w) ^ 2 :=
      (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (l2Norm_nonneg y) (l2Norm_nonneg w))).mpr habs
    rw [sq_abs, ← hdot_eq, mul_pow, l2Norm_sq, l2Norm_sq] at hsq
    exact hsq
  by_cases hw0 : w = 0
  · have h0 : -(v ⬝ᵥ (rayleighHessian A B x_star *ᵥ v)) = 0 := by rw [hM_quad, hw0]; simp
    rw [h0, mul_zero]
    exact sq_nonneg _
  · have hw_pos : 0 < w ⬝ᵥ w := by
      rw [← l2Norm_sq]
      exact sq_pos_of_pos (l2Norm_pos_iff.mpr hw0)
    have hmul_le : lam_min * (w ⬝ᵥ (M *ᵥ w)) * (w ⬝ᵥ w) ≤ (z ⬝ᵥ z) * (w ⬝ᵥ w) := by
      calc lam_min * (w ⬝ᵥ (M *ᵥ w)) * (w ⬝ᵥ w)
          = (w ⬝ᵥ (M *ᵥ w)) * (lam_min * (w ⬝ᵥ w)) := by ring
        _ ≤ (w ⬝ᵥ (M *ᵥ w)) * (w ⬝ᵥ (M *ᵥ w)) :=
            mul_le_mul_of_nonneg_left hlam_w hquad_nonneg
        _ = (w ⬝ᵥ (M *ᵥ w)) ^ 2 := by ring
        _ ≤ (y ⬝ᵥ y) * (w ⬝ᵥ w) := hcs_sq
        _ ≤ (z ⬝ᵥ z) * (w ⬝ᵥ w) := mul_le_mul_of_nonneg_right hy_dot_le hw_pos.le
    rw [hM_quad, l2Norm_sq]
    exact le_of_mul_le_mul_right hmul_le hw_pos

end SecondOrderCondition

/-! ### Section 3: Tangent projection and Taylor remainder estimates -/

section TangentAndTaylor

/-- Orthogonal projection `v = (x - x_*) - ((x - x_*) ⬝ᵥ x_*) • x_*` of `x - x_*` onto the
tangent hyperplane `{v | x_* ⬝ᵥ v = 0}` at `x_* ∈ l2UnitSphere n` (line 360). -/
@[expose] def tangentProj {n : ℕ} (x_star x : Fin n → ℝ) : Fin n → ℝ :=
  (x - x_star) - (((x - x_star) ⬝ᵥ x_star) • x_star)

theorem tangentProj_def {n : ℕ} (x_star x : Fin n → ℝ) :
    tangentProj x_star x = (x - x_star) - (((x - x_star) ⬝ᵥ x_star) • x_star) := rfl

@[simp, grind =] theorem tangentProj_apply {n : ℕ} (x_star x : Fin n → ℝ) (i : Fin n) :
    tangentProj x_star x i = (x i - x_star i) - ((x - x_star) ⬝ᵥ x_star) * x_star i := rfl

/-- `tangentProj x_star x` is orthogonal to `x_star` whenever `x_star ∈ l2UnitSphere n`. -/
theorem dotProduct_self_tangentProj_eq_zero {n : ℕ} {x_star : Fin n → ℝ}
    (hx_star : x_star ∈ l2UnitSphere n) (x : Fin n → ℝ) :
    x_star ⬝ᵥ tangentProj x_star x = 0 := by
  rw [tangentProj_def, dotProduct_sub, dotProduct_smul, mem_l2UnitSphere_iff.mp hx_star,
    smul_eq_mul, mul_one, dotProduct_comm x_star (x - x_star), sub_self]

/-- On `l2UnitSphere n`, `(x - x_*) ⬝ᵥ x_* = -(1 / 2) * l2Norm (x - x_*) ^ 2` (line 361). -/
theorem dotProduct_sub_self_of_mem_l2UnitSphere {n : ℕ} {x_star x : Fin n → ℝ}
    (hx_star : x_star ∈ l2UnitSphere n) (hx : x ∈ l2UnitSphere n) :
    (x - x_star) ⬝ᵥ x_star = -(1 / 2 : ℝ) * l2Norm (x - x_star) ^ 2 := by
  have hsq : l2Norm (x - x_star) ^ 2 = -2 * ((x - x_star) ⬝ᵥ x_star) := by
    rw [l2Norm_sq, sub_dotProduct, dotProduct_sub, dotProduct_sub, sub_dotProduct,
      mem_l2UnitSphere_iff.mp hx, mem_l2UnitSphere_iff.mp hx_star,
      dotProduct_comm x_star x]
    ring
  linarith

/-- Normal-tangent decomposition
`x - x_* = tangentProj x_* x - (1 / 2 * l2Norm (x - x_*) ^ 2) • x_*`
for `x, x_* ∈ l2UnitSphere n` (line 363). -/
theorem sub_eq_tangentProj_sub_smul {n : ℕ} {x_star x : Fin n → ℝ}
    (hx_star : x_star ∈ l2UnitSphere n) (hx : x ∈ l2UnitSphere n) :
    x - x_star = tangentProj x_star x - ((1 / 2 : ℝ) * l2Norm (x - x_star) ^ 2) • x_star := by
  rw [tangentProj_def, dotProduct_sub_self_of_mem_l2UnitSphere hx_star hx]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Pythagorean norm identity `l2Norm (tangentProj x_* x) ^ 2 = l2Norm (x - x_*) ^ 2 -
(1 / 4) * l2Norm (x - x_*) ^ 4` for `x, x_* ∈ l2UnitSphere n`. -/
theorem l2Norm_tangentProj_sq_eq {n : ℕ} {x_star x : Fin n → ℝ}
    (hx_star : x_star ∈ l2UnitSphere n) (hx : x ∈ l2UnitSphere n) :
    l2Norm (tangentProj x_star x) ^ 2 =
      l2Norm (x - x_star) ^ 2 - (1 / 4 : ℝ) * l2Norm (x - x_star) ^ 4 := by
  have horth : tangentProj x_star x ⬝ᵥ x_star = 0 := by
    rw [dotProduct_comm]
    exact dotProduct_self_tangentProj_eq_zero hx_star x
  have hdecomp := sub_eq_tangentProj_sub_smul hx_star hx
  have hsq := congrArg (fun z ↦ l2Norm z ^ 2) hdecomp
  conv_rhs at hsq =>
    rw [l2Norm_sub_sq, l2Norm_smul, mem_l2UnitSphere_iff_l2Norm.mp hx_star, mul_one,
      dotProduct_smul, smul_eq_mul, horth, mul_zero, mul_zero, sub_zero, sq_abs]
  linarith [show (((1 / 2 : ℝ) * l2Norm (x - x_star) ^ 2) ^ 2) =
    (1 / 4 : ℝ) * l2Norm (x - x_star) ^ 4 by ring]

/-- At a stationary point `rayleighGrad A B x_* = 0` on `l2UnitSphere n`
(`1 ≤ m`, `B.homogForm x_* ≠ 0`),
`rayleighHessian A B x_* *ᵥ (x - x_*) = rayleighHessian A B x_* *ᵥ tangentProj x_* x`. -/
theorem rayleighHessian_mulVec_sub_eq_tangentProj {m n : ℕ} (hm : 1 ≤ m)
    {A B : CubicTensor m n ℝ} {x_star x : Fin n → ℝ}
    (hx_star : x_star ∈ l2UnitSphere n) (hx : x ∈ l2UnitSphere n)
    (hB : B.homogForm x_star ≠ 0) (hg : rayleighGrad A B x_star = 0) :
    rayleighHessian A B x_star *ᵥ (x - x_star) =
      rayleighHessian A B x_star *ᵥ tangentProj x_star x := by
  rw [sub_eq_tangentProj_sub_smul hx_star hx, Matrix.mulVec_sub, Matrix.mulVec_smul,
    rayleighHessian_mulVec_self_of_rayleighGrad_eq_zero hm A B hB hg, smul_zero, sub_zero]

/-- At a stationary point `rayleighGrad A B x_* = 0` on `l2UnitSphere n` (`1 ≤ m`, symmetric `A, B`,
`B.homogForm x_* ≠ 0`), `(x - x_*) ⬝ᵥ (H(x_*) *ᵥ (x - x_*)) = tangentProj x_* x ⬝ᵥ
(H(x_*) *ᵥ tangentProj x_* x)`. -/
theorem dotProduct_sub_rayleighHessian_sub_eq_tangentProj {m n : ℕ} (hm : 1 ≤ m)
    {A B : CubicTensor m n ℝ} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    {x_star x : Fin n → ℝ} (hx_star : x_star ∈ l2UnitSphere n) (hx : x ∈ l2UnitSphere n)
    (hBne : B.homogForm x_star ≠ 0) (hg : rayleighGrad A B x_star = 0) :
    (x - x_star) ⬝ᵥ (rayleighHessian A B x_star *ᵥ (x - x_star)) =
      tangentProj x_star x ⬝ᵥ (rayleighHessian A B x_star *ᵥ tangentProj x_star x) := by
  rw [rayleighHessian_mulVec_sub_eq_tangentProj hm hx_star hx hBne hg,
    Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, ← Matrix.mulVec_transpose,
    (isSymm_rayleighHessian hA hB x_star).eq,
    rayleighHessian_mulVec_sub_eq_tangentProj hm hx_star hx hBne hg]

/-- Local first-order gradient remainder and second-order Rayleigh quotient remainder bounds around
a stationary point `x_* ∈ l2UnitSphere n` (`rayleighGrad A B x_* = 0`). -/
theorem exists_local_taylor_bounds_rayleighQuot_and_rayleighGrad {m n : ℕ} (hm : 1 ≤ m)
    {A B : CubicTensor m n ℝ} (hA : A.IsSymmetric) (hB : B.IsSymmetric) (hBpos : B.IsPosDef)
    {x_star : Fin n → ℝ} (hx_star : x_star ∈ l2UnitSphere n)
    (hg : rayleighGrad A B x_star = 0) :
    ∃ r₀ C_g : ℝ, 0 < r₀ ∧ 0 < C_g ∧
      ∀ x : Fin n → ℝ, l2Norm (x - x_star) ≤ r₀ →
        l2Norm (rayleighGrad A B x - rayleighHessian A B x_star *ᵥ (x - x_star)) ≤
          C_g * l2Norm (x - x_star) ^ 2 ∧
        |rayleighQuot A B x - rayleighQuot A B x_star -
            (1 / 2 : ℝ) * ((x - x_star) ⬝ᵥ (rayleighHessian A B x_star *ᵥ (x - x_star)))| ≤
          C_g * l2Norm (x - x_star) ^ 3 := by
  obtain ⟨r₀, L_H, hr₀_pos, hLH_pos, hB_ball, hH_lip⟩ :=
    lc_exists_lipschitz_rayleighHessian_near A B hBpos hx_star
  let C_g : ℝ := Real.sqrt n * L_H + 1
  have hCg_pos : 0 < C_g := by positivity
  have hseg_ball : ∀ x : Fin n → ℝ, l2Norm (x - x_star) ≤ r₀ →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, l2Norm ((x_star + t • (x - x_star)) - x_star) ≤ r₀ := by
    intro x hx t ht
    rw [add_sub_cancel_left, l2Norm_smul, abs_of_nonneg ht.1]
    calc t * l2Norm (x - x_star) ≤ 1 * l2Norm (x - x_star) :=
          mul_le_mul_of_nonneg_right ht.2 (l2Norm_nonneg _)
      _ = l2Norm (x - x_star) := one_mul _
      _ ≤ r₀ := hx
  have hseg_deriv : ∀ (d : Fin n → ℝ) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ x_star + s • d) d t := fun d t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ x_star + s • d) (0 + (1 : ℝ) • d) t :=
      (hasDerivAt_const t x_star).add ((hasDerivAt_id t).smul_const d)
    simpa only [zero_add, one_smul] using h1
  have hgrad_rem : ∀ x : Fin n → ℝ, l2Norm (x - x_star) ≤ r₀ →
      l2Norm (rayleighGrad A B x - rayleighHessian A B x_star *ᵥ (x - x_star)) ≤
        (Real.sqrt n * L_H) * l2Norm (x - x_star) ^ 2 := by
    intro x hx
    let d : Fin n → ℝ := x - x_star
    let γ : ℝ → Fin n → ℝ := fun t ↦ x_star + t • d
    have hγ_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, l2Norm (γ t - x_star) ≤ r₀ := hseg_ball x hx
    have hγ_B : ∀ t ∈ Set.Icc (0 : ℝ) 1, B.homogForm (γ t) ≠ 0 :=
      fun t ht ↦ hB_ball (γ t) (hγ_ball t ht)
    have hnorm_coord : ∀ i : Fin n,
        |(rayleighGrad A B x - rayleighHessian A B x_star *ᵥ d) i| ≤ L_H * l2Norm d ^ 2 := by
      intro i
      let φ : ℝ → ℝ := fun t ↦ rayleighGrad A B (γ t) i
      let φ' : ℝ → ℝ := fun t ↦ (rayleighHessian A B (γ t) *ᵥ d) i
      have hderiv_on : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := by
        intro t ht
        rw [Set.uIcc_of_le zero_le_one] at ht
        have hf := hasFDerivAt_rayleighGrad hm hA hB (hγ_B t ht)
        have hproj :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
            t (hf.comp_hasDerivAt t (hseg_deriv d t))
        refine hproj.congr_deriv ?_
        simp [φ', ContinuousLinearMap.proj_apply, matrixCLM_apply]
      have hint_φ' : IntervalIntegrable φ' volume 0 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le zero_le_one]
        have hγ_cont : Continuous γ := by
          rw [show γ = fun t : ℝ ↦ fun j : Fin n ↦ x_star j + t * d j from by
            funext t j; simp [γ]]
          fun_prop
        have hH_cont : ContinuousOn (fun t ↦ rayleighHessian A B (γ t)) (Set.Icc 0 1) :=
          (continuousOn_rayleighHessian A B).comp hγ_cont.continuousOn hγ_B
        dsimp [φ', Matrix.mulVec, dotProduct]
        exact lc_continuousOn_finset_sum Finset.univ fun j _ ↦
          (continuousOn_pi.mp (continuousOn_pi.mp hH_cont i) j).mul continuousOn_const
      have hftc : ∫ t in (0 : ℝ)..1, φ' t = rayleighGrad A B x i := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_on hint_φ'
        simp only [φ, show γ 1 = x by simp [γ, d], show γ 0 = x_star by simp [γ],
          hg, Pi.zero_apply, sub_zero] at h
        exact h
      let c_i : ℝ := (rayleighHessian A B x_star *ᵥ d) i
      have hsub_int : ∫ t in (0 : ℝ)..1, (φ' t - c_i) = (∫ t in (0 : ℝ)..1, φ' t) - c_i := by
        rw [intervalIntegral.integral_sub hint_φ' intervalIntegrable_const]
        simp
      have hdiff_eq : (rayleighGrad A B x - rayleighHessian A B x_star *ᵥ d) i =
          ∫ t in (0 : ℝ)..1, (φ' t - c_i) := by
        rw [Pi.sub_apply, ← hftc, hsub_int]
      rw [hdiff_eq]
      have hbound_on : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖φ' t - c_i‖ ≤ L_H * l2Norm d ^ 2 := by
        intro t ht
        rw [Real.norm_eq_abs,
          show φ' t - c_i = ((rayleighHessian A B (γ t) - rayleighHessian A B x_star) *ᵥ d) i by
            simp [φ', c_i, Matrix.sub_mulVec]]
        calc |((rayleighHessian A B (γ t) - rayleighHessian A B x_star) *ᵥ d) i|
            ≤ l2Norm ((rayleighHessian A B (γ t) - rayleighHessian A B x_star) *ᵥ d) :=
              coord_abs_le_l2Norm _ i
          _ ≤ L_H * l2Norm (γ t - x_star) * l2Norm d := hH_lip (γ t) (hγ_ball t ht) d
          _ = L_H * (t * l2Norm d) * l2Norm d := by
              rw [show γ t - x_star = t • d by simp [γ], l2Norm_smul, abs_of_nonneg ht.1]
          _ ≤ L_H * (1 * l2Norm d) * l2Norm d :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht.2 (l2Norm_nonneg d))
                  hLH_pos.le)
                (l2Norm_nonneg d)
          _ = L_H * l2Norm d ^ 2 := by ring
      have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const (C := L_H * l2Norm d ^ 2)
        (by
          rw [Set.uIoc_of_le zero_le_one]
          exact fun t ht ↦ hbound_on t (Set.Ioc_subset_Icc_self ht))
      simpa [Real.norm_eq_abs] using hint_norm
    have hpi_norm : ‖rayleighGrad A B x - rayleighHessian A B x_star *ᵥ d‖ ≤
        L_H * l2Norm d ^ 2 := by
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg hLH_pos.le (sq_nonneg _))]
      intro i; rw [Real.norm_eq_abs]; exact hnorm_coord i
    calc l2Norm (rayleighGrad A B x - rayleighHessian A B x_star *ᵥ d)
        ≤ Real.sqrt n * ‖rayleighGrad A B x - rayleighHessian A B x_star *ᵥ d‖ :=
          l2Norm_le_sqrt_card_mul_norm _
      _ ≤ Real.sqrt n * (L_H * l2Norm d ^ 2) :=
          mul_le_mul_of_nonneg_left hpi_norm (Real.sqrt_nonneg _)
      _ = (Real.sqrt n * L_H) * l2Norm (x - x_star) ^ 2 := by ring
  refine ⟨r₀, C_g, hr₀_pos, hCg_pos, fun x hx ↦ ⟨?_, ?_⟩⟩
  · exact (hgrad_rem x hx).trans (by
      have hnn : 0 ≤ l2Norm (x - x_star) ^ 2 := sq_nonneg _
      dsimp [C_g]; nlinarith)
  · let d : Fin n → ℝ := x - x_star
    let γ : ℝ → Fin n → ℝ := fun t ↦ x_star + t • d
    have hγ_B : ∀ t ∈ Set.Icc (0 : ℝ) 1, B.homogForm (γ t) ≠ 0 :=
      fun t ht ↦ hB_ball (γ t) (hseg_ball x hx t ht)
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ d t := hseg_deriv d
    let ψ : ℝ → ℝ := fun t ↦ rayleighQuot A B (γ t)
    let ψ' : ℝ → ℝ := fun t ↦ rayleighGrad A B (γ t) ⬝ᵥ d
    have hderiv_on : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hf := hasFDerivAt_rayleighQuot hm hA hB (hγ_B t ht)
      simpa [ψ, ψ', Function.comp_def, dotCLM_apply] using hf.comp_hasDerivAt t (hγ_deriv t)
    have hint_ψ' : IntervalIntegrable ψ' volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      have hγ_cont : Continuous γ := by
        rw [show γ = fun t : ℝ ↦ fun j : Fin n ↦ x_star j + t * d j from by
          funext t j; simp [γ]]
        fun_prop
      have hg_cont : ContinuousOn (fun t ↦ rayleighGrad A B (γ t)) (Set.Icc 0 1) :=
        (continuousOn_rayleighGrad A B).comp hγ_cont.continuousOn hγ_B
      dsimp [ψ', dotProduct]
      exact lc_continuousOn_finset_sum Finset.univ fun i _ ↦
        ((continuous_apply i).comp_continuousOn hg_cont).mul continuousOn_const
    have hftc : ∫ t in (0 : ℝ)..1, ψ' t = rayleighQuot A B x - rayleighQuot A B x_star := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_on hint_ψ'
      simp only [ψ, show γ 1 = x by simp [γ, d], show γ 0 = x_star by simp [γ]] at h
      exact h
    let q_val : ℝ := d ⬝ᵥ (rayleighHessian A B x_star *ᵥ d)
    let lin_t : ℝ → ℝ := fun t ↦ t * q_val
    have hint_id : ∫ t in (0 : ℝ)..1, t = (1 / 2 : ℝ) := by
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s * s / 2) t t := fun t _ ↦ by
        refine (((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const 2).congr_deriv ?_
        simp only [id_eq]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]
      norm_num
    have hint_lin : ∫ t in (0 : ℝ)..1, lin_t t = (1 / 2 : ℝ) * q_val := by
      rw [intervalIntegral.integral_mul_const q_val (fun t : ℝ ↦ t), hint_id]
    have hdiff_eq : rayleighQuot A B x - rayleighQuot A B x_star - (1 / 2 : ℝ) * q_val =
        ∫ t in (0 : ℝ)..1, (ψ' t - lin_t t) := by
      rw [← hftc]
      conv_lhs => rw [← hint_lin]
      exact (intervalIntegral.integral_sub hint_ψ'
        (Continuous.intervalIntegrable (by fun_prop) 0 1)).symm
    rw [hdiff_eq]
    have hbound_on : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖ψ' t - lin_t t‖ ≤ C_g * l2Norm d ^ 3 := by
      intro t ht
      rw [Real.norm_eq_abs]
      have heq_t : ψ' t - lin_t t =
          (rayleighGrad A B (γ t) - t • (rayleighHessian A B x_star *ᵥ d)) ⬝ᵥ d := by
        simp only [ψ', lin_t, q_val, sub_dotProduct, smul_dotProduct, smul_eq_mul,
          dotProduct_comm d (rayleighHessian A B x_star *ᵥ d)]
      rw [heq_t]
      have hrem_t := hgrad_rem (γ t) (hseg_ball x hx t ht)
      have hγ_sub : γ t - x_star = t • d := by simp [γ]
      rw [hγ_sub, Matrix.mulVec_smul, l2Norm_smul, abs_of_nonneg ht.1] at hrem_t
      calc |(rayleighGrad A B (γ t) - t • (rayleighHessian A B x_star *ᵥ d)) ⬝ᵥ d|
          ≤ l2Norm (rayleighGrad A B (γ t) - t • (rayleighHessian A B x_star *ᵥ d)) * l2Norm d :=
            abs_dotProduct_le_l2Norm_mul _ _
        _ ≤ ((Real.sqrt n * L_H) * (t * l2Norm d) ^ 2) * l2Norm d :=
            mul_le_mul_of_nonneg_right hrem_t (l2Norm_nonneg d)
        _ ≤ ((Real.sqrt n * L_H) * (1 * l2Norm d) ^ 2) * l2Norm d := by
            have h1 : (t * l2Norm d) ^ 2 ≤ (1 * l2Norm d) ^ 2 :=
              sq_le_sq.mpr (by
                rw [abs_of_nonneg (mul_nonneg ht.1 (l2Norm_nonneg d)),
                  abs_of_nonneg (mul_nonneg zero_le_one (l2Norm_nonneg d))]
                exact mul_le_mul_of_nonneg_right ht.2 (l2Norm_nonneg d))
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1 (by positivity)) (l2Norm_nonneg d)
        _ = (Real.sqrt n * L_H) * l2Norm d ^ 3 := by ring
        _ ≤ C_g * l2Norm d ^ 3 := by
            have hnn : 0 ≤ l2Norm d ^ 3 := pow_nonneg (l2Norm_nonneg d) 3
            dsimp [C_g]; nlinarith
    have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const (C := C_g * l2Norm d ^ 3)
      (by
        rw [Set.uIoc_of_le zero_le_one]
        exact fun t ht ↦ hbound_on t (Set.Ioc_subset_Icc_self ht))
    simpa [Real.norm_eq_abs] using hint_norm

end TangentAndTaylor

/-! ### Section 4: Theorem 3 Q-linear convergence rate of Algorithm 3 -/

section LinearConvergence

/-- **Theorem 3 (lines 352–409)**: Suppose `1 ≤ m`, `2 ≤ n`, `A, B` are symmetric with `B.IsPosDef`,
`0 < ρ`, `(x, α)` is an Algorithm 3 sequence (`IsAGSequence A B ρ x α`) with global-convergence
ascent constant `c > 0`, `x` converges to `x_star` with `x k ≠ x_star` eventually, and `x_star`
satisfies the second-order sufficient condition (`SecondOrderSufficientCond A B x_star`) with
tangent basis `U` (`IsTangentBasis x_star U`). Letting `lam_min` denote the smallest eigenvalue of
`reducedNegHessian A B x_star U`:
1. `0 < rayleighQuot A B x_star - rayleighQuot A B (x k)` eventually;
2. `2 * lam_min ≤ Filter.liminf (fun k ↦ l2Norm (rayleighGrad A B (x k)) ^ 2 /
   (rayleighQuot A B x_star - rayleighQuot A B (x k))) Filter.atTop`;
3. `0 ≤ Filter.limsup (fun k ↦ (rayleighQuot A B x_star - rayleighQuot A B (x (k + 1))) /
   (rayleighQuot A B x_star - rayleighQuot A B (x k))) Filter.atTop`;
4. `Filter.limsup (fun k ↦ (rayleighQuot A B x_star - rayleighQuot A B (x (k + 1))) /
   (rayleighQuot A B x_star - rayleighQuot A B (x k))) Filter.atTop ≤ 1 - 2 * c * lam_min` and
   `1 - 2 * c * lam_min < 1`. -/
theorem linear_convergence_ag {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n)
    {A B : CubicTensor m n ℝ} (hA : A.IsSymmetric) (hB : B.IsSymmetric) (hBpos : B.IsPosDef)
    {ρ : ℝ} (hρ0 : 0 < ρ) {x : ℕ → Fin n → ℝ} {α : ℕ → ℝ}
    (hag : IsAGSequence A B ρ x α) {c : ℝ} (hc_pos : 0 < c)
    (hc_step : ∀ k : ℕ,
      rayleighQuot A B (x (k + 1)) - rayleighQuot A B (x k) ≥
        c * l2Norm (rayleighGrad A B (x k)) ^ 2)
    {x_star : Fin n → ℝ} (hsoc : SecondOrderSufficientCond A B x_star)
    {U : Matrix (Fin n) (Fin (n - 1)) ℝ} (hU : IsTangentBasis x_star U)
    (hconv : Tendsto x atTop (nhds x_star))
    (hne : ∀ᶠ k in atTop, x k ≠ x_star) :
    let lam_min := @Matrix.IsHermitian.minEigenvalue ℝ (Fin (n - 1)) _ _ _ ⟨⟨0, by omega⟩⟩ _
      (isHermitian_reducedNegHessian hA hB x_star U)
    (∀ᶠ k in atTop, 0 < rayleighQuot A B x_star - rayleighQuot A B (x k)) ∧
      2 * lam_min ≤ Filter.liminf
        (fun k ↦ l2Norm (rayleighGrad A B (x k)) ^ 2 /
          (rayleighQuot A B x_star - rayleighQuot A B (x k))) Filter.atTop ∧
      0 ≤ Filter.limsup
        (fun k ↦ (rayleighQuot A B x_star - rayleighQuot A B (x (k + 1))) /
          (rayleighQuot A B x_star - rayleighQuot A B (x k))) Filter.atTop ∧
      Filter.limsup
        (fun k ↦ (rayleighQuot A B x_star - rayleighQuot A B (x (k + 1))) /
          (rayleighQuot A B x_star - rayleighQuot A B (x k))) Filter.atTop ≤
        1 - 2 * c * lam_min ∧
      1 - 2 * c * lam_min < 1 := by
  let _ : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  intro lam_min
  obtain ⟨hsph, _, _, _, _⟩ := global_convergence_ag hm hBpos hρ0 hag
  rcases hsoc with ⟨hx_sph, hg_star, hsoc_neg⟩
  have hsoc' : SecondOrderSufficientCond A B x_star := ⟨hx_sph, hg_star, hsoc_neg⟩
  have hB_star : B.homogForm x_star ≠ 0 :=
    (hBpos x_star (ne_zero_of_mem_l2UnitSphere hx_sph)).ne'
  have hlam_pos : 0 < lam_min := minEigenvalue_reducedNegHessian_pos hn hA hB hsoc' hU
  obtain ⟨r₀, C_g, hr₀_pos, hCg_pos, htaylor⟩ :=
    exists_local_taylor_bounds_rayleighQuot_and_rayleighGrad hm hA hB hBpos hx_sph hg_star
  have hd_tendsto : Tendsto (fun k : ℕ ↦ l2Norm (x k - x_star)) atTop (nhds 0) := by
    have hsub : Tendsto (fun k : ℕ ↦ x k - x_star) atTop (nhds 0) := by
      have h := hconv.sub (tendsto_const_nhds (x := x_star))
      simpa using h
    have hcomp := (continuous_l2Norm n).continuousAt.tendsto.comp hsub
    simpa [Function.comp_def, l2Norm_zero] using hcomp
  have hd_le_r0 : ∀ᶠ k in atTop, l2Norm (x k - x_star) ≤ min r₀ 1 :=
    (tendsto_order.mp hd_tendsto).2 (min r₀ 1) (lt_min hr₀_pos zero_lt_one) |>.mono
      fun _ hk ↦ hk.le
  let q : ℕ → ℝ := fun k ↦
    -(tangentProj x_star (x k) ⬝ᵥ (rayleighHessian A B x_star *ᵥ tangentProj x_star (x k)))
  let δ : ℕ → ℝ := fun k ↦ rayleighQuot A B x_star - rayleighQuot A B (x k)
  have hq_lb : ∀ᶠ k in atTop,
      (3 / 4 : ℝ) * lam_min * l2Norm (x k - x_star) ^ 2 ≤ q k := by
    filter_upwards [hd_le_r0] with k hk
    have hk1 : l2Norm (x k - x_star) ≤ 1 := hk.trans (min_le_right _ _)
    have hv_orth : x_star ⬝ᵥ tangentProj x_star (x k) = 0 :=
      dotProduct_self_tangentProj_eq_zero hx_sph (x k)
    have hv_sq := l2Norm_tangentProj_sq_eq hx_sph (hsph k)
    have hd4 : l2Norm (x k - x_star) ^ 4 ≤ l2Norm (x k - x_star) ^ 2 := by
      have hsq1 : l2Norm (x k - x_star) ^ 2 ≤ 1 := by nlinarith [l2Norm_nonneg (x k - x_star)]
      calc l2Norm (x k - x_star) ^ 4
          = l2Norm (x k - x_star) ^ 2 * l2Norm (x k - x_star) ^ 2 := by ring
        _ ≤ l2Norm (x k - x_star) ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hsq1 (sq_nonneg _)
        _ = l2Norm (x k - x_star) ^ 2 := mul_one _
    have hv_dot_lb : (3 / 4 : ℝ) * l2Norm (x k - x_star) ^ 2 ≤
        tangentProj x_star (x k) ⬝ᵥ tangentProj x_star (x k) := by
      rw [← l2Norm_sq]
      linarith
    calc (3 / 4 : ℝ) * lam_min * l2Norm (x k - x_star) ^ 2
        = lam_min * ((3 / 4 : ℝ) * l2Norm (x k - x_star) ^ 2) := by ring
      _ ≤ lam_min * (tangentProj x_star (x k) ⬝ᵥ tangentProj x_star (x k)) :=
          mul_le_mul_of_nonneg_left hv_dot_lb hlam_pos.le
      _ ≤ q k := minEigenvalue_mul_dotProduct_le_neg_hessian hn hA hB hx_sph hU hv_orth
  have hq_pos_ev : ∀ᶠ k in atTop, 0 < q k := by
    filter_upwards [hne, hq_lb] with k hnek hqk
    have hd_pos : 0 < l2Norm (x k - x_star) := l2Norm_pos_iff.mpr (sub_ne_zero.mpr hnek)
    exact lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) hlam_pos) (sq_pos_of_pos hd_pos)) hqk
  have hδ_pos : ∀ᶠ k in atTop, 0 < δ k := by
    have hd_small : ∀ᶠ k in atTop,
        C_g * l2Norm (x k - x_star) < (3 / 16 : ℝ) * lam_min := by
      have hscaled : Tendsto (fun k ↦ C_g * l2Norm (x k - x_star)) atTop (nhds 0) := by
        simpa using hd_tendsto.const_mul C_g
      exact (tendsto_order.mp hscaled).2 _ (by positivity)
    filter_upwards [hd_le_r0, hq_lb, hq_pos_ev, hd_small] with k hk hqk hq_pos hd_s
    have hkr0 : l2Norm (x k - x_star) ≤ r₀ := hk.trans (min_le_left _ _)
    have hrem := (htaylor (x k) hkr0).2
    rw [dotProduct_sub_rayleighHessian_sub_eq_tangentProj hm hA hB hx_sph (hsph k) hB_star
      hg_star] at hrem
    have hrem' : |δ k - (1 / 2 : ℝ) * q k| ≤ C_g * l2Norm (x k - x_star) ^ 3 := by
      have heq : δ k - (1 / 2 : ℝ) * q k =
          -(rayleighQuot A B (x k) - rayleighQuot A B x_star -
            (1 / 2 : ℝ) * (tangentProj x_star (x k) ⬝ᵥ
              (rayleighHessian A B x_star *ᵥ tangentProj x_star (x k)))) := by
        dsimp [δ, q]
        ring
      rw [heq, abs_neg]
      exact hrem
    have hlow := (abs_le.mp hrem').1
    have hcub : C_g * l2Norm (x k - x_star) ^ 3 ≤ (1 / 4 : ℝ) * q k := by
      calc C_g * l2Norm (x k - x_star) ^ 3
          = (C_g * l2Norm (x k - x_star)) * l2Norm (x k - x_star) ^ 2 := by ring
        _ ≤ ((3 / 16 : ℝ) * lam_min) * l2Norm (x k - x_star) ^ 2 :=
            mul_le_mul_of_nonneg_right hd_s.le (sq_nonneg _)
        _ = (1 / 4 : ℝ) * ((3 / 4 : ℝ) * lam_min * l2Norm (x k - x_star) ^ 2) := by ring
        _ ≤ (1 / 4 : ℝ) * q k := mul_le_mul_of_nonneg_left hqk (by norm_num)
    linarith
  have hδ_succ_pos : ∀ᶠ k in atTop, 0 < δ (k + 1) := by
    rw [Filter.eventually_atTop] at hδ_pos ⊢
    obtain ⟨N, hN⟩ := hδ_pos
    exact ⟨N, fun k hk ↦ hN (k + 1) (by omega)⟩
  let ratioG : ℕ → ℝ := fun k ↦ l2Norm (rayleighGrad A B (x k)) ^ 2 / δ k
  have hratioG_ev_lb : ∀ b < 2 * lam_min, ∀ᶠ k in atTop, b ≤ ratioG k := by
    intro b hb
    let ε : ℝ := min (1 / 2 : ℝ) ((2 * lam_min - b) / (6 * lam_min))
    have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
    have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
    have hε_lt_one : ε < 1 := by linarith
    have hε_b : b ≤ 2 * (1 - 3 * ε) * lam_min := by
      have hε2 : ε ≤ (2 * lam_min - b) / (6 * lam_min) := min_le_right _ _
      have hmul : ε * (6 * lam_min) ≤ 2 * lam_min - b :=
        (le_div_iff₀ (by positivity)).mp hε2
      linarith
    have hpoly : 2 * (1 - 3 * ε) * lam_min ≤ 2 * (1 - ε) ^ 2 / (1 + ε) * lam_min := by
      have h1 : 2 * (1 - 3 * ε) ≤ 2 * (1 - ε) ^ 2 / (1 + ε) := by
        rw [le_div_iff₀ (by linarith)]
        nlinarith [sq_nonneg ε]
      exact mul_le_mul_of_nonneg_right h1 hlam_pos.le
    have hb_le_eps : b ≤ 2 * (1 - ε) ^ 2 / (1 + ε) * lam_min := hε_b.trans hpoly
    have hscaled : Tendsto (fun k ↦ C_g * l2Norm (x k - x_star)) atTop (nhds 0) := by
      simpa using hd_tendsto.const_mul C_g
    have hd_small1 : ∀ᶠ k in atTop,
        C_g * l2Norm (x k - x_star) ≤ (3 / 8 : ℝ) * ε * lam_min :=
      ((tendsto_order.mp hscaled).2 _ (by positivity)).mono fun _ hk ↦ hk.le
    have hd_small2 : ∀ᶠ k in atTop,
        C_g * l2Norm (x k - x_star) ≤ ε * ((Real.sqrt 3 / 2) * lam_min) :=
      ((tendsto_order.mp hscaled).2 _ (by positivity)).mono fun _ hk ↦ hk.le
    filter_upwards [hd_le_r0, hq_lb, hq_pos_ev, hδ_pos, hd_small1, hd_small2] with
      k hk hqk hq_pos hδk hd_s1 hd_s2
    have hkr0 : l2Norm (x k - x_star) ≤ r₀ := hk.trans (min_le_left _ _)
    have hrem_f := (htaylor (x k) hkr0).2
    rw [dotProduct_sub_rayleighHessian_sub_eq_tangentProj hm hA hB hx_sph (hsph k) hB_star
      hg_star] at hrem_f
    have hrem_f' : |δ k - (1 / 2 : ℝ) * q k| ≤ C_g * l2Norm (x k - x_star) ^ 3 := by
      have heq : δ k - (1 / 2 : ℝ) * q k =
          -(rayleighQuot A B (x k) - rayleighQuot A B x_star -
            (1 / 2 : ℝ) * (tangentProj x_star (x k) ⬝ᵥ
              (rayleighHessian A B x_star *ᵥ tangentProj x_star (x k)))) := by
        dsimp [δ, q]; ring
      rw [heq, abs_neg]; exact hrem_f
    have hcub_f : C_g * l2Norm (x k - x_star) ^ 3 ≤ (ε / 2) * q k := by
      calc C_g * l2Norm (x k - x_star) ^ 3
          = (C_g * l2Norm (x k - x_star)) * l2Norm (x k - x_star) ^ 2 := by ring
        _ ≤ ((3 / 8 : ℝ) * ε * lam_min) * l2Norm (x k - x_star) ^ 2 :=
            mul_le_mul_of_nonneg_right hd_s1 (sq_nonneg _)
        _ = (ε / 2) * ((3 / 4 : ℝ) * lam_min * l2Norm (x k - x_star) ^ 2) := by ring
        _ ≤ (ε / 2) * q k := mul_le_mul_of_nonneg_left hqk (by positivity)
    have hδ_ub : δ k ≤ ((1 + ε) / 2) * q k := by
      have hup := (abs_le.mp hrem_f').2
      linarith
    let Hv := rayleighHessian A B x_star *ᵥ tangentProj x_star (x k)
    have hv_orth : x_star ⬝ᵥ tangentProj x_star (x k) = 0 :=
      dotProduct_self_tangentProj_eq_zero hx_sph (x k)
    have hHv_sq : lam_min * q k ≤ l2Norm Hv ^ 2 :=
      minEigenvalue_mul_neg_hessian_le_l2Norm_mulVec_sq hn hA hB hsoc' hU hv_orth
    have hHv_lb : (Real.sqrt 3 / 2) * lam_min * l2Norm (x k - x_star) ≤ l2Norm Hv := by
      have hsq_le : ((Real.sqrt 3 / 2) * lam_min * l2Norm (x k - x_star)) ^ 2 ≤ l2Norm Hv ^ 2 := by
        have h3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
          rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
        calc ((Real.sqrt 3 / 2) * lam_min * l2Norm (x k - x_star)) ^ 2
            = (Real.sqrt 3 / 2) ^ 2 * lam_min ^ 2 * l2Norm (x k - x_star) ^ 2 := by ring
          _ = lam_min * ((3 / 4 : ℝ) * lam_min * l2Norm (x k - x_star) ^ 2) := by
              rw [h3]; ring
          _ ≤ lam_min * q k := mul_le_mul_of_nonneg_left hqk hlam_pos.le
          _ ≤ l2Norm Hv ^ 2 := hHv_sq
      have hnonneg_lhs : 0 ≤ (Real.sqrt 3 / 2) * lam_min * l2Norm (x k - x_star) :=
        mul_nonneg (mul_nonneg (by positivity) hlam_pos.le) (l2Norm_nonneg _)
      exact (sq_le_sq₀ hnonneg_lhs (l2Norm_nonneg Hv)).mp hsq_le
    have hrem_g := (htaylor (x k) hkr0).1
    rw [rayleighHessian_mulVec_sub_eq_tangentProj hm hx_sph (hsph k) hB_star hg_star] at hrem_g
    have hrem_g_eps : l2Norm (rayleighGrad A B (x k) - Hv) ≤ ε * l2Norm Hv := by
      calc l2Norm (rayleighGrad A B (x k) - Hv)
          ≤ C_g * l2Norm (x k - x_star) ^ 2 := hrem_g
        _ = (C_g * l2Norm (x k - x_star)) * l2Norm (x k - x_star) := by ring
        _ ≤ (ε * ((Real.sqrt 3 / 2) * lam_min)) * l2Norm (x k - x_star) :=
            mul_le_mul_of_nonneg_right hd_s2 (l2Norm_nonneg _)
        _ = ε * ((Real.sqrt 3 / 2) * lam_min * l2Norm (x k - x_star)) := by ring
        _ ≤ ε * l2Norm Hv := mul_le_mul_of_nonneg_left hHv_lb hε_pos.le
    have hg_lb : (1 - ε) * l2Norm Hv ≤ l2Norm (rayleighGrad A B (x k)) := by
      have htri : l2Norm Hv ≤
          l2Norm (rayleighGrad A B (x k)) + l2Norm (rayleighGrad A B (x k) - Hv) := by
        have heq : Hv = rayleighGrad A B (x k) - (rayleighGrad A B (x k) - Hv) := by abel
        conv_lhs => rw [heq]
        exact l2Norm_sub_le _ _
      linarith
    have hg_sq_lb : (1 - ε) ^ 2 * (lam_min * q k) ≤ l2Norm (rayleighGrad A B (x k)) ^ 2 := by
      have h1 : ((1 - ε) * l2Norm Hv) ^ 2 ≤ l2Norm (rayleighGrad A B (x k)) ^ 2 :=
        (sq_le_sq₀ (mul_nonneg (by linarith) (l2Norm_nonneg Hv)) (l2Norm_nonneg _)).mpr hg_lb
      rw [mul_pow] at h1
      calc (1 - ε) ^ 2 * (lam_min * q k)
          ≤ (1 - ε) ^ 2 * l2Norm Hv ^ 2 := mul_le_mul_of_nonneg_left hHv_sq (sq_nonneg _)
        _ ≤ l2Norm (rayleighGrad A B (x k)) ^ 2 := h1
    have hratio_lb : 2 * (1 - ε) ^ 2 / (1 + ε) * lam_min ≤ ratioG k := by
      dsimp [ratioG]
      rw [le_div_iff₀ hδk]
      have hmul_pos : 0 ≤ 2 * (1 - ε) ^ 2 / (1 + ε) * lam_min := by positivity
      have h1 : (2 * (1 - ε) ^ 2 / (1 + ε) * lam_min) * δ k ≤
          (2 * (1 - ε) ^ 2 / (1 + ε) * lam_min) * (((1 + ε) / 2) * q k) :=
        mul_le_mul_of_nonneg_left hδ_ub hmul_pos
      have h2 : (2 * (1 - ε) ^ 2 / (1 + ε) * lam_min) * (((1 + ε) / 2) * q k) =
          (1 - ε) ^ 2 * (lam_min * q k) := by
        have hne1 : 1 + ε ≠ 0 := by linarith
        field_simp [hne1]
      linarith
    exact hb_le_eps.trans hratio_lb
  have hstep : ∀ k : ℕ, c * l2Norm (rayleighGrad A B (x k)) ^ 2 ≤ δ k - δ (k + 1) := fun k ↦ by
    have h1 := hc_step k
    have h2 : δ k - δ (k + 1) = rayleighQuot A B (x (k + 1)) - rayleighQuot A B (x k) := by
      dsimp [δ]; ring
    linarith
  have hliminf_ratioG : 2 * lam_min ≤ Filter.liminf ratioG Filter.atTop := by
    have hbdd_G : ∀ᶠ k in atTop, ratioG k ≤ 1 / c := by
      filter_upwards [hδ_pos, hδ_succ_pos] with k hδk hδk1
      change l2Norm (rayleighGrad A B (x k)) ^ 2 / δ k ≤ 1 / c
      rw [div_le_iff₀ hδk]
      have hle : c * l2Norm (rayleighGrad A B (x k)) ^ 2 ≤ δ k := by linarith [hstep k]
      calc l2Norm (rayleighGrad A B (x k)) ^ 2
          = (1 / c) * (c * l2Norm (rayleighGrad A B (x k)) ^ 2) := by field_simp [hc_pos.ne']
        _ ≤ (1 / c) * δ k := mul_le_mul_of_nonneg_left hle (by positivity)
    have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) atTop ratioG :=
      Filter.IsBoundedUnder.isCoboundedUnder_ge ⟨1 / c, hbdd_G⟩
    by_contra hlt
    push Not at hlt
    have hle := Filter.le_liminf_of_le hcobdd
      (hratioG_ev_lb ((Filter.liminf ratioG Filter.atTop + 2 * lam_min) / 2) (by linarith))
    linarith
  let ratioF : ℕ → ℝ := fun k ↦ δ (k + 1) / δ k
  have hratioF_nonneg : ∀ᶠ k in atTop, 0 ≤ ratioF k := by
    filter_upwards [hδ_pos, hδ_succ_pos] with k hδk hδk1
    exact div_nonneg hδk1.le hδk.le
  have hratioF_le_one : ∀ᶠ k in atTop, ratioF k ≤ 1 := by
    filter_upwards [hδ_pos] with k hδk
    change δ (k + 1) / δ k ≤ 1
    rw [div_le_one hδk]
    have hnn : 0 ≤ c * l2Norm (rayleighGrad A B (x k)) ^ 2 := mul_nonneg hc_pos.le (sq_nonneg _)
    linarith [hstep k]
  have hcobdd_F : Filter.IsCoboundedUnder (· ≤ ·) atTop ratioF :=
    Filter.IsBoundedUnder.isCoboundedUnder_le ⟨0, hratioF_nonneg⟩
  have hbdd_F : Filter.IsBoundedUnder (· ≤ ·) atTop ratioF := ⟨1, hratioF_le_one⟩
  have hliminf_F_nonneg : 0 ≤ Filter.liminf ratioF Filter.atTop :=
    Filter.le_liminf_of_le (Filter.IsBoundedUnder.isCoboundedUnder_ge ⟨1, hratioF_le_one⟩)
      hratioF_nonneg
  have hlimsup_F_nonneg : 0 ≤ Filter.limsup ratioF Filter.atTop :=
    hliminf_F_nonneg.trans (Filter.liminf_le_limsup hbdd_F ⟨0, hratioF_nonneg⟩)
  have hlimsup_F_ub : Filter.limsup ratioF Filter.atTop ≤ 1 - 2 * c * lam_min := by
    have hb_ub : ∀ b < 2 * lam_min, Filter.limsup ratioF Filter.atTop ≤ 1 - c * b := by
      intro b hb
      refine Filter.limsup_le_of_le hcobdd_F ?_
      filter_upwards [hδ_pos, hratioG_ev_lb b hb] with k hδk hgk
      change b ≤ l2Norm (rayleighGrad A B (x k)) ^ 2 / δ k at hgk
      rw [le_div_iff₀ hδk] at hgk
      change δ (k + 1) / δ k ≤ 1 - c * b
      rw [div_le_iff₀ hδk]
      nlinarith [hstep k]
    by_contra hgt
    push Not at hgt
    let b : ℝ := 2 * lam_min - (Filter.limsup ratioF Filter.atTop - (1 - 2 * c * lam_min)) / (2 * c)
    have hb_lt : b < 2 * lam_min := by
      dsimp [b]
      have hpos : 0 < (Filter.limsup ratioF Filter.atTop - (1 - 2 * c * lam_min)) / (2 * c) :=
        div_pos (by linarith) (by positivity)
      linarith
    have hcontra := hb_ub b hb_lt
    have hval : 1 - c * b =
        (Filter.limsup ratioF Filter.atTop + (1 - 2 * c * lam_min)) / 2 := by
      dsimp [b]
      field_simp [hc_pos.ne']
      ring
    linarith
  refine ⟨hδ_pos, hliminf_ratioG, hlimsup_F_nonneg, hlimsup_F_ub, ?_⟩
  nlinarith

end LinearConvergence

end Papers.arxiv_1601_01399
