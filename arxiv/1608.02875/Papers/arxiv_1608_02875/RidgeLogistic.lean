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

public import Papers.arxiv_1608_02875.RegularizedSubNewton
public import Papers.arxiv_1608_02875.SubsampledVariants

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Hessian

/-!
# Ridge Logistic Regression Model and Concrete Intended-Domain Witnesses

Formalization of the Section 6 Ridge Logistic Regression objective
`F(x) = (1 / n) ∑_{i=1}^n log (1 + exp (-b_i ⟨a_i, x⟩)) + (λ / 2) ‖x‖^2` from
*Revisiting Sub-sampled Newton Methods* (`arXiv:1608.02875v2`, submitted 2016-09-05), together with
a concrete non-degenerate `p = 2, n = 4` anisotropic witness verifying joint satisfiability of the
main theorems across Sections 4–5 and Appendix E:

1. **Logistic scalar calculus & objective**: `logisticSigmoid`,
   `logisticWeight`, `ridgeLogisticComponent`,
   `ridgeLogisticObj`, `ridgeLogisticObj_eq_finiteSumObj`, exact
   `ContDiff ℝ ⊤` regularity, gradient, Hessian matrix, convexity, component Hessian bound,
   strong convexity (`HasMinHessianEig`), and global Lipschitz Hessian (`HasLipschitzHessianOn`).
2. **Gram factorizations**: `ridgeLogisticUnregGram` (`λ = 0`, `∇² F = n⁻¹ • Bᵀ B`
   with `∇² f_i = B_i ⊗ B_i`) and `ridgeLogisticFullGram` (`λ ≥ 0`,
   `∇² F = B_fullᵀ B_full` over `Fin (n + p)`).
3. **Concrete `p = 2, n = 4` non-degenerate witness**: `ridgeWitnessA`,
   `ridgeWitnessB`, showing `0` is a strict global minimizer with anisotropic Hessian
   `diag (1/2 + λ, 1/8 + λ)` and instantiating `reSubNewton`, `reSkeNewton`, `corRandSamp`,
   `newSamp`, `regSubNewton`, `subNewton`, `sketchNewton`, `inexactSubsampled`, and `subGradient`.

## Source correspondence

From `inexct_newton.tex` (`arXiv:1608.02875v2`, Section 6, lines 710–745):
- `ridgeLogisticComponent`, `ridgeLogisticObj`, `ridgeLogisticUnregGram`,
  `ridgeLogisticFullGram`, and concrete witness instantiations.

## Formalization Notes

Sec. 6 (line 745): in `\frac{1}{n}\sum_{i=1}^n B(i,:)^T B(i,:) + \lambda I = B^T B + \lambda I`,
the factor `1 / n` is omitted on the final `B^T B` term (cf. `ridgeLogisticUnregGram` and
`ridgeLogisticFullGram`).
-/

public section

noncomputable section

open Filter InnerProductSpace Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_1608_02875

/-! ### 1. Logistic Scalar Profile and Ridge Logistic Objective -/

section RidgeLogisticObjective

/-- Logistic sigmoid function `(1 + Real.exp t)⁻¹`. -/
def logisticSigmoid (t : ℝ) : ℝ := (1 + Real.exp t)⁻¹

/-- Definitional unfolding of `logisticSigmoid`. -/
theorem logisticSigmoid_def (t : ℝ) : logisticSigmoid t = (1 + Real.exp t)⁻¹ := by rfl

/-- Logistic second-derivative weight `σ(t) * (1 - σ(t))`. -/
def logisticWeight (t : ℝ) : ℝ := logisticSigmoid t * (1 - logisticSigmoid t)

/-- Definitional unfolding of `logisticWeight`. -/
theorem logisticWeight_def (t : ℝ) :
    logisticWeight t = logisticSigmoid t * (1 - logisticSigmoid t) := by rfl

/-- Bounds `0 < logisticSigmoid t` and `logisticSigmoid t < 1` for all `t : ℝ`. -/
theorem logisticSigmoid_mem_Ioo (t : ℝ) : 0 < logisticSigmoid t ∧ logisticSigmoid t < 1 := by
  have hexp : 0 < Real.exp t := Real.exp_pos t
  have hden : 1 < 1 + Real.exp t := by linarith
  refine ⟨inv_pos.mpr (by linarith), ?_⟩
  rw [logisticSigmoid_def, inv_lt_one_iff₀]
  exact Or.inr hden

/-- Bounds `0 ≤ logisticWeight t` and `logisticWeight t ≤ 1 / 4` for all `t : ℝ`. -/
theorem logisticWeight_bounds (t : ℝ) : 0 ≤ logisticWeight t ∧ logisticWeight t ≤ 1 / 4 := by
  obtain ⟨hs0, hs1⟩ := logisticSigmoid_mem_Ioo t
  rw [logisticWeight_def]
  refine ⟨mul_nonneg hs0.le (sub_nonneg.mpr hs1.le), ?_⟩
  nlinarith [sq_nonneg (logisticSigmoid t - 1 / 2)]

/-- Evaluation `logisticSigmoid 0 = 1 / 2`. -/
@[simp, grind =]
theorem logisticSigmoid_zero : logisticSigmoid 0 = 1 / 2 := by
  simp [logisticSigmoid_def]; norm_num

/-- Evaluation `logisticWeight 0 = 1 / 4`. -/
@[simp, grind =]
theorem logisticWeight_zero : logisticWeight 0 = 1 / 4 := by
  simp [logisticWeight_def]; norm_num

private lemma contDiff_logisticLoss : ContDiff ℝ ⊤ (fun t : ℝ ↦ Real.log (1 + Real.exp (-t))) :=
  (contDiff_const.add (Real.contDiff_exp.comp contDiff_neg)).log fun t ↦
    (add_pos zero_lt_one (Real.exp_pos (-t))).ne'

private lemma hasDerivAt_logisticLoss (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.log (1 + Real.exp (-s))) (-logisticSigmoid t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t) |>.const_add 1
  have hden : 1 + Real.exp (-t) ≠ 0 := (add_pos zero_lt_one (Real.exp_pos (-t))).ne'
  convert h1.log hden using 1
  have hmul : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hden2 : 1 + Real.exp t ≠ 0 := (add_pos zero_lt_one (Real.exp_pos t)).ne'
  rw [logisticSigmoid_def]
  field_simp [hden, hden2]
  linarith

private lemma hasDerivAt_neg_logisticSigmoid (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -logisticSigmoid s) (logisticWeight t) t := by
  have hden : 1 + Real.exp t ≠ 0 := (add_pos zero_lt_one (Real.exp_pos t)).ne'
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp s) (Real.exp t) t := by
    simpa using (Real.hasDerivAt_exp t).const_add 1
  have hsig : HasDerivAt logisticSigmoid (-(Real.exp t) / (1 + Real.exp t) ^ 2) t := by
    convert h1.inv hden using 1
    ext s; exact logisticSigmoid_def s
  convert hsig.neg using 1
  rw [logisticWeight_def, logisticSigmoid_def]
  field_simp [hden]
  ring

private lemma hasDerivAt_logisticWeight (t : ℝ) :
    HasDerivAt logisticWeight (-(logisticWeight t * (1 - 2 * logisticSigmoid t))) t := by
  have hden : 1 + Real.exp t ≠ 0 := (add_pos zero_lt_one (Real.exp_pos t)).ne'
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp s) (Real.exp t) t := by
    simpa using (Real.hasDerivAt_exp t).const_add 1
  have hsig : HasDerivAt logisticSigmoid (-logisticWeight t) t := by
    convert (h1.inv hden) using 1
    · ext s; exact logisticSigmoid_def s
    · rw [logisticWeight_def, logisticSigmoid_def]
      field_simp [hden]; ring
  have hsub : HasDerivAt (fun s : ℝ ↦ 1 - logisticSigmoid s) (logisticWeight t) t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub hsig using 1
    ring
  convert hsig.mul hsub using 1
  · ext s; exact logisticWeight_def s
  · ring

private lemma abs_logisticWeight_sub_le (u v : ℝ) :
    |logisticWeight u - logisticWeight v| ≤ (1 / 4) * |u - v| := by
  have hlip : LipschitzWith ((4 : ℝ≥0)⁻¹) logisticWeight := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hasDerivAt_logisticWeight t).differentiableAt)
      fun t ↦ ?_
    rw [(hasDerivAt_logisticWeight t).deriv]
    obtain ⟨hs0, hs1⟩ := logisticSigmoid_mem_Ioo t
    obtain ⟨hw0, hw1⟩ := logisticWeight_bounds t
    have habs : |1 - 2 * logisticSigmoid t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg hw0]
    calc logisticWeight t * |1 - 2 * logisticSigmoid t|
        ≤ (1 / 4) * 1 := mul_le_mul hw1 habs (abs_nonneg _) (by norm_num)
      _ = ((4 : ℝ≥0)⁻¹ : ℝ) := by norm_num
  simpa [Real.dist_eq, one_div] using hlip.dist_le_mul u v

/-- Single component `log (1 + exp (-b ⟨a, x⟩)) + (lam / 2) ‖x‖ ^ 2` of Ridge Logistic
Regression. -/
def ridgeLogisticComponent {p : ℕ} (a : EuclideanSpace ℝ (Fin p)) (b lam : ℝ)
    (x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  Real.log (1 + Real.exp (-b * ⟪a, x⟫_ℝ)) + (lam / 2) * ‖x‖ ^ 2

/-- Definitional unfolding of `ridgeLogisticComponent`. -/
theorem ridgeLogisticComponent_def {p : ℕ} (a : EuclideanSpace ℝ (Fin p)) (b lam : ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    ridgeLogisticComponent a b lam x =
      Real.log (1 + Real.exp (-b * ⟪a, x⟫_ℝ)) + (lam / 2) * ‖x‖ ^ 2 := by rfl

/-- Ridge Logistic Regression finite-sum objective
`(1 / n) ∑ i, (log (1 + exp (-b_i ⟨a_i, x⟩)) + (lam / 2) ‖x‖ ^ 2)`. -/
def ridgeLogisticObj {n p : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin p)) (b : Fin n → ℝ)
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ridgeLogisticComponent (a i) (b i) lam x

/-- Definitional unfolding of `ridgeLogisticObj`. -/
theorem ridgeLogisticObj_def {n p : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin p)) (b : Fin n → ℝ)
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    ridgeLogisticObj a b lam x =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ridgeLogisticComponent (a i) (b i) lam x := by rfl

/-- Bridge identifying `ridgeLogisticObj` with `finiteSumObj`. -/
theorem ridgeLogisticObj_eq_finiteSumObj {n p : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin p))
    (b : Fin n → ℝ) (lam : ℝ) :
    ridgeLogisticObj a b lam =
      finiteSumObj (fun i x ↦ ridgeLogisticComponent (a i) (b i) lam x) := by
  ext x; rw [ridgeLogisticObj_def, finiteSumObj_def]

/-- Smoothness `ContDiff ℝ ⊤` of every Ridge Logistic component. -/
theorem contDiff_ridgeLogisticComponent {p : ℕ} (a : EuclideanSpace ℝ (Fin p)) (b lam : ℝ) :
    ContDiff ℝ ⊤ (ridgeLogisticComponent a b lam) := by
  have hlin : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin p) ↦ b * ⟪a, x⟫_ℝ) :=
    contDiff_const.mul ((innerSL ℝ a).contDiff)
  have h1 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin p) ↦
      Real.log (1 + Real.exp (-b * ⟪a, x⟫_ℝ))) := by
    simpa [Function.comp_def, neg_mul] using contDiff_logisticLoss.comp hlin
  have h2 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin p) ↦ (lam / 2) * ‖x‖ ^ 2) :=
    contDiff_const.mul (contDiff_norm_sq ℝ)
  exact h1.add h2

/-- Smoothness `ContDiff ℝ ⊤` of `ridgeLogisticObj`. -/
theorem contDiff_ridgeLogisticObj {n p : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin p))
    (b : Fin n → ℝ) (lam : ℝ) : ContDiff ℝ ⊤ (ridgeLogisticObj a b lam) := by
  rw [ridgeLogisticObj_eq_finiteSumObj]
  exact contDiff_finiteSumObj fun i ↦ contDiff_ridgeLogisticComponent (a i) (b i) lam

/-- Exact gradient of `ridgeLogisticComponent a b lam` at `x`:
`(-b * logisticSigmoid (b * ⟪a, x⟫)) • a + lam • x`. -/
theorem gradient_ridgeLogisticComponent {p : ℕ} (a : EuclideanSpace ℝ (Fin p)) (b lam : ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    gradient (ridgeLogisticComponent a b lam) x =
      (-b * logisticSigmoid (b * ⟪a, x⟫_ℝ)) • a + lam • x := by
  have hlin : HasGradientAt (fun y : EuclideanSpace ℝ (Fin p) ↦ b * ⟪a, y⟫_ℝ) (b • a) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hfd := ((innerSL ℝ a).hasFDerivAt (x := x)).const_mul b
    refine hfd.congr_fderiv ?_
    ext v
    simp
  have hlog : HasGradientAt (fun y : EuclideanSpace ℝ (Fin p) ↦
      Real.log (1 + Real.exp (-b * ⟪a, y⟫_ℝ)))
      ((-b * logisticSigmoid (b * ⟪a, x⟫_ℝ)) • a) x := by
    have hcomp := (hasDerivAt_logisticLoss (b * ⟪a, x⟫_ℝ)).comp_hasGradientAt
      (g := fun y : EuclideanSpace ℝ (Fin p) ↦ b * ⟪a, y⟫_ℝ) hlin
    convert hcomp using 1
    · ext y; simp [neg_mul]
    · rw [smul_smul]; ring_nf
  have hreg : HasGradientAt (fun y : EuclideanSpace ℝ (Fin p) ↦ (lam / 2) * ‖y‖ ^ 2)
      (lam • x) x := by
    simpa using TauCeti.hasGradientAt_mul_norm_sq_add lam 0 x
  have hadd : HasGradientAt (ridgeLogisticComponent a b lam)
      ((-b * logisticSigmoid (b * ⟪a, x⟫_ℝ)) • a + lam • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt] at hlog hreg ⊢
    exact (hlog.add hreg).congr_fderiv
      (map_add (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))) _ _).symm
  exact hadd.gradient

/-- Exact gradient of `ridgeLogisticObj a b lam` at `x`. -/
theorem gradient_ridgeLogisticObj {n p : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin p))
    (b : Fin n → ℝ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    gradient (ridgeLogisticObj a b lam) x =
      (n : ℝ)⁻¹ • ∑ i : Fin n,
        ((-b i * logisticSigmoid (b i * ⟪a i, x⟫_ℝ)) • a i + lam • x) := by
  rw [ridgeLogisticObj_eq_finiteSumObj, gradient_finiteSumObj fun i ↦
    (contDiff_ridgeLogisticComponent (a i) (b i) lam).differentiable (by simp) x]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ gradient_ridgeLogisticComponent (a i) (b i) lam x

private lemma toEuclideanLin_vecMulVec_apply {p : ℕ} (u v : EuclideanSpace ℝ (Fin p)) :
    (Matrix.vecMulVec u.ofLp u.ofLp).toEuclideanLin v = ⟪u, v⟫_ℝ • u := by
  ext i
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.vecMulVec_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  calc ∑ j : Fin p, u.ofLp i * u.ofLp j * v.ofLp j
      = ∑ j : Fin p, (v.ofLp j * u.ofLp j) * u.ofLp i :=
        Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (∑ x : Fin p, v.ofLp x * u.ofLp x) * u.ofLp i := (Finset.sum_mul _ _ _).symm

/-- Exact Hessian matrix of `ridgeLogisticComponent a b lam` at `x`:
`(b ^ 2 * logisticWeight (b * ⟪a, x⟫)) • (a ⊗ a) + lam • 1`. -/
theorem hessianMatrix_ridgeLogisticComponent {p : ℕ} (a : EuclideanSpace ℝ (Fin p))
    (b lam : ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    hessianMatrix (ridgeLogisticComponent a b lam) x =
      (b ^ 2 * logisticWeight (b * ⟪a, x⟫_ℝ)) • Matrix.vecMulVec a.ofLp a.ofLp + lam • 1 := by
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_hessianMatrix]
  have hgrad_fun : gradient (ridgeLogisticComponent a b lam) =
      fun y ↦ (-b * logisticSigmoid (b * ⟪a, y⟫_ℝ)) • a + lam • y :=
    funext (gradient_ridgeLogisticComponent a b lam)
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin p) ↦ b * ⟪a, y⟫_ℝ)
      (b • (innerSL ℝ a)) x := ((innerSL ℝ a).hasFDerivAt (x := x)).const_mul b
  have hsig : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin p) ↦
      -b * logisticSigmoid (b * ⟪a, y⟫_ℝ))
      ((b ^ 2 * logisticWeight (b * ⟪a, x⟫_ℝ)) • (innerSL ℝ a)) x := by
    have hcomp := (hasDerivAt_neg_logisticSigmoid (b * ⟪a, x⟫_ℝ)).comp_hasFDerivAt x hlin
    have hsm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin p) ↦
        b * (-logisticSigmoid (b * ⟪a, y⟫_ℝ)))
        (b • (logisticWeight (b * ⟪a, x⟫_ℝ) • (b • innerSL ℝ a))) x := hcomp.const_mul b
    convert hsm using 1
    · ext y; ring
    · ext v; simp [smul_eq_mul]; ring
  have hsma : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin p) ↦
      (-b * logisticSigmoid (b * ⟪a, y⟫_ℝ)) • a)
      (((b ^ 2 * logisticWeight (b * ⟪a, x⟫_ℝ)) • (innerSL ℝ a)).smulRight a) x :=
    hsig.smul_const a
  have hreg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin p) ↦ lam • y)
      (lam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p))) x :=
    (hasFDerivAt_id x).const_smul lam
  have hfderiv : fderiv ℝ (gradient (ridgeLogisticComponent a b lam)) x =
      (((b ^ 2 * logisticWeight (b * ⟪a, x⟫_ℝ)) • (innerSL ℝ a)).smulRight a) +
        lam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p)) := by
    rw [hgrad_fun]; exact (hsma.add hreg).fderiv
  have hop : TauCeti.hessianOperator (ridgeLogisticComponent a b lam) x =
      (((b ^ 2 * logisticWeight (b * ⟪a, x⟫_ℝ)) • (innerSL ℝ a)).smulRight a) +
        lam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p)) := by
    rw [← TauCeti.fderiv_gradient, hfderiv]
  rw [hop]
  ext1 v
  have h1 : ((((b ^ 2 * logisticWeight (b * ⟪a, x⟫_ℝ)) • (innerSL ℝ a)).smulRight a) +
      lam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p))) v =
      (b ^ 2 * logisticWeight (b * ⟪a, x⟫_ℝ)) • (⟪a, v⟫_ℝ • a) + lam • v := by
    simp [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul]
  have hid : (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin v = v := by
    ext i; simp [Matrix.toEuclideanLin]
  have h2 : ((b ^ 2 * logisticWeight (b * ⟪a, x⟫_ℝ)) • Matrix.vecMulVec a.ofLp a.ofLp +
      lam • (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin v =
      (b ^ 2 * logisticWeight (b * ⟪a, x⟫_ℝ)) • (⟪a, v⟫_ℝ • a) + lam • v := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      toEuclideanLin_vecMulVec_apply, hid]
  exact h1.trans h2.symm

/-- Exact Hessian matrix of `ridgeLogisticObj a b lam` at `x`. -/
theorem hessianMatrix_ridgeLogisticObj {n p : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin p))
    (b : Fin n → ℝ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    hessianMatrix (ridgeLogisticObj a b lam) x =
      (n : ℝ)⁻¹ • ∑ i : Fin n,
        ((b i ^ 2 * logisticWeight (b i * ⟪a i, x⟫_ℝ)) •
          Matrix.vecMulVec (a i).ofLp (a i).ofLp + lam • 1) := by
  rw [ridgeLogisticObj_eq_finiteSumObj, hessianMatrix_avg_eq]
  · congr 1
    exact Finset.sum_congr rfl fun i _ ↦
      hessianMatrix_ridgeLogisticComponent (a i) (b i) lam x
  · intro i
    exact Filter.Eventually.of_forall fun y ↦
      (contDiff_ridgeLogisticComponent (a i) (b i) lam).differentiable (by simp) y
  · intro i
    exact (((contDiff_ridgeLogisticComponent (a i) (b i) lam).contDiffAt (x := x)).of_le
      (by simp) |>.hasFDerivAt_gradient).differentiableAt

private lemma posSemidef_vecMulVec {p : ℕ} (u : EuclideanSpace ℝ (Fin p)) :
    (Matrix.vecMulVec u.ofLp u.ofLp).PosSemidef := by
  have hsym : (Matrix.vecMulVec u.ofLp u.ofLp).IsHermitian := by
    ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsym fun v ↦ ?_
  have hdot : star v ⬝ᵥ Matrix.vecMulVec u.ofLp u.ofLp *ᵥ v =
      (∑ i : Fin p, u.ofLp i * v i) ^ 2 := by
    simp only [star_trivial, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
    calc ∑ i : Fin p, v i * ∑ j : Fin p, u.ofLp i * u.ofLp j * v j
        = ∑ i : Fin p, (u.ofLp i * v i) * ∑ j : Fin p, u.ofLp j * v j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ i : Fin p, u.ofLp i * v i) ^ 2 := by rw [← Finset.sum_mul, sq]
  rw [hdot]; exact sq_nonneg _

private lemma l2_opNorm_vecMulVec_le {p : ℕ} (u : EuclideanSpace ℝ (Fin p)) :
    ‖Matrix.vecMulVec u.ofLp u.ofLp‖ ≤ ‖u‖ ^ 2 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) fun v ↦ ?_
  change ‖(Matrix.vecMulVec u.ofLp u.ofLp).toEuclideanLin v‖ ≤ ‖u‖ ^ 2 * ‖v‖
  rw [toEuclideanLin_vecMulVec_apply, norm_smul, Real.norm_eq_abs]
  calc |⟪u, v⟫_ℝ| * ‖u‖ ≤ (‖u‖ * ‖v‖) * ‖u‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm u v) (norm_nonneg u)
    _ = ‖u‖ ^ 2 * ‖v‖ := by ring

/-- Positive semidefiniteness of `hessianMatrix (ridgeLogisticComponent a b lam) x` when
`0 ≤ lam`. -/
theorem posSemidef_hessianMatrix_ridgeLogisticComponent {p : ℕ}
    (a : EuclideanSpace ℝ (Fin p)) (b lam : ℝ) (hlam : 0 ≤ lam)
    (x : EuclideanSpace ℝ (Fin p)) :
    (hessianMatrix (ridgeLogisticComponent a b lam) x).PosSemidef := by
  rw [hessianMatrix_ridgeLogisticComponent]
  have hw := (logisticWeight_bounds (b * ⟪a, x⟫_ℝ)).1
  exact ((posSemidef_vecMulVec a).smul (mul_nonneg (sq_nonneg b) hw)).add
    (Matrix.PosSemidef.one.smul hlam)

/-- Positive definiteness of `hessianMatrix (ridgeLogisticComponent a b lam) x` when `0 < lam`. -/
theorem posDef_hessianMatrix_ridgeLogisticComponent {p : ℕ}
    (a : EuclideanSpace ℝ (Fin p)) (b lam : ℝ) (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin p)) :
    (hessianMatrix (ridgeLogisticComponent a b lam) x).PosDef := by
  rw [hessianMatrix_ridgeLogisticComponent, add_comm]
  have hw := (logisticWeight_bounds (b * ⟪a, x⟫_ℝ)).1
  exact (Matrix.PosDef.one.smul hlam).add_posSemidef
    ((posSemidef_vecMulVec a).smul (mul_nonneg (sq_nonneg b) hw))

/-- Positive definiteness of `hessianMatrix (ridgeLogisticObj a b lam) x` when `[NeZero n]` and
`0 < lam`. -/
theorem posDef_hessianMatrix_ridgeLogisticObj {n p : ℕ} [NeZero n]
    (a : Fin n → EuclideanSpace ℝ (Fin p)) (b : Fin n → ℝ) (lam : ℝ) (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin p)) :
    (hessianMatrix (ridgeLogisticObj a b lam) x).PosDef := by
  rw [ridgeLogisticObj_eq_finiteSumObj, hessianMatrix_avg_eq]
  · refine Matrix.PosDef.smul ?_ (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n)))
    exact Matrix.PosDef.finset_sum Finset.univ_nonempty fun i _ ↦
      posDef_hessianMatrix_ridgeLogisticComponent (a i) (b i) lam hlam x
  · intro i
    exact Filter.Eventually.of_forall fun y ↦
      (contDiff_ridgeLogisticComponent (a i) (b i) lam).differentiable (by simp) y
  · intro i
    exact (((contDiff_ridgeLogisticComponent (a i) (b i) lam).contDiffAt (x := x)).of_le
      (by simp) |>.hasFDerivAt_gradient).differentiableAt

/-- Global convexity of `ridgeLogisticComponent a b lam` on `Set.univ` when `0 ≤ lam`. -/
theorem convexOn_ridgeLogisticComponent {p : ℕ} (a : EuclideanSpace ℝ (Fin p))
    (b lam : ℝ) (hlam : 0 ≤ lam) : ConvexOn ℝ Set.univ (ridgeLogisticComponent a b lam) := by
  refine TauCeti.convexOn_of_hasFDerivAt_gradient convex_univ isOpen_univ
    (fun x _ ↦ (contDiff_ridgeLogisticComponent a b lam).differentiable (by simp) x)
    (fun x _ ↦ by
      have hfd := (((contDiff_ridgeLogisticComponent a b lam).contDiffAt (x := x)).of_le
        (by simp) |>.hasFDerivAt_gradient)
      simpa [TauCeti.fderiv_gradient] using hfd)
    fun x _ v ↦ ?_
  have hpsd := posSemidef_hessianMatrix_ridgeLogisticComponent a b lam hlam x
  have heq : ⟪(TauCeti.hessianOperator (ridgeLogisticComponent a b lam) x) v, v⟫_ℝ =
      star v.ofLp ⬝ᵥ hessianMatrix (ridgeLogisticComponent a b lam) x *ᵥ v.ofLp := by
    rw [real_inner_comm, ← toEuclideanCLM_hessianMatrix, Matrix.inner_toEuclideanCLM]; simp
  rw [heq]; exact hpsd.dotProduct_mulVec_nonneg v.ofLp

/-- Global convexity of `ridgeLogisticObj a b lam` on `Set.univ` when `0 ≤ lam`. -/
theorem convexOn_ridgeLogisticObj {n p : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin p))
    (b : Fin n → ℝ) (lam : ℝ) (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (ridgeLogisticObj a b lam) := by
  rw [ridgeLogisticObj_eq_finiteSumObj]
  exact convexOn_finiteSumObj convex_univ fun i ↦
    convexOn_ridgeLogisticComponent (a i) (b i) lam hlam

/-- Strong-convexity lower eigenvalue bound `HasMinHessianEig (ridgeLogisticObj a b lam) x lam`
when `[NeZero n]`, `[NeZero p]`, and `0 ≤ lam`. -/
theorem hasMinHessianEig_ridgeLogisticObj {n p : ℕ} [NeZero n] [NeZero p]
    (a : Fin n → EuclideanSpace ℝ (Fin p)) (b : Fin n → ℝ) (lam : ℝ) (_hlam : 0 ≤ lam)
    (x : EuclideanSpace ℝ (Fin p)) :
    HasMinHessianEig (ridgeLogisticObj a b lam) x lam := by
  have hF_c2 := (contDiff_ridgeLogisticObj a b lam).contDiffAt (x := x)
  have hsym := contDiffAt_isSymm_hessianMatrix (hF_c2.of_le (by simp))
  rw [hasMinHessianEig_iff, hsym.le_lambdaMin_iff_smul_one_le]
  rw [hessianMatrix_ridgeLogisticObj]
  have hloew : ∀ i : Fin n, lam • (1 : Matrix (Fin p) (Fin p) ℝ) ≤
      (b i ^ 2 * logisticWeight (b i * ⟪a i, x⟫_ℝ)) •
        Matrix.vecMulVec (a i).ofLp (a i).ofLp + lam • 1 := fun i ↦ by
    rw [Matrix.le_iff]
    simpa [add_sub_cancel_right] using
      (posSemidef_vecMulVec (a i)).smul
        (mul_nonneg (sq_nonneg (b i)) (logisticWeight_bounds _).1)
  have hsum : ((n : ℝ) * lam) • (1 : Matrix (Fin p) (Fin p) ℝ) ≤
      ∑ i : Fin n, ((b i ^ 2 * logisticWeight (b i * ⟪a i, x⟫_ℝ)) •
        Matrix.vecMulVec (a i).ofLp (a i).ofLp + lam • 1) := by
    have hconst : ((n : ℝ) * lam) • (1 : Matrix (Fin p) (Fin p) ℝ) =
        ∑ _i : Fin n, lam • (1 : Matrix (Fin p) (Fin p) ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul]
    rw [hconst, Matrix.le_iff, ← Finset.sum_sub_distrib]
    exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
      Matrix.PosSemidef.zero fun i _ ↦ Matrix.le_iff.mp (hloew i)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsc := (Matrix.le_iff.mp hsum).smul (inv_nonneg.mpr hn_pos.le)
  rw [smul_sub, smul_smul, show (n : ℝ)⁻¹ * ((n : ℝ) * lam) = lam by field_simp [hn_pos.ne']] at hsc
  exact Matrix.le_iff.mpr hsc

/-- Componentwise Hessian operator-norm bound `HasComponentHessianBound` for Ridge Logistic
components when `∀ i, b i ^ 2 / 4 * ‖a i‖ ^ 2 + lam ≤ K`. -/
theorem hasComponentHessianBound_ridgeLogistic {n p : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin p)) (b : Fin n → ℝ) (lam : ℝ) (hlam : 0 ≤ lam)
    {K : ℝ} (hK : ∀ i : Fin n, b i ^ 2 / 4 * ‖a i‖ ^ 2 + lam ≤ K)
    (x : EuclideanSpace ℝ (Fin p)) :
    HasComponentHessianBound (fun i y ↦ ridgeLogisticComponent (a i) (b i) lam y) x K := by
  rw [hasComponentHessianBound_iff]
  intro i
  rw [hessianMatrix_ridgeLogisticComponent]
  have hw := logisticWeight_bounds (b i * ⟪a i, x⟫_ℝ)
  have h1 : ‖(b i ^ 2 * logisticWeight (b i * ⟪a i, x⟫_ℝ)) •
      Matrix.vecMulVec (a i).ofLp (a i).ofLp‖ ≤ b i ^ 2 / 4 * ‖a i‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hw.1)]
    calc b i ^ 2 * logisticWeight (b i * ⟪a i, x⟫_ℝ) * ‖Matrix.vecMulVec (a i).ofLp (a i).ofLp‖
        ≤ (b i ^ 2 * (1 / 4)) * ‖a i‖ ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hw.2 (sq_nonneg _))
            (l2_opNorm_vecMulVec_le (a i)) (norm_nonneg _) (by positivity)
      _ = b i ^ 2 / 4 * ‖a i‖ ^ 2 := by ring
  have h2 : ‖lam • (1 : Matrix (Fin p) (Fin p) ℝ)‖ ≤ lam := by
    rw [norm_smul, Real.norm_of_nonneg hlam]
    exact mul_le_of_le_one_right hlam Matrix.l2_opNorm_one_le
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans (hK i))

/-- Global Hessian Lipschitz bound `HasLipschitzHessianOn (ridgeLogisticObj a b lam) Set.univ L`
when `∀ i, |b i| ^ 3 * ‖a i‖ ^ 3 / 4 ≤ L`. -/
theorem hasLipschitzHessianOn_ridgeLogisticObj {n p : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin p)) (b : Fin n → ℝ) (lam : ℝ)
    {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ i : Fin n, |b i| ^ 3 * ‖a i‖ ^ 3 / 4 ≤ L) :
    HasLipschitzHessianOn (ridgeLogisticObj a b lam) Set.univ L := by
  rw [hasLipschitzHessianOn_iff]
  intro x _ y _
  rw [hessianMatrix_ridgeLogisticObj, hessianMatrix_ridgeLogisticObj, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  by_cases hn : n = 0
  · subst hn
    simp only [CharP.cast_eq_zero, _root_.inv_zero, Finset.univ_eq_empty, Finset.sum_empty,
      sub_self, norm_zero, mul_zero]
    exact mul_nonneg hL0 (norm_nonneg _)
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ i : Fin n,
        ‖((b i ^ 2 * logisticWeight (b i * ⟪a i, x⟫_ℝ)) •
            Matrix.vecMulVec (a i).ofLp (a i).ofLp + lam • 1) -
          ((b i ^ 2 * logisticWeight (b i * ⟪a i, y⟫_ℝ)) •
            Matrix.vecMulVec (a i).ofLp (a i).ofLp + lam • 1)‖ ≤ L * ‖x - y‖ := fun i ↦ by
      have hdiff : ((b i ^ 2 * logisticWeight (b i * ⟪a i, x⟫_ℝ)) •
            Matrix.vecMulVec (a i).ofLp (a i).ofLp + lam • 1) -
          ((b i ^ 2 * logisticWeight (b i * ⟪a i, y⟫_ℝ)) •
            Matrix.vecMulVec (a i).ofLp (a i).ofLp + lam • 1) =
          (b i ^ 2 * (logisticWeight (b i * ⟪a i, x⟫_ℝ) -
            logisticWeight (b i * ⟪a i, y⟫_ℝ))) •
            Matrix.vecMulVec (a i).ofLp (a i).ofLp := by
        rw [add_sub_add_right_eq_sub, ← sub_smul, ← mul_sub]
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_mul, abs_sq]
      have hlip_w : |logisticWeight (b i * ⟪a i, x⟫_ℝ) - logisticWeight (b i * ⟪a i, y⟫_ℝ)| ≤
          (1 / 4) * (|b i| * ‖a i‖ * ‖x - y‖) := by
        refine (abs_logisticWeight_sub_le _ _).trans ?_
        have harg : |b i * ⟪a i, x⟫_ℝ - b i * ⟪a i, y⟫_ℝ| ≤ |b i| * ‖a i‖ * ‖x - y‖ := by
          rw [← mul_sub, ← inner_sub_right, abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (a i) (x - y)) (abs_nonneg _)
        exact mul_le_mul_of_nonneg_left harg (by norm_num)
      calc b i ^ 2 * |logisticWeight (b i * ⟪a i, x⟫_ℝ) - logisticWeight (b i * ⟪a i, y⟫_ℝ)| *
            ‖Matrix.vecMulVec (a i).ofLp (a i).ofLp‖
          ≤ (b i ^ 2 * ((1 / 4) * (|b i| * ‖a i‖ * ‖x - y‖))) * ‖a i‖ ^ 2 := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left hlip_w (sq_nonneg _))
              (l2_opNorm_vecMulVec_le (a i)) (norm_nonneg _) (by positivity)
        _ = (|b i| ^ 3 * ‖a i‖ ^ 3 / 4) * ‖x - y‖ := by
            rw [← sq_abs (b i)]; ring
        _ ≤ L * ‖x - y‖ := mul_le_mul_of_nonneg_right (hL i) (norm_nonneg _)
    calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, _‖
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖_‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
      _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (L * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i)
            (inv_nonneg.mpr hn_pos.le)
      _ = L * ‖x - y‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]

end RidgeLogisticObjective

/-! ### 2. Gram Factorizations (`Bᵀ B` and `n⁻¹ Bᵀ B`) -/

section RidgeGramFactorization

/-- Unregularized Gram factor `B(x) : Matrix (Fin n) (Fin p) ℝ` for Ridge Logistic Regression
with `λ = 0`, satisfying `∇² F(x) = n⁻¹ • B(x)ᵀ B(x)` and `∇² f_i(x) = B(x)_i ⊗ B(x)_i`. -/
def ridgeLogisticUnregGram {n p : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin p)) (b : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) : Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun i j ↦ (b i * Real.sqrt (logisticWeight (b i * ⟪a i, x⟫_ℝ))) * (a i).ofLp j

/-- Definitional entry formula of `ridgeLogisticUnregGram`. -/
@[simp, grind =]
theorem ridgeLogisticUnregGram_apply {n p : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin p))
    (b : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin p)) (i : Fin n) (j : Fin p) :
    ridgeLogisticUnregGram a b x i j =
      (b i * Real.sqrt (logisticWeight (b i * ⟪a i, x⟫_ℝ))) * (a i).ofLp j := by rfl

/-- Component Hessian identity `∇² f_i(x) = B(x)_i ⊗ B(x)_i` for `λ = 0`. -/
theorem hessianMatrix_ridgeLogisticComponent_zero_eq_vecMulVec {n p : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin p)) (b : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin p))
    (i : Fin n) :
    hessianMatrix (fun y ↦ ridgeLogisticComponent (a i) (b i) 0 y) x =
      Matrix.vecMulVec (ridgeLogisticUnregGram a b x i) (ridgeLogisticUnregGram a b x i) := by
  rw [hessianMatrix_ridgeLogisticComponent, zero_smul, add_zero]
  ext k l
  have hw := (logisticWeight_bounds (b i * ⟪a i, x⟫_ℝ)).1
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, ridgeLogisticUnregGram_apply, smul_eq_mul]
  calc b i ^ 2 * logisticWeight (b i * ⟪a i, x⟫_ℝ) * ((a i).ofLp k * (a i).ofLp l)
      = b i ^ 2 * Real.sqrt (logisticWeight (b i * ⟪a i, x⟫_ℝ)) ^ 2 *
          ((a i).ofLp k * (a i).ofLp l) := by rw [Real.sq_sqrt hw]
    _ = (b i * Real.sqrt (logisticWeight (b i * ⟪a i, x⟫_ℝ)) * (a i).ofLp k) *
          (b i * Real.sqrt (logisticWeight (b i * ⟪a i, x⟫_ℝ)) * (a i).ofLp l) := by ring

/-- Objective Hessian Gram identity `∇² F(x) = n⁻¹ • B(x)ᵀ * B(x)` for `λ = 0`. -/
theorem hessianMatrix_ridgeLogisticObj_zero_eq_gram {n p : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin p)) (b : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    hessianMatrix (ridgeLogisticObj a b 0) x =
      (n : ℝ)⁻¹ • ((ridgeLogisticUnregGram a b x)ᵀ * ridgeLogisticUnregGram a b x) := by
  rw [hessianMatrix_ridgeLogisticObj]
  ext k l
  simp only [Matrix.smul_apply, Matrix.sum_apply, zero_smul, add_zero, Matrix.mul_apply,
    Matrix.transpose_apply, ridgeLogisticUnregGram_apply, smul_eq_mul, Matrix.vecMulVec_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hw := (logisticWeight_bounds (b i * ⟪a i, x⟫_ℝ)).1
  calc b i ^ 2 * logisticWeight (b i * ⟪a i, x⟫_ℝ) * ((a i).ofLp k * (a i).ofLp l)
      = b i ^ 2 * Real.sqrt (logisticWeight (b i * ⟪a i, x⟫_ℝ)) ^ 2 *
          ((a i).ofLp k * (a i).ofLp l) := by rw [Real.sq_sqrt hw]
    _ = (b i * Real.sqrt (logisticWeight (b i * ⟪a i, x⟫_ℝ)) * (a i).ofLp k) *
          (b i * Real.sqrt (logisticWeight (b i * ⟪a i, x⟫_ℝ)) * (a i).ofLp l) := by ring

/-- Full `(n + p) × p` Gram factor `B_full(x)` for regularized Ridge Logistic Regression
(`0 ≤ lam`), stacking `(n : ℝ)⁻¹/² * ridgeLogisticUnregGram` over `(Real.sqrt lam) • 1`. -/
def ridgeLogisticFullGram {n p : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin p)) (b : Fin n → ℝ)
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin p)) : Matrix (Fin (n + p)) (Fin p) ℝ :=
  Matrix.of fun r j ↦ Fin.addCases
    (fun i ↦ Real.sqrt (n : ℝ)⁻¹ * ridgeLogisticUnregGram a b x i j)
    (fun k ↦ Real.sqrt lam * (1 : Matrix (Fin p) (Fin p) ℝ) k j) r

/-- Exact Hessian factorization
`hessianMatrix (ridgeLogisticObj a b lam) x = B_full(x)ᵀ * B_full(x)` when `0 ≤ lam`. -/
theorem hessianMatrix_ridgeLogisticObj_eq_fullGram {n p : ℕ} [NeZero n]
    (a : Fin n → EuclideanSpace ℝ (Fin p)) (b : Fin n → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (x : EuclideanSpace ℝ (Fin p)) :
    hessianMatrix (ridgeLogisticObj a b lam) x =
      (ridgeLogisticFullGram a b lam x)ᵀ * ridgeLogisticFullGram a b lam x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hgram0 := hessianMatrix_ridgeLogisticObj_zero_eq_gram a b x
  have hsplit : hessianMatrix (ridgeLogisticObj a b lam) x =
      hessianMatrix (ridgeLogisticObj a b 0) x + lam • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    rw [hessianMatrix_ridgeLogisticObj, hessianMatrix_ridgeLogisticObj]
    ext k l
    simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.add_apply,
      zero_smul, add_zero, smul_eq_mul]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
  rw [hsplit, hgram0]
  ext k l
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
    ridgeLogisticFullGram, Matrix.of_apply, Fin.sum_univ_add, Fin.addCases_left,
    Fin.addCases_right, smul_eq_mul]
  have h1 : ∑ i : Fin n,
      (Real.sqrt (n : ℝ)⁻¹ * ridgeLogisticUnregGram a b x i k) *
        (Real.sqrt (n : ℝ)⁻¹ * ridgeLogisticUnregGram a b x i l) =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        ridgeLogisticUnregGram a b x i k * ridgeLogisticUnregGram a b x i l := by
    calc ∑ i : Fin n,
          (Real.sqrt (n : ℝ)⁻¹ * ridgeLogisticUnregGram a b x i k) *
            (Real.sqrt (n : ℝ)⁻¹ * ridgeLogisticUnregGram a b x i l)
        = ∑ i : Fin n, (Real.sqrt (n : ℝ)⁻¹ ^ 2) *
            (ridgeLogisticUnregGram a b x i k * ridgeLogisticUnregGram a b x i l) := by
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (n : ℝ)⁻¹ * ∑ i : Fin n,
            ridgeLogisticUnregGram a b x i k * ridgeLogisticUnregGram a b x i l := by
          rw [Real.sq_sqrt (inv_nonneg.mpr hn_pos.le), ← Finset.mul_sum]
  have h2 : ∑ i : Fin p,
      (Real.sqrt lam * (1 : Matrix (Fin p) (Fin p) ℝ) i k) *
        (Real.sqrt lam * (1 : Matrix (Fin p) (Fin p) ℝ) i l) =
      lam * (1 : Matrix (Fin p) (Fin p) ℝ) k l := by
    calc ∑ i : Fin p,
          (Real.sqrt lam * (1 : Matrix (Fin p) (Fin p) ℝ) i k) *
            (Real.sqrt lam * (1 : Matrix (Fin p) (Fin p) ℝ) i l)
        = ∑ i : Fin p, Real.sqrt lam ^ 2 *
            ((1 : Matrix (Fin p) (Fin p) ℝ) k i * (1 : Matrix (Fin p) (Fin p) ℝ) i l) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [show (1 : Matrix (Fin p) (Fin p) ℝ) i k = (1 : Matrix (Fin p) (Fin p) ℝ) k i from
            Matrix.isSymm_one.apply k i]
          ring
      _ = lam * (1 : Matrix (Fin p) (Fin p) ℝ) k l := by
          rw [Real.sq_sqrt hlam, ← Finset.mul_sum, ← Matrix.mul_apply, Matrix.one_mul]
  rw [h1, h2]

/-- Measurability of `ridgeLogisticFullGram a b lam` as a function of `x`. -/
theorem measurable_ridgeLogisticFullGram {n p : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin p))
    (b : Fin n → ℝ) (lam : ℝ) : Measurable (ridgeLogisticFullGram a b lam) := by
  refine Measurable.of_eval_matrix _ fun r j ↦ ?_
  refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) r
  · simp only [ridgeLogisticFullGram, Matrix.of_apply, Fin.addCases_left,
      ridgeLogisticUnregGram_apply]
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin p) ↦
        Real.sqrt (n : ℝ)⁻¹ * (b i * Real.sqrt (logisticWeight (b i * ⟪a i, x⟫_ℝ)) *
          (a i).ofLp j) := by
      have hsig : Continuous fun t : ℝ ↦ logisticSigmoid t :=
        (continuous_const.add Real.continuous_exp).inv₀ fun t ↦
          (add_pos zero_lt_one (Real.exp_pos t)).ne'
      have hw : Continuous fun t : ℝ ↦ logisticWeight t := hsig.mul (continuous_const.sub hsig)
      have harg : Continuous fun x : EuclideanSpace ℝ (Fin p) ↦ b i * ⟪a i, x⟫_ℝ :=
        continuous_const.mul ((innerSL ℝ (a i)).continuous)
      have hw_x : Continuous fun x : EuclideanSpace ℝ (Fin p) ↦
          Real.sqrt (logisticWeight (b i * ⟪a i, x⟫_ℝ)) :=
        Real.continuous_sqrt.comp (hw.comp harg)
      exact continuous_const.mul ((continuous_const.mul hw_x).mul continuous_const)
    exact hcont.measurable
  · simp only [ridgeLogisticFullGram, Matrix.of_apply, Fin.addCases_right]
    exact measurable_const

end RidgeGramFactorization

/-! ### 3. Concrete `p = 2, n = 4` Non-Degenerate Joint-Satisfiability Witness -/

section ConcreteWitness

/-- Anisotropic `n = 4, p = 2` input vectors `![2, 0], ![-2, 0], ![0, 1], ![0, -1]`. -/
def ridgeWitnessA : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | ⟨0, _⟩ => WithLp.toLp 2 ![2, 0]
  | ⟨1, _⟩ => WithLp.toLp 2 ![-2, 0]
  | ⟨2, _⟩ => WithLp.toLp 2 ![0, 1]
  | ⟨3, _⟩ => WithLp.toLp 2 ![0, -1]

/-- Unit labels `b_i = 1` for the `n = 4, p = 2` Ridge Logistic Regression witness. -/
def ridgeWitnessB : Fin 4 → ℝ := fun _ ↦ 1

private lemma norm_sq_ridgeWitnessA (i : Fin 4) : ‖ridgeWitnessA i‖ ^ 2 ≤ 4 := by
  fin_cases i <;>
    · simp only [ridgeWitnessA, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
      norm_num

private lemma norm_ridgeWitnessA (i : Fin 4) : ‖ridgeWitnessA i‖ ≤ 2 := by
  have h := norm_sq_ridgeWitnessA i
  nlinarith [norm_nonneg (ridgeWitnessA i)]

private lemma cube_norm_ridgeWitnessA_le (i : Fin 4) :
    |ridgeWitnessB i| ^ 3 * ‖ridgeWitnessA i‖ ^ 3 / 4 ≤ 2 := by
  have h : ‖ridgeWitnessA i‖ ≤ 2 := norm_ridgeWitnessA i
  have hnn : 0 ≤ ‖ridgeWitnessA i‖ := norm_nonneg _
  have hcube : ‖ridgeWitnessA i‖ ^ 3 ≤ 8 := by
    calc ‖ridgeWitnessA i‖ ^ 3 = ‖ridgeWitnessA i‖ * ‖ridgeWitnessA i‖ * ‖ridgeWitnessA i‖ := by
          ring
      _ ≤ 2 * 2 * 2 := by gcongr
      _ = 8 := by norm_num
  simp only [ridgeWitnessB, abs_one, one_pow, one_mul]
  linarith

/-- Stationary gradient `gradient (ridgeLogisticObj ridgeWitnessA ridgeWitnessB lam) 0 = 0`. -/
theorem gradient_ridgeWitness_zero (lam : ℝ) :
    gradient (ridgeLogisticObj ridgeWitnessA ridgeWitnessB lam) 0 = 0 := by
  rw [gradient_ridgeLogisticObj]
  ext k
  fin_cases k <;>
    simp [ridgeWitnessA, ridgeWitnessB, Fin.sum_univ_four, PiLp.smul_apply, smul_eq_mul]

/-- `0` is a global (hence local) minimizer of `ridgeLogisticObj ridgeWitnessA ridgeWitnessB lam`
for `0 ≤ lam`. -/
theorem isLocalMin_ridgeWitness_zero {lam : ℝ} (hlam : 0 ≤ lam) :
    IsLocalMin (ridgeLogisticObj ridgeWitnessA ridgeWitnessB lam) 0 := by
  have hconv := convexOn_ridgeLogisticObj ridgeWitnessA ridgeWitnessB lam hlam
  have hdiff : DifferentiableAt ℝ (ridgeLogisticObj ridgeWitnessA ridgeWitnessB lam) 0 :=
    (contDiff_ridgeLogisticObj ridgeWitnessA ridgeWitnessB lam).differentiable (by simp) 0
  have hmin_on : IsMinOn (ridgeLogisticObj ridgeWitnessA ridgeWitnessB lam) Set.univ 0 := by
    intro y _
    have htan := hconv.inner_gradient_sub_le hdiff y
    rw [gradient_ridgeWitness_zero lam, inner_zero_left] at htan
    exact sub_nonneg.mp htan
  exact hmin_on.isLocalMin Filter.univ_mem

/-- Exact anisotropic Hessian at `0`: `Matrix.diagonal ![1 / 2 + lam, 1 / 8 + lam]`. -/
theorem hessianMatrix_ridgeWitness_zero (lam : ℝ) :
    hessianMatrix (ridgeLogisticObj ridgeWitnessA ridgeWitnessB lam) 0 =
      Matrix.diagonal ![1 / 2 + lam, 1 / 8 + lam] := by
  rw [hessianMatrix_ridgeLogisticObj]
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [ridgeWitnessA, ridgeWitnessB, Fin.sum_univ_four, logisticWeight_zero] <;>
    ring

/-- Joint satisfiability of the standing assumptions on `ridgeWitnessA, ridgeWitnessB` with
`lam = 1`, `K = 2`, `σ = 1`, `L = 2`, `xStar = 0`, `U = Set.univ`. -/
theorem ridgeWitness_standing_assumptions :
    let F := ridgeLogisticObj ridgeWitnessA ridgeWitnessB 1
    let f : Fin 4 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun i x ↦ ridgeLogisticComponent (ridgeWitnessA i) (ridgeWitnessB i) 1 x
    (∀ i : Fin 4, ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))), ContDiffAt ℝ 2 (f i) y) ∧
      (∀ i : Fin 4, ∀ y : EuclideanSpace ℝ (Fin 2), (hessianMatrix (f i) y).PosSemidef) ∧
      IsLocalMin F 0 ∧
      (∀ y : EuclideanSpace ℝ (Fin 2), HasComponentHessianBound f y 2) ∧
      (∀ y : EuclideanSpace ℝ (Fin 2), HasMinHessianEig F y 1) ∧
      HasLipschitzHessianOn F Set.univ 2 := by
  refine ⟨fun i y _ ↦ ((contDiff_ridgeLogisticComponent _ _ _).contDiffAt).of_le (by simp),
    fun i y ↦ posSemidef_hessianMatrix_ridgeLogisticComponent _ _ 1 zero_le_one y,
    isLocalMin_ridgeWitness_zero zero_le_one,
    fun y ↦ hasComponentHessianBound_ridgeLogistic ridgeWitnessA ridgeWitnessB 1 zero_le_one
      (fun i ↦ by have h := norm_sq_ridgeWitnessA i; simp [ridgeWitnessB]; linarith) y,
    fun y ↦ hasMinHessianEig_ridgeLogisticObj ridgeWitnessA ridgeWitnessB 1 zero_le_one y,
    hasLipschitzHessianOn_ridgeLogisticObj ridgeWitnessA ridgeWitnessB 1 (by norm_num)
      cube_norm_ridgeWitnessA_le⟩

private lemma log_eight_lt_three : Real.log (2 * (2 : ℝ) / (1 / 2 : ℝ)) < 3 := by
  have he8 : (8 : ℝ) < Real.exp 3 := by
    have h27 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hpow : (2.7 : ℝ) ^ 3 < Real.exp 1 ^ 3 := by gcongr
    have hexp3 : Real.exp 1 ^ 3 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    linarith [show (8 : ℝ) < (2.7 : ℝ) ^ 3 by norm_num]
  have heq : 2 * (2 : ℝ) / (1 / 2 : ℝ) = 8 := by norm_num
  rw [heq, Real.log_lt_iff_lt_exp (by norm_num)]
  exact he8

/-- Concrete non-vacuity witness instantiating `reSubNewton`, `regSubNewton`, `newSamp`, and
`inexactSubsampled` on the anisotropic `p = 2, n = 4` Ridge Logistic Regression objective at
`xStar = 0`. -/
theorem ridgeWitness_main_theorems_instantiated (T : ℕ) :
    let F := ridgeLogisticObj ridgeWitnessA ridgeWitnessB 1
    let f : Fin 4 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun i x ↦ ridgeLogisticComponent (ridgeWitnessA i) (ridgeWitnessB i) 1 x
    let Hstar := hessianMatrix F 0
    let M := max ‖Hstar‖ ‖Hstar⁻¹‖
    (∃ r₀ > 0, ∃ r₁ > 0, r₀ ≤ r₁ ∧
      ∀ {x₀ : EuclideanSpace ℝ (Fin 2)}, x₀ ∈ Metric.ball 0 r₀ →
        (1 - (1 / 2 : ℝ)) ^ T ≤
          (Measure.pi (fun _ : Fin T ↦ uniformIndexProductMeasure 4 3200)).real
            {ω : Fin T → Fin 3200 → Fin 4 | ∀ t : Fin T,
              let xt := reSubNewtonTraj f x₀ (fun y ↦ (1 / 4 : ℝ) * ‖gradient F y‖) ω
                t.1 t.isLt.le
              let xnext := reSubNewtonTraj f x₀ (fun y ↦ (1 / 4 : ℝ) * ‖gradient F y‖) ω
                (t.1 + 1) t.isLt
              HasLinearQuadraticStep Hstar xt xnext 0 (1 / 4) (14 * 2 * M ^ 2)}) ∧
      (∃ r₀ > 0, ∃ r₁ > 0, r₀ ≤ r₁ ∧
        ∀ {x₀ : EuclideanSpace ℝ (Fin 2)}, x₀ ∈ Metric.ball 0 r₀ →
          (1 - (1 / 2 : ℝ)) ^ T ≤
            (Measure.pi (fun _ : Fin T ↦ uniformIndexProductMeasure 4 3200)).real
              {ω : Fin T → Fin 3200 → Fin 4 | ∀ t : Fin T,
                let stepDir := fun y ω ↦
                  (regSubHessian (subsampledHessian f y ω) 1)⁻¹.toEuclideanLin (gradient F y)
                let xt := adaptiveIterTraj stepDir x₀ ω t.1 t.isLt.le
                let xnext := adaptiveIterTraj stepDir x₀ ω (t.1 + 1) t.isLt
                HasLinearQuadraticStep Hstar xt xnext 0
                  (1 - (1 - 2 * (4 * 2 * Real.sqrt (Real.log (2 * 2 / (1 / 2 : ℝ)) / 3200))) /
                    (2 + 1))
                  (14 * 2 * M ^ 2)}) ∧
      (∃ r₀ > 0, ∃ r₁ > 0, r₀ ≤ r₁ ∧
        ∀ {x₀ : EuclideanSpace ℝ (Fin 2)}, x₀ ∈ Metric.ball 0 r₀ →
          (1 - (1 / 2 : ℝ)) ^ T ≤
            (Measure.pi (fun _ : Fin T ↦ uniformIndexProductMeasure 4 3200)).real
              {ω : Fin T → Fin 3200 → Fin 4 | ∀ t : Fin T,
                let r : Fin 2 := ⟨0, by decide⟩
                let stepDir := fun y ω ↦
                  (newSampHessian (subsampledHessian f y ω) r (1 : ℝ))⁻¹.toEuclideanLin
                    (gradient F y)
                let xt := adaptiveIterTraj stepDir x₀ ω t.1 t.isLt.le
                let xnext := adaptiveIterTraj stepDir x₀ ω (t.1 + 1) t.isLt
                HasLinearQuadraticStep Hstar xt xnext 0
                  (1 - (1 : ℝ) * (1 - 2 * (4 * 2 *
                    Real.sqrt (Real.log (2 * 2 / (1 / 2 : ℝ)) / 3200))) / 2)
                  (14 * 2 * M ^ 2)}) ∧
      (∃ δ > 0, ∀ {x v : ℕ → EuclideanSpace ℝ (Fin 2)} {H : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
          {ε₀ : ℕ → ℝ},
          x 0 ∈ Metric.ball 0 δ → (∀ t, IsUnit (H t)) → (∀ t, 0 ≤ ε₀ t) →
          (∀ t, ‖(H t).toEuclideanLin (v t) - gradient F (x t)‖ ≤ ε₀ t * ‖gradient F (x t)‖) →
          (∀ t, ε₀ t + (1 + ε₀ t) * ‖(hessianMatrix F (x t) - H t) * (H t)⁻¹‖ ≤ (1 / 2 : ℝ)) →
          (∀ t, x (t + 1) = x t - v t) →
          Tendsto x atTop (𝓝 0) ∧ ConvergesLinearly Hstar x 0) := by
  dsimp only
  have hstand := ridgeWitness_standing_assumptions
  obtain ⟨hf_c2, hpsd, hmin, hK, hσ, hLip⟩ := hstand
  have hf_eq : finiteSumObj (fun i x ↦
      ridgeLogisticComponent (ridgeWitnessA i) (ridgeWitnessB i) 1 x) =
      ridgeLogisticObj ridgeWitnessA ridgeWitnessB 1 :=
    (ridgeLogisticObj_eq_finiteSumObj _ _ _).symm
  have hlog8 := log_eight_lt_three
  have hcard1 : 16 * (2 : ℝ) ^ 2 * Real.log (2 * (2 : ℝ) / (1 / 2 : ℝ)) /
      ((1 : ℝ) ^ 2 * (1 / 4 : ℝ) ^ 2) ≤ (3200 : ℕ) := by
    norm_num at hlog8 ⊢; nlinarith
  have hcard2 : 64 * (2 : ℝ) ^ 2 * Real.log (2 * (2 : ℝ) / (1 / 2 : ℝ)) / (1 : ℝ) ^ 2 <
      ((3200 : ℕ) : ℝ) := by
    norm_num at hlog8 ⊢; nlinarith
  have hmin' : IsLocalMin (finiteSumObj fun i x ↦
      ridgeLogisticComponent (ridgeWitnessA i) (ridgeWitnessB i) 1 x) 0 := by
    rw [hf_eq]; exact hmin
  have hK' : ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
      HasComponentHessianBound (fun i x ↦
        ridgeLogisticComponent (ridgeWitnessA i) (ridgeWitnessB i) 1 x) y 2 := fun y _ ↦ hK y
  have hσ' : ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
      HasMinHessianEig (finiteSumObj fun i x ↦
        ridgeLogisticComponent (ridgeWitnessA i) (ridgeWitnessB i) 1 x) y 1 := by
    intro y _; rw [hf_eq]; exact hσ y
  have hLip' : HasLipschitzHessianOn (finiteSumObj fun i x ↦
      ridgeLogisticComponent (ridgeWitnessA i) (ridgeWitnessB i) 1 x) Set.univ 2 := by
    rw [hf_eq]; exact hLip
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨r₀, hr₀, r₁, hr₁, hle, -, hprob⟩ :=
      reSubNewton_finiteHorizon_linearQuadratic_probReal (T := T) (sCard := 3200)
        (γbar := (1 / 4 : ℝ)) Filter.univ_mem hmin' hf_c2 hK' (by norm_num) hσ' (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hLip'
        hcard1 (fun y _ ↦ mul_nonneg (by norm_num) (norm_nonneg _))
        (fun y _ hg0 ↦ mul_pos (by norm_num) (norm_pos_iff.mpr hg0)) (fun y _ ↦ le_rfl)
    refine ⟨r₀, hr₀, r₁, hr₁, hle, fun {x₀} hx₀ ↦ ?_⟩
    simpa [hf_eq] using hprob hx₀
  · obtain ⟨r₀, hr₀, r₁, hr₁, hle, -, hprob⟩ :=
      regSubNewton_finiteHorizon_linearQuadratic_probReal (T := T) (sCard := 3200)
        (α := (1 : ℝ)) Filter.univ_mem hmin' hf_c2 (fun i y _ ↦ hpsd i y) hK' (by norm_num)
        hσ' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hLip'
        (by omega) hcard2
    refine ⟨r₀, hr₀, r₁, hr₁, hle, fun {x₀} hx₀ ↦ ?_⟩
    simpa [hf_eq] using hprob hx₀
  · obtain ⟨r₀, hr₀, r₁, hr₁, hle, -, hprob⟩ :=
      newSamp_finiteHorizon_linearQuadratic_probReal (T := T) (sCard := 3200)
        (r := ⟨0, by decide⟩) (η := (1 : ℝ)) Filter.univ_mem hmin' hf_c2
        (fun i y _ ↦ hpsd i y) hK' (by norm_num) hσ' (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) le_rfl (by norm_num) hLip' (by omega) hcard2
    refine ⟨r₀, hr₀, r₁, hr₁, hle, fun {x₀} hx₀ ↦ ?_⟩
    simpa [hf_eq] using hprob hx₀
  · have hF_diff : ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
        DifferentiableAt ℝ (ridgeLogisticObj ridgeWitnessA ridgeWitnessB 1) y := fun y _ ↦
      (contDiff_ridgeLogisticObj _ _ _).differentiable (by simp) y
    have hg_diff : ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
        DifferentiableAt ℝ (gradient (ridgeLogisticObj ridgeWitnessA ridgeWitnessB 1)) y :=
      fun y _ ↦ (((contDiff_ridgeLogisticObj _ _ _).contDiffAt (x := y)).of_le
        (by simp) |>.hasFDerivAt_gradient).differentiableAt
    have hcont : ContinuousOn (hessianMatrix (ridgeLogisticObj ridgeWitnessA ridgeWitnessB 1))
        Set.univ :=
      continuousOn_hessianMatrix_of_contDiffOn isOpen_univ
        ((contDiff_ridgeLogisticObj _ _ _).contDiffOn.of_le (by simp))
    have hpos : (hessianMatrix (ridgeLogisticObj ridgeWitnessA ridgeWitnessB 1) 0).PosDef :=
      posDef_hessianMatrix_ridgeLogisticObj _ _ 1 zero_lt_one 0
    exact inexactSubsampled_linear Filter.univ_mem hmin hF_diff hg_diff hcont hpos (by norm_num)

/-- Concrete non-vacuity witness instantiating `corRandSamp_finiteHorizon_probReal`,
`reSkeNewton_finiteHorizon_probReal`, `subNewton_finiteHorizon_probReal`,
`sketchNewton_finiteHorizon_probReal`, and `subGradient_linear` on the `p = 2, n = 4`
Ridge Logistic Regression objective (using `ridgeLogisticFullGram` and `ridgeLogisticUnregGram`). -/
theorem ridgeWitness_gram_and_variants_instantiated (T : ℕ) :
    let F0 := ridgeLogisticObj ridgeWitnessA ridgeWitnessB 0
    let f0 : Fin 4 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun i x ↦ ridgeLogisticComponent (ridgeWitnessA i) (ridgeWitnessB i) 0 x
    let F1 := ridgeLogisticObj ridgeWitnessA ridgeWitnessB 1
    let f1 : Fin 4 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun i x ↦ ridgeLogisticComponent (ridgeWitnessA i) (ridgeWitnessB i) 1 x
    let B1 := ridgeLogisticFullGram ridgeWitnessA ridgeWitnessB 1
    (∃ r₀ > 0, ∃ r₁ > 0, r₀ ≤ r₁ ∧ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r₁ ⊆
        Metric.ball 0 (1 / 32) ∧
      ∀ {x₀ : EuclideanSpace ℝ (Fin 2)}, x₀ ∈ Metric.ball 0 r₀ →
        (1 - (1 / 2 : ℝ)) ^ T ≤
          (Measure.pi (fun _ : Fin T ↦ uniformIndexProductMeasure 4 1000)).real
            {ω : Fin T → Fin 1000 → Fin 4 |
              (∀ t : Fin T,
                let xt := reSubNewtonTraj f0 x₀ (fun y ↦ (1 / 4 : ℝ) * ‖gradient F0 y‖) ω
                  t.1 t.isLt.le
                let xnext := reSubNewtonTraj f0 x₀ (fun y ↦ (1 / 4 : ℝ) * ‖gradient F0 y‖) ω
                  (t.1 + 1) t.isLt
                let Ht := subsampledHessian f0 xt (ω t)
                xt ∈ Metric.ball 0 r₁ ∧ Ht.PosDef ∧
                  (1 - (1 / 4 : ℝ)) • hessianMatrix F0 xt ≤ Ht ∧
                  Ht ≤ (1 + (1 / 4 : ℝ)) • hessianMatrix F0 xt ∧
                  (0 < (1 / 4 : ℝ) * ‖gradient F0 xt‖ →
                    refinedInnerIterCount F0 Ht xt ((1 / 4 : ℝ) * ‖gradient F0 xt‖) ≤
                      refineStopBound 1 (1 / 16) (1 / 4) ((1 / 4 : ℝ) * ‖gradient F0 xt‖)
                        ‖gradient F0 xt‖) ∧
                  ‖inexactResidual F0 xt
                    (refinedNewtonDir F0 Ht xt ((1 / 4 : ℝ) * ‖gradient F0 xt‖))‖ ≤
                    (1 / 4 : ℝ) * ‖gradient F0 xt‖ ∧
                  xnext = xt - refinedNewtonDir F0 Ht xt ((1 / 4 : ℝ) * ‖gradient F0 xt‖)) ∧
              ∀ t : Fin T,
                let xt := reSubNewtonTraj f0 x₀ (fun y ↦ (1 / 4 : ℝ) * ‖gradient F0 y‖) ω
                  t.1 t.isLt.le
                let xnext := reSubNewtonTraj f0 x₀ (fun y ↦ (1 / 4 : ℝ) * ‖gradient F0 y‖) ω
                  (t.1 + 1) t.isLt
                starNorm (hessianMatrix F0 0) (xnext - 0) ≤
                  ((1 / 4 : ℝ) + 6 * max ‖hessianMatrix F0 0‖ ‖(hessianMatrix F0 0)⁻¹‖ *
                    (1 - (1 / 4 : ℝ)) /
                    (12 * max ‖hessianMatrix F0 0‖ ‖(hessianMatrix F0 0)⁻¹‖ + 1)) *
                    starNorm (hessianMatrix F0 0) (xt - 0)}) ∧
      (∃ r₀ > 0, ∃ r₁ > 0, r₀ ≤ r₁ ∧
        ∀ {x₀ : EuclideanSpace ℝ (Fin 2)}, x₀ ∈ Metric.ball 0 r₀ →
          (1 - (1 / 2 : ℝ)) ^ T ≤
            (Measure.pi (fun _ : Fin T ↦ uniformIndexProductMeasure 4 3200)).real
              {ω : Fin T → Fin 3200 → Fin 4 | ∀ t : Fin T,
                let xt := subNewtonTraj f1 x₀ ω t.1 t.isLt.le
                let xnext := subNewtonTraj f1 x₀ ω (t.1 + 1) t.isLt
                xt ∈ Metric.ball 0 r₁ ∧
                  (subsampledHessian f1 xt (ω t)).PosDef ∧
                  ‖(hessianMatrix F1 xt - subsampledHessian f1 xt (ω t)) *
                    (subsampledHessian f1 xt (ω t))⁻¹‖ ≤ (1 / 4 : ℝ) / (1 - (1 / 4 : ℝ)) ∧
                  xnext = xt - (subsampledHessian f1 xt (ω t))⁻¹.toEuclideanLin
                    (gradient F1 xt) ∧
                  starNorm (hessianMatrix F1 0) (xnext - 0) ≤
                    ((1 / 4 : ℝ) / (1 - (1 / 4 : ℝ)) +
                      6 * max ‖hessianMatrix F1 0‖ ‖(hessianMatrix F1 0)⁻¹‖ *
                        (1 - (1 / 4 : ℝ) / (1 - (1 / 4 : ℝ))) /
                        (12 * max ‖hessianMatrix F1 0‖ ‖(hessianMatrix F1 0)⁻¹‖ + 1)) *
                      starNorm (hessianMatrix F1 0) (xt - 0)}) ∧
      (∃ r₀ > 0, ∃ r₁ > 0, r₀ ≤ r₁ ∧
        ∀ {x₀ : EuclideanSpace ℝ (Fin 2)}, x₀ ∈ Metric.ball 0 r₀ →
          (1 - (1 / 2 : ℝ)) ^ T ≤
            (Measure.pi (fun _ : Fin T ↦ uniformIndexProductMeasure 6 1)).real
              {ω : Fin T → Fin 1 → Fin 6 |
                (∀ t : Fin T,
                  let xt := reSkeNewtonTraj F1 B1 (fun _ _ ↦ (1 : Matrix (Fin 6) (Fin 6) ℝ)) x₀
                    (fun y ↦ (1 / 4 : ℝ) * ‖gradient F1 y‖) ω t.1 t.isLt.le
                  let xnext := reSkeNewtonTraj F1 B1 (fun _ _ ↦ (1 : Matrix (Fin 6) (Fin 6) ℝ))
                    x₀ (fun y ↦ (1 / 4 : ℝ) * ‖gradient F1 y‖) ω (t.1 + 1) t.isLt
                  let Ht := reSkeNewtonHessian (B1 xt) (1 : Matrix (Fin 6) (Fin 6) ℝ)
                  xt ∈ Metric.ball 0 r₁ ∧ Ht.PosDef ∧
                    ‖inexactResidual F1 xt (refinedNewtonDir F1 Ht xt
                      ((1 / 4 : ℝ) * ‖gradient F1 xt‖))‖ ≤ (1 / 4 : ℝ) * ‖gradient F1 xt‖ ∧
                    xnext = xt - refinedNewtonDir F1 Ht xt ((1 / 4 : ℝ) * ‖gradient F1 xt‖)) ∧
                ∀ t : Fin T,
                  let xt := reSkeNewtonTraj F1 B1 (fun _ _ ↦ (1 : Matrix (Fin 6) (Fin 6) ℝ)) x₀
                    (fun y ↦ (1 / 4 : ℝ) * ‖gradient F1 y‖) ω t.1 t.isLt.le
                  let xnext := reSkeNewtonTraj F1 B1 (fun _ _ ↦ (1 : Matrix (Fin 6) (Fin 6) ℝ))
                    x₀ (fun y ↦ (1 / 4 : ℝ) * ‖gradient F1 y‖) ω (t.1 + 1) t.isLt
                  starNorm (hessianMatrix F1 0) (xnext - 0) ≤
                    ((1 / 4 : ℝ) + 6 * max ‖hessianMatrix F1 0‖ ‖(hessianMatrix F1 0)⁻¹‖ *
                      (1 - (1 / 4 : ℝ)) /
                      (12 * max ‖hessianMatrix F1 0‖ ‖(hessianMatrix F1 0)⁻¹‖ + 1)) *
                      starNorm (hessianMatrix F1 0) (xt - 0)}) ∧
      (∃ r₀ > 0, ∃ r₁ > 0, r₀ ≤ r₁ ∧
        ∀ {x₀ : EuclideanSpace ℝ (Fin 2)}, x₀ ∈ Metric.ball 0 r₀ →
          (1 - (1 / 2 : ℝ)) ^ T ≤
            (Measure.pi (fun _ : Fin T ↦ uniformIndexProductMeasure 6 1)).real
              {ω : Fin T → Fin 1 → Fin 6 | ∀ t : Fin T,
                let xt := sketchNewtonTraj F1 B1 (fun _ _ ↦ (1 : Matrix (Fin 6) (Fin 6) ℝ)) x₀
                  ω t.1 t.isLt.le
                let xnext := sketchNewtonTraj F1 B1 (fun _ _ ↦ (1 : Matrix (Fin 6) (Fin 6) ℝ))
                  x₀ ω (t.1 + 1) t.isLt
                let Ht := reSkeNewtonHessian (B1 xt) (1 : Matrix (Fin 6) (Fin 6) ℝ)
                xt ∈ Metric.ball 0 r₁ ∧ Ht.PosDef ∧
                  xnext = xt - Ht⁻¹.toEuclideanLin (gradient F1 xt) ∧
                  starNorm (hessianMatrix F1 0) (xnext - 0) ≤
                    ((1 / 4 : ℝ) / (1 - (1 / 4 : ℝ)) +
                      6 * max ‖hessianMatrix F1 0‖ ‖(hessianMatrix F1 0)⁻¹‖ *
                        (1 - (1 / 4 : ℝ) / (1 - (1 / 4 : ℝ))) /
                        (12 * max ‖hessianMatrix F1 0‖ ‖(hessianMatrix F1 0)⁻¹‖ + 1)) *
                      starNorm (hessianMatrix F1 0) (xt - 0)}) ∧
      (∃ δ > 0, ∀ {x g : ℕ → EuclideanSpace ℝ (Fin 2)} {H : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
          {ε₀ : ℕ → ℝ},
          x 0 ∈ Metric.ball 0 δ → (∀ t, IsUnit (H t)) → (∀ t, 0 ≤ ε₀ t) →
          (∀ t, ‖g t - gradient F1 (x t)‖ ≤ ε₀ t * ‖gradient F1 (x t)‖) →
          (∀ t, ε₀ t * ‖hessianMatrix F1 (x t) * (H t)⁻¹‖ +
              ‖(hessianMatrix F1 (x t) - H t) * (H t)⁻¹‖ ≤ (1 / 2 : ℝ)) →
          (∀ t, x (t + 1) = x t - (H t)⁻¹.toEuclideanLin (g t)) →
          Tendsto x atTop (𝓝 0) ∧ ConvergesLinearly (hessianMatrix F1 0) x 0) := by
  dsimp only
  have hF0_eq : finiteSumObj (fun i x ↦
      ridgeLogisticComponent (ridgeWitnessA i) (ridgeWitnessB i) 0 x) =
      ridgeLogisticObj ridgeWitnessA ridgeWitnessB 0 :=
    (ridgeLogisticObj_eq_finiteSumObj _ _ _).symm
  have hF1_eq : finiteSumObj (fun i x ↦
      ridgeLogisticComponent (ridgeWitnessA i) (ridgeWitnessB i) 1 x) =
      ridgeLogisticObj ridgeWitnessA ridgeWitnessB 1 :=
    (ridgeLogisticObj_eq_finiteSumObj _ _ _).symm
  have hlog8 := log_eight_lt_three
  have hF1_diff : ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
      DifferentiableAt ℝ (ridgeLogisticObj ridgeWitnessA ridgeWitnessB 1) y := fun y _ ↦
    (contDiff_ridgeLogisticObj _ _ _).differentiable (by simp) y
  have hg1_diff : ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
      DifferentiableAt ℝ (gradient (ridgeLogisticObj ridgeWitnessA ridgeWitnessB 1)) y := fun y _ ↦
    (((contDiff_ridgeLogisticObj _ _ _).contDiffAt (x := y)).of_le
      (by simp) |>.hasFDerivAt_gradient).differentiableAt
  have hcont1 : ContinuousOn (hessianMatrix (ridgeLogisticObj ridgeWitnessA ridgeWitnessB 1))
      Set.univ :=
    continuousOn_hessianMatrix_of_contDiffOn isOpen_univ
      ((contDiff_ridgeLogisticObj _ _ _).contDiffOn.of_le (by simp))
  have hpos1 : (hessianMatrix (ridgeLogisticObj ridgeWitnessA ridgeWitnessB 1) 0).PosDef :=
    posDef_hessianMatrix_ridgeLogisticObj _ _ 1 zero_lt_one 0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hf0_c2 : ∀ i : Fin 4, ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 32),
        ContDiffAt ℝ 2 (fun x ↦ ridgeLogisticComponent (ridgeWitnessA i) (ridgeWitnessB i) 0 x) y :=
      fun i y _ ↦ ((contDiff_ridgeLogisticComponent _ _ _).contDiffAt).of_le (by simp)
    have hK0 : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 32),
        ‖hessianMatrix (finiteSumObj fun i x ↦
          ridgeLogisticComponent (ridgeWitnessA i) (ridgeWitnessB i) 0 x) y‖ ≤ 1 := by
      intro y _
      have hcb : HasComponentHessianBound
          (fun i x ↦ ridgeLogisticComponent (ridgeWitnessA i) (ridgeWitnessB i) 0 x) y 1 :=
        hasComponentHessianBound_ridgeLogistic ridgeWitnessA ridgeWitnessB 0 le_rfl
          (fun i ↦ by have h := norm_sq_ridgeWitnessA i; simp [ridgeWitnessB]; linarith) y
      exact hcb.norm_hessianMatrix_finiteSumObj_le zero_le_one
        (fun i ↦ Filter.Eventually.of_forall fun z ↦
          (contDiff_ridgeLogisticComponent _ _ _).differentiable (by simp) z)
        (fun i ↦ (((contDiff_ridgeLogisticComponent _ _ _).contDiffAt (x := y)).of_le
          (by simp) |>.hasFDerivAt_gradient).differentiableAt)
    have hLip0 := hasLipschitzHessianOn_ridgeLogisticObj ridgeWitnessA ridgeWitnessB 0
      (by norm_num) cube_norm_ridgeWitnessA_le
    have hσ0 : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 32),
        HasMinHessianEig (finiteSumObj fun i x ↦
          ridgeLogisticComponent (ridgeWitnessA i) (ridgeWitnessB i) 0 x) y (1 / 16) := by
      intro y hy
      rw [hF0_eq]
      have hFy_symm : (hessianMatrix (ridgeLogisticObj ridgeWitnessA ridgeWitnessB 0) y).IsSymm :=
        contDiffAt_isSymm_hessianMatrix
          ((contDiff_ridgeLogisticObj _ _ _).contDiffAt.of_le (by simp))
      have hF0_symm : (hessianMatrix (ridgeLogisticObj ridgeWitnessA ridgeWitnessB 0) 0).IsSymm :=
        contDiffAt_isSymm_hessianMatrix
          ((contDiff_ridgeLogisticObj _ _ _).contDiffAt.of_le (by simp))
      have hweyl := (Matrix.isHermitian_iff_isSymm.mpr hF0_symm).abs_minEigenvalue_sub_le_l2_opNorm
        (Matrix.isHermitian_iff_isSymm.mpr hFy_symm)
      rw [← lambdaMin_eq_minEigenvalue, ← lambdaMin_eq_minEigenvalue, norm_sub_rev] at hweyl
      have hdiff_y0 : ‖hessianMatrix (ridgeLogisticObj ridgeWitnessA ridgeWitnessB 0) y -
          hessianMatrix (ridgeLogisticObj ridgeWitnessA ridgeWitnessB 0) 0‖ ≤ 1 / 16 := by
        have hlip := (hasLipschitzHessianOn_iff.mp hLip0) y (Set.mem_univ y) 0 (Set.mem_univ 0)
        have hy_norm : ‖y - 0‖ < 1 / 32 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
        linarith
      have hmin0 : (1 / 8 : ℝ) ≤
          (hessianMatrix (ridgeLogisticObj ridgeWitnessA ridgeWitnessB 0) 0).lambdaMin := by
        rw [hF0_symm.le_lambdaMin_iff_smul_one_le, hessianMatrix_ridgeWitness_zero, Matrix.le_iff]
        refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
        · ext i j; fin_cases i <;> fin_cases j <;> simp
        · simp [Fin.sum_univ_two, dotProduct, mulVec]; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      rw [hasMinHessianEig_iff]
      linarith [(abs_le.mp (hweyl.trans hdiff_y0)).2]
    have hcoh : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 32),
        3 * matrixCoherence (ridgeLogisticUnregGram ridgeWitnessA ridgeWitnessB y) *
          (2 : ℝ) * Real.log (2 * (2 : ℝ) / (1 / 2 : ℝ)) / (1 / 4 : ℝ) ^ 2 ≤
          ((1000 : ℕ) : ℝ) := by
      intro y hy
      have hB_inj : Function.Injective
          (ridgeLogisticUnregGram ridgeWitnessA ridgeWitnessB y).toEuclideanLin :=
        injective_toEuclideanLin_of_hessianMatrix_eq_smul_transpose_mul
          (by rw [hF0_eq]; exact hessianMatrix_ridgeLogisticObj_zero_eq_gram _ _ y)
          (hσ0 y hy) (by norm_num)
      have hG_pd : ((ridgeLogisticUnregGram ridgeWitnessA ridgeWitnessB y)ᵀ *
          ridgeLogisticUnregGram ridgeWitnessA ridgeWitnessB y).PosDef := by
        have hG_herm : ((ridgeLogisticUnregGram ridgeWitnessA ridgeWitnessB y)ᵀ *
            ridgeLogisticUnregGram ridgeWitnessA ridgeWitnessB y).IsHermitian := by
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
            Matrix.isHermitian_conjTranspose_mul_self
              (ridgeLogisticUnregGram ridgeWitnessA ridgeWitnessB y)
        refine Matrix.PosDef.of_dotProduct_mulVec_pos hG_herm fun v hv ↦ ?_
        let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 v
        have hw0 : w ≠ 0 := fun h0 ↦ hv (by simpa [w] using congrArg WithLp.ofLp h0)
        have hBw : (ridgeLogisticUnregGram ridgeWitnessA ridgeWitnessB y).toEuclideanLin w ≠ 0 :=
          fun h0 ↦ hw0 (hB_inj (h0.trans (map_zero _).symm))
        have hnorm_sq :
            ‖(ridgeLogisticUnregGram ridgeWitnessA ridgeWitnessB y).toEuclideanLin w‖ ^ 2 =
            v ⬝ᵥ ((ridgeLogisticUnregGram ridgeWitnessA ridgeWitnessB y)ᵀ *
              ridgeLogisticUnregGram ridgeWitnessA ridgeWitnessB y) *ᵥ v := by
          let B0 := ridgeLogisticUnregGram ridgeWitnessA ridgeWitnessB y
          have h1 := B0.inner_toEuclideanLin_toEuclideanLin (1 : Matrix (Fin 4) (Fin 4) ℝ) w
          simp only [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial] at h1
          have hid : (1 : Matrix (Fin 4) (Fin 4) ℝ).toEuclideanLin (B0.toEuclideanLin w) =
              B0.toEuclideanLin w := by
            ext i; simp [Matrix.toEuclideanLin]
          rw [hid, real_inner_self_eq_norm_sq, ← Matrix.toEuclideanCLM_apply,
            Matrix.inner_toEuclideanCLM] at h1
          simpa [B0, w] using h1
        rw [star_trivial, ← hnorm_sq]
        exact sq_pos_of_pos (norm_pos_iff.mpr hBw)
      have hP_le : ∀ i : Fin 4, matrixLeverageScore
          (ridgeLogisticUnregGram ridgeWitnessA ridgeWitnessB y) i ≤ 1 := fun i ↦ by
        let B := ridgeLogisticUnregGram ridgeWitnessA ridgeWitnessB y
        have hdet : IsUnit (Bᵀ * B).det := (Matrix.isUnit_iff_isUnit_det _).mp hG_pd.isUnit
        have hP_herm : (B * (Bᵀ * B)⁻¹ * Bᵀ).IsHermitian := by
          have hG_inv_herm : (Bᵀ * B)⁻¹.IsHermitian :=
            (show (Bᵀ * B).IsHermitian by
              simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
                Matrix.isHermitian_conjTranspose_mul_self B).inv
          have hG_inv_sym : (Bᵀ * B)⁻¹ᵀ = (Bᵀ * B)⁻¹ := by
            simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hG_inv_herm.eq
          have hP_ct : (B * (Bᵀ * B)⁻¹ * Bᵀ)ᴴ = B * (Bᵀ * B)⁻¹ * Bᵀ := by
            rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
              Matrix.transpose_mul, Matrix.transpose_transpose, hG_inv_sym, Matrix.mul_assoc]
          exact hP_ct
        have hP_idem : (B * (Bᵀ * B)⁻¹ * Bᵀ) * (B * (Bᵀ * B)⁻¹ * Bᵀ) = B * (Bᵀ * B)⁻¹ * Bᵀ := by
          calc (B * (Bᵀ * B)⁻¹ * Bᵀ) * (B * (Bᵀ * B)⁻¹ * Bᵀ)
              = B * ((Bᵀ * B)⁻¹ * (Bᵀ * B) * (Bᵀ * B)⁻¹) * Bᵀ := by
                simp only [Matrix.mul_assoc]
            _ = B * (Bᵀ * B)⁻¹ * Bᵀ := by
                rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
        have hnorm_le1 : ‖B * (Bᵀ * B)⁻¹ * Bᵀ‖ ≤ 1 := by
          rw [Matrix.l2_opNorm_def]
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
          rw [one_mul]
          have hsq : ‖(B * (Bᵀ * B)⁻¹ * Bᵀ).toEuclideanLin v‖ ^ 2 =
              ⟪v, (B * (Bᵀ * B)⁻¹ * Bᵀ).toEuclideanLin v⟫_ℝ := by
            have h1 := (B * (Bᵀ * B)⁻¹ * Bᵀ).inner_toEuclideanLin_toEuclideanLin 1 v
            rw [Matrix.mul_one, hP_herm.eq, hP_idem] at h1
            have hid : (1 : Matrix (Fin 4) (Fin 4) ℝ).toEuclideanLin
                ((B * (Bᵀ * B)⁻¹ * Bᵀ).toEuclideanLin v) =
                (B * (Bᵀ * B)⁻¹ * Bᵀ).toEuclideanLin v := by
              ext k; simp [Matrix.toEuclideanLin]
            rw [hid, real_inner_self_eq_norm_sq] at h1
            exact h1
          have hle_sq : ‖(B * (Bᵀ * B)⁻¹ * Bᵀ).toEuclideanLin v‖ ^ 2 ≤
              ‖v‖ * ‖(B * (Bᵀ * B)⁻¹ * Bᵀ).toEuclideanLin v‖ := by
            rw [hsq]
            exact le_trans (le_abs_self _) (abs_real_inner_le_norm _ _)
          change ‖(B * (Bᵀ * B)⁻¹ * Bᵀ).toEuclideanLin v‖ ≤ ‖v‖
          by_cases hv0 : ‖(B * (Bᵀ * B)⁻¹ * Bᵀ).toEuclideanLin v‖ = 0
          · rw [hv0]; exact norm_nonneg v
          · exact le_of_mul_le_mul_right (by simpa [sq, mul_comm] using hle_sq)
              (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv0))
        have hdiag := Matrix.norm_apply_le_l2_opNorm (B * (Bᵀ * B)⁻¹ * Bᵀ) i i
        have hlev_eq : matrixLeverageScore B i = (B * (Bᵀ * B)⁻¹ * Bᵀ) i i :=
          matrixLeverageScore_def B i
        rw [← hlev_eq, Real.norm_eq_abs, abs_of_nonneg (matrixLeverageScore_nonneg B i)] at hdiag
        exact hdiag.trans hnorm_le1
      have hcoh_le :
          matrixCoherence (ridgeLogisticUnregGram ridgeWitnessA ridgeWitnessB y) ≤ 2 := by
        rw [matrixCoherence_def]
        have hs : sSup (Set.range (matrixLeverageScore
            (ridgeLogisticUnregGram ridgeWitnessA ridgeWitnessB y))) ≤ 1 :=
          csSup_le (Set.range_nonempty _) (by rintro _ ⟨i, rfl⟩; exact hP_le i)
        have hle4 : (((4 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) * sSup (Set.range (matrixLeverageScore
            (ridgeLogisticUnregGram ridgeWitnessA ridgeWitnessB y))) ≤ 2 * 1 :=
          mul_le_mul (by norm_num) hs (by
            have h0 := matrixLeverageScore_nonneg
              (ridgeLogisticUnregGram ridgeWitnessA ridgeWitnessB y) 0
            exact h0.trans (le_csSup (Set.finite_range _).bddAbove ⟨0, rfl⟩)) (by norm_num)
        linarith
      have h3log : 3 * matrixCoherence (ridgeLogisticUnregGram ridgeWitnessA ridgeWitnessB y) *
          (2 : ℝ) * Real.log (2 * (2 : ℝ) / (1 / 2 : ℝ)) / (1 / 4 : ℝ) ^ 2 ≤
          3 * 2 * 2 * 3 / (1 / 4 : ℝ) ^ 2 := by
        have hc0 := matrixCoherence_nonneg (ridgeLogisticUnregGram ridgeWitnessA ridgeWitnessB y)
        have hlog0 : 0 ≤ Real.log (2 * (2 : ℝ) / (1 / 2 : ℝ)) :=
          Real.log_nonneg (by norm_num)
        gcongr
      norm_num at h3log ⊢
      linarith
    obtain ⟨r₀, hr₀, r₁, hr₁, hle, hr₁_sub, hprob⟩ :=
      corRandSamp_finiteHorizon_probReal (T := T) (sCard := 1000) (γbar := (1 / 4 : ℝ))
        (Metric.ball_mem_nhds 0 (by norm_num))
        (by rw [hF0_eq]; exact isLocalMin_ridgeWitness_zero le_rfl)
        hf0_c2
        (fun y _ ↦ by rw [hF0_eq]; exact hessianMatrix_ridgeLogisticObj_zero_eq_gram _ _ y)
        (fun y _ i ↦ hessianMatrix_ridgeLogisticComponent_zero_eq_vecMulVec _ _ y i)
        hK0 (by norm_num) hσ0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hcoh
        (fun y _ ↦ mul_nonneg (by norm_num) (norm_nonneg _))
        (fun y _ hg0 ↦ mul_pos (by norm_num) (norm_pos_iff.mpr hg0))
        (fun y _ ↦ le_rfl)
    refine ⟨r₀, hr₀, r₁, hr₁, hle, hr₁_sub, fun {x₀} hx₀ ↦ ?_⟩
    simpa [hF0_eq] using hprob hx₀
  · have hstand := ridgeWitness_standing_assumptions
    obtain ⟨hf_c2, -, hmin, hK, hσ, -⟩ := hstand
    have hcard1 : 16 * (2 : ℝ) ^ 2 * Real.log (2 * (2 : ℝ) / (1 / 2 : ℝ)) /
        ((1 : ℝ) ^ 2 * (1 / 4 : ℝ) ^ 2) ≤ (3200 : ℕ) := by
      norm_num at hlog8 ⊢; nlinarith
    have hmin' : IsLocalMin (finiteSumObj fun i x ↦
        ridgeLogisticComponent (ridgeWitnessA i) (ridgeWitnessB i) 1 x) 0 := by
      rw [hF1_eq]; exact hmin
    have hK' : ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
        HasComponentHessianBound (fun i x ↦
          ridgeLogisticComponent (ridgeWitnessA i) (ridgeWitnessB i) 1 x) y 2 := fun y _ ↦ hK y
    have hσ' : ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
        HasMinHessianEig (finiteSumObj fun i x ↦
          ridgeLogisticComponent (ridgeWitnessA i) (ridgeWitnessB i) 1 x) y 1 := by
      intro y _; rw [hF1_eq]; exact hσ y
    obtain ⟨r₀, hr₀, r₁, hr₁, hle, -, hprob⟩ :=
      subNewton_finiteHorizon_probReal (T := T) (sCard := 3200)
        Filter.univ_mem hmin' hf_c2 hK' (by norm_num) hσ' (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hcard1
    refine ⟨r₀, hr₀, r₁, hr₁, hle, fun {x₀} hx₀ ↦ ?_⟩
    simpa [hF1_eq] using hprob hx₀
  · have hstand := ridgeWitness_standing_assumptions
    obtain ⟨-, -, hmin, hK, hσ, -⟩ := hstand
    have hK1 : ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
        ‖hessianMatrix (ridgeLogisticObj ridgeWitnessA ridgeWitnessB 1) y‖ ≤ 2 := fun y _ ↦ by
      rw [← hF1_eq]
      exact (hK y).norm_hessianMatrix_finiteSumObj_le (by norm_num)
        (fun i ↦ Filter.Eventually.of_forall fun z ↦
          (contDiff_ridgeLogisticComponent _ _ _).differentiable (by simp) z)
        (fun i ↦ (((contDiff_ridgeLogisticComponent _ _ _).contDiffAt (x := y)).of_le
          (by simp) |>.hasFDerivAt_gradient).differentiableAt)
    have hS_emb : ∀ (y : EuclideanSpace ℝ (Fin 2)) (ε : ℝ), 0 ≤ ε →
        IsSubspaceEmbedding (1 : Matrix (Fin 6) (Fin 6) ℝ)
          (ridgeLogisticFullGram ridgeWitnessA ridgeWitnessB 1 y) ε := by
      intro y ε hε
      rw [isSubspaceEmbedding_iff]
      intro x
      rw [Matrix.one_mul]
      exact ⟨mul_le_of_le_one_left (sq_nonneg _) (by linarith),
        le_mul_of_one_le_left (sq_nonneg _) (by linarith)⟩
    have htol_meas : Measurable (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (1 / 4 : ℝ) * ‖gradient (ridgeLogisticObj ridgeWitnessA ridgeWitnessB 1) y‖) :=
      measurable_const.mul ((continuous_norm.measurable).comp (TauCeti.measurable_gradient _))
    obtain ⟨r₀, hr₀, r₁, hr₁, hle, -, hprob⟩ :=
      reSkeNewton_finiteHorizon_probReal (T := T) (s := 6)
        (uniformIndexProductMeasure 6 1) Filter.univ_mem hmin hF1_diff hg1_diff hcont1 hpos1
        (fun y _ ↦ hessianMatrix_ridgeLogisticObj_eq_fullGram _ _ zero_le_one y)
        (S := fun _ _ ↦ (1 : Matrix (Fin 6) (Fin 6) ℝ))
        (δ := 1 / 2) (ε := 1 / 4) (γbar := 1 / 4)
        hK1 (by norm_num) (fun y _ ↦ hσ y) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
        (fun y _ ↦ by
          have huniv : {a : Fin 1 → Fin 6 |
              IsSubspaceEmbedding 1 (ridgeLogisticFullGram ridgeWitnessA ridgeWitnessB 1 y)
                (1 / 4)} = Set.univ :=
            Set.eq_univ_iff_forall.mpr fun _ ↦ hS_emb y (1 / 4) (by norm_num)
          rw [huniv, probReal_univ]; norm_num)
        (fun y _ ↦ mul_nonneg (by norm_num) (norm_nonneg _))
        (fun y _ hg0 ↦ mul_pos (by norm_num) (norm_pos_iff.mpr hg0))
        (fun y _ ↦ le_rfl)
        (measurable_ridgeLogisticFullGram _ _ _) measurable_const htol_meas
    refine ⟨r₀, hr₀, r₁, hr₁, hle, fun {x₀} hx₀ ↦ ?_⟩
    refine (hprob hx₀).trans (measureReal_mono (fun ω hω ↦ ⟨fun t ↦ ?_, hω.2⟩)
      (measure_ne_top _ _))
    obtain ⟨hb, -, hpd, -, -, -, hres, hstep⟩ := hω.1 t
    exact ⟨hb, hpd, hres, hstep⟩
  · have hstand := ridgeWitness_standing_assumptions
    obtain ⟨-, -, hmin, hK, hσ, -⟩ := hstand
    have hK1 : ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
        ‖hessianMatrix (ridgeLogisticObj ridgeWitnessA ridgeWitnessB 1) y‖ ≤ 2 := fun y _ ↦ by
      rw [← hF1_eq]
      exact (hK y).norm_hessianMatrix_finiteSumObj_le (by norm_num)
        (fun i ↦ Filter.Eventually.of_forall fun z ↦
          (contDiff_ridgeLogisticComponent _ _ _).differentiable (by simp) z)
        (fun i ↦ (((contDiff_ridgeLogisticComponent _ _ _).contDiffAt (x := y)).of_le
          (by simp) |>.hasFDerivAt_gradient).differentiableAt)
    have hS_emb : ∀ (y : EuclideanSpace ℝ (Fin 2)) (ε : ℝ), 0 ≤ ε →
        IsSubspaceEmbedding (1 : Matrix (Fin 6) (Fin 6) ℝ)
          (ridgeLogisticFullGram ridgeWitnessA ridgeWitnessB 1 y) ε := by
      intro y ε hε
      rw [isSubspaceEmbedding_iff]
      intro x
      rw [Matrix.one_mul]
      exact ⟨mul_le_of_le_one_left (sq_nonneg _) (by linarith),
        le_mul_of_one_le_left (sq_nonneg _) (by linarith)⟩
    obtain ⟨r₀, hr₀, r₁, hr₁, hle, -, hprob⟩ :=
      sketchNewton_finiteHorizon_probReal (T := T) (s := 6)
        (uniformIndexProductMeasure 6 1) Filter.univ_mem hmin hF1_diff hg1_diff hcont1 hpos1
        (fun y _ ↦ hessianMatrix_ridgeLogisticObj_eq_fullGram _ _ zero_le_one y)
        (S := fun _ _ ↦ (1 : Matrix (Fin 6) (Fin 6) ℝ))
        (δ := 1 / 2) (ε := 1 / 4)
        hK1 (fun y _ ↦ hσ y) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun y _ ↦ by
          have huniv : {a : Fin 1 → Fin 6 |
              IsSubspaceEmbedding 1 (ridgeLogisticFullGram ridgeWitnessA ridgeWitnessB 1 y)
                ((1 / 4) * 1 / 2)} = Set.univ :=
            Set.eq_univ_iff_forall.mpr fun _ ↦ hS_emb y ((1 / 4) * 1 / 2) (by norm_num)
          rw [huniv, probReal_univ]; norm_num)
        (measurable_ridgeLogisticFullGram _ _ _) measurable_const
    refine ⟨r₀, hr₀, r₁, hr₁, hle, fun {x₀} hx₀ ↦ ?_⟩
    refine (hprob hx₀).trans (measureReal_mono (fun ω hω t ↦ ?_) (measure_ne_top _ _))
    obtain ⟨hb, -, hpd, -, hstep, hcontr⟩ := hω t
    exact ⟨hb, hpd, hstep, hcontr⟩
  · exact subGradient_linear Filter.univ_mem ridgeWitness_standing_assumptions.2.2.1
      hF1_diff hg1_diff hcont1 hpos1 (by norm_num)

end ConcreteWitness

end Papers.arxiv_1608_02875

end

end
