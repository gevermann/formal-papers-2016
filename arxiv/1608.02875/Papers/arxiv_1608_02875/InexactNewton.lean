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

public import Papers.arxiv_1608_02875.Defs

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Inexact Newton Convergence Theory

Local linear, superlinear, linear-quadratic, and quadratic convergence theorems for inexact Newton
methods in `EuclideanSpace ℝ (Fin p)` with `Matrix.Norms.L2Operator`, following Section 3 and
Appendix B of *Revisiting Sub-sampled Newton Methods* (`arXiv:1608.02875v2`, submitted 2016-09-05).

## Main declarations

- **Residual**: `inexactResidual`, `inexactResidual_def`,
  `inexactResidual_zero_right`.
- **Local Taylor integral calculus**:
  `continuousOn_hessianMatrix_of_hasLipschitzHessianOn`,
  `gradient_sub_eq_integral_hessian_ball`,
  `norm_gradient_sub_sub_hessianMatrix_le_of_ball`,
  `norm_gradient_sub_hessianMatrix_le_of_ball`,
  `norm_gradient_sub_sub_hessianMatrix_le_of_lipschitz`,
  `norm_gradient_sub_hessianMatrix_le_of_lipschitz`.
- **Local convergence of inexact Newton**: `inexactNewton_linear_of_continuous_const`,
  `inexactNewton_linear_of_continuous`,
  `inexactNewton_superlinear_of_continuous`,
  `inexactNewton_linearQuadratic_of_lipschitz`,
  `convergesQuadratically_of_hasLinearQuadraticStep`,
  `inexactNewton_quadratic_of_bigO`.

## Source correspondence

From `inexct_newton.tex` (`arXiv:1608.02875v2`, Section 3 and Appendix B):
- Sec. 3, Eq. (6): `inexactResidual`.
- Sec. 3, Eq. (7), Theorem 3, Eqs. (8)–(9), and Appendix B:
  `gradient_sub_eq_integral_hessian_ball`,
  `norm_gradient_sub_hessianMatrix_le_of_ball`,
  `norm_gradient_sub_hessianMatrix_le_of_lipschitz`,
  `inexactNewton_linear_of_continuous_const`,
  `inexactNewton_linear_of_continuous`,
  `inexactNewton_superlinear_of_continuous`,
  `inexactNewton_linearQuadratic_of_lipschitz`,
  `inexactNewton_quadratic_of_bigO`.

## Formalization Notes

Two statement/proof notes in Section 3 and Appendix B of `inexct_newton.tex`:
1. Sec. 3 (Eq. (7) and Theorem 3): the forcing condition is stated as `0 < γ^{(t)} < 1` without a
   uniform upper bound `γ^{(t)} ≤ γbar < 1`, which permits `γ^{(t)} → 1` and fails guaranteed
   convergence. The theorems here require `0 ≤ γ t ≤ γbar < 1` (see `README.md`, Note 4).
2. Appendix B (proof of Theorem 3): `‖[∇² F(x^{(t)})]^{-1}‖ ≤ M` can exceed
   `M = max ‖∇² F(x^*)‖ ‖(∇² F(x^*))^{-1}‖` arbitrarily slightly near `x^*`, line 909 writes
   `2 M η` for `4 M η`, and higher-order `O(η^2)` and `o(‖x^{(t)} - x^*‖_*^2)` terms are omitted.
   Using Banach inverse perturbation `‖(∇² F(x))^{-1}‖ ≤ M / (1 - M η)` together with the sharp
   Taylor remainder `(L / 2) ‖v^{(t)}‖^2`, the stated constants `6 M η` and `14 L M^2` still hold
   rigorously on a sufficiently small neighborhood of `x^*`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Set Topology
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_1608_02875

/-! ### 1. Inexact Newton Residual -/

section InexactResidual
variable {p : ℕ}

/-- Residual `∇² F(x) v - ∇ F(x)` of an inexact Newton step `v` at `x`. -/
def inexactResidual (F : EuclideanSpace ℝ (Fin p) → ℝ) (x v : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  (hessianMatrix F x).toEuclideanLin v - gradient F x

/-- Definitional unfolding of `inexactResidual`. -/
theorem inexactResidual_def (F : EuclideanSpace ℝ (Fin p) → ℝ)
    (x v : EuclideanSpace ℝ (Fin p)) :
    inexactResidual F x v = (hessianMatrix F x).toEuclideanLin v - gradient F x := by rfl

/-- Evaluating `inexactResidual` at `v = 0` gives `-gradient F x`. -/
@[simp, grind =]
theorem inexactResidual_zero_right (F : EuclideanSpace ℝ (Fin p) → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) : inexactResidual F x 0 = -gradient F x := by
  simp [inexactResidual_def]

private lemma norm_toEuclideanLin_hessianMatrix_le_of_inexactResidual
    {F : EuclideanSpace ℝ (Fin p) → ℝ} {x v : EuclideanSpace ℝ (Fin p)} {γ : ℝ}
    (hres : ‖inexactResidual F x v‖ ≤ γ * ‖gradient F x‖) :
    ‖(hessianMatrix F x).toEuclideanLin v‖ ≤ (1 + γ) * ‖gradient F x‖ := by
  have heq : (hessianMatrix F x).toEuclideanLin v = inexactResidual F x v + gradient F x := by
    rw [inexactResidual_def, sub_add_cancel]
  rw [heq]
  calc ‖inexactResidual F x v + gradient F x‖
      ≤ ‖inexactResidual F x v‖ + ‖gradient F x‖ := norm_add_le _ _
    _ ≤ γ * ‖gradient F x‖ + ‖gradient F x‖ := add_le_add hres le_rfl
    _ = (1 + γ) * ‖gradient F x‖ := by ring

end InexactResidual

/-! ### 2. Local Taylor Integral Calculus on Euclidean Balls -/

section LocalTaylor
variable {p : ℕ}

private lemma norm_toEuclideanLin_le (A : Matrix (Fin p) (Fin p) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) : ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
  rw [← Matrix.toEuclideanCLM_apply, ← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℝ) A]
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm x

/-- `HasLipschitzHessianOn F s L` implies `ContinuousOn (hessianMatrix F) s`. -/
theorem continuousOn_hessianMatrix_of_hasLipschitzHessianOn
    {F : EuclideanSpace ℝ (Fin p) → ℝ} {s : Set (EuclideanSpace ℝ (Fin p))} {L : ℝ}
    (hLip : HasLipschitzHessianOn F s L) : ContinuousOn (hessianMatrix F) s := by
  rw [hasLipschitzHessianOn_iff] at hLip
  by_cases hpair : ∃ a ∈ s, ∃ b ∈ s, a ≠ b
  · obtain ⟨a, ha, b, hb, hab⟩ := hpair
    have hpos_dist : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
    have hL0 : 0 ≤ L := nonneg_of_mul_nonneg_left
      ((norm_nonneg _).trans (hLip a ha b hb)) hpos_dist
    have hwith : LipschitzOnWith (Real.toNNReal L) (hessianMatrix F) s := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL0]
      exact hLip x hx y hy
    exact hwith.continuousOn
  · intro x hx
    have hsub : s.Subsingleton := fun a ha b hb ↦ by
      by_contra hne
      exact hpair ⟨a, ha, b, hb, hne⟩
    have hconst : ∀ y ∈ s, hessianMatrix F y = hessianMatrix F x := fun y hy ↦ by
      rw [hsub hy hx]
    exact (continuousOn_const.congr hconst) x hx

private lemma hasDerivAt_seg (y z : EuclideanSpace ℝ (Fin p)) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ y + t • (z - y)) (z - y) s := by
  simpa only [one_smul] using ((hasDerivAt_id' s).smul_const (z - y)).const_add y

private lemma intervalIntegrable_hessianMatrix_seg {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {xStar y z : EuclideanSpace ℝ (Fin p)} {r : ℝ}
    (hcont : ContinuousOn (hessianMatrix F) (Metric.ball xStar r))
    (hy : y ∈ Metric.ball xStar r) (hz : z ∈ Metric.ball xStar r) :
    IntervalIntegrable
      (fun s : ℝ ↦ (hessianMatrix F (y + s • (z - y))).toEuclideanLin (z - y)) volume 0 1 := by
  let γ : ℝ → EuclideanSpace ℝ (Fin p) := fun s ↦ y + s • (z - y)
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ Metric.ball xStar r := fun s hs ↦
    (convex_ball xStar r).add_smul_sub_mem hy hz hs
  have hH_cont : ContinuousOn (fun s : ℝ ↦ hessianMatrix F (γ s)) (Set.Icc 0 1) :=
    hcont.comp hγ_cont.continuousOn hγ_mem
  have hCLM_cont : ContinuousOn
      (fun s : ℝ ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) (hessianMatrix F (γ s))) (z - y))
      (Set.Icc 0 1) :=
    (Matrix.continuous_toEuclideanCLM.continuousOn.comp hH_cont
      (Set.mapsTo_image _ _)).clm_apply continuousOn_const
  have hlin_cont : ContinuousOn
      (fun s : ℝ ↦ (hessianMatrix F (γ s)).toEuclideanLin (z - y)) (Set.Icc 0 1) :=
    hCLM_cont.congr fun s _ ↦ Matrix.toEuclideanCLM_apply _ _
  exact hlin_cont.intervalIntegrable_of_Icc zero_le_one

/-- Local fundamental theorem of calculus for `gradient F` along segments inside
`Metric.ball xStar r`. -/
theorem gradient_sub_eq_integral_hessian_ball {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {xStar y z : EuclideanSpace ℝ (Fin p)} {r : ℝ}
    (hdiff : ∀ w ∈ Metric.ball xStar r,
      DifferentiableAt ℝ F w ∧ DifferentiableAt ℝ (gradient F) w)
    (hcont : ContinuousOn (hessianMatrix F) (Metric.ball xStar r))
    (hy : y ∈ Metric.ball xStar r) (hz : z ∈ Metric.ball xStar r) :
    gradient F z - gradient F y =
      ∫ s in (0 : ℝ)..1, (hessianMatrix F (y + s • (z - y))).toEuclideanLin (z - y) := by
  let γ : ℝ → EuclideanSpace ℝ (Fin p) := fun s ↦ y + s • (z - y)
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ gradient F (γ t)) ((hessianMatrix F (γ s)).toEuclideanLin (z - y)) s := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hmem : γ s ∈ Metric.ball xStar r := (convex_ball xStar r).add_smul_sub_mem hy hz hs
    have hfd : HasFDerivAt (gradient F)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (hessianMatrix F (γ s))) (γ s) := by
      rw [toEuclideanCLM_hessianMatrix, ← TauCeti.fderiv_gradient]
      exact (hdiff (γ s) hmem).2.hasFDerivAt
    simpa only [Function.comp_def, Matrix.toEuclideanCLM_apply] using
      hfd.comp_hasDerivAt s (hasDerivAt_seg y z s)
  simpa [γ] using
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (intervalIntegrable_hessianMatrix_seg hcont hy hz)).symm

private lemma gradient_sub_sub_hessianMatrix_eq_integral {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {xStar y z : EuclideanSpace ℝ (Fin p)} {r : ℝ}
    (hdiff : ∀ w ∈ Metric.ball xStar r,
      DifferentiableAt ℝ F w ∧ DifferentiableAt ℝ (gradient F) w)
    (hcont : ContinuousOn (hessianMatrix F) (Metric.ball xStar r))
    (hy : y ∈ Metric.ball xStar r) (hz : z ∈ Metric.ball xStar r) :
    gradient F z - gradient F y - (hessianMatrix F y).toEuclideanLin (z - y) =
      ∫ s in (0 : ℝ)..1,
        (hessianMatrix F (y + s • (z - y)) - hessianMatrix F y).toEuclideanLin (z - y) := by
  have hint := intervalIntegrable_hessianMatrix_seg hcont hy hz
  rw [gradient_sub_eq_integral_hessian_ball hdiff hcont hy hz]
  conv_lhs =>
    rw [show (hessianMatrix F y).toEuclideanLin (z - y) =
      ∫ _s in (0 : ℝ)..1, (hessianMatrix F y).toEuclideanLin (z - y) by simp]
  rw [← intervalIntegral.integral_sub hint intervalIntegrable_const]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [map_sub, LinearMap.sub_apply]
  abel

/-- First-order Taylor gradient increment bound on `Metric.ball xStar r` under a uniform Hessian
oscillation bound `‖hessianMatrix F w - hessianMatrix F y‖ ≤ η`. -/
theorem norm_gradient_sub_sub_hessianMatrix_le_of_ball {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {xStar y z : EuclideanSpace ℝ (Fin p)} {r η : ℝ}
    (hdiff : ∀ w ∈ Metric.ball xStar r,
      DifferentiableAt ℝ F w ∧ DifferentiableAt ℝ (gradient F) w)
    (hcont : ContinuousOn (hessianMatrix F) (Metric.ball xStar r))
    (hbound : ∀ w ∈ Metric.ball xStar r, ‖hessianMatrix F w - hessianMatrix F y‖ ≤ η)
    (hy : y ∈ Metric.ball xStar r) (hz : z ∈ Metric.ball xStar r) :
    ‖gradient F z - gradient F y - (hessianMatrix F y).toEuclideanLin (z - y)‖ ≤ η * ‖z - y‖ := by
  rw [gradient_sub_sub_hessianMatrix_eq_integral hdiff hcont hy hz]
  have hle : ‖∫ s in (0 : ℝ)..1,
      (hessianMatrix F (y + s • (z - y)) - hessianMatrix F y).toEuclideanLin (z - y)‖ ≤
      (η * ‖z - y‖) * |(1 : ℝ) - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hmem : y + s • (z - y) ∈ Metric.ball xStar r :=
      (convex_ball xStar r).add_smul_sub_mem hy hz ⟨hs.1.le, hs.2⟩
    calc ‖(hessianMatrix F (y + s • (z - y)) - hessianMatrix F y).toEuclideanLin (z - y)‖
        ≤ ‖hessianMatrix F (y + s • (z - y)) - hessianMatrix F y‖ * ‖z - y‖ :=
          norm_toEuclideanLin_le _ _
      _ ≤ η * ‖z - y‖ := mul_le_mul_of_nonneg_right (hbound _ hmem) (norm_nonneg _)
  simpa using hle

/-- Gradient linearization error bound at a stationary point `xStar` on `Metric.ball xStar r`
when `‖hessianMatrix F w - hessianMatrix F xStar‖ ≤ η`. -/
theorem norm_gradient_sub_hessianMatrix_le_of_ball {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {xStar y : EuclideanSpace ℝ (Fin p)} {r η : ℝ}
    (hdiff : ∀ w ∈ Metric.ball xStar r,
      DifferentiableAt ℝ F w ∧ DifferentiableAt ℝ (gradient F) w)
    (hcont : ContinuousOn (hessianMatrix F) (Metric.ball xStar r))
    (hgrad : gradient F xStar = 0)
    (hbound : ∀ w ∈ Metric.ball xStar r, ‖hessianMatrix F w - hessianMatrix F xStar‖ ≤ η)
    (hy : y ∈ Metric.ball xStar r) :
    ‖gradient F y - (hessianMatrix F xStar).toEuclideanLin (y - xStar)‖ ≤ η * ‖y - xStar‖ := by
  have hx : xStar ∈ Metric.ball xStar r := Metric.mem_ball_self (Metric.pos_of_mem_ball hy)
  simpa [hgrad] using
    norm_gradient_sub_sub_hessianMatrix_le_of_ball hdiff hcont hbound hx hy

/-- Quadratic gradient Taylor remainder bound on `Metric.ball xStar r` for locally
`L`-Lipschitz Hessians. -/
theorem norm_gradient_sub_sub_hessianMatrix_le_of_lipschitz {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {xStar y z : EuclideanSpace ℝ (Fin p)} {r L : ℝ}
    (hdiff : ∀ w ∈ Metric.ball xStar r,
      DifferentiableAt ℝ F w ∧ DifferentiableAt ℝ (gradient F) w)
    (hLip : HasLipschitzHessianOn F (Metric.ball xStar r) L)
    (hy : y ∈ Metric.ball xStar r) (hz : z ∈ Metric.ball xStar r) :
    ‖gradient F z - gradient F y - (hessianMatrix F y).toEuclideanLin (z - y)‖ ≤
      (L / 2) * ‖z - y‖ ^ 2 := by
  have hcont := continuousOn_hessianMatrix_of_hasLipschitzHessianOn hLip
  rw [gradient_sub_sub_hessianMatrix_eq_integral hdiff hcont hy hz]
  have hle : ‖∫ s in (0 : ℝ)..1,
      (hessianMatrix F (y + s • (z - y)) - hessianMatrix F y).toEuclideanLin (z - y)‖ ≤
      ∫ s in (0 : ℝ)..1, L * s * ‖z - y‖ ^ 2 := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
      ((by fun_prop : Continuous fun s : ℝ ↦ L * s * ‖z - y‖ ^ 2).intervalIntegrable 0 1)
    filter_upwards with s hs
    have hmem : y + s • (z - y) ∈ Metric.ball xStar r :=
      (convex_ball xStar r).add_smul_sub_mem hy hz ⟨hs.1.le, hs.2⟩
    calc ‖(hessianMatrix F (y + s • (z - y)) - hessianMatrix F y).toEuclideanLin (z - y)‖
        ≤ ‖hessianMatrix F (y + s • (z - y)) - hessianMatrix F y‖ * ‖z - y‖ :=
          norm_toEuclideanLin_le _ _
      _ ≤ (L * ‖(y + s • (z - y)) - y‖) * ‖z - y‖ :=
          mul_le_mul_of_nonneg_right ((hasLipschitzHessianOn_iff.mp hLip) _ hmem _ hy)
            (norm_nonneg _)
      _ = L * s * ‖z - y‖ ^ 2 := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1.le]; ring
  refine hle.trans_eq ?_
  calc ∫ s in (0 : ℝ)..1, L * s * ‖z - y‖ ^ 2
      = (L * ‖z - y‖ ^ 2) * ∫ s in (0 : ℝ)..1, s := by
        rw [← intervalIntegral.integral_const_mul]; congr 1; ext s; ring
    _ = (L / 2) * ‖z - y‖ ^ 2 := by rw [integral_id]; ring

/-- Quadratic gradient linearization error bound at a stationary point `xStar` on
`Metric.ball xStar r` when `hessianMatrix F` is `L`-Lipschitz on `Metric.ball xStar r`. -/
theorem norm_gradient_sub_hessianMatrix_le_of_lipschitz {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {xStar y : EuclideanSpace ℝ (Fin p)} {r L : ℝ}
    (hdiff : ∀ w ∈ Metric.ball xStar r,
      DifferentiableAt ℝ F w ∧ DifferentiableAt ℝ (gradient F) w)
    (hgrad : gradient F xStar = 0)
    (hLip : HasLipschitzHessianOn F (Metric.ball xStar r) L)
    (hy : y ∈ Metric.ball xStar r) :
    ‖gradient F y - (hessianMatrix F xStar).toEuclideanLin (y - xStar)‖ ≤
      (L / 2) * ‖y - xStar‖ ^ 2 := by
  have hx : xStar ∈ Metric.ball xStar r := Metric.mem_ball_self (Metric.pos_of_mem_ball hy)
  simpa [hgrad] using
    norm_gradient_sub_sub_hessianMatrix_le_of_lipschitz hdiff hLip hx hy

end LocalTaylor

/-! ### 3. Local Convergence of Inexact Newton Methods (Theorem 3) -/

section InexactNewtonConvergence

private lemma starNorm_zero {p : ℕ} (Hstar : Matrix (Fin p) (Fin p) ℝ) :
    starNorm Hstar 0 = 0 := by
  simp [starNorm_def]

private lemma zero_dim_inexact_converges {F : EuclideanSpace ℝ (Fin 0) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin 0)} (hpos : (hessianMatrix F xStar).PosDef)
    (x : ℕ → EuclideanSpace ℝ (Fin 0)) :
    Tendsto x atTop (𝓝 xStar) ∧ ConvergesLinearly (hessianMatrix F xStar) x xStar ∧
      ∀ t, starNorm (hessianMatrix F xStar) (x (t + 1) - xStar) = 0 := by
  have hx_eq : x = fun _ ↦ xStar := funext fun t ↦ Subsingleton.elim (x t) xStar
  have hstep0 : ∀ t, starNorm (hessianMatrix F xStar) (x (t + 1) - xStar) ≤
      0 * starNorm (hessianMatrix F xStar) (x t - xStar) := fun t ↦ by
    simp [hx_eq, starNorm_zero]
  have hlin := convergesLinearly_of_eventually_step_le hpos.isUnit zero_lt_one
    (Eventually.of_forall hstep0)
  exact ⟨(convergesLinearly_iff.mp hlin).1, hlin, fun t ↦ by simp [hx_eq, starNorm_zero]⟩

private lemma norm_le_l2_opNorm_inv_mul_norm_toEuclideanLin {p : ℕ}
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : IsUnit B) (v : EuclideanSpace ℝ (Fin p)) :
    ‖v‖ ≤ ‖B⁻¹‖ * ‖B.toEuclideanLin v‖ := by
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hmul : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hdet
  have hv : B⁻¹.toEuclideanLin (B.toEuclideanLin v) = v := by
    apply WithLp.ofLp_injective 2
    change B⁻¹ *ᵥ (B *ᵥ v.ofLp) = v.ofLp
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  have hle := (Matrix.toEuclideanCLM (𝕜 := ℝ) B⁻¹).le_opNorm (B.toEuclideanLin v)
  rw [Matrix.toEuclideanCLM_apply, hv, Matrix.l2_opNorm_toEuclideanCLM] at hle
  exact hle

private lemma starNorm_le_max_mul_norm {p : ℕ} {Hstar : Matrix (Fin p) (Fin p) ℝ}
    (y : EuclideanSpace ℝ (Fin p)) :
    starNorm Hstar y ≤ max ‖Hstar‖ ‖Hstar⁻¹‖ * ‖y‖ :=
  (starNorm_le_norm Hstar y).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg y))

private lemma norm_le_max_mul_starNorm {p : ℕ} {Hstar : Matrix (Fin p) (Fin p) ℝ}
    (hpos : Hstar.PosDef) (y : EuclideanSpace ℝ (Fin p)) :
    ‖y‖ ≤ max ‖Hstar‖ ‖Hstar⁻¹‖ * starNorm Hstar y := by
  by_cases hp : p = 0
  · subst hp; rw [Subsingleton.elim y 0]; simp [starNorm_zero]
  · have : NeZero p := ⟨hp⟩
    have hinv_pos : 0 < ‖Hstar⁻¹‖ := by
      rw [hpos.l2_opNorm_inv_eq_inv_minEigenvalue, inv_pos]; exact hpos.minEigenvalue_pos
    have hle : ‖y‖ ≤ ‖Hstar⁻¹‖ * starNorm Hstar y :=
      (inv_mul_le_iff₀ hinv_pos).mp (inv_norm_le_starNorm hpos y)
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (starNorm_nonneg Hstar y))

private lemma inv_norm_pos_and_one_le_max_of_posDef {p : ℕ} (hp : p ≠ 0)
    {Hstar : Matrix (Fin p) (Fin p) ℝ} (hpos : Hstar.PosDef) :
    0 < ‖Hstar⁻¹‖ ∧ 1 ≤ max ‖Hstar‖ ‖Hstar⁻¹‖ := by
  have hne : Nonempty (Fin p) := ⟨⟨0, Nat.pos_of_ne_zero hp⟩⟩
  have h1 : ‖(1 : Matrix (Fin p) (Fin p) ℝ)‖ = 1 := @Matrix.l2_opNorm_one ℝ (Fin p) _ _ _ hne
  have hmul : Hstar * Hstar⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Hstar ((Matrix.isUnit_iff_isUnit_det Hstar).mp hpos.isUnit)
  have h1_le : (1 : ℝ) ≤ ‖Hstar‖ * ‖Hstar⁻¹‖ := by
    calc (1 : ℝ) = ‖(1 : Matrix (Fin p) (Fin p) ℝ)‖ := h1.symm
      _ = ‖Hstar * Hstar⁻¹‖ := by rw [hmul]
      _ ≤ ‖Hstar‖ * ‖Hstar⁻¹‖ := Matrix.l2_opNorm_mul Hstar Hstar⁻¹
  have hinv_pos : 0 < ‖Hstar⁻¹‖ := by nlinarith [norm_nonneg Hstar, norm_nonneg Hstar⁻¹]
  have hM_ge : 1 ≤ max ‖Hstar‖ ‖Hstar⁻¹‖ := by
    nlinarith [le_max_left ‖Hstar‖ ‖Hstar⁻¹‖, le_max_right ‖Hstar‖ ‖Hstar⁻¹‖,
      norm_nonneg Hstar, norm_nonneg Hstar⁻¹]
  exact ⟨hinv_pos, hM_ge⟩

private lemma gradient_eq_zero_of_isLocalMin {p : ℕ} {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin p)} (hmin : IsLocalMin F xStar) : gradient F xStar = 0 :=
  TauCeti.gradient_eq_zero_iff.mpr hmin.fderiv_eq_zero

private lemma inv_hessianMatrix_le_of_sub_bound {p : ℕ} (hp : p ≠ 0)
    {F : EuclideanSpace ℝ (Fin p) → ℝ} {xStar x : EuclideanSpace ℝ (Fin p)}
    (hpos : (hessianMatrix F xStar).PosDef) {θ : ℝ}
    (hθ1 : θ < 1)
    (hx_bound : max ‖hessianMatrix F xStar‖ ‖(hessianMatrix F xStar)⁻¹‖ *
      ‖hessianMatrix F x - hessianMatrix F xStar‖ ≤ θ) :
    IsUnit (hessianMatrix F x) ∧
      ‖(hessianMatrix F x)⁻¹‖ ≤
        max ‖hessianMatrix F xStar‖ ‖(hessianMatrix F xStar)⁻¹‖ / (1 - θ) := by
  let Hstar := hessianMatrix F xStar
  obtain ⟨hinv_pos, _⟩ := inv_norm_pos_and_one_le_max_of_posDef hp hpos
  have hprod : ‖Hstar⁻¹‖ * ‖hessianMatrix F x - Hstar‖ < 1 :=
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)).trans hx_bound).trans_lt hθ1
  have hlt : ‖hessianMatrix F x - Hstar‖ < ‖Hstar⁻¹‖⁻¹ := by
    rw [inv_eq_one_div, lt_div_iff₀ hinv_pos]
    simpa [mul_comm] using hprod
  obtain ⟨hunit, hinv⟩ := Matrix.isUnit_and_l2_opNorm_inv_le_of_sub_lt hpos.isUnit hlt
  have hden : 0 < 1 - θ := sub_pos.mpr hθ1
  have hden_le : 1 - θ ≤ 1 - ‖Hstar⁻¹‖ * ‖hessianMatrix F x - Hstar‖ := by
    have hle := mul_le_mul_of_nonneg_right (le_max_right ‖Hstar‖ ‖Hstar⁻¹‖)
      (norm_nonneg (hessianMatrix F x - Hstar))
    linarith [hx_bound, hle]
  refine ⟨hunit, hinv.trans ?_⟩
  exact div_le_div₀ (le_trans (norm_nonneg _) (le_max_right _ _)) (le_max_right _ _) hden hden_le

private lemma norm_gradient_le_of_starNorm_add_err {p : ℕ}
    {F : EuclideanSpace ℝ (Fin p) → ℝ} {xStar x : EuclideanSpace ℝ (Fin p)} {err : ℝ}
    (herr : ‖gradient F x - (hessianMatrix F xStar).toEuclideanLin (x - xStar)‖ ≤ err) :
    ‖gradient F x‖ ≤ starNorm (hessianMatrix F xStar) (x - xStar) + err := by
  rw [starNorm_def]
  calc ‖gradient F x‖
      = ‖(gradient F x - (hessianMatrix F xStar).toEuclideanLin (x - xStar)) +
          (hessianMatrix F xStar).toEuclideanLin (x - xStar)‖ := by abel_nf
    _ ≤ ‖gradient F x - (hessianMatrix F xStar).toEuclideanLin (x - xStar)‖ +
        ‖(hessianMatrix F xStar).toEuclideanLin (x - xStar)‖ := norm_add_le _ _
    _ ≤ err + ‖(hessianMatrix F xStar).toEuclideanLin (x - xStar)‖ := add_le_add herr le_rfl
    _ = ‖(hessianMatrix F xStar).toEuclideanLin (x - xStar)‖ + err := add_comm _ _

private lemma starNorm_le_norm_gradient_add_err {p : ℕ}
    {F : EuclideanSpace ℝ (Fin p) → ℝ} {xStar x : EuclideanSpace ℝ (Fin p)} {err : ℝ}
    (herr : ‖gradient F x - (hessianMatrix F xStar).toEuclideanLin (x - xStar)‖ ≤ err) :
    starNorm (hessianMatrix F xStar) (x - xStar) ≤ ‖gradient F x‖ + err := by
  rw [starNorm_def]
  calc ‖(hessianMatrix F xStar).toEuclideanLin (x - xStar)‖
      = ‖gradient F x - (gradient F x - (hessianMatrix F xStar).toEuclideanLin (x - xStar))‖ := by
          abel_nf
    _ ≤ ‖gradient F x‖ + ‖gradient F x - (hessianMatrix F xStar).toEuclideanLin (x - xStar)‖ :=
          norm_sub_le _ _
    _ ≤ ‖gradient F x‖ + err := add_le_add le_rfl herr

private lemma step_norm_bound_of_ball {p : ℕ} (hp : p ≠ 0)
    {F : EuclideanSpace ℝ (Fin p) → ℝ} {xStar x v : EuclideanSpace ℝ (Fin p)}
    {r η γ γbar : ℝ}
    (hdiff : ∀ w ∈ Metric.ball xStar r,
      DifferentiableAt ℝ F w ∧ DifferentiableAt ℝ (gradient F) w)
    (hcont : ContinuousOn (hessianMatrix F) (Metric.ball xStar r))
    (hpos : (hessianMatrix F xStar).PosDef) (hgrad : gradient F xStar = 0)
    (hbound : ∀ w ∈ Metric.ball xStar r, ‖hessianMatrix F w - hessianMatrix F xStar‖ ≤ η)
    (hγ : γ ≤ γbar) (hMη : max ‖hessianMatrix F xStar‖
      ‖(hessianMatrix F xStar)⁻¹‖ * η ≤ (1 - max γbar 0) / 2)
    (hx : x ∈ Metric.ball xStar r) (hres : ‖inexactResidual F x v‖ ≤ γ * ‖gradient F x‖) :
    ‖v‖ ≤ 2 * max ‖hessianMatrix F xStar‖ ‖(hessianMatrix F xStar)⁻¹‖ * ‖gradient F x‖ ∧
      ‖(x - v) - xStar‖ ≤
        (1 + 2 * max ‖hessianMatrix F xStar‖ ‖(hessianMatrix F xStar)⁻¹‖ *
          (max ‖hessianMatrix F xStar‖ ‖(hessianMatrix F xStar)⁻¹‖ + η)) * ‖x - xStar‖ := by
  let Hstar := hessianMatrix F xStar
  let M := max ‖Hstar‖ ‖Hstar⁻¹‖
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (le_max_left _ _)
  have hθ1 : M * η < 1 := hMη.trans_lt (by linarith [le_max_right γbar 0])
  have hx_bound : M * ‖hessianMatrix F x - Hstar‖ ≤ M * η :=
    mul_le_mul_of_nonneg_left (hbound x hx) hM_nn
  obtain ⟨hunit, hinv⟩ := inv_hessianMatrix_le_of_sub_bound hp hpos hθ1 hx_bound
  have hv_lin := norm_le_l2_opNorm_inv_mul_norm_toEuclideanLin hunit v
  have hHv := norm_toEuclideanLin_hessianMatrix_le_of_inexactResidual hres
  have hv1 : ‖v‖ ≤ (M / (1 - M * η)) * ((1 + γ) * ‖gradient F x‖) :=
    hv_lin.trans (mul_le_mul hinv hHv (norm_nonneg _) (div_nonneg hM_nn (sub_nonneg.mpr hθ1.le)))
  have h1γ : 1 + γ ≤ 2 * (1 - M * η) := by
    linarith [le_max_left γbar 0]
  have hfrac : (M / (1 - M * η)) * (1 + γ) ≤ 2 * M := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (sub_pos.mpr hθ1)]
    exact (mul_le_mul_of_nonneg_left h1γ hM_nn).trans_eq (by ring)
  have hv_le : ‖v‖ ≤ 2 * M * ‖gradient F x‖ := by
    calc ‖v‖ ≤ (M / (1 - M * η)) * ((1 + γ) * ‖gradient F x‖) := hv1
      _ = ((M / (1 - M * η)) * (1 + γ)) * ‖gradient F x‖ := by ring
      _ ≤ (2 * M) * ‖gradient F x‖ := mul_le_mul_of_nonneg_right hfrac (norm_nonneg _)
  have hg_le : ‖gradient F x‖ ≤ (M + η) * ‖x - xStar‖ := by
    have hlin := norm_gradient_sub_hessianMatrix_le_of_ball hdiff hcont hgrad hbound hx
    have htri := norm_gradient_le_of_starNorm_add_err hlin
    calc ‖gradient F x‖ ≤ starNorm Hstar (x - xStar) + η * ‖x - xStar‖ := htri
      _ ≤ M * ‖x - xStar‖ + η * ‖x - xStar‖ :=
          add_le_add (starNorm_le_max_mul_norm _) le_rfl
      _ = (M + η) * ‖x - xStar‖ := by ring
  have hnext : ‖(x - v) - xStar‖ ≤ (1 + 2 * M * (M + η)) * ‖x - xStar‖ := by
    rw [show (x - v) - xStar = (x - xStar) - v by abel]
    calc ‖(x - xStar) - v‖ ≤ ‖x - xStar‖ + ‖v‖ := norm_sub_le _ _
      _ ≤ ‖x - xStar‖ + 2 * M * ‖gradient F x‖ := add_le_add le_rfl hv_le
      _ ≤ ‖x - xStar‖ + 2 * M * ((M + η) * ‖x - xStar‖) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hg_le (mul_nonneg zero_le_two hM_nn))
      _ = (1 + 2 * M * (M + η)) * ‖x - xStar‖ := by ring
  exact ⟨hv_le, hnext⟩

private lemma starNorm_step_le_of_ball {p : ℕ} (hp : p ≠ 0)
    {F : EuclideanSpace ℝ (Fin p) → ℝ} {xStar x v : EuclideanSpace ℝ (Fin p)}
    {r η γ γbar : ℝ}
    (hdiff : ∀ w ∈ Metric.ball xStar r,
      DifferentiableAt ℝ F w ∧ DifferentiableAt ℝ (gradient F) w)
    (hcont : ContinuousOn (hessianMatrix F) (Metric.ball xStar r))
    (hpos : (hessianMatrix F xStar).PosDef) (hgrad : gradient F xStar = 0)
    (hbound : ∀ w ∈ Metric.ball xStar r, ‖hessianMatrix F w - hessianMatrix F xStar‖ ≤ η)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ γbar)
    (hMη : 5 * (max ‖hessianMatrix F xStar‖ ‖(hessianMatrix F xStar)⁻¹‖ * η) ≤ 1 - max γbar 0)
    (hx : x ∈ Metric.ball xStar r) (hx' : x - v ∈ Metric.ball xStar r)
    (hres : ‖inexactResidual F x v‖ ≤ γ * ‖gradient F x‖) :
    starNorm (hessianMatrix F xStar) ((x - v) - xStar) ≤
      (γ + 6 * max ‖hessianMatrix F xStar‖ ‖(hessianMatrix F xStar)⁻¹‖ * η) *
        starNorm (hessianMatrix F xStar) (x - xStar) := by
  let Hstar := hessianMatrix F xStar
  let M := max ‖Hstar‖ ‖Hstar⁻¹‖
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (le_max_left _ _)
  have hη_nn : 0 ≤ η := by
    have h0 := hbound xStar (Metric.mem_ball_self (Metric.pos_of_mem_ball hx))
    simpa only [sub_self, norm_zero] using h0
  have hMη_half : M * η ≤ (1 - max γbar 0) / 2 := by
    have hnn : 0 ≤ M * η := mul_nonneg hM_nn hη_nn
    linarith
  have hMη_lt : M * η < 1 := hMη_half.trans_lt (by linarith [le_max_right γbar 0])
  obtain ⟨hv_le, -⟩ := step_norm_bound_of_ball hp hdiff hcont hpos hgrad hbound hγ
    hMη_half hx hres
  have hosc : ∀ w ∈ Metric.ball xStar r, ‖hessianMatrix F w - hessianMatrix F x‖ ≤ 2 * η := by
    intro w hw
    calc ‖hessianMatrix F w - hessianMatrix F x‖
        = ‖(hessianMatrix F w - Hstar) - (hessianMatrix F x - Hstar)‖ := by abel_nf
      _ ≤ ‖hessianMatrix F w - Hstar‖ + ‖hessianMatrix F x - Hstar‖ := norm_sub_le _ _
      _ ≤ η + η := add_le_add (hbound w hw) (hbound x hx)
      _ = 2 * η := by ring
  have hrem := norm_gradient_sub_sub_hessianMatrix_le_of_ball hdiff hcont hosc hx hx'
  have hrem_eq :
      gradient F (x - v) - gradient F x - (hessianMatrix F x).toEuclideanLin ((x - v) - x) =
        gradient F (x - v) + inexactResidual F x v := by
    rw [show (x - v) - x = -v by abel, map_neg, inexactResidual_def]; abel
  rw [hrem_eq, show (x - v) - x = -v by abel, norm_neg] at hrem
  have hg_next : ‖gradient F (x - v)‖ ≤ (γ + 4 * M * η) * ‖gradient F x‖ := by
    have h2η : 0 ≤ 2 * η := mul_nonneg zero_le_two hη_nn
    calc ‖gradient F (x - v)‖
        = ‖(gradient F (x - v) + inexactResidual F x v) - inexactResidual F x v‖ := by abel_nf
      _ ≤ ‖gradient F (x - v) + inexactResidual F x v‖ + ‖inexactResidual F x v‖ :=
          norm_sub_le _ _
      _ ≤ 2 * η * ‖v‖ + γ * ‖gradient F x‖ := add_le_add hrem hres
      _ ≤ 2 * η * (2 * M * ‖gradient F x‖) + γ * ‖gradient F x‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hv_le h2η) le_rfl
      _ = (γ + 4 * M * η) * ‖gradient F x‖ := by ring
  have hg_curr : ‖gradient F x‖ ≤ (1 + M * η) * starNorm Hstar (x - xStar) := by
    have hlin := norm_gradient_sub_hessianMatrix_le_of_ball hdiff hcont hgrad hbound hx
    have htri := norm_gradient_le_of_starNorm_add_err hlin
    calc ‖gradient F x‖ ≤ starNorm Hstar (x - xStar) + η * ‖x - xStar‖ := htri
      _ ≤ starNorm Hstar (x - xStar) + η * (M * starNorm Hstar (x - xStar)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_le_max_mul_starNorm hpos _) hη_nn)
      _ = (1 + M * η) * starNorm Hstar (x - xStar) := by ring
  have hstar_next : (1 - M * η) * starNorm Hstar ((x - v) - xStar) ≤ ‖gradient F (x - v)‖ := by
    have hlin := norm_gradient_sub_hessianMatrix_le_of_ball hdiff hcont hgrad hbound hx'
    have hle := starNorm_le_norm_gradient_add_err hlin
    have hmul := mul_le_mul_of_nonneg_left (norm_le_max_mul_starNorm hpos ((x - v) - xStar)) hη_nn
    linarith
  have hcomb : (1 - M * η) * starNorm Hstar ((x - v) - xStar) ≤
      (γ + 4 * M * η) * (1 + M * η) * starNorm Hstar (x - xStar) := by
    have hfac_nn : 0 ≤ γ + 4 * M * η := by
      have : 0 ≤ 4 * M * η := mul_nonneg (mul_nonneg (by norm_num) hM_nn) hη_nn
      linarith
    calc (1 - M * η) * starNorm Hstar ((x - v) - xStar) ≤ ‖gradient F (x - v)‖ := hstar_next
      _ ≤ (γ + 4 * M * η) * ‖gradient F x‖ := hg_next
      _ ≤ (γ + 4 * M * η) * ((1 + M * η) * starNorm Hstar (x - xStar)) :=
          mul_le_mul_of_nonneg_left hg_curr hfac_nn
      _ = (γ + 4 * M * η) * (1 + M * η) * starNorm Hstar (x - xStar) := by ring
  have halg : (γ + 4 * M * η) * (1 + M * η) ≤ (γ + 6 * M * η) * (1 - M * η) := by
    have h1 : 0 ≤ M * η := mul_nonneg hM_nn hη_nn
    have h2 : 5 * (M * η) ≤ 1 - γ := hMη.trans (by linarith [le_max_left γbar 0])
    nlinarith
  have hfinal : (1 - M * η) * starNorm Hstar ((x - v) - xStar) ≤
      (1 - M * η) * ((γ + 6 * M * η) * starNorm Hstar (x - xStar)) :=
    hcomb.trans ((mul_le_mul_of_nonneg_right halg (starNorm_nonneg Hstar _)).trans_eq (by ring))
  exact le_of_mul_le_mul_left hfinal (sub_pos.mpr hMη_lt)

private lemma continuous_orbit_invariant {p : ℕ} (hp : p ≠ 0)
    {F : EuclideanSpace ℝ (Fin p) → ℝ} {xStar : EuclideanSpace ℝ (Fin p)}
    {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hmin : IsLocalMin F xStar)
    (hF : ∀ y ∈ U, DifferentiableAt ℝ F y)
    (hg : ∀ y ∈ U, DifferentiableAt ℝ (gradient F) y)
    (hcont : ContinuousOn (hessianMatrix F) U)
    (hpos : (hessianMatrix F xStar).PosDef)
    {γbar η₀ : ℝ} (hγbar : γbar < 1) (hη₀ : 0 < η₀) :
    ∃ r₀ > 0, ∃ δ > 0, ∃ η₁ > 0, η₁ ≤ η₀ ∧
      Metric.ball xStar r₀ ⊆ U ∧
      (∀ w ∈ Metric.ball xStar r₀, ‖hessianMatrix F w - hessianMatrix F xStar‖ ≤ η₁) ∧
      6 * max ‖hessianMatrix F xStar‖ ‖(hessianMatrix F xStar)⁻¹‖ * η₁ ≤ (1 - max γbar 0) / 2 ∧
      ∀ {x v : ℕ → EuclideanSpace ℝ (Fin p)} {γ : ℕ → ℝ},
        x 0 ∈ Metric.ball xStar δ → (∀ t, 0 ≤ γ t) → (∀ t, γ t ≤ γbar) →
        (∀ t, x (t + 1) = x t - v t) →
        (∀ t, ‖inexactResidual F (x t) (v t)‖ ≤ γ t * ‖gradient F (x t)‖) →
        (∀ t, x t ∈ Metric.ball xStar r₀) ∧
          (∀ t, starNorm (hessianMatrix F xStar) (x (t + 1) - xStar) ≤
            (γ t + 6 * max ‖hessianMatrix F xStar‖ ‖(hessianMatrix F xStar)⁻¹‖ * η₁) *
              starNorm (hessianMatrix F xStar) (x t - xStar)) := by
  let Hstar := hessianMatrix F xStar
  let M := max ‖Hstar‖ ‖Hstar⁻¹‖
  let γbar' := max γbar 0
  obtain ⟨_, hM_ge⟩ := inv_norm_pos_and_one_le_max_of_posDef hp hpos
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge
  have h1γ : 0 < 1 - γbar' := sub_pos.mpr (max_lt hγbar zero_lt_one)
  let η₁ := min η₀ ((1 - γbar') / (12 * M + 1))
  have hη₁_pos : 0 < η₁ := lt_min hη₀ (div_pos h1γ (by positivity))
  have hη₁_le : η₁ ≤ η₀ := min_le_left _ _
  have h6Mη₁ : 6 * M * η₁ ≤ (1 - γbar') / 2 := by
    have hle : η₁ ≤ (1 - γbar') / (12 * M + 1) := min_le_right _ _
    have hmul : 6 * M * η₁ ≤ 6 * M * ((1 - γbar') / (12 * M + 1)) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    refine hmul.trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h5Mη₁ : 5 * (M * η₁) ≤ 1 - γbar' := by linarith [h6Mη₁, h1γ]
  have hcont_at : ContinuousAt (hessianMatrix F) xStar := hcont.continuousAt hU
  have hball_nhds : {w | ‖hessianMatrix F w - Hstar‖ < η₁} ∈ 𝓝 xStar := by
    simpa only [Set.preimage, Metric.mem_ball, dist_eq_norm] using
      hcont_at.preimage_mem_nhds (Metric.ball_mem_nhds Hstar hη₁_pos)
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU hball_nhds)
  have hr₀_U : Metric.ball xStar r₀ ⊆ U := fun w hw ↦ (hr₀_sub hw).1
  have hr₀_osc : ∀ w ∈ Metric.ball xStar r₀, ‖hessianMatrix F w - Hstar‖ ≤ η₁ := fun w hw ↦
    (hr₀_sub hw).2.le
  let C := 2 + 2 * M * (M + η₁)
  have hC_pos : 0 < C := by positivity
  let R := r₀ / (M * C)
  have hR_pos : 0 < R := div_pos hr₀_pos (mul_pos hM_pos hC_pos)
  let δ := R / M
  have hδ_pos : 0 < δ := div_pos hR_pos hM_pos
  refine ⟨r₀, hr₀_pos, δ, hδ_pos, η₁, hη₁_pos, hη₁_le, hr₀_U, hr₀_osc, h6Mη₁, ?_⟩
  intro x v γ hx0 hγ0 hγ1 hx_step hres
  have hdiff : ∀ w ∈ Metric.ball xStar r₀,
      DifferentiableAt ℝ F w ∧ DifferentiableAt ℝ (gradient F) w :=
    fun w hw ↦ ⟨hF w (hr₀_U hw), hg w (hr₀_U hw)⟩
  have hcont_ball : ContinuousOn (hessianMatrix F) (Metric.ball xStar r₀) := hcont.mono hr₀_U
  have hgrad : gradient F xStar = 0 := gradient_eq_zero_of_isLocalMin hmin
  have hstar0 : starNorm Hstar (x 0 - xStar) < R := by
    have h0 : ‖x 0 - xStar‖ < δ := Metric.mem_ball.mp hx0
    calc starNorm Hstar (x 0 - xStar) ≤ M * ‖x 0 - xStar‖ := starNorm_le_max_mul_norm _
      _ < M * δ := mul_lt_mul_of_pos_left h0 hM_pos
      _ = R := mul_div_cancel₀ R hM_pos.ne'
  have hinv : ∀ t, starNorm Hstar (x t - xStar) < R ∧ x t ∈ Metric.ball xStar r₀ := by
    intro t
    induction t with
    | zero =>
      have hx0_norm : ‖x 0 - xStar‖ ≤ M * starNorm Hstar (x 0 - xStar) :=
        norm_le_max_mul_starNorm hpos _
      have hx0_ball : x 0 ∈ Metric.ball xStar r₀ := by
        rw [Metric.mem_ball, dist_eq_norm]
        calc ‖x 0 - xStar‖ ≤ M * starNorm Hstar (x 0 - xStar) := hx0_norm
          _ < M * R := mul_lt_mul_of_pos_left hstar0 hM_pos
          _ = r₀ / C := by simp only [R]; field_simp [hM_pos.ne']
          _ < r₀ := div_lt_self hr₀_pos (by dsimp [C]; nlinarith [hη₁_pos, hM_pos])
      exact ⟨hstar0, hx0_ball⟩
    | succ t ih =>
      obtain ⟨ht_R, ht_ball⟩ := ih
      have hMη_half : M * η₁ ≤ (1 - γbar') / 2 := by linarith
      obtain ⟨-, hnext_norm⟩ := step_norm_bound_of_ball hp hdiff hcont_ball hpos hgrad hr₀_osc
        (hγ1 t) hMη_half ht_ball (hres t)
      have hxt_norm : ‖x t - xStar‖ ≤ M * starNorm Hstar (x t - xStar) :=
        norm_le_max_mul_starNorm hpos _
      have hxt1_ball : x (t + 1) ∈ Metric.ball xStar r₀ := by
        rw [Metric.mem_ball, dist_eq_norm, hx_step t]
        calc ‖(x t - v t) - xStar‖
            ≤ (1 + 2 * M * (M + η₁)) * ‖x t - xStar‖ := hnext_norm
          _ ≤ (1 + 2 * M * (M + η₁)) * (M * starNorm Hstar (x t - xStar)) :=
              mul_le_mul_of_nonneg_left hxt_norm (by positivity)
          _ ≤ C * (M * starNorm Hstar (x t - xStar)) := by
              have hlt1 : 1 + 2 * M * (M + η₁) ≤ C := by dsimp [C]; linarith
              exact mul_le_mul_of_nonneg_right hlt1
                (mul_nonneg hM_pos.le (starNorm_nonneg Hstar _))
          _ < C * (M * R) := by
              have hlt2 : M * starNorm Hstar (x t - xStar) < M * R :=
                mul_lt_mul_of_pos_left ht_R hM_pos
              exact mul_lt_mul_of_pos_left hlt2 hC_pos
          _ = r₀ := by simp only [R]; field_simp [hM_pos.ne', hC_pos.ne']
      have hstep := starNorm_step_le_of_ball hp hdiff hcont_ball hpos hgrad hr₀_osc
        (hγ0 t) (hγ1 t) h5Mη₁ ht_ball (hx_step t ▸ hxt1_ball) (hres t)
      have hρ_le : γ t + 6 * M * η₁ ≤ 1 := by
        linarith [hγ1 t, le_max_left γbar 0, h6Mη₁, h1γ]
      have hxt1_R : starNorm Hstar (x (t + 1) - xStar) < R := by
        rw [hx_step t]
        calc starNorm Hstar ((x t - v t) - xStar)
            ≤ (γ t + 6 * M * η₁) * starNorm Hstar (x t - xStar) := hstep
          _ ≤ 1 * starNorm Hstar (x t - xStar) :=
              mul_le_mul_of_nonneg_right hρ_le (starNorm_nonneg Hstar _)
          _ = starNorm Hstar (x t - xStar) := one_mul _
          _ < R := ht_R
      exact ⟨hxt1_R, hxt1_ball⟩
  refine ⟨fun t ↦ (hinv t).2, fun t ↦ ?_⟩
  rw [hx_step t]
  exact starNorm_step_le_of_ball hp hdiff hcont_ball hpos hgrad hr₀_osc (hγ0 t) (hγ1 t)
    h5Mη₁ (hinv t).2 (hx_step t ▸ (hinv (t + 1)).2) (hres t)

private lemma convergesLinearly_of_continuous_step_bound {p : ℕ}
    {Hstar : Matrix (Fin p) (Fin p) ℝ} (hpos : Hstar.PosDef)
    {x : ℕ → EuclideanSpace ℝ (Fin p)} {xStar : EuclideanSpace ℝ (Fin p)}
    {γ : ℕ → ℝ} {γbar η₁ : ℝ} (hγbar : γbar < 1) (hγ1 : ∀ t, γ t ≤ γbar)
    (h6Mη₁ : 6 * max ‖Hstar‖ ‖Hstar⁻¹‖ * η₁ ≤ (1 - max γbar 0) / 2)
    (hstep : ∀ t, starNorm Hstar (x (t + 1) - xStar) ≤
      (γ t + 6 * max ‖Hstar‖ ‖Hstar⁻¹‖ * η₁) * starNorm Hstar (x t - xStar)) :
    ConvergesLinearly Hstar x xStar := by
  let M := max ‖Hstar‖ ‖Hstar⁻¹‖
  let ρ := max γbar 0 + 6 * M * η₁
  have hρ1 : ρ < 1 := by
    have : max γbar 0 < 1 := max_lt hγbar zero_lt_one
    linarith
  have hstep_ρ : ∀ t, starNorm Hstar (x (t + 1) - xStar) ≤ ρ * starNorm Hstar (x t - xStar) :=
    fun t ↦ (hstep t).trans (mul_le_mul_of_nonneg_right
      (add_le_add ((hγ1 t).trans (le_max_left _ _)) le_rfl) (starNorm_nonneg Hstar _))
  exact convergesLinearly_of_eventually_step_le hpos.isUnit hρ1 (Eventually.of_forall hstep_ρ)

/-- **Theorem 3 (constant-`η₀` continuous-Hessian form)**: for any prescribed `η₀ > 0`, if `x 0`
is sufficiently close to `xStar` and the forcing sequence satisfies `0 ≤ γ t ≤ γbar < 1`, then
inexact Newton converges linearly to `xStar` with step bound
`starNorm Hstar (x (t + 1) - xStar) ≤ (γ t + 6 * M * η₀) * starNorm Hstar (x t - xStar)`. -/
theorem inexactNewton_linear_of_continuous_const {p : ℕ}
    {F : EuclideanSpace ℝ (Fin p) → ℝ} {xStar : EuclideanSpace ℝ (Fin p)}
    {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hmin : IsLocalMin F xStar)
    (hF : ∀ y ∈ U, DifferentiableAt ℝ F y)
    (hg : ∀ y ∈ U, DifferentiableAt ℝ (gradient F) y)
    (hcont : ContinuousOn (hessianMatrix F) U)
    (hpos : (hessianMatrix F xStar).PosDef)
    {γbar : ℝ} (hγbar : γbar < 1) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    (let Hstar := hessianMatrix F xStar
     let M := max ‖Hstar‖ ‖Hstar⁻¹‖
     ∃ δ > 0, ∀ {x v : ℕ → EuclideanSpace ℝ (Fin p)} {γ : ℕ → ℝ},
       x 0 ∈ Metric.ball xStar δ → (∀ t, 0 ≤ γ t) → (∀ t, γ t ≤ γbar) →
       (∀ t, x (t + 1) = x t - v t) →
       (∀ t, ‖inexactResidual F (x t) (v t)‖ ≤ γ t * ‖gradient F (x t)‖) →
       Tendsto x atTop (𝓝 xStar) ∧ ConvergesLinearly Hstar x xStar ∧
         ∀ t, starNorm Hstar (x (t + 1) - xStar) ≤
           (γ t + 6 * M * η₀) * starNorm Hstar (x t - xStar)) := by
  by_cases hp : p = 0
  · subst hp
    refine ⟨1, zero_lt_one, fun {x _ _} _ _ _ _ _ ↦ ?_⟩
    obtain ⟨htend, hlin, h0⟩ := zero_dim_inexact_converges hpos x
    exact ⟨htend, hlin, fun t ↦ by
      rw [h0 t, Subsingleton.elim (x t) xStar, sub_self, starNorm_zero, mul_zero]⟩
  · dsimp only
    let Hstar := hessianMatrix F xStar
    let M := max ‖Hstar‖ ‖Hstar⁻¹‖
    obtain ⟨r₀, _, δ, hδ_pos, η₁, _, hη₁_le, _, _, h6Mη₁, horbit⟩ :=
      continuous_orbit_invariant hp hU hmin hF hg hcont hpos hγbar hη₀
    refine ⟨δ, hδ_pos, fun {x v γ} hx0 hγ0 hγ1 hx_step hres ↦ ?_⟩
    obtain ⟨_, hstep₁⟩ := horbit hx0 hγ0 hγ1 hx_step hres
    have hlin := convergesLinearly_of_continuous_step_bound hpos hγbar hγ1 h6Mη₁ hstep₁
    have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (le_max_left _ _)
    have hstep0 : ∀ t, starNorm Hstar (x (t + 1) - xStar) ≤
        (γ t + 6 * M * η₀) * starNorm Hstar (x t - xStar) := fun t ↦
      (hstep₁ t).trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hη₁_le (mul_nonneg (by norm_num) hM_nn)))
        (starNorm_nonneg Hstar _))
    exact ⟨(convergesLinearly_iff.mp hlin).1, hlin, hstep0⟩

private lemma vanishing_eta_step_of_continuous_orbit {p : ℕ} (hp : p ≠ 0)
    {F : EuclideanSpace ℝ (Fin p) → ℝ} {xStar : EuclideanSpace ℝ (Fin p)}
    {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hmin : IsLocalMin F xStar)
    (hF : ∀ y ∈ U, DifferentiableAt ℝ F y)
    (hg : ∀ y ∈ U, DifferentiableAt ℝ (gradient F) y)
    (hcont : ContinuousOn (hessianMatrix F) U)
    (hpos : (hessianMatrix F xStar).PosDef)
    {γbar r₀ η₁ : ℝ} (hγbar : γbar < 1) (hr₀ : Metric.ball xStar r₀ ⊆ U)
    (hosc : ∀ w ∈ Metric.ball xStar r₀, ‖hessianMatrix F w - hessianMatrix F xStar‖ ≤ η₁)
    (h6M : 6 * max ‖hessianMatrix F xStar‖ ‖(hessianMatrix F xStar)⁻¹‖ * η₁ ≤ (1 - max γbar 0) / 2)
    {x v : ℕ → EuclideanSpace ℝ (Fin p)} {γ : ℕ → ℝ}
    (htend : Tendsto x atTop (𝓝 xStar))
    (hx_ball : ∀ t, x t ∈ Metric.ball xStar r₀)
    (hγ0 : ∀ t, 0 ≤ γ t) (hγ1 : ∀ t, γ t ≤ γbar)
    (hx_step : ∀ t, x (t + 1) = x t - v t)
    (hres : ∀ t, ‖inexactResidual F (x t) (v t)‖ ≤ γ t * ‖gradient F (x t)‖) :
    ∃ η : ℕ → ℝ, (∀ t, 0 ≤ η t) ∧ Tendsto η atTop (𝓝 0) ∧
      ∀ t, starNorm (hessianMatrix F xStar) (x (t + 1) - xStar) ≤
        (γ t + 6 * max ‖hessianMatrix F xStar‖ ‖(hessianMatrix F xStar)⁻¹‖ * η t) *
          starNorm (hessianMatrix F xStar) (x t - xStar) := by
  let Hstar := hessianMatrix F xStar
  let M := max ‖Hstar‖ ‖Hstar⁻¹‖
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (le_max_left _ _)
  let s : ℕ → ℝ := fun t ↦ max ‖x t - xStar‖ ‖x (t + 1) - xStar‖
  let r : ℕ → ℝ := fun t ↦ min (2 * s t) ((s t + r₀) / 2)
  let η : ℕ → ℝ := fun t ↦ if s t = 0 then 0 else
    sSup ((fun z ↦ ‖hessianMatrix F z - Hstar‖) '' Metric.ball xStar (r t))
  have hs_lt : ∀ t, s t < r₀ := fun t ↦
    max_lt (by simpa [dist_eq_norm] using Metric.mem_ball.mp (hx_ball t))
      (by simpa [dist_eq_norm] using Metric.mem_ball.mp (hx_ball (t + 1)))
  have hs_nn : ∀ t, 0 ≤ s t := fun t ↦ le_max_of_le_left (norm_nonneg _)
  have hr_pos : ∀ t, s t ≠ 0 → 0 < r t := fun t hne ↦ by
    have hs_pos : 0 < s t := lt_of_le_of_ne (hs_nn t) (Ne.symm hne)
    exact lt_min (by positivity) (by linarith [hs_lt t])
  have hr_sub : ∀ t, s t ≠ 0 → Metric.ball xStar (r t) ⊆ Metric.ball xStar r₀ := fun t hne ↦
    Metric.ball_subset_ball ((min_le_right _ _).trans (by linarith [hs_lt t]))
  have h0_mem : ∀ t (h0 : s t ≠ 0),
      (0 : ℝ) ∈ (fun z ↦ ‖hessianMatrix F z - Hstar‖) '' Metric.ball xStar (r t) :=
    fun t h0 ↦ ⟨xStar, Metric.mem_ball_self (hr_pos t h0), by simp [Hstar]⟩
  have hbdd_set : ∀ t (h0 : s t ≠ 0),
      BddAbove ((fun z ↦ ‖hessianMatrix F z - Hstar‖) '' Metric.ball xStar (r t)) :=
    fun t h0 ↦ ⟨η₁, fun d ⟨z, hz, hd⟩ ↦ hd ▸ hosc z (hr_sub t h0 hz)⟩
  have hη_nn : ∀ t, 0 ≤ η t := fun t ↦ by
    dsimp only [η]
    split_ifs with h0
    · exact le_rfl
    · exact le_csSup (hbdd_set t h0) (h0_mem t h0)
  have hη_le : ∀ t, s t ≠ 0 → η t ≤ η₁ := fun t h0 ↦ by
    dsimp only [η]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0]
    exact csSup_le ⟨0, h0_mem t h0⟩ fun d ⟨z, hz, hd⟩ ↦ hd ▸ hosc z (hr_sub t h0 hz)
  have hη_tend : Tendsto η atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hcont_at : ContinuousAt (hessianMatrix F) xStar := hcont.continuousAt hU
    obtain ⟨δ_ε, hδ_ε_pos, hδ_ε⟩ := Metric.continuousAt_iff.mp hcont_at (ε / 2) (half_pos hε)
    have hs_tend : Tendsto s atTop (𝓝 0) := by
      have h1 : Tendsto (fun t ↦ ‖x t - xStar‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp htend
      have h2 : Tendsto (fun t ↦ ‖x (t + 1) - xStar‖) atTop (𝓝 0) :=
        (tendsto_add_atTop_iff_nat 1).mpr h1
      simpa using h1.max h2
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp (hs_tend.const_mul (2 : ℝ)) δ_ε hδ_ε_pos
    refine ⟨T, fun t ht ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hη_nn t)]
    by_cases h0 : s t = 0
    · simpa [η, h0] using hε
    · have h2s : 2 * s t < δ_ε := by
        simpa [Real.dist_eq, sub_zero, abs_of_nonneg (hs_nn t)] using hT t ht
      have hrt : r t < δ_ε := (min_le_left _ _).trans_lt h2s
      dsimp only [η]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0]
      have hle : sSup ((fun z ↦ ‖hessianMatrix F z - Hstar‖) '' Metric.ball xStar (r t)) ≤
          ε / 2 := by
        refine csSup_le ⟨0, h0_mem t h0⟩ ?_
        rintro d ⟨z, hz, rfl⟩
        have hz' : dist z xStar < δ_ε := (Metric.mem_ball.mp hz).trans hrt
        simpa [dist_eq_norm] using (hδ_ε hz').le
      linarith
  have hstep : ∀ t, starNorm Hstar (x (t + 1) - xStar) ≤
      (γ t + 6 * M * η t) * starNorm Hstar (x t - xStar) := by
    intro t
    by_cases h0 : s t = 0
    · have hxt : x t = xStar := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
        (h0 ▸ le_max_left _ _) (norm_nonneg _)))
      have hxt1 : x (t + 1) = xStar := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
        (h0 ▸ le_max_right _ _) (norm_nonneg _)))
      simp [hxt, hxt1, starNorm_zero]
    · have hs_pos : 0 < s t := lt_of_le_of_ne (hs_nn t) (Ne.symm h0)
      have hs_lt_rt : s t < r t := lt_min (by linarith) (by linarith [hs_lt t])
      have hxt_rt : x t ∈ Metric.ball xStar (r t) := by
        rw [Metric.mem_ball, dist_eq_norm]
        exact (le_max_left _ _).trans_lt hs_lt_rt
      have hxt1_rt : x (t + 1) ∈ Metric.ball xStar (r t) := by
        rw [Metric.mem_ball, dist_eq_norm]
        exact (le_max_right _ _).trans_lt hs_lt_rt
      have hsub_rt : Metric.ball xStar (r t) ⊆ U := (hr_sub t h0).trans hr₀
      have hdiff_rt : ∀ w ∈ Metric.ball xStar (r t),
          DifferentiableAt ℝ F w ∧ DifferentiableAt ℝ (gradient F) w :=
        fun w hw ↦ ⟨hF w (hsub_rt hw), hg w (hsub_rt hw)⟩
      have hosc_rt : ∀ w ∈ Metric.ball xStar (r t), ‖hessianMatrix F w - Hstar‖ ≤ η t := by
        intro w hw
        dsimp only [η]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0]
        exact le_csSup (hbdd_set t h0) ⟨w, hw, rfl⟩
      have h5M : 5 * (M * η t) ≤ 1 - max γbar 0 := by
        have hMηt : M * η t ≤ M * η₁ := mul_le_mul_of_nonneg_left (hη_le t h0) hM_nn
        have h1γ : 0 < 1 - max γbar 0 := sub_pos.mpr (max_lt hγbar zero_lt_one)
        have hMη_nn : 0 ≤ M * η t := mul_nonneg hM_nn (hη_nn t)
        linarith
      rw [hx_step t]
      exact starNorm_step_le_of_ball hp hdiff_rt (hcont.mono hsub_rt) hpos
        (gradient_eq_zero_of_isLocalMin hmin) hosc_rt (hγ0 t) (hγ1 t) h5M hxt_rt
        (hx_step t ▸ hxt1_rt) (hres t)
  exact ⟨η, hη_nn, hη_tend, hstep⟩

/-- **Theorem 3 (linear convergence under continuous Hessian)**: if `F` is twice differentiable
on a neighborhood `U` of a local minimizer `xStar` with `ContinuousOn (hessianMatrix F) U` and
`PosDef (hessianMatrix F xStar)`, and the forcing sequence satisfies `0 ≤ γ t ≤ γbar < 1`, then
for starting points sufficiently close to `xStar` the inexact Newton iterates converge linearly to
`xStar` and satisfy
`starNorm Hstar (x (t + 1) - xStar) ≤ (γ t + 6 * M * η t) * starNorm Hstar (x t - xStar)`
for a nonnegative sequence `η t → 0`. -/
theorem inexactNewton_linear_of_continuous {p : ℕ}
    {F : EuclideanSpace ℝ (Fin p) → ℝ} {xStar : EuclideanSpace ℝ (Fin p)}
    {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hmin : IsLocalMin F xStar)
    (hF : ∀ y ∈ U, DifferentiableAt ℝ F y)
    (hg : ∀ y ∈ U, DifferentiableAt ℝ (gradient F) y)
    (hcont : ContinuousOn (hessianMatrix F) U)
    (hpos : (hessianMatrix F xStar).PosDef)
    {γbar : ℝ} (hγbar : γbar < 1) :
    (let Hstar := hessianMatrix F xStar
     let M := max ‖Hstar‖ ‖Hstar⁻¹‖
     ∃ δ > 0, ∀ {x v : ℕ → EuclideanSpace ℝ (Fin p)} {γ : ℕ → ℝ},
       x 0 ∈ Metric.ball xStar δ → (∀ t, 0 ≤ γ t) → (∀ t, γ t ≤ γbar) →
       (∀ t, x (t + 1) = x t - v t) →
       (∀ t, ‖inexactResidual F (x t) (v t)‖ ≤ γ t * ‖gradient F (x t)‖) →
       Tendsto x atTop (𝓝 xStar) ∧ ConvergesLinearly Hstar x xStar ∧
         ∃ η : ℕ → ℝ, (∀ t, 0 ≤ η t) ∧ Tendsto η atTop (𝓝 0) ∧
           ∀ t, starNorm Hstar (x (t + 1) - xStar) ≤
             (γ t + 6 * M * η t) * starNorm Hstar (x t - xStar)) := by
  by_cases hp : p = 0
  · subst hp
    refine ⟨1, zero_lt_one, fun {x _ _} _ _ _ _ _ ↦ ?_⟩
    obtain ⟨htend, hlin, h0⟩ := zero_dim_inexact_converges hpos x
    exact ⟨htend, hlin, fun _ ↦ 0, fun _ ↦ le_rfl, tendsto_const_nhds, fun t ↦ by
      rw [h0 t, Subsingleton.elim (x t) xStar, sub_self, starNorm_zero, mul_zero]⟩
  · dsimp only
    let Hstar := hessianMatrix F xStar
    let M := max ‖Hstar‖ ‖Hstar⁻¹‖
    obtain ⟨r₀, _, δ, hδ_pos, η₁, _, _, hr₀_U, hr₀_osc, h6Mη₁, horbit⟩ :=
      continuous_orbit_invariant hp hU hmin hF hg hcont hpos hγbar zero_lt_one
    refine ⟨δ, hδ_pos, fun {x v γ} hx0 hγ0 hγ1 hx_step hres ↦ ?_⟩
    obtain ⟨hx_ball, hstep₁⟩ := horbit hx0 hγ0 hγ1 hx_step hres
    have hlin := convergesLinearly_of_continuous_step_bound hpos hγbar hγ1 h6Mη₁ hstep₁
    have htend : Tendsto x atTop (𝓝 xStar) := (convergesLinearly_iff.mp hlin).1
    obtain ⟨η, hη_nn, hη_tend, hη_step⟩ := vanishing_eta_step_of_continuous_orbit hp hU hmin hF hg
      hcont hpos hγbar hr₀_U hr₀_osc h6Mη₁ htend hx_ball hγ0 hγ1 hx_step hres
    exact ⟨htend, hlin, η, hη_nn, hη_tend, hη_step⟩

/-- **Theorem 3 (superlinear convergence)**: under the hypotheses of
`inexactNewton_linear_of_continuous`, if additionally `Tendsto γ atTop (𝓝 0)`, then
the inexact Newton sequence converges superlinearly to `xStar` in
`starNorm (hessianMatrix F xStar)`. -/
theorem inexactNewton_superlinear_of_continuous {p : ℕ}
    {F : EuclideanSpace ℝ (Fin p) → ℝ} {xStar : EuclideanSpace ℝ (Fin p)}
    {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hmin : IsLocalMin F xStar)
    (hF : ∀ y ∈ U, DifferentiableAt ℝ F y)
    (hg : ∀ y ∈ U, DifferentiableAt ℝ (gradient F) y)
    (hcont : ContinuousOn (hessianMatrix F) U)
    (hpos : (hessianMatrix F xStar).PosDef)
    {γbar : ℝ} (hγbar : γbar < 1) :
    ∃ δ > 0, ∀ {x v : ℕ → EuclideanSpace ℝ (Fin p)} {γ : ℕ → ℝ},
      x 0 ∈ Metric.ball xStar δ → (∀ t, 0 ≤ γ t) → (∀ t, γ t ≤ γbar) →
      Tendsto γ atTop (𝓝 0) → (∀ t, x (t + 1) = x t - v t) →
      (∀ t, ‖inexactResidual F (x t) (v t)‖ ≤ γ t * ‖gradient F (x t)‖) →
      ConvergesSuperlinearly (hessianMatrix F xStar) x xStar := by
  obtain ⟨δ, hδ_pos, hmain⟩ := inexactNewton_linear_of_continuous hU hmin hF hg hcont hpos hγbar
  refine ⟨δ, hδ_pos, fun {x v γ} hx0 hγ0 hγ1 hγ_tend hx_step hres ↦ ?_⟩
  obtain ⟨-, -, η, -, hη_tend, hstep⟩ := hmain hx0 hγ0 hγ1 hx_step hres
  let M := max ‖hessianMatrix F xStar‖ ‖(hessianMatrix F xStar)⁻¹‖
  have hα_tend : Tendsto (fun t ↦ γ t + 6 * M * η t) atTop (𝓝 0) := by
    simpa using hγ_tend.add (hη_tend.const_mul (6 * M))
  exact convergesSuperlinearly_of_step_ratio hpos.isUnit hα_tend (Eventually.of_forall hstep)

private lemma starNorm_step_le_of_lipschitz {p : ℕ} (hp : p ≠ 0)
    {F : EuclideanSpace ℝ (Fin p) → ℝ} {xStar x v : EuclideanSpace ℝ (Fin p)}
    {r L γ γbar : ℝ}
    (hdiff : ∀ w ∈ Metric.ball xStar r,
      DifferentiableAt ℝ F w ∧ DifferentiableAt ℝ (gradient F) w)
    (hLip : HasLipschitzHessianOn F (Metric.ball xStar r) L)
    (hpos : (hessianMatrix F xStar).PosDef) (hgrad : gradient F xStar = 0)
    (hL0 : 0 ≤ L) (hγbar : γbar < 1) (hγ0 : 0 ≤ γ) (hγ : γ ≤ γbar)
    (hx : x ∈ Metric.ball xStar r)
    (h3M : 3 * max ‖hessianMatrix F xStar‖ ‖(hessianMatrix F xStar)⁻¹‖ *
      starNorm (hessianMatrix F xStar) (x - xStar) < r)
    (hsmall : 14 * L * max ‖hessianMatrix F xStar‖ ‖(hessianMatrix F xStar)⁻¹‖ ^ 2 *
      starNorm (hessianMatrix F xStar) (x - xStar) ≤ (1 - max γbar 0) / 2)
    (hres : ‖inexactResidual F x v‖ ≤ γ * ‖gradient F x‖) :
    x - v ∈ Metric.ball xStar r ∧
      HasLinearQuadraticStep (hessianMatrix F xStar) x (x - v) xStar γ
        (14 * L * max ‖hessianMatrix F xStar‖ ‖(hessianMatrix F xStar)⁻¹‖ ^ 2) ∧
      starNorm (hessianMatrix F xStar) ((x - v) - xStar) ≤
        ((max γbar 0 + 1) / 2) * starNorm (hessianMatrix F xStar) (x - xStar) := by
  let Hstar := hessianMatrix F xStar
  let M := max ‖Hstar‖ ‖Hstar⁻¹‖
  let γbar' := max γbar 0
  let d := starNorm Hstar (x - xStar)
  obtain ⟨_, hM_ge⟩ := inv_norm_pos_and_one_le_max_of_posDef hp hpos
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge
  have hd_nn : 0 ≤ d := starNorm_nonneg Hstar _
  have hx_norm : ‖x - xStar‖ ≤ M * d := norm_le_max_mul_starNorm hpos _
  have hu_nn : 0 ≤ L * M ^ 2 * d := by positivity
  have hu_le : L * M ^ 2 * d ≤ (1 - γbar') / 28 := by linarith [hsmall]
  have h1γ : 0 < 1 - γbar' := sub_pos.mpr (max_lt hγbar zero_lt_one)
  have hu_lt1 : L * M ^ 2 * d < 1 := hu_le.trans_lt (by linarith [le_max_right γbar 0])
  have hx_bound : M * ‖hessianMatrix F x - Hstar‖ ≤ L * M ^ 2 * d := by
    have hHx := (hasLipschitzHessianOn_iff.mp hLip) x hx xStar
      (Metric.mem_ball_self (Metric.pos_of_mem_ball hx))
    calc M * ‖hessianMatrix F x - Hstar‖ ≤ M * (L * ‖x - xStar‖) :=
          mul_le_mul_of_nonneg_left hHx hM_pos.le
      _ ≤ M * (L * (M * d)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx_norm hL0) hM_pos.le
      _ = L * M ^ 2 * d := by ring
  obtain ⟨hunit, hinv⟩ := inv_hessianMatrix_le_of_sub_bound hp hpos hu_lt1 hx_bound
  have hgx_err := norm_gradient_sub_hessianMatrix_le_of_lipschitz hdiff hgrad hLip hx
  have hgx_le : ‖gradient F x‖ ≤ d + (L / 2) * M ^ 2 * d ^ 2 := by
    have hgx_tri := norm_gradient_le_of_starNorm_add_err hgx_err
    have hsq : ‖x - xStar‖ ^ 2 ≤ (M * d) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hx_norm 2
    calc ‖gradient F x‖ ≤ d + (L / 2) * ‖x - xStar‖ ^ 2 := hgx_tri
      _ ≤ d + (L / 2) * (M * d) ^ 2 :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq (by positivity))
      _ = d + (L / 2) * M ^ 2 * d ^ 2 := by ring
  have hv_le : ‖v‖ ≤ 2 * M * d := by
    have hv_lin := norm_le_l2_opNorm_inv_mul_norm_toEuclideanLin hunit v
    have hHv := norm_toEuclideanLin_hessianMatrix_le_of_inexactResidual hres
    have hgx_fac : ‖gradient F x‖ ≤ (1 + (L * M ^ 2 * d) / 2) * d := by
      linarith [show d + (L / 2) * M ^ 2 * d ^ 2 = (1 + (L * M ^ 2 * d) / 2) * d by ring]
    have hcoef : (1 + γ) * (1 + (L * M ^ 2 * d) / 2) ≤ 2 * (1 - L * M ^ 2 * d) := by
      have hγ_le : γ ≤ γbar' := hγ.trans (le_max_left _ _)
      nlinarith
    have hv1 : ‖v‖ ≤ (M / (1 - L * M ^ 2 * d)) * ((1 + γ) * (1 + (L * M ^ 2 * d) / 2) * d) :=
      hv_lin.trans (mul_le_mul hinv
        (hHv.trans ((mul_le_mul_of_nonneg_left hgx_fac (add_nonneg zero_le_one hγ0)).trans_eq
          (by ring)))
        (norm_nonneg _) (div_nonneg hM_pos.le (sub_nonneg.mpr hu_lt1.le)))
    have hdiv : (M / (1 - L * M ^ 2 * d)) * ((1 + γ) * (1 + (L * M ^ 2 * d) / 2)) ≤ 2 * M := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (sub_pos.mpr hu_lt1)]
      exact (mul_le_mul_of_nonneg_left hcoef hM_pos.le).trans_eq (by ring)
    calc ‖v‖ ≤ ((M / (1 - L * M ^ 2 * d)) * ((1 + γ) * (1 + (L * M ^ 2 * d) / 2))) * d := by
          linarith [show (M / (1 - L * M ^ 2 * d)) * ((1 + γ) * (1 + (L * M ^ 2 * d) / 2) * d) =
            ((M / (1 - L * M ^ 2 * d)) * ((1 + γ) * (1 + (L * M ^ 2 * d) / 2))) * d by ring]
      _ ≤ (2 * M) * d := mul_le_mul_of_nonneg_right hdiv hd_nn
      _ = 2 * M * d := by ring
  have hnext_norm : ‖(x - v) - xStar‖ ≤ 3 * M * d := by
    rw [show (x - v) - xStar = (x - xStar) - v by abel]
    calc ‖(x - xStar) - v‖ ≤ ‖x - xStar‖ + ‖v‖ := norm_sub_le _ _
      _ ≤ M * d + 2 * M * d := add_le_add hx_norm hv_le
      _ = 3 * M * d := by ring
  have hx_next_ball : x - v ∈ Metric.ball xStar r := by
    rw [Metric.mem_ball, dist_eq_norm]; exact hnext_norm.trans_lt h3M
  have hrem := norm_gradient_sub_sub_hessianMatrix_le_of_lipschitz hdiff hLip hx hx_next_ball
  have hrem_eq :
      gradient F (x - v) - gradient F x - (hessianMatrix F x).toEuclideanLin ((x - v) - x) =
        gradient F (x - v) + inexactResidual F x v := by
    rw [show (x - v) - x = -v by abel, map_neg, inexactResidual_def]; abel
  rw [hrem_eq, show (x - v) - x = -v by abel, norm_neg] at hrem
  have hg_next : ‖gradient F (x - v)‖ ≤ γ * d + (5 / 2) * L * M ^ 2 * d ^ 2 := by
    have hv_sq : ‖v‖ ^ 2 ≤ (2 * M * d) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv_le 2
    have hγ_lt1 : γ ≤ 1 := (hγ.trans (le_max_left _ _)).trans (le_of_lt (max_lt hγbar zero_lt_one))
    calc ‖gradient F (x - v)‖
        = ‖(gradient F (x - v) + inexactResidual F x v) - inexactResidual F x v‖ := by abel_nf
      _ ≤ ‖gradient F (x - v) + inexactResidual F x v‖ + ‖inexactResidual F x v‖ :=
          norm_sub_le _ _
      _ ≤ (L / 2) * ‖v‖ ^ 2 + γ * ‖gradient F x‖ := add_le_add hrem hres
      _ ≤ (L / 2) * (2 * M * d) ^ 2 + γ * (d + (L / 2) * M ^ 2 * d ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hv_sq (by positivity))
            (mul_le_mul_of_nonneg_left hgx_le hγ0)
      _ ≤ 2 * L * M ^ 2 * d ^ 2 + (γ * d + 1 * ((L / 2) * M ^ 2 * d ^ 2)) := by
          have hmul : γ * ((L / 2) * M ^ 2 * d ^ 2) ≤ 1 * ((L / 2) * M ^ 2 * d ^ 2) :=
            mul_le_mul_of_nonneg_right hγ_lt1 (by positivity)
          linarith
      _ = γ * d + (5 / 2) * L * M ^ 2 * d ^ 2 := by ring
  have hnext_err := norm_gradient_sub_hessianMatrix_le_of_lipschitz hdiff hgrad hLip hx_next_ball
  have hstar_next : starNorm Hstar ((x - v) - xStar) ≤ γ * d + 7 * L * M ^ 2 * d ^ 2 := by
    have htri := starNorm_le_norm_gradient_add_err hnext_err
    have hsq_next : ‖(x - v) - xStar‖ ^ 2 ≤ (3 * M * d) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnext_norm 2
    calc starNorm Hstar ((x - v) - xStar)
        ≤ ‖gradient F (x - v)‖ + (L / 2) * ‖(x - v) - xStar‖ ^ 2 := htri
      _ ≤ (γ * d + (5 / 2) * L * M ^ 2 * d ^ 2) + (L / 2) * (3 * M * d) ^ 2 :=
          add_le_add hg_next (mul_le_mul_of_nonneg_left hsq_next (by positivity))
      _ = γ * d + 7 * L * M ^ 2 * d ^ 2 := by ring
  have hlq : HasLinearQuadraticStep Hstar x (x - v) xStar γ (14 * L * M ^ 2) := by
    rw [hasLinearQuadraticStep_iff]
    refine hstar_next.trans ?_
    have hnn : 0 ≤ 7 * L * M ^ 2 * d ^ 2 := by positivity
    linarith
  have hlin_step : starNorm Hstar ((x - v) - xStar) ≤ ((γbar' + 1) / 2) * d := by
    have h1 : γ * d ≤ γbar' * d := mul_le_mul_of_nonneg_right (hγ.trans (le_max_left _ _)) hd_nn
    have h2 : 14 * L * M ^ 2 * d ^ 2 ≤ ((1 - γbar') / 2) * d := by
      have hmul := mul_le_mul_of_nonneg_right hsmall hd_nn
      linarith
    have h3 : starNorm Hstar ((x - v) - xStar) ≤ γ * d + 14 * L * M ^ 2 * d ^ 2 :=
      hasLinearQuadraticStep_iff.mp hlq
    linarith
  exact ⟨hx_next_ball, hlq, hlin_step⟩

/-- **Theorem 3 (linear-quadratic convergence under Lipschitz Hessian)**: if `F` is twice
differentiable on a neighborhood `U` of a local minimizer `xStar` with `HasLipschitzHessianOn F U L`
(`0 ≤ L`), `PosDef (hessianMatrix F xStar)`, and `0 ≤ γ t ≤ γbar < 1`, then for starting points
sufficiently close to `xStar`, `x` converges to `xStar`, every step satisfies
`HasLinearQuadraticStep Hstar (x t) (x (t + 1)) xStar (γ t) (14 * L * M ^ 2)`, and `x` has a
linear-quadratic convergence rate. -/
theorem inexactNewton_linearQuadratic_of_lipschitz {p : ℕ}
    {F : EuclideanSpace ℝ (Fin p) → ℝ} {xStar : EuclideanSpace ℝ (Fin p)}
    {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hmin : IsLocalMin F xStar)
    (hF : ∀ y ∈ U, DifferentiableAt ℝ F y)
    (hg : ∀ y ∈ U, DifferentiableAt ℝ (gradient F) y)
    (hpos : (hessianMatrix F xStar).PosDef)
    {γbar : ℝ} (hγbar : γbar < 1) {L : ℝ} (hL0 : 0 ≤ L) (hLip : HasLipschitzHessianOn F U L) :
    (let Hstar := hessianMatrix F xStar
     let M := max ‖Hstar‖ ‖Hstar⁻¹‖
     ∃ δ > 0, ∀ {x v : ℕ → EuclideanSpace ℝ (Fin p)} {γ : ℕ → ℝ},
       x 0 ∈ Metric.ball xStar δ → (∀ t, 0 ≤ γ t) → (∀ t, γ t ≤ γbar) →
       (∀ t, x (t + 1) = x t - v t) →
       (∀ t, ‖inexactResidual F (x t) (v t)‖ ≤ γ t * ‖gradient F (x t)‖) →
       Tendsto x atTop (𝓝 xStar) ∧
         (∀ t, HasLinearQuadraticStep Hstar (x t) (x (t + 1)) xStar (γ t) (14 * L * M ^ 2)) ∧
         HasLinearQuadraticRate Hstar x xStar) := by
  by_cases hp : p = 0
  · subst hp
    refine ⟨1, zero_lt_one, fun {x _ γ} _ _ _ _ _ ↦ ?_⟩
    obtain ⟨htend, -, h0⟩ := zero_dim_inexact_converges hpos x
    have hstep : ∀ t, HasLinearQuadraticStep (hessianMatrix F xStar) (x t) (x (t + 1)) xStar
        (γ t) (14 * L * (max ‖hessianMatrix F xStar‖ ‖(hessianMatrix F xStar)⁻¹‖) ^ 2) :=
      fun t ↦ by
        rw [hasLinearQuadraticStep_iff, h0 t, Subsingleton.elim (x t) xStar, sub_self,
          starNorm_zero]
        simp
    refine ⟨htend, hstep, hasLinearQuadraticRate_iff.mpr
      ⟨htend, 0, 14 * L * (max ‖hessianMatrix F xStar‖ ‖(hessianMatrix F xStar)⁻¹‖) ^ 2,
        le_rfl, zero_lt_one, by positivity, Eventually.of_forall fun t ↦ by
          rw [hasLinearQuadraticStep_iff, h0 t, Subsingleton.elim (x t) xStar, sub_self,
            starNorm_zero]
          simp⟩⟩
  · dsimp only
    let Hstar := hessianMatrix F xStar
    let M := max ‖Hstar‖ ‖Hstar⁻¹‖
    obtain ⟨_, hM_ge⟩ := inv_norm_pos_and_one_le_max_of_posDef hp hpos
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp hU
    let γbar' := max γbar 0
    have h1γ : 0 < 1 - γbar' := sub_pos.mpr (max_lt hγbar zero_lt_one)
    let R := min (r₀ / (3 * M + 1)) ((1 - γbar') / (28 * L * M ^ 2 + 1))
    have hR_pos : 0 < R := lt_min (div_pos hr₀_pos (by positivity)) (div_pos h1γ (by positivity))
    let δ := R / M
    have hδ_pos : 0 < δ := div_pos hR_pos hM_pos
    refine ⟨δ, hδ_pos, fun {x v γ} hx0 hγ0 hγ1 hx_step hres ↦ ?_⟩
    have hdiff : ∀ w ∈ Metric.ball xStar r₀,
        DifferentiableAt ℝ F w ∧ DifferentiableAt ℝ (gradient F) w :=
      fun w hw ↦ ⟨hF w (hr₀_sub hw), hg w (hr₀_sub hw)⟩
    have hLip_ball : HasLipschitzHessianOn F (Metric.ball xStar r₀) L :=
      hasLipschitzHessianOn_iff.mpr fun a ha b hb ↦
        (hasLipschitzHessianOn_iff.mp hLip) a (hr₀_sub ha) b (hr₀_sub hb)
    have hgrad : gradient F xStar = 0 := gradient_eq_zero_of_isLocalMin hmin
    have hstar0 : starNorm Hstar (x 0 - xStar) < R := by
      have h0 : ‖x 0 - xStar‖ < δ := Metric.mem_ball.mp hx0
      calc starNorm Hstar (x 0 - xStar) ≤ M * ‖x 0 - xStar‖ := starNorm_le_max_mul_norm _
        _ < M * δ := mul_lt_mul_of_pos_left h0 hM_pos
        _ = R := mul_div_cancel₀ R hM_pos.ne'
    have hR_3M : 3 * M * R < r₀ := by
      have h1 : R ≤ r₀ / (3 * M + 1) := min_le_left _ _
      have h2 : R * (3 * M + 1) ≤ r₀ := (le_div_iff₀ (by positivity)).mp h1
      linarith
    have hR_14 : 14 * L * M ^ 2 * R ≤ (1 - γbar') / 2 := by
      have h1 : R ≤ (1 - γbar') / (28 * L * M ^ 2 + 1) := min_le_right _ _
      have h2 : R * (28 * L * M ^ 2 + 1) ≤ 1 - γbar' := (le_div_iff₀ (by positivity)).mp h1
      linarith
    have hρ1 : (γbar' + 1) / 2 < 1 := by linarith [max_lt hγbar zero_lt_one]
    have hinv : ∀ t, starNorm Hstar (x t - xStar) < R ∧ x t ∈ Metric.ball xStar r₀ := by
      intro t
      induction t with
      | zero =>
        have hx0_ball : x 0 ∈ Metric.ball xStar r₀ := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hx0_norm : ‖x 0 - xStar‖ ≤ M * starNorm Hstar (x 0 - xStar) :=
            norm_le_max_mul_starNorm hpos _
          calc ‖x 0 - xStar‖ ≤ M * starNorm Hstar (x 0 - xStar) := hx0_norm
            _ < M * R := mul_lt_mul_of_pos_left hstar0 hM_pos
            _ ≤ 3 * M * R := by nlinarith [hR_pos, hM_ge]
            _ < r₀ := hR_3M
        exact ⟨hstar0, hx0_ball⟩
      | succ t ih =>
        obtain ⟨ht_R, ht_ball⟩ := ih
        have h3M_t : 3 * M * starNorm Hstar (x t - xStar) < r₀ :=
          (mul_le_mul_of_nonneg_left ht_R.le (by positivity)).trans_lt hR_3M
        have h14_t : 14 * L * M ^ 2 * starNorm Hstar (x t - xStar) ≤ (1 - γbar') / 2 :=
          (mul_le_mul_of_nonneg_left ht_R.le (by positivity)).trans hR_14
        obtain ⟨hxt1_ball, -, hlin_t⟩ := starNorm_step_le_of_lipschitz hp hdiff hLip_ball hpos
          hgrad hL0 hγbar (hγ0 t) (hγ1 t) ht_ball h3M_t h14_t (hres t)
        have hxt1_R : starNorm Hstar (x (t + 1) - xStar) < R := by
          rw [hx_step t]
          calc starNorm Hstar ((x t - v t) - xStar)
              ≤ ((γbar' + 1) / 2) * starNorm Hstar (x t - xStar) := hlin_t
            _ ≤ 1 * starNorm Hstar (x t - xStar) :=
                mul_le_mul_of_nonneg_right hρ1.le (starNorm_nonneg Hstar _)
            _ = starNorm Hstar (x t - xStar) := one_mul _
            _ < R := ht_R
        exact ⟨hxt1_R, hx_step t ▸ hxt1_ball⟩
    have hstep_all : ∀ t,
        HasLinearQuadraticStep Hstar (x t) (x (t + 1)) xStar (γ t) (14 * L * M ^ 2) ∧
        starNorm Hstar (x (t + 1) - xStar) ≤ ((γbar' + 1) / 2) * starNorm Hstar (x t - xStar) := by
      intro t
      have ht_R := (hinv t).1
      have h3M_t : 3 * M * starNorm Hstar (x t - xStar) < r₀ :=
        (mul_le_mul_of_nonneg_left ht_R.le (by positivity)).trans_lt hR_3M
      have h14_t : 14 * L * M ^ 2 * starNorm Hstar (x t - xStar) ≤ (1 - γbar') / 2 :=
        (mul_le_mul_of_nonneg_left ht_R.le (by positivity)).trans hR_14
      obtain ⟨-, hlq, hlin_t⟩ := starNorm_step_le_of_lipschitz hp hdiff hLip_ball hpos
        hgrad hL0 hγbar (hγ0 t) (hγ1 t) (hinv t).2 h3M_t h14_t (hres t)
      rw [← hx_step t] at hlq hlin_t
      exact ⟨hlq, hlin_t⟩
    have hlin : ConvergesLinearly Hstar x xStar :=
      convergesLinearly_of_eventually_step_le hpos.isUnit hρ1
        (Eventually.of_forall fun t ↦ (hstep_all t).2)
    have htend : Tendsto x atTop (𝓝 xStar) := (convergesLinearly_iff.mp hlin).1
    have hrate : HasLinearQuadraticRate Hstar x xStar := by
      rw [hasLinearQuadraticRate_iff]
      refine ⟨htend, γbar', 14 * L * M ^ 2, le_max_right _ _, max_lt hγbar zero_lt_one,
        by positivity, Eventually.of_forall fun t ↦ ?_⟩
      rw [hasLinearQuadraticStep_iff]
      have h1 := hasLinearQuadraticStep_iff.mp (hstep_all t).1
      exact h1.trans (add_le_add (mul_le_mul_of_nonneg_right ((hγ1 t).trans (le_max_left _ _))
        (starNorm_nonneg Hstar _)) le_rfl)
    exact ⟨htend, fun t ↦ (hstep_all t).1, hrate⟩

/-- Sequence-level transfer from `HasLinearQuadraticStep` and `γ t ≤ C * ‖gradient F (x t)‖`
to `ConvergesQuadratically (hessianMatrix F xStar) x xStar`. -/
theorem convergesQuadratically_of_hasLinearQuadraticStep {p : ℕ}
    {F : EuclideanSpace ℝ (Fin p) → ℝ} {xStar : EuclideanSpace ℝ (Fin p)}
    {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hmin : IsLocalMin F xStar)
    (hF : ∀ y ∈ U, DifferentiableAt ℝ F y)
    (hg : ∀ y ∈ U, DifferentiableAt ℝ (gradient F) y)
    (hpos : (hessianMatrix F xStar).PosDef)
    {L K C : ℝ} (hLip : HasLipschitzHessianOn F U L) (hC : 0 ≤ C)
    {x : ℕ → EuclideanSpace ℝ (Fin p)} {γ : ℕ → ℝ}
    (htend : Tendsto x atTop (𝓝 xStar))
    (hstep : ∀ᶠ t in atTop, HasLinearQuadraticStep (hessianMatrix F xStar)
      (x t) (x (t + 1)) xStar (γ t) K)
    (hbigO : ∀ᶠ t in atTop, γ t ≤ C * ‖gradient F (x t)‖) :
    ConvergesQuadratically (hessianMatrix F xStar) x xStar := by
  let Hstar := hessianMatrix F xStar
  let M := max ‖Hstar‖ ‖Hstar⁻¹‖
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp hU
  have hdiff : ∀ w ∈ Metric.ball xStar r₀,
      DifferentiableAt ℝ F w ∧ DifferentiableAt ℝ (gradient F) w :=
    fun w hw ↦ ⟨hF w (hr₀_sub hw), hg w (hr₀_sub hw)⟩
  have hLip_ball : HasLipschitzHessianOn F (Metric.ball xStar r₀) L :=
    hasLipschitzHessianOn_iff.mpr fun a ha b hb ↦
      (hasLipschitzHessianOn_iff.mp hLip) a (hr₀_sub ha) b (hr₀_sub hb)
  have hgrad : gradient F xStar = 0 := gradient_eq_zero_of_isLocalMin hmin
  have hev_ball : ∀ᶠ t in atTop, x t ∈ Metric.ball xStar r₀ :=
    htend.eventually (Metric.ball_mem_nhds xStar hr₀_pos)
  have hev_one : ∀ᶠ t in atTop, ‖x t - xStar‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using
      htend.eventually (Metric.closedBall_mem_nhds xStar zero_lt_one)
  let K' := C * (1 + (|L| / 2) * M) + K
  have hsq_ev : ∀ᶠ t in atTop,
      starNorm Hstar (x (t + 1) - xStar) ≤ K' * starNorm Hstar (x t - xStar) ^ 2 := by
    filter_upwards [hstep, hbigO, hev_ball, hev_one] with t ht hγt hxt_ball hxt_one
    have herr := norm_gradient_sub_hessianMatrix_le_of_lipschitz hdiff hgrad hLip_ball hxt_ball
    have hgrad_le : ‖gradient F (x t)‖ ≤
        (1 + (|L| / 2) * M) * starNorm Hstar (x t - xStar) := by
      have htri := norm_gradient_le_of_starNorm_add_err herr
      have hquad : (L / 2) * ‖x t - xStar‖ ^ 2 ≤ (|L| / 2) * M * starNorm Hstar (x t - xStar) := by
        calc (L / 2) * ‖x t - xStar‖ ^ 2
            ≤ (|L| / 2) * ‖x t - xStar‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_abs_self L) zero_le_two)
                (sq_nonneg _)
          _ ≤ (|L| / 2) * (1 * ‖x t - xStar‖) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              calc ‖x t - xStar‖ ^ 2 = ‖x t - xStar‖ * ‖x t - xStar‖ := sq _
                _ ≤ 1 * ‖x t - xStar‖ := mul_le_mul_of_nonneg_right hxt_one (norm_nonneg _)
          _ ≤ (|L| / 2) * (M * starNorm Hstar (x t - xStar)) := by
              rw [one_mul]
              exact mul_le_mul_of_nonneg_left (norm_le_max_mul_starNorm hpos _) (by positivity)
          _ = (|L| / 2) * M * starNorm Hstar (x t - xStar) := by ring
      linarith
    have hγ_star : γ t ≤ C * (1 + (|L| / 2) * M) * starNorm Hstar (x t - xStar) := by
      calc γ t ≤ C * ‖gradient F (x t)‖ := hγt
        _ ≤ C * ((1 + (|L| / 2) * M) * starNorm Hstar (x t - xStar)) :=
            mul_le_mul_of_nonneg_left hgrad_le hC
        _ = C * (1 + (|L| / 2) * M) * starNorm Hstar (x t - xStar) := by ring
    have ht' := hasLinearQuadraticStep_iff.mp ht
    calc starNorm Hstar (x (t + 1) - xStar)
        ≤ γ t * starNorm Hstar (x t - xStar) + K * starNorm Hstar (x t - xStar) ^ 2 := ht'
      _ ≤ (C * (1 + (|L| / 2) * M) * starNorm Hstar (x t - xStar)) *
            starNorm Hstar (x t - xStar) + K * starNorm Hstar (x t - xStar) ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right hγ_star (starNorm_nonneg Hstar _)) le_rfl
      _ = K' * starNorm Hstar (x t - xStar) ^ 2 := by dsimp [K']; ring
  exact convergesQuadratically_of_step_sq_le htend hsq_ev

/-- **Theorem 3 (quadratic convergence)**: under the hypotheses of
`inexactNewton_linearQuadratic_of_lipschitz`, if additionally the forcing sequence
satisfies `∃ C ≥ 0, ∀ t, γ t ≤ C * ‖gradient F (x t)‖`, then `x` converges quadratically to
`xStar` in `starNorm (hessianMatrix F xStar)`. -/
theorem inexactNewton_quadratic_of_bigO {p : ℕ}
    {F : EuclideanSpace ℝ (Fin p) → ℝ} {xStar : EuclideanSpace ℝ (Fin p)}
    {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hmin : IsLocalMin F xStar)
    (hF : ∀ y ∈ U, DifferentiableAt ℝ F y)
    (hg : ∀ y ∈ U, DifferentiableAt ℝ (gradient F) y)
    (hpos : (hessianMatrix F xStar).PosDef)
    {γbar : ℝ} (hγbar : γbar < 1) {L : ℝ} (hL0 : 0 ≤ L) (hLip : HasLipschitzHessianOn F U L) :
    ∃ δ > 0, ∀ {x v : ℕ → EuclideanSpace ℝ (Fin p)} {γ : ℕ → ℝ},
      x 0 ∈ Metric.ball xStar δ → (∀ t, 0 ≤ γ t) → (∀ t, γ t ≤ γbar) →
      (∃ C ≥ 0, ∀ t, γ t ≤ C * ‖gradient F (x t)‖) →
      (∀ t, x (t + 1) = x t - v t) →
      (∀ t, ‖inexactResidual F (x t) (v t)‖ ≤ γ t * ‖gradient F (x t)‖) →
      ConvergesQuadratically (hessianMatrix F xStar) x xStar := by
  obtain ⟨δ, hδ_pos, hmain⟩ :=
    inexactNewton_linearQuadratic_of_lipschitz hU hmin hF hg hpos hγbar hL0 hLip
  refine ⟨δ, hδ_pos, fun {x v γ} hx0 hγ0 hγ1 ⟨C, hC0, hγC⟩ hx_step hres ↦ ?_⟩
  obtain ⟨htend, hstep, -⟩ := hmain hx0 hγ0 hγ1 hx_step hres
  exact convergesQuadratically_of_hasLinearQuadraticStep hU hmin hF hg hpos hLip hC0 htend
    (Eventually.of_forall hstep) (Eventually.of_forall hγC)

end InexactNewtonConvergence

end Papers.arxiv_1608_02875

end

end
