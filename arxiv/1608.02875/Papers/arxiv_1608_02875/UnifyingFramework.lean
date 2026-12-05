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

public import Papers.arxiv_1608_02875.ReSubSketchNewton

import PaperLib.Analysis.Matrix.OperatorNormFrobenius

/-!
# Unifying Inexact Newton Framework, Inexact Sub-sampled Newton, and Sub-sampled Gradients

Formalization of Sections 5.1, 5.3, 5.4, and Appendix C of *Revisiting Sub-sampled Newton Methods*
(`arXiv:1608.02875v2`, submitted 2016-09-05):

1. **Unifying framework (Theorem 7)**: `univFrameStep`,
   `univFrameStep_def`, `inexactResidual_inv_eq`,
   `norm_inexactResidual_inv_le`, `univFrame_linear`,
   `univFrame_superlinear`, `univFrame_linearQuadratic`,
   `univFrame_quadratic`, and shared finite-sum adaptive orbit wrappers
   `univFrame_local_superlinear`, `finiteSumObj_nhd_setup`,
   `sigma_le_K_of_finiteSumObj`, `finiteSumObj_adaptive_finiteHorizon`,
   `finiteSumObj_adaptive_linearQuadratic`.
2. **Inexact Sub-sampled Newton (Theorem 10)**:
   `inexactSubsampled_residual_le`, `inexactSubsampled_linear`,
   `inexactSubsampled_linearQuadratic`.
3. **Sub-sampled Hessian and Gradient (Algorithm 6, Theorem 11)**:
   `subsampledGradient`, `subsampledGradient_def`,
   `integral_subsampledGradient`, `subHessianGradStep`,
   `subHessianGradStep_def`, `subHessianGradient_residual_le`,
   `subGradient_linear`, `subGradient_linearQuadratic`.

## Source correspondence

From `inexct_newton.tex` (`arXiv:1608.02875v2`):
- Sec. 5.1 & App. C (Theorem 7): `univFrameStep`, `inexactResidual_inv_eq`,
  `norm_inexactResidual_inv_le`, `univFrame_linear`, `univFrame_superlinear`,
  `univFrame_linearQuadratic`, `univFrame_quadratic`.
- Sec. 5.3 & App. C (Eq. (11), Theorem 10): `inexactSubsampled_residual_le`,
  `inexactSubsampled_linear`, `inexactSubsampled_linearQuadratic`.
- Sec. 5.4 & App. C (Algorithm 6, Theorem 11):
  `subsampledGradient`, `integral_subsampledGradient`, `subHessianGradStep`,
  `subHessianGradient_residual_le`, `subGradient_linear`, `subGradient_linearQuadratic`.

## Formalization Notes

Sec. 5.1 (Theorem 7, Parts 1 and 3) and Sec. 5.3–5.4 (Theorems 10 and 11): the forcing condition
omits the uniform upper bound `γ^{(t)} ≤ γbar < 1` (shared with Theorem 3, Sec. 3); formalized
here with uniform bound `≤ γbar < 1` (see `README.md`, Note 4).
-/

public section

noncomputable section

open Filter InnerProductSpace Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_1608_02875

/-! ### 1. Unifying Inexact Newton Framework (Theorem 7) -/

section UnifyingFramework

/-- One Newton-like update step `x - H⁻¹ ∇ F(x)` using preconditioner `H`. -/
def univFrameStep {p : ℕ} (F : EuclideanSpace ℝ (Fin p) → ℝ)
    (H : Matrix (Fin p) (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  x - H⁻¹.toEuclideanLin (gradient F x)

/-- Definitional unfolding of `univFrameStep`. -/
theorem univFrameStep_def {p : ℕ} (F : EuclideanSpace ℝ (Fin p) → ℝ)
    (H : Matrix (Fin p) (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    univFrameStep F H x = x - H⁻¹.toEuclideanLin (gradient F x) := by rfl

/-- Exact residual identity for invertible `H`:
`inexactResidual F x (H⁻¹ ∇ F(x)) = ((∇² F(x) - H) * H⁻¹) ∇ F(x)`. -/
theorem inexactResidual_inv_eq {p : ℕ} (F : EuclideanSpace ℝ (Fin p) → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) {H : Matrix (Fin p) (Fin p) ℝ} (hH : IsUnit H) :
    inexactResidual F x (H⁻¹.toEuclideanLin (gradient F x)) =
      ((hessianMatrix F x - H) * H⁻¹).toEuclideanLin (gradient F x) := by
  have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH
  rw [inexactResidual_def, Matrix.sub_mul]
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mul_nonsing_inv H hdet]

/-- Residual norm bound in Theorem 7: for invertible `H`,
`‖inexactResidual F x (H⁻¹ ∇ F(x))‖ ≤ ‖(∇² F(x) - H) * H⁻¹‖ * ‖∇ F(x)‖`. -/
theorem norm_inexactResidual_inv_le {p : ℕ} (F : EuclideanSpace ℝ (Fin p) → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) {H : Matrix (Fin p) (Fin p) ℝ} (hH : IsUnit H) :
    ‖inexactResidual F x (H⁻¹.toEuclideanLin (gradient F x))‖ ≤
      ‖(hessianMatrix F x - H) * H⁻¹‖ * ‖gradient F x‖ := by
  rw [inexactResidual_inv_eq F x hH, ← Matrix.toEuclideanCLM_apply,
    ← Matrix.l2_opNorm_toEuclideanCLM]
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) ((hessianMatrix F x - H) * H⁻¹)).le_opNorm _

/-- Residual bound expressed via `x - univFrameStep F H x = H⁻¹ ∇ F(x)`. -/
theorem norm_inexactResidual_univFrameStep_le {p : ℕ} (F : EuclideanSpace ℝ (Fin p) → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) {H : Matrix (Fin p) (Fin p) ℝ} (hH : IsUnit H) :
    ‖inexactResidual F x (x - univFrameStep F H x)‖ ≤
      ‖(hessianMatrix F x - H) * H⁻¹‖ * ‖gradient F x‖ := by
  rw [univFrameStep_def, sub_sub_cancel]
  exact norm_inexactResidual_inv_le F x hH

/-- **Theorem 7, Part 1 (`univFrame_linear`)**: if `x (t + 1) = x t - (H t)⁻¹ ∇ F(x t)` with
invertible `H t` and `γ t := ‖(∇² F(x t) - H t) * (H t)⁻¹‖ ≤ γbar < 1`, then for `x 0` near `xStar`
the sequence converges linearly to `xStar`. -/
theorem univFrame_linear {p : ℕ} {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin p)} {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hmin : IsLocalMin F xStar)
    (hF : ∀ y ∈ U, DifferentiableAt ℝ F y)
    (hg : ∀ y ∈ U, DifferentiableAt ℝ (gradient F) y)
    (hcont : ContinuousOn (hessianMatrix F) U)
    (hpos : (hessianMatrix F xStar).PosDef) {γbar : ℝ} (hγbar : γbar < 1) :
    (let Hstar := hessianMatrix F xStar
     let M := max ‖Hstar‖ ‖Hstar⁻¹‖
     ∃ δ > 0, ∀ {x : ℕ → EuclideanSpace ℝ (Fin p)} {H : ℕ → Matrix (Fin p) (Fin p) ℝ},
       x 0 ∈ Metric.ball xStar δ →
       (∀ t, IsUnit (H t)) →
       (∀ t, ‖(hessianMatrix F (x t) - H t) * (H t)⁻¹‖ ≤ γbar) →
       (∀ t, x (t + 1) = x t - (H t)⁻¹.toEuclideanLin (gradient F (x t))) →
       Tendsto x atTop (𝓝 xStar) ∧ ConvergesLinearly Hstar x xStar ∧
         ∃ η : ℕ → ℝ, (∀ t, 0 ≤ η t) ∧ Tendsto η atTop (𝓝 0) ∧
           ∀ t, starNorm Hstar (x (t + 1) - xStar) ≤
             (‖(hessianMatrix F (x t) - H t) * (H t)⁻¹‖ + 6 * M * η t) *
               starNorm Hstar (x t - xStar)) := by
  obtain ⟨δ, hδ, hmain⟩ := inexactNewton_linear_of_continuous hU hmin hF hg hcont hpos hγbar
  exact ⟨δ, hδ, fun {x H} hx0 hunit hγ hx ↦
    hmain (v := fun t ↦ (H t)⁻¹.toEuclideanLin (gradient F (x t)))
      (γ := fun t ↦ ‖(hessianMatrix F (x t) - H t) * (H t)⁻¹‖)
      hx0 (fun _ ↦ norm_nonneg _) hγ hx
      (fun t ↦ norm_inexactResidual_inv_le F (x t) (hunit t))⟩

/-- **Theorem 7, Part 2 (`univFrame_superlinear`)**: if additionally
`‖(∇² F(x t) - H t) * (H t)⁻¹‖ → 0`, then `x` converges superlinearly to `xStar`. -/
theorem univFrame_superlinear {p : ℕ} {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin p)} {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hmin : IsLocalMin F xStar)
    (hF : ∀ y ∈ U, DifferentiableAt ℝ F y)
    (hg : ∀ y ∈ U, DifferentiableAt ℝ (gradient F) y)
    (hcont : ContinuousOn (hessianMatrix F) U)
    (hpos : (hessianMatrix F xStar).PosDef) {γbar : ℝ} (hγbar : γbar < 1) :
    ∃ δ > 0, ∀ {x : ℕ → EuclideanSpace ℝ (Fin p)} {H : ℕ → Matrix (Fin p) (Fin p) ℝ},
      x 0 ∈ Metric.ball xStar δ →
      (∀ t, IsUnit (H t)) →
      (∀ t, ‖(hessianMatrix F (x t) - H t) * (H t)⁻¹‖ ≤ γbar) →
      Tendsto (fun t ↦ ‖(hessianMatrix F (x t) - H t) * (H t)⁻¹‖) atTop (𝓝 0) →
      (∀ t, x (t + 1) = x t - (H t)⁻¹.toEuclideanLin (gradient F (x t))) →
      ConvergesSuperlinearly (hessianMatrix F xStar) x xStar := by
  obtain ⟨δ, hδ, hmain⟩ := inexactNewton_superlinear_of_continuous hU hmin hF hg hcont hpos hγbar
  exact ⟨δ, hδ, fun {x H} hx0 hunit hγ hγt hx ↦
    hmain (v := fun t ↦ (H t)⁻¹.toEuclideanLin (gradient F (x t)))
      (γ := fun t ↦ ‖(hessianMatrix F (x t) - H t) * (H t)⁻¹‖)
      hx0 (fun _ ↦ norm_nonneg _) hγ hγt hx
      (fun t ↦ norm_inexactResidual_inv_le F (x t) (hunit t))⟩

/-- **Theorem 7, Part 3 (`univFrame_linearQuadratic`)**: under `HasLipschitzHessianOn F U L`,
the sequence achieves linear-quadratic convergence toward `xStar`. -/
theorem univFrame_linearQuadratic {p : ℕ} {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin p)} {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hmin : IsLocalMin F xStar)
    (hF : ∀ y ∈ U, DifferentiableAt ℝ F y)
    (hg : ∀ y ∈ U, DifferentiableAt ℝ (gradient F) y)
    (hpos : (hessianMatrix F xStar).PosDef)
    {γbar L : ℝ} (hγbar : γbar < 1) (hL0 : 0 ≤ L) (hLip : HasLipschitzHessianOn F U L) :
    (let Hstar := hessianMatrix F xStar
     let M := max ‖Hstar‖ ‖Hstar⁻¹‖
     ∃ δ > 0, ∀ {x : ℕ → EuclideanSpace ℝ (Fin p)} {H : ℕ → Matrix (Fin p) (Fin p) ℝ},
       x 0 ∈ Metric.ball xStar δ →
       (∀ t, IsUnit (H t)) →
       (∀ t, ‖(hessianMatrix F (x t) - H t) * (H t)⁻¹‖ ≤ γbar) →
       (∀ t, x (t + 1) = x t - (H t)⁻¹.toEuclideanLin (gradient F (x t))) →
       Tendsto x atTop (𝓝 xStar) ∧
         (∀ t, HasLinearQuadraticStep Hstar (x t) (x (t + 1)) xStar
           ‖(hessianMatrix F (x t) - H t) * (H t)⁻¹‖ (14 * L * M ^ 2)) ∧
         HasLinearQuadraticRate Hstar x xStar) := by
  obtain ⟨δ, hδ, hmain⟩ :=
    inexactNewton_linearQuadratic_of_lipschitz hU hmin hF hg hpos hγbar hL0 hLip
  exact ⟨δ, hδ, fun {x H} hx0 hunit hγ hx ↦
    hmain (v := fun t ↦ (H t)⁻¹.toEuclideanLin (gradient F (x t)))
      (γ := fun t ↦ ‖(hessianMatrix F (x t) - H t) * (H t)⁻¹‖)
      hx0 (fun _ ↦ norm_nonneg _) hγ hx
      (fun t ↦ norm_inexactResidual_inv_le F (x t) (hunit t))⟩

/-- **Theorem 7, Part 4 (`univFrame_quadratic`)**: under `HasLipschitzHessianOn F U L`, if
`‖(∇² F(x t) - H t) * (H t)⁻¹‖ ≤ C * ‖∇ F(x t)‖`, then `x` converges quadratically to
`xStar`. -/
theorem univFrame_quadratic {p : ℕ} {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin p)} {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hmin : IsLocalMin F xStar)
    (hF : ∀ y ∈ U, DifferentiableAt ℝ F y)
    (hg : ∀ y ∈ U, DifferentiableAt ℝ (gradient F) y)
    (hpos : (hessianMatrix F xStar).PosDef)
    {γbar L : ℝ} (hγbar : γbar < 1) (hL0 : 0 ≤ L) (hLip : HasLipschitzHessianOn F U L) :
    ∃ δ > 0, ∀ {x : ℕ → EuclideanSpace ℝ (Fin p)} {H : ℕ → Matrix (Fin p) (Fin p) ℝ},
      x 0 ∈ Metric.ball xStar δ →
      (∀ t, IsUnit (H t)) →
      (∀ t, ‖(hessianMatrix F (x t) - H t) * (H t)⁻¹‖ ≤ γbar) →
      (∃ C ≥ 0, ∀ t, ‖(hessianMatrix F (x t) - H t) * (H t)⁻¹‖ ≤ C * ‖gradient F (x t)‖) →
      (∀ t, x (t + 1) = x t - (H t)⁻¹.toEuclideanLin (gradient F (x t))) →
      ConvergesQuadratically (hessianMatrix F xStar) x xStar := by
  obtain ⟨δ, hδ, hmain⟩ := inexactNewton_quadratic_of_bigO hU hmin hF hg hpos hγbar hL0 hLip
  exact ⟨δ, hδ, fun {x H} hx0 hunit hγ hbig hx ↦
    hmain (v := fun t ↦ (H t)⁻¹.toEuclideanLin (gradient F (x t)))
      (γ := fun t ↦ ‖(hessianMatrix F (x t) - H t) * (H t)⁻¹‖)
      hx0 (fun _ ↦ norm_nonneg _) hγ hbig hx
      (fun t ↦ norm_inexactResidual_inv_le F (x t) (hunit t))⟩

/-- Neighborhood-localized version of `univFrame_superlinear` requiring the preconditioner bound
only while `x t ∈ U`. -/
theorem univFrame_local_superlinear {p : ℕ} {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin p)} {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hmin : IsLocalMin F xStar)
    (hF : ∀ y ∈ U, DifferentiableAt ℝ F y)
    (hg : ∀ y ∈ U, DifferentiableAt ℝ (gradient F) y)
    (hcont : ContinuousOn (hessianMatrix F) U)
    (hpos : (hessianMatrix F xStar).PosDef) {γbar : ℝ} (hγ1 : γbar < 1) :
    ∃ δ > 0, ∀ {x : ℕ → EuclideanSpace ℝ (Fin p)} {H : ℕ → Matrix (Fin p) (Fin p) ℝ}
      {γ : ℕ → ℝ},
      x 0 ∈ Metric.ball xStar δ → (∀ t, 0 ≤ γ t) → (∀ t, γ t ≤ γbar) →
      Tendsto γ atTop (𝓝 0) →
      (∀ t, x t ∈ U → IsUnit (H t) ∧ ‖(hessianMatrix F (x t) - H t) * (H t)⁻¹‖ ≤ γ t) →
      (∀ t, x (t + 1) = x t - (H t)⁻¹.toEuclideanLin (gradient F (x t))) →
      ConvergesSuperlinearly (hessianMatrix F xStar) x xStar := by
  by_cases hp : p = 0
  · subst hp
    refine ⟨1, zero_lt_one, fun {x H γ} _ _ _ _ _ _ ↦ ?_⟩
    have hx_eq : x = fun _ ↦ xStar := funext fun t ↦ Subsingleton.elim (x t) xStar
    exact convergesSuperlinearly_of_step_ratio hpos.isUnit tendsto_const_nhds
      (Eventually.of_forall fun t ↦ by simp [hx_eq, starNorm_def])
  · obtain ⟨r₀, hr₀_pos, r₁, _, _, hr₁_U, _, horbit⟩ :=
      orbit_mem_ball_of_local_res hp hU hmin hF hg hcont hpos hγ1
    obtain ⟨δ, hδ_pos, hsup⟩ := inexactNewton_superlinear_of_continuous hU hmin hF hg hcont hpos hγ1
    refine ⟨min δ r₀, lt_min hδ_pos hr₀_pos, fun {x H γ} hx0 hγ0t hγ1t hγt hloc hx ↦ ?_⟩
    have hloc_res : ∀ t, x t ∈ Metric.ball xStar r₁ →
        ‖inexactResidual F (x t) ((H t)⁻¹.toEuclideanLin (gradient F (x t)))‖ ≤
          γ t * ‖gradient F (x t)‖ := fun t ht_ball ↦ by
      obtain ⟨hunit, hnorm⟩ := hloc t (hr₁_U ht_ball)
      exact (norm_inexactResidual_inv_le F (x t) hunit).trans
        (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
    have hres_all := (horbit (Metric.ball_subset_ball (min_le_right _ _) hx0) hγ0t hγ1t hx
      hloc_res).2
    exact hsup (Metric.ball_subset_ball (min_le_left _ _) hx0) hγ0t hγ1t hγt hx hres_all

/-- Regularity and positive-definiteness setup for `finiteSumObj f` on a neighborhood `U` of
`xStar` with `C²` components and `HasMinHessianEig (finiteSumObj f) y σ`. -/
theorem finiteSumObj_nhd_setup {n p : ℕ} [NeZero p]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {xStar : EuclideanSpace ℝ (Fin p)}
    {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hf : ∀ i : Fin n, ∀ y ∈ U, ContDiffAt ℝ 2 (f i) y)
    {σ : ℝ} (hσ : ∀ y ∈ U, HasMinHessianEig (finiteSumObj f) y σ) (hσ0 : 0 < σ) :
    (∀ y ∈ U, DifferentiableAt ℝ (finiteSumObj f) y) ∧
      (∀ y ∈ U, DifferentiableAt ℝ (gradient (finiteSumObj f)) y) ∧
      ContinuousOn (hessianMatrix (finiteSumObj f)) U ∧
      (hessianMatrix (finiteSumObj f) xStar).PosDef := by
  have hF_fun : finiteSumObj f = fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y :=
    funext (finiteSumObj_def f)
  have hF_c2 : ∀ y ∈ U, ContDiffAt ℝ 2 (finiteSumObj f) y := fun y hy ↦ by
    rw [hF_fun]; exact contDiffAt_const.mul (ContDiffAt.sum fun i _ ↦ hf i y hy)
  have hF_diff : ∀ y ∈ U, DifferentiableAt ℝ (finiteSumObj f) y :=
    fun y hy ↦ (hF_c2 y hy).differentiableAt (by norm_num)
  have hg_diff : ∀ y ∈ U, DifferentiableAt ℝ (gradient (finiteSumObj f)) y :=
    fun y hy ↦ (hF_c2 y hy).hasFDerivAt_gradient.differentiableAt
  have hF_cont : ContinuousOn (hessianMatrix (finiteSumObj f)) U :=
    fun y hy ↦ (continuousAt_hessianMatrix_of_contDiffAt (hF_c2 y hy)).continuousWithinAt
  have hpos : (hessianMatrix (finiteSumObj f) xStar).PosDef :=
    (hσ xStar (mem_of_mem_nhds hU)).posDef hσ0
      (contDiffAt_isSymm_hessianMatrix (hF_c2 xStar (mem_of_mem_nhds hU)))
  exact ⟨hF_diff, hg_diff, hF_cont, hpos⟩

/-- For `finiteSumObj f` with `C²` components at `x ∈ U`, `HasComponentHessianBound f x K`,
and `HasMinHessianEig (finiteSumObj f) x σ` (`0 < σ`), we have `σ ≤ K`. -/
theorem sigma_le_K_of_finiteSumObj {n p : ℕ} [NeZero p]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {x : EuclideanSpace ℝ (Fin p)}
    {U : Set (EuclideanSpace ℝ (Fin p))} (hxU : x ∈ U)
    (hf : ∀ i : Fin n, ∀ y ∈ U, ContDiffAt ℝ 2 (f i) y)
    {K σ : ℝ} (hK : HasComponentHessianBound f x K) (hK0 : 0 ≤ K)
    (hσ : HasMinHessianEig (finiteSumObj f) x σ) (hσ0 : 0 < σ) : σ ≤ K := by
  have hF_fun : finiteSumObj f = fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y :=
    funext (finiteSumObj_def f)
  have hF_c2 : ContDiffAt ℝ 2 (finiteSumObj f) x := by
    rw [hF_fun]; exact contDiffAt_const.mul (ContDiffAt.sum fun i _ ↦ hf i x hxU)
  have hpd := hσ.posDef hσ0 (contDiffAt_isSymm_hessianMatrix hF_c2)
  calc σ ≤ hpd.isHermitian.minEigenvalue := by
        rw [← lambdaMin_eq_minEigenvalue hpd.isHermitian]
        exact hasMinHessianEig_iff.mp hσ
    _ ≤ hpd.isHermitian.maxEigenvalue := hpd.isHermitian.minEigenvalue_le_maxEigenvalue
    _ = ‖hessianMatrix (finiteSumObj f) x‖ := hpd.posSemidef.l2_opNorm_eq_maxEigenvalue.symm
    _ ≤ K := hK.norm_hessianMatrix_finiteSumObj_le hK0
        (fun i ↦ ((hf i x hxU).eventually (by norm_num)).mono fun _ hz ↦
          hz.differentiableAt (by norm_num))
        (fun i ↦ (hf i x hxU).hasFDerivAt_gradient.differentiableAt)

/-- Finite-horizon `(1 - δ) ^ T` adaptive linear contraction wrapper for `finiteSumObj f` using
matrix preconditioner `Hmat y a`. -/
theorem finiteSumObj_adaptive_finiteHorizon {n p T : ℕ} [NeZero p] {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {xStar : EuclideanSpace ℝ (Fin p)}
    {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hmin : IsLocalMin (finiteSumObj f) xStar)
    (hf : ∀ i : Fin n, ∀ y ∈ U, ContDiffAt ℝ 2 (f i) y)
    {σ δ γbar : ℝ} (hσ : ∀ y ∈ U, HasMinHessianEig (finiteSumObj f) y σ) (hσ0 : 0 < σ)
    (hδ1 : δ ≤ 1) (hγ0 : 0 ≤ γbar) (hγ1 : γbar < 1)
    (Hmat : EuclideanSpace ℝ (Fin p) → Ω → Matrix (Fin p) (Fin p) ℝ)
    (goodDraw : EuclideanSpace ℝ (Fin p) → Ω → Prop)
    (hprob : ∀ y ∈ U, 1 - δ ≤ μ.real {a | goodDraw y a})
    (hgood : ∀ y ∈ U, ∀ a : Ω, goodDraw y a →
      IsUnit (Hmat y a) ∧ ‖(hessianMatrix (finiteSumObj f) y - Hmat y a) * (Hmat y a)⁻¹‖ ≤ γbar)
    (hmeas : ∀ x₀ r₁ R (t : ℕ), MeasurableSet {q : (Fin t → Ω) × Ω |
      let stepDir := fun y a ↦ (Hmat y a)⁻¹.toEuclideanLin (gradient (finiteSumObj f) y)
      let xt := adaptiveIterPrefix stepDir x₀ t q.1
      xt ∈ Metric.ball xStar r₁ ∧
        starNorm (hessianMatrix (finiteSumObj f) xStar) (xt - xStar) < R ∧ goodDraw xt q.2}) :
    (let F := finiteSumObj f
     let Hstar := hessianMatrix F xStar
     let M := max ‖Hstar‖ ‖Hstar⁻¹‖
     let stepDir := fun y a ↦ (Hmat y a)⁻¹.toEuclideanLin (gradient F y)
     ∃ r₀ > 0, ∃ r₁ > 0, r₀ ≤ r₁ ∧ Metric.ball xStar r₁ ⊆ U ∧
       ∀ {x₀ : EuclideanSpace ℝ (Fin p)}, x₀ ∈ Metric.ball xStar r₀ →
         (1 - δ) ^ T ≤ (Measure.pi (fun _ : Fin T ↦ μ)).real
           {ω : Fin T → Ω | ∀ t : Fin T,
             let xt := adaptiveIterTraj stepDir x₀ ω t.1 t.isLt.le
             let xnext := adaptiveIterTraj stepDir x₀ ω (t.1 + 1) t.isLt
             xt ∈ Metric.ball xStar r₁ ∧ goodDraw xt (ω t) ∧
               xnext = xt - stepDir xt (ω t) ∧
               starNorm Hstar (xnext - xStar) ≤
                 (γbar + 6 * M * (1 - γbar) / (12 * M + 1)) * starNorm Hstar (xt - xStar)}) := by
  obtain ⟨hF_diff, hg_diff, hF_cont, hpos⟩ := finiteSumObj_nhd_setup hU hf hσ hσ0
  exact probReal_adaptiveOrbit_finiteHorizon (T := T) (NeZero.ne p) μ hU hmin hF_diff hg_diff
    hF_cont hpos (fun y a ↦ (Hmat y a)⁻¹.toEuclideanLin (gradient (finiteSumObj f) y)) goodDraw
    hδ1 hγ0 hγ1 hprob
    (fun y hy a ha ↦ (norm_inexactResidual_inv_le _ y (hgood y hy a ha).1).trans
      (mul_le_mul_of_nonneg_right (hgood y hy a ha).2 (norm_nonneg _)))
    hmeas

/-- Finite-horizon `(1 - δ) ^ T` adaptive linear-quadratic contraction wrapper for `finiteSumObj f`
using matrix preconditioner `Hmat y a`. -/
theorem finiteSumObj_adaptive_linearQuadratic {n p T : ℕ} [NeZero p] {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {xStar : EuclideanSpace ℝ (Fin p)}
    {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hmin : IsLocalMin (finiteSumObj f) xStar)
    (hf : ∀ i : Fin n, ∀ y ∈ U, ContDiffAt ℝ 2 (f i) y)
    {σ δ γbar L : ℝ} (hσ : ∀ y ∈ U, HasMinHessianEig (finiteSumObj f) y σ) (hσ0 : 0 < σ)
    (hδ1 : δ ≤ 1) (hγ0 : 0 ≤ γbar) (hγ1 : γbar < 1)
    (hL0 : 0 ≤ L) (hLip : HasLipschitzHessianOn (finiteSumObj f) U L)
    (Hmat : EuclideanSpace ℝ (Fin p) → Ω → Matrix (Fin p) (Fin p) ℝ)
    (goodDraw : EuclideanSpace ℝ (Fin p) → Ω → Prop)
    (hprob : ∀ y ∈ U, 1 - δ ≤ μ.real {a | goodDraw y a})
    (hgood : ∀ y ∈ U, ∀ a : Ω, goodDraw y a →
      IsUnit (Hmat y a) ∧ ‖(hessianMatrix (finiteSumObj f) y - Hmat y a) * (Hmat y a)⁻¹‖ ≤ γbar)
    (hmeas : ∀ x₀ r₁ R (t : ℕ), MeasurableSet {q : (Fin t → Ω) × Ω |
      let stepDir := fun y a ↦ (Hmat y a)⁻¹.toEuclideanLin (gradient (finiteSumObj f) y)
      let xt := adaptiveIterPrefix stepDir x₀ t q.1
      xt ∈ Metric.ball xStar r₁ ∧
        starNorm (hessianMatrix (finiteSumObj f) xStar) (xt - xStar) < R ∧ goodDraw xt q.2}) :
    (let F := finiteSumObj f
     let Hstar := hessianMatrix F xStar
     let M := max ‖Hstar‖ ‖Hstar⁻¹‖
     let stepDir := fun y a ↦ (Hmat y a)⁻¹.toEuclideanLin (gradient F y)
     ∃ r₀ > 0, ∃ r₁ > 0, r₀ ≤ r₁ ∧ Metric.ball xStar r₁ ⊆ U ∧
       ∀ {x₀ : EuclideanSpace ℝ (Fin p)}, x₀ ∈ Metric.ball xStar r₀ →
         (1 - δ) ^ T ≤ (Measure.pi (fun _ : Fin T ↦ μ)).real
           {ω : Fin T → Ω | ∀ t : Fin T,
             let xt := adaptiveIterTraj stepDir x₀ ω t.1 t.isLt.le
             let xnext := adaptiveIterTraj stepDir x₀ ω (t.1 + 1) t.isLt
             xt ∈ Metric.ball xStar r₁ ∧ goodDraw xt (ω t) ∧
               HasLinearQuadraticStep Hstar xt xnext xStar γbar (14 * L * M ^ 2)}) := by
  obtain ⟨hF_diff, hg_diff, _, hpos⟩ := finiteSumObj_nhd_setup hU hf hσ hσ0
  exact probReal_adaptiveOrbit_linearQuadratic (T := T) (NeZero.ne p) μ hU hmin hF_diff hg_diff
    hpos (fun y a ↦ (Hmat y a)⁻¹.toEuclideanLin (gradient (finiteSumObj f) y)) goodDraw
    hδ1 hγ0 hγ1 hL0 hLip hprob
    (fun y hy a ha ↦ (norm_inexactResidual_inv_le _ y (hgood y hy a ha).1).trans
      (mul_le_mul_of_nonneg_right (hgood y hy a ha).2 (norm_nonneg _)))
    hmeas

end UnifyingFramework

/-! ### 2. Inexact Sub-sampled Newton (Theorem 10) -/

section InexactSubsampledNewtonSection

/-- **Residual bound for Inexact Sub-sampled Newton** (Theorem 10): if `H` is
invertible and `‖H p - ∇ F(x)‖ ≤ ε₀ * ‖∇ F(x)‖`, then
`‖∇² F(x) p - ∇ F(x)‖ ≤ (ε₀ + (1 + ε₀) * ‖(∇² F(x) - H) * H⁻¹‖) * ‖∇ F(x)‖`. -/
theorem inexactSubsampled_residual_le {p : ℕ} (F : EuclideanSpace ℝ (Fin p) → ℝ)
    (x v : EuclideanSpace ℝ (Fin p)) {H : Matrix (Fin p) (Fin p) ℝ} (hH : IsUnit H)
    {ε₀ : ℝ} (hv : ‖H.toEuclideanLin v - gradient F x‖ ≤ ε₀ * ‖gradient F x‖) :
    ‖inexactResidual F x v‖ ≤
      (ε₀ + (1 + ε₀) * ‖(hessianMatrix F x - H) * H⁻¹‖) * ‖gradient F x‖ := by
  have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH
  let A := hessianMatrix F x
  let d := H.toEuclideanLin v - gradient F x
  have hHinv : ((A - H) * H⁻¹).toEuclideanLin (H.toEuclideanLin v) = (A - H).toEuclideanLin v := by
    ext i
    change (((A - H) * H⁻¹) *ᵥ (H *ᵥ v.ofLp)) i = ((A - H) *ᵥ v.ofLp) i
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul H hdet, Matrix.mul_one]
  have hid : inexactResidual F x v =
      d + ((A - H) * H⁻¹).toEuclideanLin d + ((A - H) * H⁻¹).toEuclideanLin (gradient F x) := by
    have h1 : ((A - H) * H⁻¹).toEuclideanLin d + ((A - H) * H⁻¹).toEuclideanLin (gradient F x) =
        (A - H).toEuclideanLin v := by
      rw [← map_add, show d + gradient F x = H.toEuclideanLin v by dsimp [d]; abel, hHinv]
    rw [add_assoc, h1, inexactResidual_def]
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, A, d]
  have hn1 : ‖((A - H) * H⁻¹).toEuclideanLin d‖ ≤ ‖(A - H) * H⁻¹‖ * (ε₀ * ‖gradient F x‖) := by
    calc ‖((A - H) * H⁻¹).toEuclideanLin d‖
        = ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) ((A - H) * H⁻¹)) d‖ := by
          rw [Matrix.toEuclideanCLM_apply]
      _ ≤ ‖(A - H) * H⁻¹‖ * ‖d‖ := by
          rw [← Matrix.l2_opNorm_toEuclideanCLM]; exact ContinuousLinearMap.le_opNorm _ d
      _ ≤ ‖(A - H) * H⁻¹‖ * (ε₀ * ‖gradient F x‖) :=
          mul_le_mul_of_nonneg_left hv (norm_nonneg _)
  have hn2 : ‖((A - H) * H⁻¹).toEuclideanLin (gradient F x)‖ ≤
      ‖(A - H) * H⁻¹‖ * ‖gradient F x‖ := by
    rw [← Matrix.toEuclideanCLM_apply, ← Matrix.l2_opNorm_toEuclideanCLM]
    exact ContinuousLinearMap.le_opNorm _ (gradient F x)
  rw [hid]
  calc ‖d + ((A - H) * H⁻¹).toEuclideanLin d + ((A - H) * H⁻¹).toEuclideanLin (gradient F x)‖
      ≤ ‖d + ((A - H) * H⁻¹).toEuclideanLin d‖ +
          ‖((A - H) * H⁻¹).toEuclideanLin (gradient F x)‖ := norm_add_le _ _
    _ ≤ (‖d‖ + ‖((A - H) * H⁻¹).toEuclideanLin d‖) +
          ‖((A - H) * H⁻¹).toEuclideanLin (gradient F x)‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ε₀ * ‖gradient F x‖ + ‖(A - H) * H⁻¹‖ * (ε₀ * ‖gradient F x‖) +
          ‖(A - H) * H⁻¹‖ * ‖gradient F x‖ := add_le_add (add_le_add hv hn1) hn2
    _ = (ε₀ + (1 + ε₀) * ‖(A - H) * H⁻¹‖) * ‖gradient F x‖ := by ring

/-- **Theorem 10, Part 1 (`inexactSubsampled_linear`)**: if `‖(H t) (p t) - ∇ F(x t)‖ ≤ ε₀ t ‖∇ F‖`
(`0 ≤ ε₀ t`) and `γ t := ε₀ t + (1 + ε₀ t) * ‖(∇² F(x t) - H t) * (H t)⁻¹‖ ≤ γbar < 1`, then
`x (t + 1) = x t - p t` converges linearly to `xStar`. -/
theorem inexactSubsampled_linear {p : ℕ} {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin p)} {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hmin : IsLocalMin F xStar)
    (hF : ∀ y ∈ U, DifferentiableAt ℝ F y)
    (hg : ∀ y ∈ U, DifferentiableAt ℝ (gradient F) y)
    (hcont : ContinuousOn (hessianMatrix F) U)
    (hpos : (hessianMatrix F xStar).PosDef) {γbar : ℝ} (hγbar : γbar < 1) :
    ∃ δ > 0, ∀ {x v : ℕ → EuclideanSpace ℝ (Fin p)} {H : ℕ → Matrix (Fin p) (Fin p) ℝ}
      {ε₀ : ℕ → ℝ},
      x 0 ∈ Metric.ball xStar δ →
      (∀ t, IsUnit (H t)) → (∀ t, 0 ≤ ε₀ t) →
      (∀ t, ‖(H t).toEuclideanLin (v t) - gradient F (x t)‖ ≤ ε₀ t * ‖gradient F (x t)‖) →
      (∀ t, ε₀ t + (1 + ε₀ t) * ‖(hessianMatrix F (x t) - H t) * (H t)⁻¹‖ ≤ γbar) →
      (∀ t, x (t + 1) = x t - v t) →
      Tendsto x atTop (𝓝 xStar) ∧ ConvergesLinearly (hessianMatrix F xStar) x xStar := by
  obtain ⟨δ, hδ, hmain⟩ := inexactNewton_linear_of_continuous hU hmin hF hg hcont hpos hγbar
  refine ⟨δ, hδ, fun {x v H ε₀} hx0 hunit hε0 hv hγ hx ↦ ?_⟩
  let γ : ℕ → ℝ := fun t ↦ ε₀ t + (1 + ε₀ t) * ‖(hessianMatrix F (x t) - H t) * (H t)⁻¹‖
  have h1 := hmain (γ := γ) hx0
    (fun t ↦ add_nonneg (hε0 t) (mul_nonneg (by linarith [hε0 t]) (norm_nonneg _)))
    hγ hx (fun t ↦ inexactSubsampled_residual_le F (x t) (v t) (hunit t) (hv t))
  exact ⟨h1.1, h1.2.1⟩

/-- **Theorem 10, Part 2 (`inexactSubsampled_linearQuadratic`)**: adding
`HasLipschitzHessianOn F U L` gives a linear-quadratic convergence rate. -/
theorem inexactSubsampled_linearQuadratic {p : ℕ} {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin p)} {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hmin : IsLocalMin F xStar)
    (hF : ∀ y ∈ U, DifferentiableAt ℝ F y)
    (hg : ∀ y ∈ U, DifferentiableAt ℝ (gradient F) y)
    (hpos : (hessianMatrix F xStar).PosDef)
    {γbar L : ℝ} (hγbar : γbar < 1) (hL0 : 0 ≤ L) (hLip : HasLipschitzHessianOn F U L) :
    (let Hstar := hessianMatrix F xStar
     let M := max ‖Hstar‖ ‖Hstar⁻¹‖
     ∃ δ > 0, ∀ {x v : ℕ → EuclideanSpace ℝ (Fin p)} {H : ℕ → Matrix (Fin p) (Fin p) ℝ}
       {ε₀ : ℕ → ℝ},
       x 0 ∈ Metric.ball xStar δ →
       (∀ t, IsUnit (H t)) → (∀ t, 0 ≤ ε₀ t) →
       (∀ t, ‖(H t).toEuclideanLin (v t) - gradient F (x t)‖ ≤ ε₀ t * ‖gradient F (x t)‖) →
       (∀ t, ε₀ t + (1 + ε₀ t) * ‖(hessianMatrix F (x t) - H t) * (H t)⁻¹‖ ≤ γbar) →
       (∀ t, x (t + 1) = x t - v t) →
       Tendsto x atTop (𝓝 xStar) ∧
         (∀ t, HasLinearQuadraticStep Hstar (x t) (x (t + 1)) xStar
           (ε₀ t + (1 + ε₀ t) * ‖(hessianMatrix F (x t) - H t) * (H t)⁻¹‖)
           (14 * L * M ^ 2)) ∧
         HasLinearQuadraticRate Hstar x xStar) := by
  obtain ⟨δ, hδ, hmain⟩ :=
    inexactNewton_linearQuadratic_of_lipschitz hU hmin hF hg hpos hγbar hL0 hLip
  exact ⟨δ, hδ, fun {x v H ε₀} hx0 hunit hε0 hv hγ hx ↦
    hmain (γ := fun t ↦ ε₀ t + (1 + ε₀ t) * ‖(hessianMatrix F (x t) - H t) * (H t)⁻¹‖)
      hx0 (fun t ↦ add_nonneg (hε0 t) (mul_nonneg (by linarith [hε0 t]) (norm_nonneg _)))
      hγ hx (fun t ↦ inexactSubsampled_residual_le F (x t) (v t) (hunit t) (hv t))⟩

end InexactSubsampledNewtonSection

/-! ### 3. Sub-sampled Hessian and Gradient (Algorithm 6, Theorem 11) -/

section SubHessianAndGradientSection

/-- Uniformly subsampled gradient `(sgCard : ℝ)⁻¹ • ∑ j : Fin sgCard, gradient (f (ωg j)) x`
(Algorithm 6). -/
def subsampledGradient {n p sgCard : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (ωg : Fin sgCard → Fin n) : EuclideanSpace ℝ (Fin p) :=
  (sgCard : ℝ)⁻¹ • ∑ j : Fin sgCard, gradient (f (ωg j)) x

/-- Definitional unfolding of `subsampledGradient`. -/
theorem subsampledGradient_def {n p sgCard : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (ωg : Fin sgCard → Fin n) :
    subsampledGradient f x ωg = (sgCard : ℝ)⁻¹ • ∑ j : Fin sgCard, gradient (f (ωg j)) x := by rfl

/-- Expectation of `subsampledGradient` equals `gradient (finiteSumObj f) x`. -/
theorem integral_subsampledGradient {n p sgCard : ℕ} [NeZero n] (hsg : 1 ≤ sgCard)
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {x : EuclideanSpace ℝ (Fin p)}
    (hf : ∀ i : Fin n, DifferentiableAt ℝ (f i) x) :
    ∫ ω, subsampledGradient f x ω ∂(uniformIndexProductMeasure n sgCard) =
      gradient (finiteSumObj f) x := by
  have hsg_pos : (0 : ℝ) < sgCard := Nat.cast_pos.mpr hsg
  simp only [subsampledGradient_def, integral_smul]
  rw [MeasureTheory.integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  simp_rw [uniformIndexProductMeasure_eval_integral (fun i ↦ gradient (f i) x)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hsg_pos.ne', one_smul, gradient_finiteSumObj hf]

/-- Update step `x - H⁻¹ g` with approximate Hessian `H` and approximate gradient `g`. -/
def subHessianGradStep {p : ℕ} (H : Matrix (Fin p) (Fin p) ℝ)
    (g x : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  x - H⁻¹.toEuclideanLin g

/-- Definitional unfolding of `subHessianGradStep`. -/
theorem subHessianGradStep_def {p : ℕ} (H : Matrix (Fin p) (Fin p) ℝ)
    (g x : EuclideanSpace ℝ (Fin p)) :
    subHessianGradStep H g x = x - H⁻¹.toEuclideanLin g := by rfl

/-- **Residual bound for Sub-sampled Hessian and Gradient** (Theorem 11):
if `IsUnit H` and `‖g - ∇ F(x)‖ ≤ ε₀ * ‖∇ F(x)‖`, then
`‖inexactResidual F x (H⁻¹ g)‖ ≤ (ε₀ * ‖∇² F(x) * H⁻¹‖ + ‖(∇² F(x) - H) * H⁻¹‖) * ‖∇ F(x)‖`. -/
theorem subHessianGradient_residual_le {p : ℕ} (F : EuclideanSpace ℝ (Fin p) → ℝ)
    (x g : EuclideanSpace ℝ (Fin p)) {H : Matrix (Fin p) (Fin p) ℝ} (hH : IsUnit H)
    {ε₀ : ℝ} (hg_approx : ‖g - gradient F x‖ ≤ ε₀ * ‖gradient F x‖) :
    ‖inexactResidual F x (H⁻¹.toEuclideanLin g)‖ ≤
      (ε₀ * ‖hessianMatrix F x * H⁻¹‖ + ‖(hessianMatrix F x - H) * H⁻¹‖) *
        ‖gradient F x‖ := by
  let A := hessianMatrix F x
  have hid : inexactResidual F x (H⁻¹.toEuclideanLin g) =
      (A * H⁻¹).toEuclideanLin (g - gradient F x) +
        inexactResidual F x (H⁻¹.toEuclideanLin (gradient F x)) := by
    rw [inexactResidual_def, inexactResidual_def, map_sub]
    have hmul : (A * H⁻¹).toEuclideanLin g - (A * H⁻¹).toEuclideanLin (gradient F x) =
        A.toEuclideanLin (H⁻¹.toEuclideanLin g) -
          A.toEuclideanLin (H⁻¹.toEuclideanLin (gradient F x)) := by
      congr 1 <;>
        · ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [hmul]; abel
  have hn1 : ‖(A * H⁻¹).toEuclideanLin (g - gradient F x)‖ ≤
      ‖A * H⁻¹‖ * (ε₀ * ‖gradient F x‖) := by
    rw [← Matrix.toEuclideanCLM_apply]
    calc ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (A * H⁻¹)) (g - gradient F x)‖
        ≤ ‖A * H⁻¹‖ * ‖g - gradient F x‖ := by
          rw [← Matrix.l2_opNorm_toEuclideanCLM]; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖A * H⁻¹‖ * (ε₀ * ‖gradient F x‖) := mul_le_mul_of_nonneg_left hg_approx (norm_nonneg _)
  have hn2 := norm_inexactResidual_inv_le F x hH
  rw [hid]
  calc ‖(A * H⁻¹).toEuclideanLin (g - gradient F x) +
          inexactResidual F x (H⁻¹.toEuclideanLin (gradient F x))‖
      ≤ ‖(A * H⁻¹).toEuclideanLin (g - gradient F x)‖ +
          ‖inexactResidual F x (H⁻¹.toEuclideanLin (gradient F x))‖ := norm_add_le _ _
    _ ≤ ‖A * H⁻¹‖ * (ε₀ * ‖gradient F x‖) + ‖(A - H) * H⁻¹‖ * ‖gradient F x‖ :=
        add_le_add hn1 hn2
    _ = (ε₀ * ‖A * H⁻¹‖ + ‖(A - H) * H⁻¹‖) * ‖gradient F x‖ := by ring

/-- Residual bound expressed in terms of `x - subHessianGradStep H g x = H⁻¹ g`. -/
theorem norm_inexactResidual_subHessianGradStep_le {p : ℕ} (F : EuclideanSpace ℝ (Fin p) → ℝ)
    (x g : EuclideanSpace ℝ (Fin p)) {H : Matrix (Fin p) (Fin p) ℝ} (hH : IsUnit H)
    {ε₀ : ℝ} (hg_approx : ‖g - gradient F x‖ ≤ ε₀ * ‖gradient F x‖) :
    ‖inexactResidual F x (x - subHessianGradStep H g x)‖ ≤
      (ε₀ * ‖hessianMatrix F x * H⁻¹‖ + ‖(hessianMatrix F x - H) * H⁻¹‖) *
        ‖gradient F x‖ := by
  rw [subHessianGradStep_def, sub_sub_cancel]
  exact subHessianGradient_residual_le F x g hH hg_approx

/-- **Theorem 11, Part 1 (`subGradient_linear`)**: linear convergence of Algorithm 6. -/
theorem subGradient_linear {p : ℕ} {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin p)} {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hmin : IsLocalMin F xStar)
    (hF : ∀ y ∈ U, DifferentiableAt ℝ F y)
    (hg : ∀ y ∈ U, DifferentiableAt ℝ (gradient F) y)
    (hcont : ContinuousOn (hessianMatrix F) U)
    (hpos : (hessianMatrix F xStar).PosDef) {γbar : ℝ} (hγbar : γbar < 1) :
    ∃ δ > 0, ∀ {x g : ℕ → EuclideanSpace ℝ (Fin p)} {H : ℕ → Matrix (Fin p) (Fin p) ℝ}
      {ε₀ : ℕ → ℝ},
      x 0 ∈ Metric.ball xStar δ →
      (∀ t, IsUnit (H t)) → (∀ t, 0 ≤ ε₀ t) →
      (∀ t, ‖g t - gradient F (x t)‖ ≤ ε₀ t * ‖gradient F (x t)‖) →
      (∀ t, ε₀ t * ‖hessianMatrix F (x t) * (H t)⁻¹‖ +
          ‖(hessianMatrix F (x t) - H t) * (H t)⁻¹‖ ≤ γbar) →
      (∀ t, x (t + 1) = x t - (H t)⁻¹.toEuclideanLin (g t)) →
      Tendsto x atTop (𝓝 xStar) ∧ ConvergesLinearly (hessianMatrix F xStar) x xStar := by
  obtain ⟨δ, hδ, hmain⟩ := inexactNewton_linear_of_continuous hU hmin hF hg hcont hpos hγbar
  refine ⟨δ, hδ, fun {x g H ε₀} hx0 hunit hε0 hga hγ hx ↦ ?_⟩
  let γ : ℕ → ℝ := fun t ↦
    ε₀ t * ‖hessianMatrix F (x t) * (H t)⁻¹‖ + ‖(hessianMatrix F (x t) - H t) * (H t)⁻¹‖
  have h1 := hmain (v := fun t ↦ (H t)⁻¹.toEuclideanLin (g t)) (γ := γ) hx0
    (fun t ↦ add_nonneg (mul_nonneg (hε0 t) (norm_nonneg _)) (norm_nonneg _)) hγ hx
    (fun t ↦ subHessianGradient_residual_le F (x t) (g t) (hunit t) (hga t))
  exact ⟨h1.1, h1.2.1⟩

/-- **Theorem 11, Part 2 (`subGradient_linearQuadratic`)**: linear-quadratic convergence under
`HasLipschitzHessianOn F U L`. -/
theorem subGradient_linearQuadratic {p : ℕ} {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin p)} {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hmin : IsLocalMin F xStar)
    (hF : ∀ y ∈ U, DifferentiableAt ℝ F y)
    (hg : ∀ y ∈ U, DifferentiableAt ℝ (gradient F) y)
    (hpos : (hessianMatrix F xStar).PosDef)
    {γbar L : ℝ} (hγbar : γbar < 1) (hL0 : 0 ≤ L) (hLip : HasLipschitzHessianOn F U L) :
    (let Hstar := hessianMatrix F xStar
     let M := max ‖Hstar‖ ‖Hstar⁻¹‖
     ∃ δ > 0, ∀ {x g : ℕ → EuclideanSpace ℝ (Fin p)} {H : ℕ → Matrix (Fin p) (Fin p) ℝ}
       {ε₀ : ℕ → ℝ},
       x 0 ∈ Metric.ball xStar δ →
       (∀ t, IsUnit (H t)) → (∀ t, 0 ≤ ε₀ t) →
       (∀ t, ‖g t - gradient F (x t)‖ ≤ ε₀ t * ‖gradient F (x t)‖) →
       (∀ t, ε₀ t * ‖hessianMatrix F (x t) * (H t)⁻¹‖ +
           ‖(hessianMatrix F (x t) - H t) * (H t)⁻¹‖ ≤ γbar) →
       (∀ t, x (t + 1) = x t - (H t)⁻¹.toEuclideanLin (g t)) →
       Tendsto x atTop (𝓝 xStar) ∧
         (∀ t, HasLinearQuadraticStep Hstar (x t) (x (t + 1)) xStar
           (ε₀ t * ‖hessianMatrix F (x t) * (H t)⁻¹‖ +
             ‖(hessianMatrix F (x t) - H t) * (H t)⁻¹‖) (14 * L * M ^ 2)) ∧
         HasLinearQuadraticRate Hstar x xStar) := by
  obtain ⟨δ, hδ, hmain⟩ :=
    inexactNewton_linearQuadratic_of_lipschitz hU hmin hF hg hpos hγbar hL0 hLip
  exact ⟨δ, hδ, fun {x g H ε₀} hx0 hunit hε0 hga hγ hx ↦
    hmain (v := fun t ↦ (H t)⁻¹.toEuclideanLin (g t))
      (γ := fun t ↦
        ε₀ t * ‖hessianMatrix F (x t) * (H t)⁻¹‖ + ‖(hessianMatrix F (x t) - H t) * (H t)⁻¹‖)
      hx0 (fun t ↦ add_nonneg (mul_nonneg (hε0 t) (norm_nonneg _)) (norm_nonneg _)) hγ hx
      (fun t ↦ subHessianGradient_residual_le F (x t) (g t) (hunit t) (hga t))⟩

end SubHessianAndGradientSection

end Papers.arxiv_1608_02875

end

end
