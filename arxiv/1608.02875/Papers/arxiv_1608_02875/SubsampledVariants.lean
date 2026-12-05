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

public import Papers.arxiv_1608_02875.UnifyingFramework

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Sub-sample Newton, Sketch Newton, and Preconditioned Newton-CG

Formalization of Section 1 (Algorithms 1, 2, 5), Section 4 (line 553), and Appendix E of
*Revisiting Sub-sampled Newton Methods* (`arXiv:1608.02875v2`, submitted 2016-09-05):

1. **Sub-sample Newton (`SubNewton`, Algorithm 1, Theorem 14)**:
   `subNewtonTraj`, `subNewtonTraj_zero`,
   `subNewtonSingleStep_probReal`, `subNewton_finiteHorizon_probReal`,
   `subNewton_finiteHorizon_linearQuadratic_probReal`,
   `subNewton_superlinear`.
2. **Sketch Newton (`SkeNewton`, Algorithm 2, Theorem 15)**:
   `sketchNewtonTraj`, `sketchNewtonTraj_zero`,
   `sketchNewtonSingleStep_bound`, `sketchNewton_finiteHorizon_probReal`,
   `sketchNewton_finiteHorizon_linearQuadratic_probReal`,
   `sketchNewton_superlinear`.
3. **Preconditioned Newton-CG (Algorithm 5)**:
   `precondCGNext`, `precondCGNext_def`,
   `precondCG_residual_invariant`, `norm_inexactResidual_precondCG_le`,
   `precondNewtonCG_superlinear`, `precondNewtonCG_quadratic`.

## Source correspondence

From `inexct_newton.tex` (`arXiv:1608.02875v2`):
- Sec. 1 & App. E (Algorithm 1, Theorem 14): `subNewtonTraj`,
  `subNewtonSingleStep_probReal`, `subNewton_finiteHorizon_probReal`,
  `subNewton_finiteHorizon_linearQuadratic_probReal`, `subNewton_superlinear`.
- Sec. 1 & App. E (Algorithm 2, Theorem 15): `sketchNewtonTraj`,
  `sketchNewtonSingleStep_bound`, `sketchNewton_finiteHorizon_probReal`,
  `sketchNewton_finiteHorizon_linearQuadratic_probReal`, `sketchNewton_superlinear`.
- Sec. 1 & Sec. 4 (Algorithm 5): `precondCGNext`,
  `precondCG_residual_invariant`, `norm_inexactResidual_precondCG_le`,
  `precondNewtonCG_superlinear`, `precondNewtonCG_quadratic`.

## Formalization Notes

Sec. 1 (Algorithm 5): line 382 initializes `p_0 = 0` before updating `z_{i+1}`, line 385 writes
`r_i^T r_i` instead of the preconditioned inner product `r_i^T y_i`, and line 389 writes
`p^{(t)} = -r_{i+1}` instead of `p^{(t)} = -z_{i+1}` (see `README.md`, Note 6).
-/

public section

noncomputable section

open Filter InnerProductSpace Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_1608_02875

/-! ### 1. Sub-sample Newton (Algorithm 1, Theorem 14) -/

section SubNewtonSection

/-- Adaptive `T`-step trajectory of Sub-sample Newton (Algorithm 1). -/
def subNewtonTraj {n p sCard T : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin p)) (ω : Fin T → Fin sCard → Fin n) :
    ∀ t : ℕ, t ≤ T → EuclideanSpace ℝ (Fin p) :=
  adaptiveIterTraj
    (fun y a ↦ (subsampledHessian f y a)⁻¹.toEuclideanLin (gradient (finiteSumObj f) y)) x₀ ω

/-- Base iterate `subNewtonTraj ... 0 h0 = x₀`. -/
@[simp, grind =]
theorem subNewtonTraj_zero {n p sCard T : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin p)) (ω : Fin T → Fin sCard → Fin n) (h0 : 0 ≤ T) :
    subNewtonTraj f x₀ ω 0 h0 = x₀ := adaptiveIterTraj_zero _ x₀ ω h0

private lemma subNewton_bound_of_norm {p : ℕ} [NeZero p]
    {A H_S : Matrix (Fin p) (Fin p) ℝ} (hA_symm : A.IsSymm) (hH_symm : H_S.IsSymm)
    {σ ε : ℝ} (hσ : σ ≤ A.lambdaMin) (hσ0 : 0 < σ) (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2)
    (hnorm : ‖H_S - A‖ ≤ ε * σ) :
    H_S.PosDef ∧ ‖(A - H_S) * H_S⁻¹‖ ≤ ε / (1 - ε) := by
  have hweyl := (Matrix.isHermitian_iff_isSymm.mpr hA_symm).abs_minEigenvalue_sub_le_l2_opNorm
    (Matrix.isHermitian_iff_isSymm.mpr hH_symm)
  rw [← lambdaMin_eq_minEigenvalue (Matrix.isHermitian_iff_isSymm.mpr hA_symm),
    ← lambdaMin_eq_minEigenvalue (Matrix.isHermitian_iff_isSymm.mpr hH_symm),
    norm_sub_rev] at hweyl
  have hmin_ge : (1 - ε) * σ ≤ H_S.lambdaMin := by
    linarith [(abs_le.mp (hweyl.trans hnorm)).2, hσ]
  have h1ε : 0 < 1 - ε := by linarith
  have hH_pd : H_S.PosDef :=
    (Matrix.isHermitian_iff_isSymm.mpr hH_symm).posDef_iff_minEigenvalue_pos.mpr
      (by rw [← lambdaMin_eq_minEigenvalue]; exact (mul_pos h1ε hσ0).trans_le hmin_ge)
  have hinv_le : ‖H_S⁻¹‖ ≤ ((1 - ε) * σ)⁻¹ := by
    rw [hH_pd.l2_opNorm_inv_eq_inv_minEigenvalue, ← lambdaMin_eq_minEigenvalue]
    exact inv_anti₀ (mul_pos h1ε hσ0) hmin_ge
  refine ⟨hH_pd, ?_⟩
  calc ‖(A - H_S) * H_S⁻¹‖
      ≤ ‖A - H_S‖ * ‖H_S⁻¹‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (ε * σ) * ((1 - ε) * σ)⁻¹ := by
        rw [norm_sub_rev]
        exact mul_le_mul hnorm hinv_le (norm_nonneg _) (mul_nonneg hε0 hσ0.le)
    _ = ε / (1 - ε) := by field_simp [hσ0.ne', h1ε.ne']

/-- **Theorem 14 (`SubNewton`, single-step `1 - δ` bound)**: when `0 < ε < 1/2` and
`|S| ≥ 16 K^2 log(2p/δ) / (σ^2 ε^2)`, with probability at least `1 - δ` we have `H_S.PosDef`
and `‖(∇² F(x) - H_S) * H_S⁻¹‖ ≤ ε / (1 - ε) < 1`. -/
theorem subNewtonSingleStep_probReal {n p sCard : ℕ} [NeZero n] [NeZero p]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {x : EuclideanSpace ℝ (Fin p)} {K σ δ ε : ℝ}
    (hf_diff : ∀ i : Fin n, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (f i) y)
    (hg_diff : ∀ i : Fin n, DifferentiableAt ℝ (gradient (f i)) x)
    (hK : HasComponentHessianBound f x K) (hK0 : 0 < K)
    (hσ : HasMinHessianEig (finiteSumObj f) x σ) (hσ0 : 0 < σ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hs_card : 16 * K ^ 2 * Real.log (2 * (p : ℝ) / δ) / (σ ^ 2 * ε ^ 2) ≤ (sCard : ℝ)) :
    1 - δ ≤ (uniformIndexProductMeasure n sCard).real
      {ω | (subsampledHessian f x ω).PosDef ∧
        ‖(hessianMatrix (finiteSumObj f) x - subsampledHessian f x ω) *
            (subsampledHessian f x ω)⁻¹‖ ≤ ε / (1 - ε)} := by
  have hconc :=
    probReal_norm_subsampledHessian_sub_le hf_diff hg_diff hK hK0 hδ0 hδ1 hε0 hσ0 hs_card
  refine hconc.trans (measureReal_mono fun ω hω ↦ ?_)
  have hAs (i : Fin n) : (hessianMatrix (f i) x).IsSymm :=
    isSymm_hessianMatrix (hf_diff i) (hg_diff i)
  have hA_symm : (hessianMatrix (finiteSumObj f) x).IsSymm := by
    rw [hessianMatrix_avg_eq f hf_diff hg_diff]
    exact (Finset.sum_induction (fun i ↦ hessianMatrix (f i) x) Matrix.IsSymm
      (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.isSymm_zero fun i _ ↦ hAs i).smul _
  exact subNewton_bound_of_norm hA_symm (isSymm_subsampledHessian hAs ω)
    (hasMinHessianEig_iff.mp hσ) hσ0 hε0.le hε1 hω

/-- **Theorem 14, Part 1 (`SubNewton`, finite-horizon `(1 - δ) ^ T` linear contraction)**:
all `T` iterates of Algorithm 1 stay in `U` and contract linearly with probability `≥ (1 - δ) ^ T`.
-/
theorem subNewton_finiteHorizon_probReal {n p sCard T : ℕ} [NeZero n] [NeZero p]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {xStar : EuclideanSpace ℝ (Fin p)}
    {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hmin : IsLocalMin (finiteSumObj f) xStar)
    (hf : ∀ i : Fin n, ∀ y ∈ U, ContDiffAt ℝ 2 (f i) y)
    {K σ δ ε : ℝ}
    (hK : ∀ y ∈ U, HasComponentHessianBound f y K) (hK0 : 0 < K)
    (hσ : ∀ y ∈ U, HasMinHessianEig (finiteSumObj f) y σ) (hσ0 : 0 < σ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hs_card : 16 * K ^ 2 * Real.log (2 * (p : ℝ) / δ) / (σ ^ 2 * ε ^ 2) ≤ (sCard : ℝ)) :
    (let F := finiteSumObj f
     let Hstar := hessianMatrix F xStar
     let M := max ‖Hstar‖ ‖Hstar⁻¹‖
     let γbar := ε / (1 - ε)
     ∃ r₀ > 0, ∃ r₁ > 0, r₀ ≤ r₁ ∧ Metric.ball xStar r₁ ⊆ U ∧
       ∀ {x₀ : EuclideanSpace ℝ (Fin p)}, x₀ ∈ Metric.ball xStar r₀ →
         (1 - δ) ^ T ≤ (Measure.pi (fun _ : Fin T ↦ uniformIndexProductMeasure n sCard)).real
           {ω : Fin T → Fin sCard → Fin n | ∀ t : Fin T,
             let xt := subNewtonTraj f x₀ ω t.1 t.isLt.le
             let xnext := subNewtonTraj f x₀ ω (t.1 + 1) t.isLt
             xt ∈ Metric.ball xStar r₁ ∧
               (subsampledHessian f xt (ω t)).PosDef ∧
               ‖(hessianMatrix F xt - subsampledHessian f xt (ω t)) *
                 (subsampledHessian f xt (ω t))⁻¹‖ ≤ γbar ∧
               xnext = xt - (subsampledHessian f xt (ω t))⁻¹.toEuclideanLin (gradient F xt) ∧
               starNorm Hstar (xnext - xStar) ≤
                 (γbar + 6 * M * (1 - γbar) / (12 * M + 1)) * starNorm Hstar (xt - xStar)}) := by
  let γbar := ε / (1 - ε)
  have hγ0 : 0 ≤ γbar := div_nonneg hε0.le (by linarith)
  have hγ1 : γbar < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hmain := finiteSumObj_adaptive_finiteHorizon (T := T)
    (uniformIndexProductMeasure n sCard) hU hmin hf hσ hσ0 hδ1.le hγ0 hγ1
    (fun y a ↦ subsampledHessian f y a)
    (fun y a ↦ (subsampledHessian f y a).PosDef ∧
      ‖(hessianMatrix (finiteSumObj f) y - subsampledHessian f y a) *
        (subsampledHessian f y a)⁻¹‖ ≤ γbar)
    (fun y hy ↦ subNewtonSingleStep_probReal
      (fun i ↦ ((hf i y hy).eventually (by norm_num)).mono fun _ hz ↦
        hz.differentiableAt (by norm_num))
      (fun i ↦ (hf i y hy).hasFDerivAt_gradient.differentiableAt)
      (hK y hy) hK0 (hσ y hy) hσ0 hδ0 hδ1 hε0 hε1 hs_card)
    (fun _ _ a ha ↦ ⟨ha.1.isUnit, ha.2⟩)
    (fun _ _ _ _ ↦ MeasurableSet.of_discrete)
  obtain ⟨r₀, hr₀_pos, r₁, hr₁_pos, hr₀_le, hr₁_U, hprob⟩ := hmain
  refine ⟨r₀, hr₀_pos, r₁, hr₁_pos, hr₀_le, hr₁_U, fun hx₀ ↦
    (hprob hx₀).trans (measureReal_mono fun ω hω t ↦ ?_)⟩
  obtain ⟨hb, ha, hstep, hcontr⟩ := hω t
  exact ⟨hb, ha.1, ha.2, hstep, hcontr⟩

/-- **Theorem 14, Part 3 (`SubNewton`, finite-horizon `(1 - δ) ^ T` linear-quadratic contraction)**:
under `HasLipschitzHessianOn (finiteSumObj f) U L`, all `T` steps satisfy `HasLinearQuadraticStep`
with probability at least `(1 - δ) ^ T`. -/
theorem subNewton_finiteHorizon_linearQuadratic_probReal {n p sCard T : ℕ} [NeZero n] [NeZero p]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {xStar : EuclideanSpace ℝ (Fin p)}
    {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hmin : IsLocalMin (finiteSumObj f) xStar)
    (hf : ∀ i : Fin n, ∀ y ∈ U, ContDiffAt ℝ 2 (f i) y)
    {K σ δ ε L : ℝ}
    (hK : ∀ y ∈ U, HasComponentHessianBound f y K) (hK0 : 0 < K)
    (hσ : ∀ y ∈ U, HasMinHessianEig (finiteSumObj f) y σ) (hσ0 : 0 < σ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hL0 : 0 ≤ L) (hLip : HasLipschitzHessianOn (finiteSumObj f) U L)
    (hs_card : 16 * K ^ 2 * Real.log (2 * (p : ℝ) / δ) / (σ ^ 2 * ε ^ 2) ≤ (sCard : ℝ)) :
    (let F := finiteSumObj f
     let Hstar := hessianMatrix F xStar
     let M := max ‖Hstar‖ ‖Hstar⁻¹‖
     let γbar := ε / (1 - ε)
     ∃ r₀ > 0, ∃ r₁ > 0, r₀ ≤ r₁ ∧ Metric.ball xStar r₁ ⊆ U ∧
       ∀ {x₀ : EuclideanSpace ℝ (Fin p)}, x₀ ∈ Metric.ball xStar r₀ →
         (1 - δ) ^ T ≤ (Measure.pi (fun _ : Fin T ↦ uniformIndexProductMeasure n sCard)).real
           {ω : Fin T → Fin sCard → Fin n | ∀ t : Fin T,
             let xt := subNewtonTraj f x₀ ω t.1 t.isLt.le
             let xnext := subNewtonTraj f x₀ ω (t.1 + 1) t.isLt
             HasLinearQuadraticStep Hstar xt xnext xStar γbar (14 * L * M ^ 2)}) := by
  let γbar := ε / (1 - ε)
  have hγ0 : 0 ≤ γbar := div_nonneg hε0.le (by linarith)
  have hγ1 : γbar < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hmain := finiteSumObj_adaptive_linearQuadratic (T := T)
    (uniformIndexProductMeasure n sCard) hU hmin hf hσ hσ0 hδ1.le hγ0 hγ1 hL0 hLip
    (fun y a ↦ subsampledHessian f y a)
    (fun y a ↦ (subsampledHessian f y a).PosDef ∧
      ‖(hessianMatrix (finiteSumObj f) y - subsampledHessian f y a) *
        (subsampledHessian f y a)⁻¹‖ ≤ γbar)
    (fun y hy ↦ subNewtonSingleStep_probReal
      (fun i ↦ ((hf i y hy).eventually (by norm_num)).mono fun _ hz ↦
        hz.differentiableAt (by norm_num))
      (fun i ↦ (hf i y hy).hasFDerivAt_gradient.differentiableAt)
      (hK y hy) hK0 (hσ y hy) hσ0 hδ0 hδ1 hε0 hε1 hs_card)
    (fun _ _ a ha ↦ ⟨ha.1.isUnit, ha.2⟩)
    (fun _ _ _ _ ↦ MeasurableSet.of_discrete)
  obtain ⟨r₀, hr₀_pos, r₁, hr₁_pos, hr₀_le, hr₁_U, hprob⟩ := hmain
  exact ⟨r₀, hr₀_pos, r₁, hr₁_pos, hr₀_le, hr₁_U, fun hx₀ ↦
    (hprob hx₀).trans (measureReal_mono fun ω hω t ↦ (hω t).2.2)⟩

/-- **Theorem 14, Part 2 (`SubNewton`, superlinear convergence)**: if
`‖H_S(ω t) - ∇² F(x t)‖ ≤ ε t * σ` with `0 ≤ ε t ≤ εbar < 1 / 2` and `ε t → 0`, then `x`
converges superlinearly to `xStar`. -/
theorem subNewton_superlinear {n p : ℕ} [NeZero p]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {xStar : EuclideanSpace ℝ (Fin p)}
    {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hmin : IsLocalMin (finiteSumObj f) xStar)
    (hf : ∀ i : Fin n, ∀ y ∈ U, ContDiffAt ℝ 2 (f i) y)
    {σ εbar : ℝ} (hσ : ∀ y ∈ U, HasMinHessianEig (finiteSumObj f) y σ) (hσ0 : 0 < σ)
    (hεbar1 : εbar < 1 / 2) :
    ∃ δ > 0, ∀ {sCard : ℕ → ℕ} {x : ℕ → EuclideanSpace ℝ (Fin p)}
      {ω : ∀ t : ℕ, Fin (sCard t) → Fin n} {ε : ℕ → ℝ},
      x 0 ∈ Metric.ball xStar δ → (∀ t, 0 ≤ ε t) → (∀ t, ε t ≤ εbar) →
      Tendsto ε atTop (𝓝 0) →
      (∀ t, x t ∈ U → ‖subsampledHessian f (x t) (ω t) - hessianMatrix (finiteSumObj f) (x t)‖ ≤
        ε t * σ) →
      (∀ t, x (t + 1) = x t - (subsampledHessian f (x t) (ω t))⁻¹.toEuclideanLin
        (gradient (finiteSumObj f) (x t))) →
      ConvergesSuperlinearly (hessianMatrix (finiteSumObj f) xStar) x xStar := by
  obtain ⟨hF_diff, hg_diff, hF_cont, hpos⟩ := finiteSumObj_nhd_setup hU hf hσ hσ0
  let γbar := εbar / (1 - εbar)
  have hγ1 : γbar < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  obtain ⟨δ, hδ, hcore⟩ := univFrame_local_superlinear hU hmin hF_diff hg_diff hF_cont hpos hγ1
  refine ⟨δ, hδ, fun {sCard x ω ε} hx0 hε0 hε1 hεt hnorm hx ↦ ?_⟩
  have hγ_tend : Tendsto (fun t ↦ ε t / (1 - ε t)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun t ↦ 1 - ε t) atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub hεt
    have hdiv : Tendsto (fun t ↦ ε t / (1 - ε t)) atTop (𝓝 (0 / (1 - 0))) :=
      (hεt.div hsub (by norm_num)).congr fun _ ↦ rfl
    simpa only [sub_zero, zero_div] using hdiv
  refine hcore (H := fun t ↦ subsampledHessian f (x t) (ω t)) (γ := fun t ↦ ε t / (1 - ε t))
    hx0 (fun t ↦ div_nonneg (hε0 t) (by linarith [hε1 t]))
    (fun t ↦ div_le_div₀ (hε0 t |>.trans (hε1 t)) (hε1 t) (by linarith) (by linarith [hε1 t]))
    hγ_tend (fun t htU ↦ ?_) hx
  have hf_d : ∀ i : Fin n, ∀ᶠ y in 𝓝 (x t), DifferentiableAt ℝ (f i) y := fun i ↦
    ((hf i (x t) htU).eventually (by norm_num)).mono fun _ hz ↦ hz.differentiableAt (by norm_num)
  have hg_d : ∀ i : Fin n, DifferentiableAt ℝ (gradient (f i)) (x t) := fun i ↦
    (hf i (x t) htU).hasFDerivAt_gradient.differentiableAt
  have hAs (i : Fin n) : (hessianMatrix (f i) (x t)).IsSymm :=
    isSymm_hessianMatrix (hf_d i) (hg_d i)
  have hA_symm : (hessianMatrix (finiteSumObj f) (x t)).IsSymm := by
    rw [hessianMatrix_avg_eq f hf_d hg_d]
    exact (Finset.sum_induction (fun i ↦ hessianMatrix (f i) (x t)) Matrix.IsSymm
      (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.isSymm_zero fun i _ ↦ hAs i).smul _
  have hsub := subNewton_bound_of_norm hA_symm (isSymm_subsampledHessian hAs (ω t))
    (hasMinHessianEig_iff.mp (hσ (x t) htU)) hσ0 (hε0 t) ((hε1 t).trans_lt hεbar1) (hnorm t htU)
  exact ⟨hsub.1.isUnit, hsub.2⟩

end SubNewtonSection

/-! ### 2. Sketch Newton (Algorithm 2, Theorem 15) -/

section SketchNewtonSection

/-- Adaptive `T`-step trajectory of Sketch Newton (Algorithm 2). -/
def sketchNewtonTraj {s m p T : ℕ} {Ω : Type*} (F : EuclideanSpace ℝ (Fin p) → ℝ)
    (B : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin p) ℝ)
    (S : EuclideanSpace ℝ (Fin p) → Ω → Matrix (Fin s) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin p)) (ω : Fin T → Ω) :
    ∀ t : ℕ, t ≤ T → EuclideanSpace ℝ (Fin p) :=
  adaptiveIterTraj
    (fun y a ↦ (reSkeNewtonHessian (B y) (S y a))⁻¹.toEuclideanLin (gradient F y)) x₀ ω

/-- Base iterate `sketchNewtonTraj ... 0 h0 = x₀`. -/
@[simp, grind =]
theorem sketchNewtonTraj_zero {s m p T : ℕ} {Ω : Type*} (F : EuclideanSpace ℝ (Fin p) → ℝ)
    (B : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin p) ℝ)
    (S : EuclideanSpace ℝ (Fin p) → Ω → Matrix (Fin s) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin p)) (ω : Fin T → Ω) (h0 : 0 ≤ T) :
    sketchNewtonTraj F B S x₀ ω 0 h0 = x₀ := adaptiveIterTraj_zero _ x₀ ω h0

/-- **Theorem 15, single-step bound (`SkeNewton`)**: if `∇² F(x) = Bᵀ * B`,
`‖∇² F(x)‖ ≤ K`, `σ ≤ λ_min(∇² F(x))` (`0 < σ`), `0 ≤ ε < 1/2`, and `S` is an
`(ε * σ / K)`-subspace embedding for `B`, then `(reSkeNewtonHessian B S).PosDef` and
`‖(∇² F(x) - reSkeNewtonHessian B S) * (reSkeNewtonHessian B S)⁻¹‖ ≤ ε / (1 - ε)`. -/
theorem sketchNewtonSingleStep_bound {s m p : ℕ} [NeZero p]
    {F : EuclideanSpace ℝ (Fin p) → ℝ} {x : EuclideanSpace ℝ (Fin p)}
    {B : Matrix (Fin m) (Fin p) ℝ} {S : Matrix (Fin s) (Fin m) ℝ} {K σ ε : ℝ}
    (hhess : hessianMatrix F x = Bᵀ * B) (hK : ‖hessianMatrix F x‖ ≤ K)
    (hσ : HasMinHessianEig F x σ) (hσ0 : 0 < σ) (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2)
    (hS : IsSubspaceEmbedding S B (ε * σ / K)) :
    (reSkeNewtonHessian B S).PosDef ∧
      ‖(hessianMatrix F x - reSkeNewtonHessian B S) * (reSkeNewtonHessian B S)⁻¹‖ ≤
        ε / (1 - ε) := by
  let A := hessianMatrix F x
  let H := reSkeNewtonHessian B S
  have hA_symm : A.IsSymm := by
    rw [show A = Bᵀ * B from hhess]
    exact Matrix.isHermitian_iff_isSymm.mp
      (by simpa using Matrix.isHermitian_conjTranspose_mul_self B)
  have hA_pd : A.PosDef := hσ.posDef hσ0 hA_symm
  have hK0 : 0 < K := by
    have hlam : σ ≤ ‖A‖ := by
      calc σ ≤ hA_pd.isHermitian.minEigenvalue := by
            rw [← lambdaMin_eq_minEigenvalue hA_pd.isHermitian]; exact hasMinHessianEig_iff.mp hσ
        _ ≤ hA_pd.isHermitian.maxEigenvalue := hA_pd.isHermitian.minEigenvalue_le_maxEigenvalue
        _ = ‖A‖ := hA_pd.posSemidef.l2_opNorm_eq_maxEigenvalue.symm
    exact hσ0.trans_le (hlam.trans hK)
  have hloew := (isSubspaceEmbedding_iff_loewner S B (ε * σ / K)).mp hS
  rw [← hhess, ← reSkeNewtonHessian_def] at hloew
  have hH_symm := isSymm_reSkeNewtonHessian B S
  have hdiff_symm : (H - A).IsSymm := hH_symm.sub hA_symm
  have hA_le_K : A ≤ K • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    rw [← hA_symm.lambdaMax_le_iff_le_smul_one]
    exact hA_symm.lambdaMax_le_norm.trans hK
  have hcA_le : (ε * σ / K) • A ≤ (ε * σ) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    have h1 := (Matrix.le_iff.mp hA_le_K).smul (by positivity : 0 ≤ ε * σ / K)
    rw [smul_sub, smul_smul, show (ε * σ / K) * K = ε * σ by field_simp [hK0.ne']] at h1
    exact Matrix.le_iff.mpr h1
  have hhi_smul : H - A ≤ (ε * σ) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    have h1 : H - A ≤ (ε * σ / K) • A := by
      rw [Matrix.le_iff, show (ε * σ / K) • A - (H - A) = (1 + ε * σ / K) • A - H by
        rw [add_smul, one_smul]; abel]
      exact Matrix.le_iff.mp hloew.2
    exact h1.trans hcA_le
  have hlo_smul : -(H - A) ≤ (ε * σ) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    have h1 : -(H - A) ≤ (ε * σ / K) • A := by
      rw [Matrix.le_iff, show (ε * σ / K) • A - -(H - A) = H - (1 - ε * σ / K) • A by
        rw [sub_smul, one_smul]; abel]
      exact Matrix.le_iff.mp hloew.1
    exact h1.trans hcA_le
  have hnorm_diff : ‖H - A‖ ≤ ε * σ := by
    rw [hdiff_symm.norm_le_iff_lambdaMax_le]
    exact ⟨(hdiff_symm.lambdaMax_le_iff_le_smul_one _).mpr hhi_smul,
      (hdiff_symm.neg.lambdaMax_le_iff_le_smul_one _).mpr hlo_smul⟩
  exact subNewton_bound_of_norm hA_symm hH_symm (hasMinHessianEig_iff.mp hσ) hσ0 hε0 hε1 hnorm_diff

private lemma measurable_sketchNewton_prefix_and_goodDraw {s m p : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (F : EuclideanSpace ℝ (Fin p) → ℝ)
    {B : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin p) ℝ}
    {S : EuclideanSpace ℝ (Fin p) → Ω → Matrix (Fin s) (Fin m) ℝ}
    (hB : Measurable B) (hS : Measurable (Function.uncurry S))
    (xStar : EuclideanSpace ℝ (Fin p)) (ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin p))
    (r₁ R : ℝ) (t : ℕ) :
    let stepDir := fun y a ↦ (reSkeNewtonHessian (B y) (S y a))⁻¹.toEuclideanLin (gradient F y)
    MeasurableSet {q : (Fin t → Ω) × Ω |
      let xt := adaptiveIterPrefix stepDir x₀ t q.1
      xt ∈ Metric.ball xStar r₁ ∧ starNorm (hessianMatrix F xStar) (xt - xStar) < R ∧
        IsSubspaceEmbedding (S xt q.2) (B xt) ε} := by
  intro stepDir
  have hH_meas : Measurable fun z : EuclideanSpace ℝ (Fin p) × Ω ↦
      reSkeNewtonHessian (B z.1) (S z.1 z.2) := by
    simp_rw [reSkeNewtonHessian_def]
    have hB1 : Measurable fun z : EuclideanSpace ℝ (Fin p) × Ω ↦ B z.1 := hB.comp measurable_fst
    have hBt : Measurable fun z : EuclideanSpace ℝ (Fin p) × Ω ↦ (B z.1)ᵀ :=
      Measurable.of_eval_matrix _ fun i j ↦ hB1.eval_matrix
    have hSt : Measurable fun z : EuclideanSpace ℝ (Fin p) × Ω ↦ (S z.1 z.2)ᵀ :=
      Measurable.of_eval_matrix _ fun i j ↦ hS.eval_matrix
    have h1 := TauCeti.measurable_matrix_mul.comp (hBt.prodMk hSt)
    have h2 := TauCeti.measurable_matrix_mul.comp (h1.prodMk hS)
    exact TauCeti.measurable_matrix_mul.comp (h2.prodMk hB1)
  have hstep_meas : Measurable (Function.uncurry stepDir) := by
    have hg : Measurable fun z : EuclideanSpace ℝ (Fin p) × Ω ↦ gradient F z.1 :=
      (TauCeti.measurable_gradient F).comp measurable_fst
    change Measurable fun z : EuclideanSpace ℝ (Fin p) × Ω ↦
      (reSkeNewtonHessian (B z.1) (S z.1 z.2))⁻¹.toEuclideanLin (gradient F z.1)
    have hinv : Measurable fun z : EuclideanSpace ℝ (Fin p) × Ω ↦
        (reSkeNewtonHessian (B z.1) (S z.1 z.2))⁻¹ := hH_meas.inv
    have hheq : (fun z : EuclideanSpace ℝ (Fin p) × Ω ↦
          (reSkeNewtonHessian (B z.1) (S z.1 z.2))⁻¹.toEuclideanLin (gradient F z.1)) =
        fun z ↦ WithLp.toLp 2 (fun i ↦ ∑ j : Fin p,
          (reSkeNewtonHessian (B z.1) (S z.1 z.2))⁻¹ i j * (gradient F z.1).ofLp j) := by
      ext z i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [hheq]
    refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦
      Finset.measurable_sum _ fun j _ ↦ ?_)
    exact (hinv.eval_matrix).mul (((WithLp.measurable_ofLp 2 _).comp hg).eval)
  have hxt : Measurable fun q : (Fin t → Ω) × Ω ↦ adaptiveIterPrefix stepDir x₀ t q.1 :=
    (measurable_adaptiveIterPrefix hstep_meas x₀ t).comp measurable_fst
  have hball : MeasurableSet {q : (Fin t → Ω) × Ω |
      adaptiveIterPrefix stepDir x₀ t q.1 ∈ Metric.ball xStar r₁} :=
    Metric.isOpen_ball.measurableSet.preimage hxt
  have hstar_cont : Continuous fun y : EuclideanSpace ℝ (Fin p) ↦
      starNorm (hessianMatrix F xStar) (y - xStar) := by
    simp_rw [starNorm_def]
    exact continuous_norm.comp
      (((hessianMatrix F xStar).toEuclideanLin.continuous_of_finiteDimensional).comp
        (continuous_id.sub continuous_const))
  have hstar : MeasurableSet {q : (Fin t → Ω) × Ω |
      starNorm (hessianMatrix F xStar) (adaptiveIterPrefix stepDir x₀ t q.1 - xStar) < R} :=
    measurableSet_lt (hstar_cont.measurable.comp hxt) measurable_const
  have hemb : MeasurableSet {q : (Fin t → Ω) × Ω |
      IsSubspaceEmbedding (S (adaptiveIterPrefix stepDir x₀ t q.1) q.2)
        (B (adaptiveIterPrefix stepDir x₀ t q.1)) ε} :=
    measurableSet_isSubspaceEmbedding (hS.comp (hxt.prodMk measurable_snd)) (hB.comp hxt) ε
  exact hball.inter (hstar.inter hemb)

/-- **Theorem 15, Part 1 (`SkeNewton`, finite-horizon `(1 - δ) ^ T` linear contraction)**:
all `T` iterates of Algorithm 2 stay in `U` and contract linearly with probability `≥ (1 - δ) ^ T`.
-/
theorem sketchNewton_finiteHorizon_probReal {s m p T : ℕ} [NeZero p] {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin p) → ℝ} {xStar : EuclideanSpace ℝ (Fin p)}
    {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hmin : IsLocalMin F xStar)
    (hF : ∀ y ∈ U, DifferentiableAt ℝ F y)
    (hg : ∀ y ∈ U, DifferentiableAt ℝ (gradient F) y)
    (hcont : ContinuousOn (hessianMatrix F) U)
    (hpos : (hessianMatrix F xStar).PosDef)
    {B : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin p) ℝ}
    (hhess : ∀ y ∈ U, hessianMatrix F y = (B y)ᵀ * B y)
    {S : EuclideanSpace ℝ (Fin p) → Ω → Matrix (Fin s) (Fin m) ℝ}
    {K σ δ ε : ℝ} (hK : ∀ y ∈ U, ‖hessianMatrix F y‖ ≤ K)
    (hσ : ∀ y ∈ U, HasMinHessianEig F y σ) (hσ0 : 0 < σ)
    (hδ1 : δ ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2)
    (hS_prob : ∀ y ∈ U, 1 - δ ≤ μ.real {a | IsSubspaceEmbedding (S y a) (B y) (ε * σ / K)})
    (hB_meas : Measurable B) (hS_meas : Measurable (Function.uncurry S)) :
    (let Hstar := hessianMatrix F xStar
     let M := max ‖Hstar‖ ‖Hstar⁻¹‖
     let γbar := ε / (1 - ε)
     ∃ r₀ > 0, ∃ r₁ > 0, r₀ ≤ r₁ ∧ Metric.ball xStar r₁ ⊆ U ∧
       ∀ {x₀ : EuclideanSpace ℝ (Fin p)}, x₀ ∈ Metric.ball xStar r₀ →
         (1 - δ) ^ T ≤ (Measure.pi (fun _ : Fin T ↦ μ)).real
           {ω : Fin T → Ω | ∀ t : Fin T,
             let xt := sketchNewtonTraj F B S x₀ ω t.1 t.isLt.le
             let xnext := sketchNewtonTraj F B S x₀ ω (t.1 + 1) t.isLt
             let Ht := reSkeNewtonHessian (B xt) (S xt (ω t))
             xt ∈ Metric.ball xStar r₁ ∧
               IsSubspaceEmbedding (S xt (ω t)) (B xt) (ε * σ / K) ∧
               Ht.PosDef ∧
               ‖(hessianMatrix F xt - Ht) * Ht⁻¹‖ ≤ γbar ∧
               xnext = xt - Ht⁻¹.toEuclideanLin (gradient F xt) ∧
               starNorm Hstar (xnext - xStar) ≤
                 (γbar + 6 * M * (1 - γbar) / (12 * M + 1)) * starNorm Hstar (xt - xStar)}) := by
  let γbar := ε / (1 - ε)
  have hγ0 : 0 ≤ γbar := div_nonneg hε0 (by linarith)
  have hγ1 : γbar < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let stepDir : EuclideanSpace ℝ (Fin p) → Ω → EuclideanSpace ℝ (Fin p) :=
    fun y a ↦ (reSkeNewtonHessian (B y) (S y a))⁻¹.toEuclideanLin (gradient F y)
  have hprob := probReal_adaptiveOrbit_finiteHorizon (T := T) (NeZero.ne p) μ hU hmin hF hg
    hcont hpos stepDir (fun y a ↦ IsSubspaceEmbedding (S y a) (B y) (ε * σ / K))
    hδ1 hγ0 hγ1 hS_prob
    (fun y hy a ha ↦ by
      have hsb := sketchNewtonSingleStep_bound (hhess y hy) (hK y hy) (hσ y hy) hσ0 hε0 hε1 ha
      exact (norm_inexactResidual_inv_le F y hsb.1.isUnit).trans
        (mul_le_mul_of_nonneg_right hsb.2 (norm_nonneg _)))
    (measurable_sketchNewton_prefix_and_goodDraw F hB_meas hS_meas xStar (ε * σ / K))
  obtain ⟨r₀, hr₀_pos, r₁, hr₁_pos, hr₀_le, hr₁_U, hmain⟩ := hprob
  refine ⟨r₀, hr₀_pos, r₁, hr₁_pos, hr₀_le, hr₁_U, fun hx₀ ↦
    (hmain hx₀).trans (measureReal_mono fun ω hω t ↦ ?_)⟩
  obtain ⟨hb, hemb, hstep, hcontr⟩ := hω t
  have hsb := sketchNewtonSingleStep_bound (hhess _ (hr₁_U hb)) (hK _ (hr₁_U hb))
    (hσ _ (hr₁_U hb)) hσ0 hε0 hε1 hemb
  exact ⟨hb, hemb, hsb.1, hsb.2, hstep, hcontr⟩

/-- **Theorem 15, Part 3 (`SkeNewton`, finite-horizon `(1 - δ) ^ T` linear-quadratic
contraction)**: adding `HasLipschitzHessianOn F U L` yields `HasLinearQuadraticStep` at every step
`t < T` with probability at least `(1 - δ) ^ T`. -/
theorem sketchNewton_finiteHorizon_linearQuadratic_probReal {s m p T : ℕ} [NeZero p] {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin p) → ℝ} {xStar : EuclideanSpace ℝ (Fin p)}
    {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hmin : IsLocalMin F xStar)
    (hF : ∀ y ∈ U, DifferentiableAt ℝ F y)
    (hg : ∀ y ∈ U, DifferentiableAt ℝ (gradient F) y)
    (hpos : (hessianMatrix F xStar).PosDef)
    {B : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin p) ℝ}
    (hhess : ∀ y ∈ U, hessianMatrix F y = (B y)ᵀ * B y)
    {S : EuclideanSpace ℝ (Fin p) → Ω → Matrix (Fin s) (Fin m) ℝ}
    {K σ δ ε L : ℝ} (hK : ∀ y ∈ U, ‖hessianMatrix F y‖ ≤ K)
    (hσ : ∀ y ∈ U, HasMinHessianEig F y σ) (hσ0 : 0 < σ)
    (hδ1 : δ ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2)
    (hL0 : 0 ≤ L) (hLip : HasLipschitzHessianOn F U L)
    (hS_prob : ∀ y ∈ U, 1 - δ ≤ μ.real {a | IsSubspaceEmbedding (S y a) (B y) (ε * σ / K)})
    (hB_meas : Measurable B) (hS_meas : Measurable (Function.uncurry S)) :
    (let Hstar := hessianMatrix F xStar
     let M := max ‖Hstar‖ ‖Hstar⁻¹‖
     let γbar := ε / (1 - ε)
     ∃ r₀ > 0, ∃ r₁ > 0, r₀ ≤ r₁ ∧ Metric.ball xStar r₁ ⊆ U ∧
       ∀ {x₀ : EuclideanSpace ℝ (Fin p)}, x₀ ∈ Metric.ball xStar r₀ →
         (1 - δ) ^ T ≤ (Measure.pi (fun _ : Fin T ↦ μ)).real
           {ω : Fin T → Ω | ∀ t : Fin T,
             let xt := sketchNewtonTraj F B S x₀ ω t.1 t.isLt.le
             let xnext := sketchNewtonTraj F B S x₀ ω (t.1 + 1) t.isLt
             HasLinearQuadraticStep Hstar xt xnext xStar γbar (14 * L * M ^ 2)}) := by
  let γbar := ε / (1 - ε)
  have hγ0 : 0 ≤ γbar := div_nonneg hε0 (by linarith)
  have hγ1 : γbar < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let stepDir : EuclideanSpace ℝ (Fin p) → Ω → EuclideanSpace ℝ (Fin p) :=
    fun y a ↦ (reSkeNewtonHessian (B y) (S y a))⁻¹.toEuclideanLin (gradient F y)
  have hprob := probReal_adaptiveOrbit_linearQuadratic (T := T) (NeZero.ne p) μ hU hmin hF hg
    hpos stepDir (fun y a ↦ IsSubspaceEmbedding (S y a) (B y) (ε * σ / K))
    hδ1 hγ0 hγ1 hL0 hLip hS_prob
    (fun y hy a ha ↦ by
      have hsb := sketchNewtonSingleStep_bound (hhess y hy) (hK y hy) (hσ y hy) hσ0 hε0 hε1 ha
      exact (norm_inexactResidual_inv_le F y hsb.1.isUnit).trans
        (mul_le_mul_of_nonneg_right hsb.2 (norm_nonneg _)))
    (measurable_sketchNewton_prefix_and_goodDraw F hB_meas hS_meas xStar (ε * σ / K))
  obtain ⟨r₀, hr₀_pos, r₁, hr₁_pos, hr₀_le, hr₁_U, hmain⟩ := hprob
  exact ⟨r₀, hr₀_pos, r₁, hr₁_pos, hr₀_le, hr₁_U, fun hx₀ ↦
    (hmain hx₀).trans (measureReal_mono fun ω hω t ↦ (hω t).2.2)⟩

/-- **Theorem 15, Part 2 (`SkeNewton`, superlinear convergence)**: if `S t` is an
`(ε t * σ / K)`-subspace embedding for `B (x t)` with `0 ≤ ε t ≤ εbar < 1 / 2` and `ε t → 0`,
then `x` converges superlinearly to `xStar`. -/
theorem sketchNewton_superlinear {s m p : ℕ} [NeZero p]
    {F : EuclideanSpace ℝ (Fin p) → ℝ} {xStar : EuclideanSpace ℝ (Fin p)}
    {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hmin : IsLocalMin F xStar)
    (hF : ∀ y ∈ U, DifferentiableAt ℝ F y)
    (hg : ∀ y ∈ U, DifferentiableAt ℝ (gradient F) y)
    (hcont : ContinuousOn (hessianMatrix F) U)
    (hpos : (hessianMatrix F xStar).PosDef)
    {B : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin p) ℝ}
    (hhess : ∀ y ∈ U, hessianMatrix F y = (B y)ᵀ * B y)
    {K σ εbar : ℝ} (hK : ∀ y ∈ U, ‖hessianMatrix F y‖ ≤ K)
    (hσ : ∀ y ∈ U, HasMinHessianEig F y σ) (hσ0 : 0 < σ)
    (hεbar1 : εbar < 1 / 2) :
    ∃ δ > 0, ∀ {x : ℕ → EuclideanSpace ℝ (Fin p)} {S : ℕ → Matrix (Fin s) (Fin m) ℝ}
      {ε : ℕ → ℝ},
      x 0 ∈ Metric.ball xStar δ → (∀ t, 0 ≤ ε t) → (∀ t, ε t ≤ εbar) →
      Tendsto ε atTop (𝓝 0) →
      (∀ t, x t ∈ U → IsSubspaceEmbedding (S t) (B (x t)) (ε t * σ / K)) →
      (∀ t, x (t + 1) = x t - (reSkeNewtonHessian (B (x t)) (S t))⁻¹.toEuclideanLin
        (gradient F (x t))) →
      ConvergesSuperlinearly (hessianMatrix F xStar) x xStar := by
  let γbar := εbar / (1 - εbar)
  have hγ1 : γbar < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  obtain ⟨δ, hδ, hcore⟩ := univFrame_local_superlinear hU hmin hF hg hcont hpos hγ1
  refine ⟨δ, hδ, fun {x S ε} hx0 hε0 hε1 hεt hS hx ↦ ?_⟩
  have hγ_tend : Tendsto (fun t ↦ ε t / (1 - ε t)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun t ↦ 1 - ε t) atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub hεt
    have hdiv : Tendsto (fun t ↦ ε t / (1 - ε t)) atTop (𝓝 (0 / (1 - 0))) :=
      (hεt.div hsub (by norm_num)).congr fun _ ↦ rfl
    simpa only [sub_zero, zero_div] using hdiv
  refine hcore (H := fun t ↦ reSkeNewtonHessian (B (x t)) (S t)) (γ := fun t ↦ ε t / (1 - ε t))
    hx0 (fun t ↦ div_nonneg (hε0 t) (by linarith [hε1 t]))
    (fun t ↦ div_le_div₀ (hε0 t |>.trans (hε1 t)) (hε1 t) (by linarith) (by linarith [hε1 t]))
    hγ_tend (fun t htU ↦ ?_) hx
  have hsb := sketchNewtonSingleStep_bound (hhess (x t) htU) (hK (x t) htU) (hσ (x t) htU)
    hσ0 (hε0 t) ((hε1 t).trans_lt hεbar1) (hS t htU)
  exact ⟨hsb.1.isUnit, hsb.2⟩

end SketchNewtonSection

/-! ### 3. Preconditioned Newton-CG (Algorithm 5) -/

section PreconditionedNewtonCGSection

/-- One step of repaired Preconditioned Conjugate Gradient (Algorithm 5)
on state `(z, r, d)` solving `A (-z) = b` with preconditioner `H` (`r = A z + b`, repaired
`α = ⟨r, y⟩ / ⟨d, A d⟩`). -/
def precondCGNext {p : ℕ} (A H : Matrix (Fin p) (Fin p) ℝ)
    (state : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) :=
  let (z, r, d) := state
  let y := H⁻¹.toEuclideanLin r
  let denom := ⟪d, A.toEuclideanLin d⟫_ℝ
  let α := if denom = 0 then 0 else ⟪r, y⟫_ℝ / denom
  let z' := z + α • d
  let r' := r + α • A.toEuclideanLin d
  let y' := H⁻¹.toEuclideanLin r'
  let ry := ⟪r, y⟫_ℝ
  let β := if ry = 0 then 0 else ⟪r', y'⟫_ℝ / ry
  (z', r', -y' + β • d)

/-- Definitional unfolding of `precondCGNext`. -/
theorem precondCGNext_def {p : ℕ} (A H : Matrix (Fin p) (Fin p) ℝ)
    (z r d : EuclideanSpace ℝ (Fin p)) :
    precondCGNext A H (z, r, d) =
      (let y := H⁻¹.toEuclideanLin r
       let denom := ⟪d, A.toEuclideanLin d⟫_ℝ
       let α := if denom = 0 then 0 else ⟪r, y⟫_ℝ / denom
       let z' := z + α • d
       let r' := r + α • A.toEuclideanLin d
       let y' := H⁻¹.toEuclideanLin r'
       let ry := ⟪r, y⟫_ℝ
       let β := if ry = 0 then 0 else ⟪r', y'⟫_ℝ / ry
       (z', r', -y' + β • d)) := by rfl

/-- Loop invariant for Algorithm 5: after `k` steps of `precondCGNext (hessianMatrix F x) H`
starting from `(0, ∇ F(x), -H⁻¹ ∇ F(x))`, the residual `r_k` satisfies `r_k = ∇² F(x) z_k + ∇ F(x)`
and the repaired Newton direction `p = -z_k` satisfies `inexactResidual F x (-z_k) = -r_k` (so
`‖r_k‖ ≤ tol` implies `‖inexactResidual F x (-z_k)‖ ≤ tol`). -/
theorem precondCG_residual_invariant {p : ℕ} (F : EuclideanSpace ℝ (Fin p) → ℝ)
    (H : Matrix (Fin p) (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    let init := (0, gradient F x, -(H⁻¹.toEuclideanLin (gradient F x)))
    let st := (precondCGNext (hessianMatrix F x) H)^[k] init
    st.2.1 = (hessianMatrix F x).toEuclideanLin st.1 + gradient F x ∧
      inexactResidual F x (-st.1) = -st.2.1 := by
  intro init
  have hinv : ∀ m,
      ((precondCGNext (hessianMatrix F x) H)^[m] init).2.1 =
        (hessianMatrix F x).toEuclideanLin ((precondCGNext (hessianMatrix F x) H)^[m] init).1 +
          gradient F x := by
    intro m
    induction m with
    | zero => simp [init]
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      rcases hst : (precondCGNext (hessianMatrix F x) H)^[m] init with ⟨z, r, d⟩
      rw [hst] at ih
      dsimp only at ih
      rw [precondCGNext_def]
      dsimp only
      rw [map_add, map_smul, ih]
      abel
  have hres := hinv k
  refine ⟨hres, ?_⟩
  rw [inexactResidual_def, map_neg, hres]; abel

/-- Residual norm bound from Algorithm 5 stopping condition `‖r_k‖ ≤ tol`. -/
theorem norm_inexactResidual_precondCG_le {p : ℕ} (F : EuclideanSpace ℝ (Fin p) → ℝ)
    (H : Matrix (Fin p) (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin p)) (k : ℕ) {tol : ℝ}
    (hstop : ‖((precondCGNext (hessianMatrix F x) H)^[k]
      (0, gradient F x, -(H⁻¹.toEuclideanLin (gradient F x)))).2.1‖ ≤ tol) :
    ‖inexactResidual F x (-((precondCGNext (hessianMatrix F x) H)^[k]
      (0, gradient F x, -(H⁻¹.toEuclideanLin (gradient F x)))).1)‖ ≤ tol := by
  rw [(precondCG_residual_invariant F H x k).2, norm_neg]
  exact hstop

/-- **Algorithm 5 superlinear convergence** (Sec. 4 line 553): any outer sequence
`x (t + 1) = x t - v t` whose inner solver satisfies `‖inexactResidual F (x t) (v t)‖ ≤ tol t`
(such as repaired `precondCGNext` stopping at `‖r‖ ≤ tol t`) converges superlinearly when
`tol t / ‖∇ F(x t)‖ → 0`. -/
theorem precondNewtonCG_superlinear {p : ℕ} {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin p)} {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hmin : IsLocalMin F xStar)
    (hF : ∀ y ∈ U, DifferentiableAt ℝ F y)
    (hg : ∀ y ∈ U, DifferentiableAt ℝ (gradient F) y)
    (hcont : ContinuousOn (hessianMatrix F) U)
    (hpos : (hessianMatrix F xStar).PosDef) {γbar : ℝ} (hγbar : γbar < 1) :
    ∃ δ > 0, ∀ {x v : ℕ → EuclideanSpace ℝ (Fin p)} {tol γ : ℕ → ℝ},
      x 0 ∈ Metric.ball xStar δ → (∀ t, 0 ≤ γ t) → (∀ t, γ t ≤ γbar) →
      Tendsto γ atTop (𝓝 0) →
      (∀ t, ‖inexactResidual F (x t) (v t)‖ ≤ tol t) →
      (∀ t, tol t ≤ γ t * ‖gradient F (x t)‖) →
      (∀ t, x (t + 1) = x t - v t) →
      ConvergesSuperlinearly (hessianMatrix F xStar) x xStar := by
  obtain ⟨δ, hδ, hsup⟩ := inexactNewton_superlinear_of_continuous hU hmin hF hg hcont hpos hγbar
  exact ⟨δ, hδ, fun {x v tol γ} hx0 hγ0 hγ1 hγt hres htol hx ↦
    hsup hx0 hγ0 hγ1 hγt hx fun t ↦ (hres t).trans (htol t)⟩

/-- **Algorithm 5 quadratic convergence** (Sec. 4 line 553): under `HasLipschitzHessianOn F U L`,
when `tol t ≤ C * ‖∇ F(x t)‖ ^ 2` and `tol t ≤ γbar * ‖∇ F(x t)‖` (`γbar < 1`), the outer
sequence converges quadratically to `xStar`. -/
theorem precondNewtonCG_quadratic {p : ℕ} {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin p)} {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hmin : IsLocalMin F xStar)
    (hF : ∀ y ∈ U, DifferentiableAt ℝ F y)
    (hg : ∀ y ∈ U, DifferentiableAt ℝ (gradient F) y)
    (hpos : (hessianMatrix F xStar).PosDef)
    {γbar L : ℝ} (hγbar : γbar < 1) (hL0 : 0 ≤ L) (hLip : HasLipschitzHessianOn F U L) :
    ∃ δ > 0, ∀ {x v : ℕ → EuclideanSpace ℝ (Fin p)} {tol : ℕ → ℝ} {C : ℝ},
      x 0 ∈ Metric.ball xStar δ → 0 ≤ C →
      (∀ t, ‖inexactResidual F (x t) (v t)‖ ≤ tol t) →
      (∀ t, tol t ≤ C * ‖gradient F (x t)‖ ^ 2 ∧ tol t ≤ γbar * ‖gradient F (x t)‖) →
      (∀ t, x (t + 1) = x t - v t) →
      ConvergesQuadratically (hessianMatrix F xStar) x xStar := by
  classical
  obtain ⟨δ, hδ, hquad⟩ :=
    inexactNewton_quadratic_of_bigO hU hmin hF hg hpos (max_lt hγbar zero_lt_one) hL0 hLip
  refine ⟨δ, hδ, fun {x v tol C} hx0 hC0 hres htol hx ↦ ?_⟩
  let γ : ℕ → ℝ := fun t ↦ if gradient F (x t) = 0 then 0 else tol t / ‖gradient F (x t)‖
  have hres0 : ∀ t, 0 ≤ tol t := fun t ↦ (norm_nonneg _).trans (hres t)
  have hγ0 : ∀ t, 0 ≤ γ t := fun t ↦ by
    dsimp only [γ]; split_ifs
    exacts [le_rfl, div_nonneg (hres0 t) (norm_nonneg _)]
  have hγ1 : ∀ t, γ t ≤ max γbar 0 := fun t ↦ by
    dsimp only [γ]; split_ifs with hg0
    · exact le_max_right _ _
    · exact ((div_le_iff₀ (norm_pos_iff.mpr hg0)).mpr (htol t).2).trans (le_max_left _ _)
  have hγC : ∀ t, γ t ≤ C * ‖gradient F (x t)‖ := fun t ↦ by
    dsimp only [γ]; split_ifs with hg0
    · rw [hg0, norm_zero, mul_zero]
    · exact (div_le_iff₀ (norm_pos_iff.mpr hg0)).mpr
        ((htol t).1.trans_eq (by ring))
  have hres_g : ∀ t, ‖inexactResidual F (x t) (v t)‖ ≤ γ t * ‖gradient F (x t)‖ := fun t ↦ by
    dsimp only [γ]; split_ifs with hg0
    · rw [hg0, norm_zero, mul_zero]
      have h0 : tol t ≤ 0 := by simpa [hg0] using (htol t).2
      exact le_antisymm ((hres t).trans h0) (norm_nonneg _) |>.le
    · rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hg0)]
      exact hres t
  exact hquad hx0 hγ0 hγ1 ⟨C, hC0, hγC⟩ hx hres_g

end PreconditionedNewtonCGSection

end Papers.arxiv_1608_02875

end

end
