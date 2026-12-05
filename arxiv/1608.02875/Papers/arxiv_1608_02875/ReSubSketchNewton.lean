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

public import Papers.arxiv_1608_02875.AdaptiveRefinement

import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Refined Sub-sampled and Sketch Newton Methods

Formalization of Section 4 and Appendix D of *Revisiting Sub-sampled Newton Methods*
(`arXiv:1608.02875v2`, submitted 2016-09-05):

1. **Refined Sub-sampled Newton (`ReSubNewton`, Algorithm 3, Theorem 4)**:
   `reSubNewtonStep`, `reSubNewtonTraj`,
   `reSubNewtonSingleStep_probReal`, `reSubNewton_finiteHorizon_probReal`,
   `reSubNewton_finiteHorizon_linearQuadratic_probReal`,
   `reSubNewton_superlinear`, `reSubNewton_quadratic`,
   `reSubNewton_superlinear_of_subsampledHessian`,
   `reSubNewton_quadratic_of_subsampledHessian`.
2. **Refined Sketch Newton (`ReSkeNewton`, Algorithm 4, Theorem 5)**:
   `reSkeNewtonHessian`, `reSkeNewtonStep`,
   `reSkeNewtonTraj`, `reSkeNewton_innerLoop_le`,
   `reSkeNewton_finiteHorizon_probReal`,
   `reSkeNewton_finiteHorizon_linearQuadratic_probReal`,
   `reSkeNewton_superlinear`, `reSkeNewton_quadratic`.
3. **Uniform-coherence condition-number-independent `ReSubNewton` (Corollary 6)**:
   `corRandSamp_singleStep_probReal`,
   `corRandSamp_finiteHorizon_probReal`,
   `corRandSamp_finiteHorizon_linearQuadratic_probReal`,
   `corRandSamp_superlinear`, `corRandSamp_quadratic`.

## Source correspondence

From `inexct_newton.tex` (`arXiv:1608.02875v2`, Section 4 and Appendix D):
- Sec. 4, Algorithm 3 & Theorem 4: `reSubNewtonStep`, `reSubNewtonTraj`,
  `reSubNewtonSingleStep_probReal`, `reSubNewton_finiteHorizon_probReal`,
  `reSubNewton_finiteHorizon_linearQuadratic_probReal`,
  `reSubNewton_superlinear`, `reSubNewton_quadratic`,
  `reSubNewton_superlinear_of_subsampledHessian`,
  `reSubNewton_quadratic_of_subsampledHessian`.
- Sec. 4, Algorithm 4 & Theorem 5: `reSkeNewtonHessian`, `reSkeNewtonStep`,
  `reSkeNewtonTraj`, `reSkeNewton_innerLoop_le`,
  `reSkeNewton_finiteHorizon_probReal`,
  `reSkeNewton_finiteHorizon_linearQuadratic_probReal`,
  `reSkeNewton_superlinear`, `reSkeNewton_quadratic`.
- Sec. 4, Corollary 6: `corRandSamp_singleStep_probReal`, `corRandSamp_finiteHorizon_probReal`,
  `corRandSamp_finiteHorizon_linearQuadratic_probReal`,
  `corRandSamp_superlinear`, `corRandSamp_quadratic`.

## Formalization Notes

Two discrepancies in Section 4 and Appendix D of `inexct_newton.tex` are handled directly
(see `README.md`, Note 2):
1. Appendix D (Theorems 4 and 5): inverting `(1 - ε) • A ≤ B ≤ (1 + ε) • A` (`0 < ε < 1 / 2`)
   yields contraction ratio `ε / (1 - ε)` rather than `ε`, so `refineStopBound` uses denominator
   `Real.log ((1 - ε) / ε)`.
2. Sec. 4 (Theorem 4 and Corollary 6): the statements omit the per-iteration failure probability `δ`
   (`1 - δ` per step, `(1 - δ) ^ T` across `T` steps).
-/

public section

noncomputable section

open Filter InnerProductSpace Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_1608_02875

/-! ### 1. Refined Sub-sampled Newton (`ReSubNewton`, Algorithm 3, Theorem 4) -/

section ReSubNewton

/-- One step of Refined Sub-sampled Newton (`ReSubNewton`) using subsampled Hessian at `x`
with sample tuple `ω` and stopping tolerance `tol`. -/
def reSubNewtonStep {n p sCard : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (tol : EuclideanSpace ℝ (Fin p) → ℝ) (x : EuclideanSpace ℝ (Fin p))
    (ω : Fin sCard → Fin n) : EuclideanSpace ℝ (Fin p) :=
  x - refinedNewtonDir (finiteSumObj f) (subsampledHessian f x ω) x (tol x)

/-- Definitional unfolding of `reSubNewtonStep`. -/
theorem reSubNewtonStep_def {n p sCard : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (tol : EuclideanSpace ℝ (Fin p) → ℝ) (x : EuclideanSpace ℝ (Fin p))
    (ω : Fin sCard → Fin n) :
    reSubNewtonStep f tol x ω =
      x - refinedNewtonDir (finiteSumObj f) (subsampledHessian f x ω) x (tol x) := by rfl

/-- Adaptive `T`-step trajectory of `ReSubNewton` driven by sample path
`ω : Fin T → Fin sCard → Fin n`. -/
def reSubNewtonTraj {n p sCard T : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin p)) (tol : EuclideanSpace ℝ (Fin p) → ℝ)
    (ω : Fin T → Fin sCard → Fin n) : ∀ t : ℕ, t ≤ T → EuclideanSpace ℝ (Fin p) :=
  adaptiveIterTraj (fun y a ↦ refinedNewtonDir (finiteSumObj f) (subsampledHessian f y a) y (tol y))
    x₀ ω

/-- Base iterate `reSubNewtonTraj ... 0 h0 = x₀`. -/
@[simp, grind =]
theorem reSubNewtonTraj_zero {n p sCard T : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin p)) (tol : EuclideanSpace ℝ (Fin p) → ℝ)
    (ω : Fin T → Fin sCard → Fin n) (h0 : 0 ≤ T) :
    reSubNewtonTraj f x₀ tol ω 0 h0 = x₀ := adaptiveIterTraj_zero _ x₀ ω h0

private lemma norm_sub_le_imp_loewner_sandwich {p : ℕ} [NeZero p]
    {A B : Matrix (Fin p) (Fin p) ℝ} {σ ε : ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (hσ : σ ≤ A.lambdaMin)
    (hε0 : 0 ≤ ε) (hnorm : ‖B - A‖ ≤ ε * σ) :
    (1 - ε) • A ≤ B ∧ B ≤ (1 + ε) • A := by
  have hDiff_symm : (B - A).IsSymm := hB.sub hA
  have hDiff_herm : (B - A).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hDiff_symm
  have hA_one : σ • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ A :=
    (hA.le_lambdaMin_iff_smul_one_le σ).mp hσ
  have hlam : ∀ i, |hDiff_herm.eigenvalues i| ≤ ε * σ := fun i ↦ by
    have h1 : |hDiff_herm.eigenvalues i| ≤ ‖B - A‖ := by
      rw [hDiff_herm.l2_opNorm_eq_norm_eigenvalues]; exact norm_le_pi_norm hDiff_herm.eigenvalues i
    exact h1.trans hnorm
  have hlo_psd : (B - A - (-(ε * σ)) • (1 : Matrix (Fin p) (Fin p) ℝ)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (hDiff_herm.sub (isHermitian_one.smul (IsSelfAdjoint.all _))) fun v ↦ ?_
    have hmin := hDiff_herm.minEigenvalue_mul_dotProduct_le v
    obtain ⟨i₀, hi₀⟩ := hDiff_herm.isLeast_range_eigenvalues_minEigenvalue.1
    have hge : -(ε * σ) ≤ hDiff_herm.minEigenvalue := by rw [← hi₀]; exact (abs_le.mp (hlam i₀)).1
    have hv : -(ε * σ) * (v ⬝ᵥ v) ≤ hDiff_herm.minEigenvalue * (v ⬝ᵥ v) :=
      mul_le_mul_of_nonneg_right hge (dotProduct_self_star_nonneg v)
    have hquad : star v ⬝ᵥ (B - A - (-(ε * σ)) • (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ v =
        (v ⬝ᵥ (B - A) *ᵥ v) + (ε * σ) * (v ⬝ᵥ v) := by
      conv_lhs =>
        rw [star_trivial, neg_smul, sub_neg_eq_add, Matrix.add_mulVec, Matrix.smul_mulVec,
          Matrix.one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [hquad]; linarith [hv, hmin]
  have hhi_psd : ((ε * σ) • (1 : Matrix (Fin p) (Fin p) ℝ) - (B - A)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      ((isHermitian_one.smul (IsSelfAdjoint.all _)).sub hDiff_herm) fun v ↦ ?_
    have hmax := hDiff_herm.dotProduct_le_maxEigenvalue_mul v
    obtain ⟨i₀, hi₀⟩ := hDiff_herm.isGreatest_range_eigenvalues_maxEigenvalue.1
    have hle : hDiff_herm.maxEigenvalue ≤ ε * σ := by rw [← hi₀]; exact (abs_le.mp (hlam i₀)).2
    have hv : hDiff_herm.maxEigenvalue * (v ⬝ᵥ v) ≤ (ε * σ) * (v ⬝ᵥ v) :=
      mul_le_mul_of_nonneg_right hle (dotProduct_self_star_nonneg v)
    have hquad : star v ⬝ᵥ ((ε * σ) • (1 : Matrix (Fin p) (Fin p) ℝ) - (B - A)) *ᵥ v =
        (ε * σ) * (v ⬝ᵥ v) - (v ⬝ᵥ (B - A) *ᵥ v) := by
      simp [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, one_mulVec]
    rw [hquad]; linarith [hv, hmax]
  have hεA_psd : (ε • A - (ε * σ) • (1 : Matrix (Fin p) (Fin p) ℝ)).PosSemidef := by
    rw [show ε • A - (ε * σ) • (1 : Matrix (Fin p) (Fin p) ℝ) =
        ε • (A - σ • (1 : Matrix (Fin p) (Fin p) ℝ)) by rw [smul_sub, smul_smul]]
    exact (Matrix.le_iff.mp hA_one).smul hε0
  refine ⟨Matrix.le_iff.mpr ?_, Matrix.le_iff.mpr ?_⟩
  · have hsum := hlo_psd.add hεA_psd
    rwa [show (B - A - (-(ε * σ)) • (1 : Matrix (Fin p) (Fin p) ℝ)) +
        (ε • A - (ε * σ) • (1 : Matrix (Fin p) (Fin p) ℝ)) = B - (1 - ε) • A by
      rw [neg_smul, sub_neg_eq_add, sub_smul, one_smul]; abel] at hsum
  · have hsum := hhi_psd.add hεA_psd
    rwa [show ((ε * σ) • (1 : Matrix (Fin p) (Fin p) ℝ) - (B - A)) +
        (ε • A - (ε * σ) • (1 : Matrix (Fin p) (Fin p) ℝ)) = (1 + ε) • A - B by
      rw [add_smul, one_smul]; abel] at hsum

/-- Per-step `1 - δ` probability guarantee for `ReSubNewton` (Theorem 4, single-step event):
with probability `≥ 1 - δ`, the subsampled Hessian satisfies
`(1 - ε) • ∇² F(x) ≤ H ≤ (1 + ε) • ∇² F(x)` and the inner refinement loop reaches
`‖inexactResidual‖ ≤ tol` within `refineStopBound` steps (whenever `0 < tol`). -/
theorem reSubNewtonSingleStep_probReal {n p sCard : ℕ} [NeZero n] [NeZero p]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {x : EuclideanSpace ℝ (Fin p)} {K σ δ ε tol : ℝ}
    (hf_diff : ∀ i : Fin n, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (f i) y)
    (hg_diff : ∀ i : Fin n, DifferentiableAt ℝ (gradient (f i)) x)
    (hK : HasComponentHessianBound f x K) (hK0 : 0 < K)
    (hσ : HasMinHessianEig (finiteSumObj f) x σ) (hσ0 : 0 < σ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (htol_nn : 0 ≤ tol) (htol_pos : gradient (finiteSumObj f) x ≠ 0 → 0 < tol)
    (hs_card : 16 * K ^ 2 * Real.log (2 * (p : ℝ) / δ) / (σ ^ 2 * ε ^ 2) ≤ (sCard : ℝ)) :
    1 - δ ≤ (uniformIndexProductMeasure n sCard).real
      {ω | (subsampledHessian f x ω).PosDef ∧
        (1 - ε) • hessianMatrix (finiteSumObj f) x ≤ subsampledHessian f x ω ∧
        subsampledHessian f x ω ≤ (1 + ε) • hessianMatrix (finiteSumObj f) x ∧
        (0 < tol → refinedInnerIterCount (finiteSumObj f) (subsampledHessian f x ω) x tol ≤
          refineStopBound K σ ε tol ‖gradient (finiteSumObj f) x‖) ∧
        ‖inexactResidual (finiteSumObj f) x
          (refinedNewtonDir (finiteSumObj f) (subsampledHessian f x ω) x tol)‖ ≤ tol} := by
  have hconc :=
    probReal_norm_subsampledHessian_sub_le hf_diff hg_diff hK hK0 hδ0 hδ1 hε0 hσ0 hs_card
  refine hconc.trans (measureReal_mono fun ω hω ↦ ?_)
  have hAs : ∀ i : Fin n, (hessianMatrix (f i) x).IsSymm := fun i ↦
    isSymm_hessianMatrix (hf_diff i) (hg_diff i)
  have hH_symm : (subsampledHessian f x ω).IsSymm := isSymm_subsampledHessian hAs ω
  have hA_symm : (hessianMatrix (finiteSumObj f) x).IsSymm := by
    rw [hessianMatrix_avg_eq f hf_diff hg_diff]
    exact (Finset.sum_induction (fun i ↦ hessianMatrix (f i) x) Matrix.IsSymm
      (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.isSymm_zero (fun i _ ↦ hAs i)).smul _
  obtain ⟨hlo, hhi⟩ := norm_sub_le_imp_loewner_sandwich hA_symm hH_symm
    (hasMinHessianEig_iff.mp hσ) hε0.le hω
  have hH_pd : (subsampledHessian f x ω).PosDef :=
    (refineSeq_contract_rev (hσ.posDef hσ0 hA_symm) hH_symm hε0 hε1 hlo hhi
      (gradient (finiteSumObj f) x) 0 0).1
  have hnorm_A : ‖hessianMatrix (finiteSumObj f) x‖ ≤ K :=
    hK.norm_hessianMatrix_finiteSumObj_le hK0.le hf_diff hg_diff
  obtain ⟨hk_le, hk_res⟩ := refinedInnerIterCount_le_and_residual_le_guarded hA_symm hH_symm
    hnorm_A hK0 hσ hσ0 hε0 hε1 hlo hhi htol_nn htol_pos
  exact ⟨hH_pd, hlo, hhi, hk_le, hk_res⟩

private lemma finiteSumObj_setup_pos {n p : ℕ} [NeZero p]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {xStar : EuclideanSpace ℝ (Fin p)}
    {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hmin : IsLocalMin (finiteSumObj f) xStar)
    (hf : ∀ i : Fin n, ∀ y ∈ U, ContDiffAt ℝ 2 (f i) y)
    {σ γbar : ℝ} (hσ : ∀ y ∈ U, HasMinHessianEig (finiteSumObj f) y σ) (hσ0 : 0 < σ)
    {tol : EuclideanSpace ℝ (Fin p) → ℝ}
    (htol_pos : ∀ y ∈ U, gradient (finiteSumObj f) y ≠ 0 → 0 < tol y)
    (htol_le : ∀ y ∈ U, tol y ≤ γbar * ‖gradient (finiteSumObj f) y‖) :
    (∀ y ∈ U, DifferentiableAt ℝ (finiteSumObj f) y) ∧
      (∀ y ∈ U, DifferentiableAt ℝ (gradient (finiteSumObj f)) y) ∧
      ContinuousOn (hessianMatrix (finiteSumObj f)) U ∧
      (hessianMatrix (finiteSumObj f) xStar).PosDef ∧
      0 < γbar := by
  have hF_fun : finiteSumObj f = fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y :=
    funext (finiteSumObj_def f)
  have hF_c2 : ∀ y ∈ U, ContDiffAt ℝ 2 (finiteSumObj f) y := fun y hy ↦ by
    rw [hF_fun]
    exact contDiffAt_const.mul (ContDiffAt.sum fun i _ ↦ hf i y hy)
  have hF_diff : ∀ y ∈ U, DifferentiableAt ℝ (finiteSumObj f) y :=
    fun y hy ↦ (hF_c2 y hy).differentiableAt (by norm_num)
  have hg_diff : ∀ y ∈ U, DifferentiableAt ℝ (gradient (finiteSumObj f)) y :=
    fun y hy ↦ (hF_c2 y hy).hasFDerivAt_gradient.differentiableAt
  have hF_cont : ContinuousOn (hessianMatrix (finiteSumObj f)) U :=
    fun y hy ↦ (continuousAt_hessianMatrix_of_contDiffAt (hF_c2 y hy)).continuousWithinAt
  have hpos : (hessianMatrix (finiteSumObj f) xStar).PosDef :=
    (hσ xStar (mem_of_mem_nhds hU)).posDef hσ0
      (contDiffAt_isSymm_hessianMatrix (hF_c2 xStar (mem_of_mem_nhds hU)))
  exact ⟨hF_diff, hg_diff, hF_cont, hpos,
    pos_gammaBar_of_tol hU hmin hF_diff hg_diff hF_cont hpos htol_pos htol_le⟩

private lemma reSubNewton_finiteHorizon_of_step {n p sCard T : ℕ} [NeZero n] [NeZero p]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {xStar : EuclideanSpace ℝ (Fin p)}
    {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hmin : IsLocalMin (finiteSumObj f) xStar)
    (hf : ∀ i : Fin n, ∀ y ∈ U, ContDiffAt ℝ 2 (f i) y)
    {K σ δ ε γbar : ℝ}
    (hσ : ∀ y ∈ U, HasMinHessianEig (finiteSumObj f) y σ) (hσ0 : 0 < σ)
    (hδ1 : δ ≤ 1) (hγbar : γbar < 1)
    {tol : EuclideanSpace ℝ (Fin p) → ℝ}
    (htol_pos : ∀ y ∈ U, gradient (finiteSumObj f) y ≠ 0 → 0 < tol y)
    (htol_le : ∀ y ∈ U, tol y ≤ γbar * ‖gradient (finiteSumObj f) y‖)
    (hsingle : ∀ y ∈ U, 1 - δ ≤ (uniformIndexProductMeasure n sCard).real
      {a | (subsampledHessian f y a).PosDef ∧
        (1 - ε) • hessianMatrix (finiteSumObj f) y ≤ subsampledHessian f y a ∧
        subsampledHessian f y a ≤ (1 + ε) • hessianMatrix (finiteSumObj f) y ∧
        (0 < tol y → refinedInnerIterCount (finiteSumObj f) (subsampledHessian f y a) y (tol y) ≤
          refineStopBound K σ ε (tol y) ‖gradient (finiteSumObj f) y‖) ∧
        ‖inexactResidual (finiteSumObj f) y
          (refinedNewtonDir (finiteSumObj f) (subsampledHessian f y a) y (tol y))‖ ≤ tol y}) :
    (let F := finiteSumObj f
     let Hstar := hessianMatrix F xStar
     let M := max ‖Hstar‖ ‖Hstar⁻¹‖
     ∃ r₀ > 0, ∃ r₁ > 0, r₀ ≤ r₁ ∧ Metric.ball xStar r₁ ⊆ U ∧
       ∀ {x₀ : EuclideanSpace ℝ (Fin p)}, x₀ ∈ Metric.ball xStar r₀ →
         (1 - δ) ^ T ≤ (Measure.pi (fun _ : Fin T ↦ uniformIndexProductMeasure n sCard)).real
           {ω : Fin T → Fin sCard → Fin n |
             (∀ t : Fin T,
               let xt := reSubNewtonTraj f x₀ tol ω t.1 t.isLt.le
               let xnext := reSubNewtonTraj f x₀ tol ω (t.1 + 1) t.isLt
               let Ht := subsampledHessian f xt (ω t)
               xt ∈ Metric.ball xStar r₁ ∧
                 Ht.PosDef ∧
                 (1 - ε) • hessianMatrix F xt ≤ Ht ∧
                 Ht ≤ (1 + ε) • hessianMatrix F xt ∧
                 (0 < tol xt → refinedInnerIterCount F Ht xt (tol xt) ≤
                   refineStopBound K σ ε (tol xt) ‖gradient F xt‖) ∧
                 ‖inexactResidual F xt (refinedNewtonDir F Ht xt (tol xt))‖ ≤ tol xt ∧
                 xnext = xt - refinedNewtonDir F Ht xt (tol xt)) ∧
             ∀ t : Fin T,
               let xt := reSubNewtonTraj f x₀ tol ω t.1 t.isLt.le
               let xnext := reSubNewtonTraj f x₀ tol ω (t.1 + 1) t.isLt
               starNorm Hstar (xnext - xStar) ≤
                 (γbar + 6 * M * (1 - γbar) / (12 * M + 1)) * starNorm Hstar (xt - xStar)}) := by
  obtain ⟨hF_diff, hg_diff, hF_cont, hpos, hγ0⟩ :=
    finiteSumObj_setup_pos hU hmin hf hσ hσ0 htol_pos htol_le
  let F := finiteSumObj f
  let stepDir : EuclideanSpace ℝ (Fin p) → (Fin sCard → Fin n) → EuclideanSpace ℝ (Fin p) :=
    fun y a ↦ refinedNewtonDir F (subsampledHessian f y a) y (tol y)
  let goodDraw : EuclideanSpace ℝ (Fin p) → (Fin sCard → Fin n) → Prop := fun y a ↦
    let Hy := subsampledHessian f y a
    Hy.PosDef ∧ (1 - ε) • hessianMatrix F y ≤ Hy ∧ Hy ≤ (1 + ε) • hessianMatrix F y ∧
      (0 < tol y → refinedInnerIterCount F Hy y (tol y) ≤
        refineStopBound K σ ε (tol y) ‖gradient F y‖) ∧
      ‖inexactResidual F y (refinedNewtonDir F Hy y (tol y))‖ ≤ tol y
  have hprob := probReal_adaptiveOrbit_finiteHorizon (T := T) (NeZero.ne p)
    (uniformIndexProductMeasure n sCard) hU hmin hF_diff hg_diff hF_cont hpos stepDir goodDraw
    hδ1 hγ0.le hγbar hsingle (fun y hy a ha ↦ ha.2.2.2.2.trans (htol_le y hy))
    (fun _ _ _ _ ↦ MeasurableSet.of_discrete)
  obtain ⟨r₀, hr₀_pos, r₁, hr₁_pos, hr₀_le, hr₁_U, hmain⟩ := hprob
  refine ⟨r₀, hr₀_pos, r₁, hr₁_pos, hr₀_le, hr₁_U, fun hx₀ ↦
    (hmain hx₀).trans (measureReal_mono fun ω hω ↦ ⟨fun t ↦ ?_, fun t ↦ (hω t).2.2.2⟩)⟩
  obtain ⟨hb, hg, hstep, _⟩ := hω t
  exact ⟨hb, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2, hstep⟩

private lemma reSubNewton_finiteHorizon_lq_of_step {n p sCard T : ℕ} [NeZero n] [NeZero p]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {xStar : EuclideanSpace ℝ (Fin p)}
    {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hmin : IsLocalMin (finiteSumObj f) xStar)
    (hf : ∀ i : Fin n, ∀ y ∈ U, ContDiffAt ℝ 2 (f i) y)
    {K σ δ ε γbar L : ℝ}
    (hσ : ∀ y ∈ U, HasMinHessianEig (finiteSumObj f) y σ) (hσ0 : 0 < σ)
    (hδ1 : δ ≤ 1) (hγbar : γbar < 1) (hL0 : 0 ≤ L)
    (hLip : HasLipschitzHessianOn (finiteSumObj f) U L)
    {tol : EuclideanSpace ℝ (Fin p) → ℝ}
    (htol_pos : ∀ y ∈ U, gradient (finiteSumObj f) y ≠ 0 → 0 < tol y)
    (htol_le : ∀ y ∈ U, tol y ≤ γbar * ‖gradient (finiteSumObj f) y‖)
    (hsingle : ∀ y ∈ U, 1 - δ ≤ (uniformIndexProductMeasure n sCard).real
      {a | (subsampledHessian f y a).PosDef ∧
        (1 - ε) • hessianMatrix (finiteSumObj f) y ≤ subsampledHessian f y a ∧
        subsampledHessian f y a ≤ (1 + ε) • hessianMatrix (finiteSumObj f) y ∧
        (0 < tol y → refinedInnerIterCount (finiteSumObj f) (subsampledHessian f y a) y (tol y) ≤
          refineStopBound K σ ε (tol y) ‖gradient (finiteSumObj f) y‖) ∧
        ‖inexactResidual (finiteSumObj f) y
          (refinedNewtonDir (finiteSumObj f) (subsampledHessian f y a) y (tol y))‖ ≤ tol y}) :
    (let F := finiteSumObj f
     let Hstar := hessianMatrix F xStar
     let M := max ‖Hstar‖ ‖Hstar⁻¹‖
     ∃ r₀ > 0, ∃ r₁ > 0, r₀ ≤ r₁ ∧ Metric.ball xStar r₁ ⊆ U ∧
       ∀ {x₀ : EuclideanSpace ℝ (Fin p)}, x₀ ∈ Metric.ball xStar r₀ →
         (1 - δ) ^ T ≤ (Measure.pi (fun _ : Fin T ↦ uniformIndexProductMeasure n sCard)).real
           {ω : Fin T → Fin sCard → Fin n |
             ∀ t : Fin T,
               let xt := reSubNewtonTraj f x₀ tol ω t.1 t.isLt.le
               let xnext := reSubNewtonTraj f x₀ tol ω (t.1 + 1) t.isLt
               HasLinearQuadraticStep Hstar xt xnext xStar γbar (14 * L * M ^ 2)}) := by
  obtain ⟨hF_diff, hg_diff, _, hpos, hγ0⟩ :=
    finiteSumObj_setup_pos hU hmin hf hσ hσ0 htol_pos htol_le
  let F := finiteSumObj f
  let stepDir : EuclideanSpace ℝ (Fin p) → (Fin sCard → Fin n) → EuclideanSpace ℝ (Fin p) :=
    fun y a ↦ refinedNewtonDir F (subsampledHessian f y a) y (tol y)
  let goodDraw : EuclideanSpace ℝ (Fin p) → (Fin sCard → Fin n) → Prop := fun y a ↦
    let Hy := subsampledHessian f y a
    Hy.PosDef ∧ (1 - ε) • hessianMatrix F y ≤ Hy ∧ Hy ≤ (1 + ε) • hessianMatrix F y ∧
      (0 < tol y → refinedInnerIterCount F Hy y (tol y) ≤
        refineStopBound K σ ε (tol y) ‖gradient F y‖) ∧
      ‖inexactResidual F y (refinedNewtonDir F Hy y (tol y))‖ ≤ tol y
  have hprob := probReal_adaptiveOrbit_linearQuadratic (T := T) (NeZero.ne p)
    (uniformIndexProductMeasure n sCard) hU hmin hF_diff hg_diff hpos stepDir goodDraw
    hδ1 hγ0.le hγbar hL0 hLip hsingle (fun y hy a ha ↦ ha.2.2.2.2.trans (htol_le y hy))
    (fun _ _ _ _ ↦ MeasurableSet.of_discrete)
  obtain ⟨r₀, hr₀_pos, r₁, hr₁_pos, hr₀_le, hr₁_U, hmain⟩ := hprob
  exact ⟨r₀, hr₀_pos, r₁, hr₁_pos, hr₀_le, hr₁_U, fun hx₀ ↦
    (hmain hx₀).trans (measureReal_mono fun ω hω t ↦ (hω t).2.2)⟩

/-- **Theorem 4 (`ReSubNewton`, finite-horizon `(1 - δ) ^ T` guarantee)**: on a neighborhood `U`
of a local minimizer `xStar` satisfying Eqs. (3)–(4), with probability at least `(1 - δ) ^ T` over
`T` i.i.d. uniform subsample draws, all `T` iterates of `ReSubNewton` stay in `U`, terminate their
inner loop in at most `refineStopBound` iterations, and satisfy the Theorem 3 linear contraction
bound. -/
theorem reSubNewton_finiteHorizon_probReal {n p sCard T : ℕ} [NeZero n] [NeZero p]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {xStar : EuclideanSpace ℝ (Fin p)}
    {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hmin : IsLocalMin (finiteSumObj f) xStar)
    (hf : ∀ i : Fin n, ∀ y ∈ U, ContDiffAt ℝ 2 (f i) y)
    {K σ δ ε γbar : ℝ}
    (hK : ∀ y ∈ U, HasComponentHessianBound f y K) (hK0 : 0 < K)
    (hσ : ∀ y ∈ U, HasMinHessianEig (finiteSumObj f) y σ) (hσ0 : 0 < σ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hγbar : γbar < 1)
    (hs_card : 16 * K ^ 2 * Real.log (2 * (p : ℝ) / δ) / (σ ^ 2 * ε ^ 2) ≤ (sCard : ℝ))
    {tol : EuclideanSpace ℝ (Fin p) → ℝ}
    (htol_nn : ∀ y ∈ U, 0 ≤ tol y)
    (htol_pos : ∀ y ∈ U, gradient (finiteSumObj f) y ≠ 0 → 0 < tol y)
    (htol_le : ∀ y ∈ U, tol y ≤ γbar * ‖gradient (finiteSumObj f) y‖) :
    (let F := finiteSumObj f
     let Hstar := hessianMatrix F xStar
     let M := max ‖Hstar‖ ‖Hstar⁻¹‖
     ∃ r₀ > 0, ∃ r₁ > 0, r₀ ≤ r₁ ∧ Metric.ball xStar r₁ ⊆ U ∧
       ∀ {x₀ : EuclideanSpace ℝ (Fin p)}, x₀ ∈ Metric.ball xStar r₀ →
         (1 - δ) ^ T ≤ (Measure.pi (fun _ : Fin T ↦ uniformIndexProductMeasure n sCard)).real
           {ω : Fin T → Fin sCard → Fin n |
             (∀ t : Fin T,
               let xt := reSubNewtonTraj f x₀ tol ω t.1 t.isLt.le
               let xnext := reSubNewtonTraj f x₀ tol ω (t.1 + 1) t.isLt
               let Ht := subsampledHessian f xt (ω t)
               xt ∈ Metric.ball xStar r₁ ∧
                 Ht.PosDef ∧
                 (1 - ε) • hessianMatrix F xt ≤ Ht ∧
                 Ht ≤ (1 + ε) • hessianMatrix F xt ∧
                 (0 < tol xt → refinedInnerIterCount F Ht xt (tol xt) ≤
                   refineStopBound K σ ε (tol xt) ‖gradient F xt‖) ∧
                 ‖inexactResidual F xt (refinedNewtonDir F Ht xt (tol xt))‖ ≤ tol xt ∧
                 xnext = xt - refinedNewtonDir F Ht xt (tol xt)) ∧
             ∀ t : Fin T,
               let xt := reSubNewtonTraj f x₀ tol ω t.1 t.isLt.le
               let xnext := reSubNewtonTraj f x₀ tol ω (t.1 + 1) t.isLt
               starNorm Hstar (xnext - xStar) ≤
                 (γbar + 6 * M * (1 - γbar) / (12 * M + 1)) * starNorm Hstar (xt - xStar)}) :=
  reSubNewton_finiteHorizon_of_step hU hmin hf hσ hσ0 hδ1.le hγbar htol_pos htol_le fun y hy ↦
    reSubNewtonSingleStep_probReal
      (fun i ↦ ((hf i y hy).eventually (by norm_num)).mono fun _ hz ↦
        hz.differentiableAt (by norm_num))
      (fun i ↦ (hf i y hy).hasFDerivAt_gradient.differentiableAt)
      (hK y hy) hK0 (hσ y hy) hσ0 hδ0 hδ1 hε0 hε1 (htol_nn y hy) (htol_pos y hy) hs_card

/-- **Theorem 4, Lipschitz finite-horizon `(1 - δ) ^ T` linear-quadratic guarantee**: under the
hypotheses of `reSubNewton_finiteHorizon_probReal` plus
`HasLipschitzHessianOn (finiteSumObj f) U L`,
the `(1 - δ) ^ T` event additionally yields `HasLinearQuadraticStep` at every step `t < T`. -/
theorem reSubNewton_finiteHorizon_linearQuadratic_probReal {n p sCard T : ℕ}
    [NeZero n] [NeZero p]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {xStar : EuclideanSpace ℝ (Fin p)}
    {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hmin : IsLocalMin (finiteSumObj f) xStar)
    (hf : ∀ i : Fin n, ∀ y ∈ U, ContDiffAt ℝ 2 (f i) y)
    {K σ δ ε γbar L : ℝ}
    (hK : ∀ y ∈ U, HasComponentHessianBound f y K) (hK0 : 0 < K)
    (hσ : ∀ y ∈ U, HasMinHessianEig (finiteSumObj f) y σ) (hσ0 : 0 < σ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hγbar : γbar < 1)
    (hL0 : 0 ≤ L) (hLip : HasLipschitzHessianOn (finiteSumObj f) U L)
    (hs_card : 16 * K ^ 2 * Real.log (2 * (p : ℝ) / δ) / (σ ^ 2 * ε ^ 2) ≤ (sCard : ℝ))
    {tol : EuclideanSpace ℝ (Fin p) → ℝ}
    (htol_nn : ∀ y ∈ U, 0 ≤ tol y)
    (htol_pos : ∀ y ∈ U, gradient (finiteSumObj f) y ≠ 0 → 0 < tol y)
    (htol_le : ∀ y ∈ U, tol y ≤ γbar * ‖gradient (finiteSumObj f) y‖) :
    (let F := finiteSumObj f
     let Hstar := hessianMatrix F xStar
     let M := max ‖Hstar‖ ‖Hstar⁻¹‖
     ∃ r₀ > 0, ∃ r₁ > 0, r₀ ≤ r₁ ∧ Metric.ball xStar r₁ ⊆ U ∧
       ∀ {x₀ : EuclideanSpace ℝ (Fin p)}, x₀ ∈ Metric.ball xStar r₀ →
         (1 - δ) ^ T ≤ (Measure.pi (fun _ : Fin T ↦ uniformIndexProductMeasure n sCard)).real
           {ω : Fin T → Fin sCard → Fin n |
             ∀ t : Fin T,
               let xt := reSubNewtonTraj f x₀ tol ω t.1 t.isLt.le
               let xnext := reSubNewtonTraj f x₀ tol ω (t.1 + 1) t.isLt
               HasLinearQuadraticStep Hstar xt xnext xStar γbar (14 * L * M ^ 2)}) :=
  reSubNewton_finiteHorizon_lq_of_step hU hmin hf hσ hσ0 hδ1.le hγbar hL0 hLip htol_pos htol_le
    fun y hy ↦ reSubNewtonSingleStep_probReal
      (fun i ↦ ((hf i y hy).eventually (by norm_num)).mono fun _ hz ↦
        hz.differentiableAt (by norm_num))
      (fun i ↦ (hf i y hy).hasFDerivAt_gradient.differentiableAt)
      (hK y hy) hK0 (hσ y hy) hσ0 hδ0 hδ1 hε0 hε1 (htol_nn y hy) (htol_pos y hy) hs_card

private lemma isSymm_hessianMatrix_local {p : ℕ} {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {xStar x : EuclideanSpace ℝ (Fin p)} {r : ℝ}
    (hF : ∀ y ∈ Metric.ball xStar r, DifferentiableAt ℝ F y)
    (hg : ∀ y ∈ Metric.ball xStar r, DifferentiableAt ℝ (gradient F) y)
    (hx : x ∈ Metric.ball xStar r) : (hessianMatrix F x).IsSymm :=
  isSymm_hessianMatrix (Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hx) hF) (hg x hx)

private lemma refinedNewton_superlinear_core {p : ℕ} {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin p)} {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hmin : IsLocalMin F xStar)
    (hF : ∀ y ∈ U, DifferentiableAt ℝ F y)
    (hg : ∀ y ∈ U, DifferentiableAt ℝ (gradient F) y)
    (hcont : ContinuousOn (hessianMatrix F) U)
    (hpos : (hessianMatrix F xStar).PosDef)
    {K σ ε γbar : ℝ} (hK : ∀ y ∈ U, ‖hessianMatrix F y‖ ≤ K) (hK0 : 0 < K)
    (hσ : ∀ y ∈ U, HasMinHessianEig F y σ) (hσ0 : 0 < σ)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hγbar : γbar < 1) :
    ∃ δ > 0, ∀ {x : ℕ → EuclideanSpace ℝ (Fin p)} {H : ℕ → Matrix (Fin p) (Fin p) ℝ}
      {tol : ℕ → ℝ} {γ : ℕ → ℝ},
      x 0 ∈ Metric.ball xStar δ → (∀ t, 0 ≤ γ t) → (∀ t, γ t ≤ γbar) →
      Tendsto γ atTop (𝓝 0) →
      (∀ t, x t ∈ U → 0 ≤ tol t ∧ (gradient F (x t) ≠ 0 → 0 < tol t) ∧
        tol t ≤ γ t * ‖gradient F (x t)‖) →
      (∀ t, x t ∈ U → (H t).IsSymm) →
      (∀ t, x t ∈ U →
        (1 - ε) • hessianMatrix F (x t) ≤ H t ∧ H t ≤ (1 + ε) • hessianMatrix F (x t)) →
      (∀ t, x (t + 1) = x t - refinedNewtonDir F (H t) (x t) (tol t)) →
      (∀ t, x t ∈ U → 0 < tol t →
        refinedInnerIterCount F (H t) (x t) (tol t) ≤
          refineStopBound K σ ε (tol t) ‖gradient F (x t)‖) ∧
        ConvergesSuperlinearly (hessianMatrix F xStar) x xStar := by
  by_cases hp : p = 0
  · subst hp
    refine ⟨1, zero_lt_one, fun {x H tol _} _ _ _ _ htol _ _ _ ↦ ⟨fun t htU _ ↦ ?_, ?_⟩⟩
    · rw [refinedInnerIterCount_zero_grad (H t) (Subsingleton.elim _ 0) (htol t htU).1]
      exact Nat.zero_le _
    · have hx_eq : x = fun _ ↦ xStar := funext fun t ↦ Subsingleton.elim (x t) xStar
      exact convergesSuperlinearly_of_step_ratio hpos.isUnit tendsto_const_nhds
        (Eventually.of_forall fun t ↦ by simp [hx_eq, starNorm_def])
  · obtain ⟨r₀, hr₀_pos, r₁, _, _, hr₁_U, _, horbit⟩ :=
      orbit_mem_ball_of_local_res hp hU hmin hF hg hcont hpos hγbar
    obtain ⟨δ, hδ_pos, hsup⟩ :=
      inexactNewton_superlinear_of_continuous hU hmin hF hg hcont hpos hγbar
    refine ⟨min δ r₀, lt_min hδ_pos hr₀_pos,
      fun {x H tol γ} hx0 hγ0 hγ1 hγ_tend htol hH_symm hloew hx_step ↦ ?_⟩
    have hlocal : ∀ t, x t ∈ Metric.ball xStar r₁ →
        ‖inexactResidual F (x t) (refinedNewtonDir F (H t) (x t) (tol t))‖ ≤
          γ t * ‖gradient F (x t)‖ := fun t ht_ball ↦ by
      have htU := hr₁_U ht_ball
      have hAs := isSymm_hessianMatrix_local (fun y hy ↦ hF y (hr₁_U hy))
        (fun y hy ↦ hg y (hr₁_U hy)) ht_ball
      obtain ⟨ht_nn, ht_pos, ht_le⟩ := htol t htU
      exact ((refinedInnerIterCount_le_and_residual_le_guarded hAs (hH_symm t htU) (hK (x t) htU)
        hK0 (hσ (x t) htU) hσ0 hε0 hε1 (hloew t htU).1 (hloew t htU).2 ht_nn ht_pos).2).trans
        ht_le
    obtain ⟨hx_ball, hres_all⟩ := horbit (Metric.ball_subset_ball (min_le_right _ _) hx0)
      hγ0 hγ1 hx_step hlocal
    refine ⟨fun t htU htol_pos ↦ ?_, hsup (Metric.ball_subset_ball (min_le_left _ _) hx0)
      hγ0 hγ1 hγ_tend hx_step hres_all⟩
    have hAs := isSymm_hessianMatrix_local (fun y hy ↦ hF y (hr₁_U hy))
      (fun y hy ↦ hg y (hr₁_U hy)) (hx_ball t)
    exact (refinedInnerIterCount_le_and_residual_le hAs (hH_symm t htU) (hK (x t) htU) hK0
      (hσ (x t) htU) hσ0 hε0 hε1 (hloew t htU).1 (hloew t htU).2 htol_pos).1

private lemma refinedNewton_quadratic_core {p : ℕ} {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin p)} {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hmin : IsLocalMin F xStar)
    (hF : ∀ y ∈ U, DifferentiableAt ℝ F y)
    (hg : ∀ y ∈ U, DifferentiableAt ℝ (gradient F) y)
    (hpos : (hessianMatrix F xStar).PosDef)
    {K σ ε γbar L : ℝ} (hK : ∀ y ∈ U, ‖hessianMatrix F y‖ ≤ K) (hK0 : 0 < K)
    (hσ : ∀ y ∈ U, HasMinHessianEig F y σ) (hσ0 : 0 < σ)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hγbar : γbar < 1)
    (hL0 : 0 ≤ L) (hLip : HasLipschitzHessianOn F U L) :
    ∃ δ > 0, ∀ {x : ℕ → EuclideanSpace ℝ (Fin p)} {H : ℕ → Matrix (Fin p) (Fin p) ℝ}
      {tol : ℕ → ℝ} {C : ℝ},
      x 0 ∈ Metric.ball xStar δ → 0 ≤ C →
      (∀ t, x t ∈ U → 0 ≤ tol t ∧ (gradient F (x t) ≠ 0 → 0 < tol t) ∧
        tol t ≤ C * ‖gradient F (x t)‖ ^ 2 ∧ tol t ≤ γbar * ‖gradient F (x t)‖) →
      (∀ t, x t ∈ U → (H t).IsSymm) →
      (∀ t, x t ∈ U →
        (1 - ε) • hessianMatrix F (x t) ≤ H t ∧ H t ≤ (1 + ε) • hessianMatrix F (x t)) →
      (∀ t, x (t + 1) = x t - refinedNewtonDir F (H t) (x t) (tol t)) →
      (∀ t, x t ∈ U → 0 < tol t →
        refinedInnerIterCount F (H t) (x t) (tol t) ≤
          refineStopBound K σ ε (tol t) ‖gradient F (x t)‖) ∧
        ConvergesQuadratically (hessianMatrix F xStar) x xStar := by
  classical
  by_cases hp : p = 0
  · subst hp
    refine ⟨1, zero_lt_one, fun {x H tol _} _ _ htol _ _ _ ↦ ⟨fun t htU _ ↦ ?_, ?_⟩⟩
    · rw [refinedInnerIterCount_zero_grad (H t) (Subsingleton.elim _ 0) (htol t htU).1]
      exact Nat.zero_le _
    · have hx_eq : x = fun _ ↦ xStar := funext fun t ↦ Subsingleton.elim (x t) xStar
      exact convergesQuadratically_of_step_sq_le (by simp [hx_eq]) (C := 0)
        (Eventually.of_forall fun t ↦ by simp [hx_eq, starNorm_def])
  · have hcont : ContinuousOn (hessianMatrix F) U :=
      continuousOn_hessianMatrix_of_hasLipschitzHessianOn hLip
    let γbar' := max γbar 0
    have hγ'_lt : γbar' < 1 := max_lt hγbar zero_lt_one
    obtain ⟨r₀, hr₀_pos, r₁, _, _, hr₁_U, _, horbit⟩ :=
      orbit_mem_ball_of_local_res hp hU hmin hF hg hcont hpos hγ'_lt
    obtain ⟨δ, hδ_pos, hquad⟩ :=
      inexactNewton_quadratic_of_bigO hU hmin hF hg hpos hγ'_lt hL0 hLip
    refine ⟨min δ r₀, lt_min hδ_pos hr₀_pos,
      fun {x H tol C} hx0 hC0 htol hH_symm hloew hx_step ↦ ?_⟩
    let γ : ℕ → ℝ := fun t ↦
      if x t ∈ U then if gradient F (x t) = 0 then 0 else tol t / ‖gradient F (x t)‖ else 0
    have hγ0 : ∀ t, 0 ≤ γ t := fun t ↦ by
      dsimp only [γ]; split_ifs with htU hg0
      exacts [le_rfl, div_nonneg (htol t htU).1 (norm_nonneg _), le_rfl]
    have hγ1 : ∀ t, γ t ≤ γbar' := fun t ↦ by
      dsimp only [γ]; split_ifs with htU hg0
      · exact le_max_right _ _
      · exact ((div_le_iff₀ (norm_pos_iff.mpr hg0)).mpr (htol t htU).2.2.2).trans (le_max_left _ _)
      · exact le_max_right _ _
    have hlocal : ∀ t, x t ∈ Metric.ball xStar r₁ →
        ‖inexactResidual F (x t) (refinedNewtonDir F (H t) (x t) (tol t))‖ ≤
          γ t * ‖gradient F (x t)‖ := fun t ht_ball ↦ by
      have htU := hr₁_U ht_ball
      have hAs := isSymm_hessianMatrix_local (fun y hy ↦ hF y (hr₁_U hy))
        (fun y hy ↦ hg y (hr₁_U hy)) ht_ball
      obtain ⟨ht_nn, ht_pos, -, ht_le⟩ := htol t htU
      have hres := (refinedInnerIterCount_le_and_residual_le_guarded hAs (hH_symm t htU)
        (hK (x t) htU) hK0 (hσ (x t) htU) hσ0 hε0 hε1 (hloew t htU).1 (hloew t htU).2
        ht_nn ht_pos).2
      refine hres.trans ?_
      dsimp only [γ]; rw [ite_eq_left htU]
      by_cases hg0 : gradient F (x t) = 0
      · rw [ite_eq_left hg0, hg0, norm_zero, mul_zero]; simpa [hg0] using ht_le
      · rw [ite_eq_right hg0, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hg0)]
    obtain ⟨hx_ball, hres_all⟩ := horbit (Metric.ball_subset_ball (min_le_right _ _) hx0)
      hγ0 hγ1 hx_step hlocal
    have hγ_bigO : ∀ t, γ t ≤ C * ‖gradient F (x t)‖ := fun t ↦ by
      have htU := hr₁_U (hx_ball t)
      dsimp only [γ]; rw [ite_eq_left htU]
      by_cases hg0 : gradient F (x t) = 0
      · rw [ite_eq_left hg0, hg0, norm_zero, mul_zero]
      · rw [ite_eq_right hg0]
        refine (div_le_iff₀ (norm_pos_iff.mpr hg0)).mpr ?_
        calc tol t ≤ C * ‖gradient F (x t)‖ ^ 2 := (htol t htU).2.2.1
          _ = C * ‖gradient F (x t)‖ * ‖gradient F (x t)‖ := by ring
    refine ⟨fun t htU htol_pos ↦ ?_, hquad (Metric.ball_subset_ball (min_le_left _ _) hx0)
      hγ0 hγ1 ⟨C, hC0, hγ_bigO⟩ hx_step hres_all⟩
    have hAs := isSymm_hessianMatrix_local (fun y hy ↦ hF y (hr₁_U hy))
      (fun y hy ↦ hg y (hr₁_U hy)) (hx_ball t)
    exact (refinedInnerIterCount_le_and_residual_le hAs (hH_symm t htU) (hK (x t) htU) hK0
      (hσ (x t) htU) hσ0 hε0 hε1 (hloew t htU).1 (hloew t htU).2 htol_pos).1

/-- **Theorem 4, Part 1 (`ReSubNewton`, superlinear convergence)**: if each step uses a symmetric
preconditioner `H t` satisfying `(1 - ε) • ∇² F(x t) ≤ H t ≤ (1 + ε) • ∇² F(x t)` (`0 < ε < 1/2`),
with tolerance `0 ≤ tol t ≤ γ t * ‖∇ F(x t)‖`, `tol t > 0` whenever `∇ F(x t) ≠ 0`, and
`γ t → 0`, then `x` converges superlinearly to `xStar` and the inner loop stops in at most
`refineStopBound` iterations at every step. -/
theorem reSubNewton_superlinear {p : ℕ} {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin p)} {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hmin : IsLocalMin F xStar)
    (hF : ∀ y ∈ U, DifferentiableAt ℝ F y)
    (hg : ∀ y ∈ U, DifferentiableAt ℝ (gradient F) y)
    (hcont : ContinuousOn (hessianMatrix F) U)
    (hpos : (hessianMatrix F xStar).PosDef)
    {K σ ε γbar : ℝ} (hK : ∀ y ∈ U, ‖hessianMatrix F y‖ ≤ K) (hK0 : 0 < K)
    (hσ : ∀ y ∈ U, HasMinHessianEig F y σ) (hσ0 : 0 < σ)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hγbar : γbar < 1) :
    ∃ δ > 0, ∀ {x : ℕ → EuclideanSpace ℝ (Fin p)} {H : ℕ → Matrix (Fin p) (Fin p) ℝ}
      {tol : ℕ → ℝ} {γ : ℕ → ℝ},
      x 0 ∈ Metric.ball xStar δ → (∀ t, 0 ≤ γ t) → (∀ t, γ t ≤ γbar) →
      Tendsto γ atTop (𝓝 0) →
      (∀ t, x t ∈ U → 0 ≤ tol t ∧ (gradient F (x t) ≠ 0 → 0 < tol t) ∧
        tol t ≤ γ t * ‖gradient F (x t)‖) →
      (∀ t, (H t).IsSymm) →
      (∀ t, (1 - ε) • hessianMatrix F (x t) ≤ H t ∧ H t ≤ (1 + ε) • hessianMatrix F (x t)) →
      (∀ t, x (t + 1) = x t - refinedNewtonDir F (H t) (x t) (tol t)) →
      (∀ t, x t ∈ U → 0 < tol t →
        refinedInnerIterCount F (H t) (x t) (tol t) ≤
          refineStopBound K σ ε (tol t) ‖gradient F (x t)‖) ∧
        ConvergesSuperlinearly (hessianMatrix F xStar) x xStar := by
  obtain ⟨δ, hδ, hcore⟩ := refinedNewton_superlinear_core hU hmin hF hg hcont hpos hK hK0 hσ hσ0
    hε0 hε1 hγbar
  exact ⟨δ, hδ, fun hx0 hγ0 hγ1 hγt htol hHs hlo hx ↦
    hcore hx0 hγ0 hγ1 hγt htol (fun t _ ↦ hHs t) (fun t _ ↦ hlo t) hx⟩

/-- **Theorem 4, Part 2 (`ReSubNewton`, quadratic convergence)**: under the hypotheses of
`reSubNewton_superlinear` together with `HasLipschitzHessianOn F U L`, if
`tol t ≤ C * ‖∇ F(x t)‖ ^ 2` and `tol t ≤ γbar * ‖∇ F(x t)‖`, then `x` converges quadratically
to `xStar`. -/
theorem reSubNewton_quadratic {p : ℕ} {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin p)} {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hmin : IsLocalMin F xStar)
    (hF : ∀ y ∈ U, DifferentiableAt ℝ F y)
    (hg : ∀ y ∈ U, DifferentiableAt ℝ (gradient F) y)
    (hpos : (hessianMatrix F xStar).PosDef)
    {K σ ε γbar L : ℝ} (hK : ∀ y ∈ U, ‖hessianMatrix F y‖ ≤ K) (hK0 : 0 < K)
    (hσ : ∀ y ∈ U, HasMinHessianEig F y σ) (hσ0 : 0 < σ)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hγbar : γbar < 1)
    (hL0 : 0 ≤ L) (hLip : HasLipschitzHessianOn F U L) :
    ∃ δ > 0, ∀ {x : ℕ → EuclideanSpace ℝ (Fin p)} {H : ℕ → Matrix (Fin p) (Fin p) ℝ}
      {tol : ℕ → ℝ} {C : ℝ},
      x 0 ∈ Metric.ball xStar δ → 0 ≤ C →
      (∀ t, x t ∈ U → 0 ≤ tol t ∧ (gradient F (x t) ≠ 0 → 0 < tol t) ∧
        tol t ≤ C * ‖gradient F (x t)‖ ^ 2 ∧ tol t ≤ γbar * ‖gradient F (x t)‖) →
      (∀ t, (H t).IsSymm) →
      (∀ t, (1 - ε) • hessianMatrix F (x t) ≤ H t ∧ H t ≤ (1 + ε) • hessianMatrix F (x t)) →
      (∀ t, x (t + 1) = x t - refinedNewtonDir F (H t) (x t) (tol t)) →
      (∀ t, x t ∈ U → 0 < tol t →
        refinedInnerIterCount F (H t) (x t) (tol t) ≤
          refineStopBound K σ ε (tol t) ‖gradient F (x t)‖) ∧
        ConvergesQuadratically (hessianMatrix F xStar) x xStar := by
  obtain ⟨δ, hδ, hcore⟩ := refinedNewton_quadratic_core hU hmin hF hg hpos hK hK0 hσ hσ0
    hε0 hε1 hγbar hL0 hLip
  exact ⟨δ, hδ, fun hx0 hC0 htol hHs hlo hx ↦
    hcore hx0 hC0 htol (fun t _ ↦ hHs t) (fun t _ ↦ hlo t) hx⟩

private lemma subsampledHessian_symm_and_loewner {n p sCard : ℕ} [NeZero p]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {y : EuclideanSpace ℝ (Fin p)}
    {U : Set (EuclideanSpace ℝ (Fin p))} (hy : y ∈ U)
    (hf : ∀ i : Fin n, ∀ z ∈ U, ContDiffAt ℝ 2 (f i) z)
    {σ ε : ℝ} (hσ : HasMinHessianEig (finiteSumObj f) y σ) (hε0 : 0 < ε)
    {ω : Fin sCard → Fin n}
    (hnorm : ‖subsampledHessian f y ω - hessianMatrix (finiteSumObj f) y‖ ≤ ε * σ) :
    (subsampledHessian f y ω).IsSymm ∧
      ((1 - ε) • hessianMatrix (finiteSumObj f) y ≤ subsampledHessian f y ω ∧
        subsampledHessian f y ω ≤ (1 + ε) • hessianMatrix (finiteSumObj f) y) := by
  have hf_d : ∀ i : Fin n, ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ (f i) z := fun i ↦
    ((hf i y hy).eventually (by norm_num)).mono fun _ hz ↦ hz.differentiableAt (by norm_num)
  have hg_d : ∀ i : Fin n, DifferentiableAt ℝ (gradient (f i)) y := fun i ↦
    (hf i y hy).hasFDerivAt_gradient.differentiableAt
  have hAs : ∀ i : Fin n, (hessianMatrix (f i) y).IsSymm := fun i ↦
    isSymm_hessianMatrix (hf_d i) (hg_d i)
  have hH_symm := isSymm_subsampledHessian hAs ω
  have hA_symm : (hessianMatrix (finiteSumObj f) y).IsSymm := by
    rw [hessianMatrix_avg_eq f hf_d hg_d]
    exact (Finset.sum_induction (fun i ↦ hessianMatrix (f i) y) Matrix.IsSymm
      (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.isSymm_zero (fun i _ ↦ hAs i)).smul _
  exact ⟨hH_symm, norm_sub_le_imp_loewner_sandwich hA_symm hH_symm
    (hasMinHessianEig_iff.mp hσ) hε0.le hnorm⟩

/-- **Theorem 4, Part 1 (`ReSubNewton` with `subsampledHessian`, superlinear convergence)**:
specialization of `reSubNewton_superlinear` to explicit `subsampledHessian f (x t) (ω t)`
satisfying `‖subsampledHessian f (x t) (ω t) - ∇² F(x t)‖ ≤ ε * σ`. -/
theorem reSubNewton_superlinear_of_subsampledHessian {n p sCard : ℕ} [NeZero p]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {xStar : EuclideanSpace ℝ (Fin p)}
    {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hmin : IsLocalMin (finiteSumObj f) xStar)
    (hf : ∀ i : Fin n, ∀ y ∈ U, ContDiffAt ℝ 2 (f i) y)
    {K σ ε γbar : ℝ} (hK : ∀ y ∈ U, ‖hessianMatrix (finiteSumObj f) y‖ ≤ K) (hK0 : 0 < K)
    (hσ : ∀ y ∈ U, HasMinHessianEig (finiteSumObj f) y σ) (hσ0 : 0 < σ)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hγbar : γbar < 1) :
    ∃ δ > 0, ∀ {x : ℕ → EuclideanSpace ℝ (Fin p)} {ω : ℕ → Fin sCard → Fin n}
      {tol : ℕ → ℝ} {γ : ℕ → ℝ},
      x 0 ∈ Metric.ball xStar δ → (∀ t, 0 ≤ γ t) → (∀ t, γ t ≤ γbar) →
      Tendsto γ atTop (𝓝 0) →
      (∀ t, x t ∈ U → 0 ≤ tol t ∧ (gradient (finiteSumObj f) (x t) ≠ 0 → 0 < tol t) ∧
        tol t ≤ γ t * ‖gradient (finiteSumObj f) (x t)‖) →
      (∀ t, x t ∈ U →
        ‖subsampledHessian f (x t) (ω t) - hessianMatrix (finiteSumObj f) (x t)‖ ≤ ε * σ) →
      (∀ t, x (t + 1) = x t - refinedNewtonDir (finiteSumObj f)
        (subsampledHessian f (x t) (ω t)) (x t) (tol t)) →
      (∀ t, x t ∈ U → 0 < tol t →
        refinedInnerIterCount (finiteSumObj f) (subsampledHessian f (x t) (ω t)) (x t) (tol t) ≤
          refineStopBound K σ ε (tol t) ‖gradient (finiteSumObj f) (x t)‖) ∧
        ConvergesSuperlinearly (hessianMatrix (finiteSumObj f) xStar) x xStar := by
  have hF_fun : finiteSumObj f = fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y :=
    funext (finiteSumObj_def f)
  have hF_c2 : ∀ y ∈ U, ContDiffAt ℝ 2 (finiteSumObj f) y := fun y hy ↦ by
    rw [hF_fun]; exact contDiffAt_const.mul (ContDiffAt.sum fun i _ ↦ hf i y hy)
  obtain ⟨δ, hδ, hcore⟩ := refinedNewton_superlinear_core hU hmin
    (fun y hy ↦ (hF_c2 y hy).differentiableAt (by norm_num))
    (fun y hy ↦ (hF_c2 y hy).hasFDerivAt_gradient.differentiableAt)
    (fun y hy ↦ (continuousAt_hessianMatrix_of_contDiffAt (hF_c2 y hy)).continuousWithinAt)
    ((hσ xStar (mem_of_mem_nhds hU)).posDef hσ0
      (contDiffAt_isSymm_hessianMatrix (hF_c2 xStar (mem_of_mem_nhds hU))))
    hK hK0 hσ hσ0 hε0 hε1 hγbar
  refine ⟨δ, hδ, fun {x ω tol γ} hx0 hγ0 hγ1 hγt htol hnorm hx ↦
    hcore (H := fun t ↦ subsampledHessian f (x t) (ω t)) hx0 hγ0 hγ1 hγt htol
      (fun t htU ↦ (subsampledHessian_symm_and_loewner htU hf (hσ (x t) htU) hε0
        (hnorm t htU)).1)
      (fun t htU ↦ (subsampledHessian_symm_and_loewner htU hf (hσ (x t) htU) hε0
        (hnorm t htU)).2)
      hx⟩

/-- **Theorem 4, Part 2 (`ReSubNewton` with `subsampledHessian`, quadratic convergence)**:
specialization of `reSubNewton_quadratic` to explicit `subsampledHessian f (x t) (ω t)`
satisfying `‖subsampledHessian f (x t) (ω t) - ∇² F(x t)‖ ≤ ε * σ`. -/
theorem reSubNewton_quadratic_of_subsampledHessian {n p sCard : ℕ} [NeZero p]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {xStar : EuclideanSpace ℝ (Fin p)}
    {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hmin : IsLocalMin (finiteSumObj f) xStar)
    (hf : ∀ i : Fin n, ∀ y ∈ U, ContDiffAt ℝ 2 (f i) y)
    {K σ ε γbar L : ℝ} (hK : ∀ y ∈ U, ‖hessianMatrix (finiteSumObj f) y‖ ≤ K) (hK0 : 0 < K)
    (hσ : ∀ y ∈ U, HasMinHessianEig (finiteSumObj f) y σ) (hσ0 : 0 < σ)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hγbar : γbar < 1)
    (hL0 : 0 ≤ L) (hLip : HasLipschitzHessianOn (finiteSumObj f) U L) :
    ∃ δ > 0, ∀ {x : ℕ → EuclideanSpace ℝ (Fin p)} {ω : ℕ → Fin sCard → Fin n}
      {tol : ℕ → ℝ} {C : ℝ},
      x 0 ∈ Metric.ball xStar δ → 0 ≤ C →
      (∀ t, x t ∈ U → 0 ≤ tol t ∧ (gradient (finiteSumObj f) (x t) ≠ 0 → 0 < tol t) ∧
        tol t ≤ C * ‖gradient (finiteSumObj f) (x t)‖ ^ 2 ∧
        tol t ≤ γbar * ‖gradient (finiteSumObj f) (x t)‖) →
      (∀ t, x t ∈ U →
        ‖subsampledHessian f (x t) (ω t) - hessianMatrix (finiteSumObj f) (x t)‖ ≤ ε * σ) →
      (∀ t, x (t + 1) = x t - refinedNewtonDir (finiteSumObj f)
        (subsampledHessian f (x t) (ω t)) (x t) (tol t)) →
      (∀ t, x t ∈ U → 0 < tol t →
        refinedInnerIterCount (finiteSumObj f) (subsampledHessian f (x t) (ω t)) (x t) (tol t) ≤
          refineStopBound K σ ε (tol t) ‖gradient (finiteSumObj f) (x t)‖) ∧
        ConvergesQuadratically (hessianMatrix (finiteSumObj f) xStar) x xStar := by
  have hF_fun : finiteSumObj f = fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y :=
    funext (finiteSumObj_def f)
  have hF_c2 : ∀ y ∈ U, ContDiffAt ℝ 2 (finiteSumObj f) y := fun y hy ↦ by
    rw [hF_fun]; exact contDiffAt_const.mul (ContDiffAt.sum fun i _ ↦ hf i y hy)
  obtain ⟨δ, hδ, hcore⟩ := refinedNewton_quadratic_core hU hmin
    (fun y hy ↦ (hF_c2 y hy).differentiableAt (by norm_num))
    (fun y hy ↦ (hF_c2 y hy).hasFDerivAt_gradient.differentiableAt)
    ((hσ xStar (mem_of_mem_nhds hU)).posDef hσ0
      (contDiffAt_isSymm_hessianMatrix (hF_c2 xStar (mem_of_mem_nhds hU))))
    hK hK0 hσ hσ0 hε0 hε1 hγbar hL0 hLip
  refine ⟨δ, hδ, fun {x ω tol C} hx0 hC0 htol hnorm hx ↦
    hcore (H := fun t ↦ subsampledHessian f (x t) (ω t)) hx0 hC0 htol
      (fun t htU ↦ (subsampledHessian_symm_and_loewner htU hf (hσ (x t) htU) hε0
        (hnorm t htU)).1)
      (fun t htU ↦ (subsampledHessian_symm_and_loewner htU hf (hσ (x t) htU) hε0
        (hnorm t htU)).2)
      hx⟩

end ReSubNewton

/-! ### 2. Refined Sketch Newton (`ReSkeNewton`, Algorithm 4, Theorem 5) -/

section ReSkeNewton

/-- Sketched Hessian `Bᵀ * Sᵀ * S * B` for `B : Matrix (Fin m) (Fin p) ℝ` and sketching matrix
`S : Matrix (Fin s) (Fin m) ℝ`. -/
def reSkeNewtonHessian {s m p : ℕ} (B : Matrix (Fin m) (Fin p) ℝ)
    (S : Matrix (Fin s) (Fin m) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Bᵀ * Sᵀ * S * B

/-- Definitional unfolding of `reSkeNewtonHessian`. -/
theorem reSkeNewtonHessian_def {s m p : ℕ} (B : Matrix (Fin m) (Fin p) ℝ)
    (S : Matrix (Fin s) (Fin m) ℝ) :
    reSkeNewtonHessian B S = Bᵀ * Sᵀ * S * B := by rfl

/-- `reSkeNewtonHessian B S` is always symmetric. -/
theorem isSymm_reSkeNewtonHessian {s m p : ℕ} (B : Matrix (Fin m) (Fin p) ℝ)
    (S : Matrix (Fin s) (Fin m) ℝ) : (reSkeNewtonHessian B S).IsSymm := by
  have hgram : reSkeNewtonHessian B S = (S * B)ᵀ * (S * B) := by
    rw [reSkeNewtonHessian_def, Matrix.transpose_mul, ← Matrix.mul_assoc]
  rw [hgram]
  exact Matrix.isHermitian_iff_isSymm.mp
    (by simpa using Matrix.isHermitian_conjTranspose_mul_self (S * B))

/-- One step of Refined Sketch Newton (`ReSkeNewton`) at `x` using sketching matrix `S`. -/
def reSkeNewtonStep {s m p : ℕ} (F : EuclideanSpace ℝ (Fin p) → ℝ)
    (B : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin p) ℝ)
    (tol : EuclideanSpace ℝ (Fin p) → ℝ) (x : EuclideanSpace ℝ (Fin p))
    (S : Matrix (Fin s) (Fin m) ℝ) : EuclideanSpace ℝ (Fin p) :=
  x - refinedNewtonDir F (reSkeNewtonHessian (B x) S) x (tol x)

/-- Definitional unfolding of `reSkeNewtonStep`. -/
theorem reSkeNewtonStep_def {s m p : ℕ} (F : EuclideanSpace ℝ (Fin p) → ℝ)
    (B : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin p) ℝ)
    (tol : EuclideanSpace ℝ (Fin p) → ℝ) (x : EuclideanSpace ℝ (Fin p))
    (S : Matrix (Fin s) (Fin m) ℝ) :
    reSkeNewtonStep F B tol x S =
      x - refinedNewtonDir F (reSkeNewtonHessian (B x) S) x (tol x) := by rfl

/-- Adaptive `T`-step trajectory of `ReSkeNewton` driven by sample path `ω : Fin T → Ω`. -/
def reSkeNewtonTraj {s m p T : ℕ} {Ω : Type*} (F : EuclideanSpace ℝ (Fin p) → ℝ)
    (B : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin p) ℝ)
    (S : EuclideanSpace ℝ (Fin p) → Ω → Matrix (Fin s) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin p)) (tol : EuclideanSpace ℝ (Fin p) → ℝ)
    (ω : Fin T → Ω) : ∀ t : ℕ, t ≤ T → EuclideanSpace ℝ (Fin p) :=
  adaptiveIterTraj (fun y a ↦ refinedNewtonDir F (reSkeNewtonHessian (B y) (S y a)) y (tol y))
    x₀ ω

/-- Base iterate `reSkeNewtonTraj ... 0 h0 = x₀`. -/
@[simp, grind =]
theorem reSkeNewtonTraj_zero {s m p T : ℕ} {Ω : Type*} (F : EuclideanSpace ℝ (Fin p) → ℝ)
    (B : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin p) ℝ)
    (S : EuclideanSpace ℝ (Fin p) → Ω → Matrix (Fin s) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin p)) (tol : EuclideanSpace ℝ (Fin p) → ℝ)
    (ω : Fin T → Ω) (h0 : 0 ≤ T) :
    reSkeNewtonTraj F B S x₀ tol ω 0 h0 = x₀ := adaptiveIterTraj_zero _ x₀ ω h0

/-- Single-step spectral and inner-loop guarantee for `ReSkeNewton` (Theorem 5, inner-loop bound):
if `∇² F(x) = Bᵀ * B` and `S` is an `ε`-subspace embedding for `B` (`0 < ε < 1/2`), then
`(reSkeNewtonHessian B S).PosDef`, `(1 - ε) • ∇² F(x) ≤ reSkeNewtonHessian B S ≤ (1 + ε) • ∇² F(x)`,
and the inner refinement loop terminates in at most `refineStopBound K σ ε tol ‖∇ F(x)‖` steps. -/
theorem reSkeNewton_innerLoop_le {s m p : ℕ} {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {x : EuclideanSpace ℝ (Fin p)} {B : Matrix (Fin m) (Fin p) ℝ}
    {S : Matrix (Fin s) (Fin m) ℝ} {K σ ε tol : ℝ}
    (hhess : hessianMatrix F x = Bᵀ * B)
    (hK : ‖hessianMatrix F x‖ ≤ K) (hK0 : 0 < K)
    (hσ : HasMinHessianEig F x σ) (hσ0 : 0 < σ)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hS : IsSubspaceEmbedding S B ε)
    (htol_nn : 0 ≤ tol) (htol_pos : gradient F x ≠ 0 → 0 < tol) :
    (reSkeNewtonHessian B S).PosDef ∧
      (1 - ε) • hessianMatrix F x ≤ reSkeNewtonHessian B S ∧
      reSkeNewtonHessian B S ≤ (1 + ε) • hessianMatrix F x ∧
      (0 < tol → refinedInnerIterCount F (reSkeNewtonHessian B S) x tol ≤
        refineStopBound K σ ε tol ‖gradient F x‖) ∧
      ‖inexactResidual F x (refinedNewtonDir F (reSkeNewtonHessian B S) x tol)‖ ≤ tol := by
  have hA_symm : (hessianMatrix F x).IsSymm := by
    rw [hhess]
    exact Matrix.isHermitian_iff_isSymm.mp
      (by simpa using Matrix.isHermitian_conjTranspose_mul_self B)
  have hH_symm : (reSkeNewtonHessian B S).IsSymm := isSymm_reSkeNewtonHessian B S
  obtain ⟨hlo, hhi⟩ := (isSubspaceEmbedding_iff_loewner S B ε).mp hS
  rw [← hhess] at hlo hhi
  rw [← reSkeNewtonHessian_def] at hlo hhi
  have hH_pd : (reSkeNewtonHessian B S).PosDef := by
    by_cases hp : p = 0
    · subst hp
      refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hH_symm) ?_
      intro v hv; exact absurd (Subsingleton.elim v 0) hv
    · have : NeZero p := ⟨hp⟩
      exact (refineSeq_contract_rev (hσ.posDef hσ0 hA_symm) hH_symm hε0 hε1 hlo hhi
        (gradient F x) 0 0).1
  obtain ⟨hcnt, hres⟩ := refinedInnerIterCount_le_and_residual_le_guarded hA_symm hH_symm
    hK hK0 hσ hσ0 hε0 hε1 hlo hhi htol_nn htol_pos
  exact ⟨hH_pd, hlo, hhi, hcnt, hres⟩

private lemma measurable_reSkeNewton_prefix_and_goodDraw {s m p : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (F : EuclideanSpace ℝ (Fin p) → ℝ)
    {B : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin p) ℝ}
    {S : EuclideanSpace ℝ (Fin p) → Ω → Matrix (Fin s) (Fin m) ℝ}
    {tol : EuclideanSpace ℝ (Fin p) → ℝ}
    (hB : Measurable B) (hS : Measurable (Function.uncurry S)) (htol : Measurable tol)
    (xStar : EuclideanSpace ℝ (Fin p)) (ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin p))
    (r₁ R : ℝ) (t : ℕ) :
    let stepDir : EuclideanSpace ℝ (Fin p) → Ω → EuclideanSpace ℝ (Fin p) :=
      fun y a ↦ refinedNewtonDir F (reSkeNewtonHessian (B y) (S y a)) y (tol y)
    MeasurableSet {q : (Fin t → Ω) × Ω |
      let xt := adaptiveIterPrefix stepDir x₀ t q.1
      xt ∈ Metric.ball xStar r₁ ∧ starNorm (hessianMatrix F xStar) (xt - xStar) < R ∧
        IsSubspaceEmbedding (S xt q.2) (B xt) ε} := by
  intro stepDir
  have hstep_meas : Measurable (Function.uncurry stepDir) := by
    have hH : Measurable fun z : EuclideanSpace ℝ (Fin p) × Ω ↦
        reSkeNewtonHessian (B z.1) (S z.1 z.2) := by
      simp_rw [reSkeNewtonHessian_def]
      have hB1 : Measurable fun z : EuclideanSpace ℝ (Fin p) × Ω ↦ B z.1 := hB.comp measurable_fst
      have hS1 : Measurable fun z : EuclideanSpace ℝ (Fin p) × Ω ↦ S z.1 z.2 := hS
      have hBt : Measurable fun z : EuclideanSpace ℝ (Fin p) × Ω ↦ (B z.1)ᵀ :=
        Measurable.of_eval_matrix _ fun i j ↦ hB1.eval_matrix
      have hSt : Measurable fun z : EuclideanSpace ℝ (Fin p) × Ω ↦ (S z.1 z.2)ᵀ :=
        Measurable.of_eval_matrix _ fun i j ↦ hS1.eval_matrix
      have h1 : Measurable fun z : EuclideanSpace ℝ (Fin p) × Ω ↦ (B z.1)ᵀ * (S z.1 z.2)ᵀ :=
        TauCeti.measurable_matrix_mul.comp (hBt.prodMk hSt)
      have h2 : Measurable fun z : EuclideanSpace ℝ (Fin p) × Ω ↦
          (B z.1)ᵀ * (S z.1 z.2)ᵀ * S z.1 z.2 :=
        TauCeti.measurable_matrix_mul.comp (h1.prodMk hS1)
      exact TauCeti.measurable_matrix_mul.comp (h2.prodMk hB1)
    exact measurable_refinedNewtonDir F measurable_fst hH (htol.comp measurable_fst)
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

/-- **Theorem 5 (`ReSkeNewton`, finite-horizon `(1 - δ) ^ T` guarantee)**: when at every `y ∈ U`
the random sketch `S y ·` is an `ε`-subspace embedding for `B y` with probability at least `1 - δ`
(`0 < ε < 1/2`), all `T` iterates of `ReSkeNewton` stay in `U`, terminate the inner loop in at
most `refineStopBound` steps, and satisfy the Theorem 3 linear contraction bound with probability
at least `(1 - δ) ^ T`. -/
theorem reSkeNewton_finiteHorizon_probReal {s m p T : ℕ} [NeZero p] {Ω : Type*}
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
    {K σ δ ε γbar : ℝ} (hK : ∀ y ∈ U, ‖hessianMatrix F y‖ ≤ K) (hK0 : 0 < K)
    (hσ : ∀ y ∈ U, HasMinHessianEig F y σ) (hσ0 : 0 < σ)
    (hδ1 : δ ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hγbar : γbar < 1)
    (hS_prob : ∀ y ∈ U, 1 - δ ≤ μ.real {a | IsSubspaceEmbedding (S y a) (B y) ε})
    {tol : EuclideanSpace ℝ (Fin p) → ℝ}
    (htol_nn : ∀ y ∈ U, 0 ≤ tol y)
    (htol_pos : ∀ y ∈ U, gradient F y ≠ 0 → 0 < tol y)
    (htol_le : ∀ y ∈ U, tol y ≤ γbar * ‖gradient F y‖)
    (hB_meas : Measurable B) (hS_meas : Measurable (Function.uncurry S))
    (htol_meas : Measurable tol) :
    (let Hstar := hessianMatrix F xStar
     let M := max ‖Hstar‖ ‖Hstar⁻¹‖
     ∃ r₀ > 0, ∃ r₁ > 0, r₀ ≤ r₁ ∧ Metric.ball xStar r₁ ⊆ U ∧
       ∀ {x₀ : EuclideanSpace ℝ (Fin p)}, x₀ ∈ Metric.ball xStar r₀ →
         (1 - δ) ^ T ≤ (Measure.pi (fun _ : Fin T ↦ μ)).real
           {ω : Fin T → Ω |
             (∀ t : Fin T,
               let xt := reSkeNewtonTraj F B S x₀ tol ω t.1 t.isLt.le
               let xnext := reSkeNewtonTraj F B S x₀ tol ω (t.1 + 1) t.isLt
               let Ht := reSkeNewtonHessian (B xt) (S xt (ω t))
               xt ∈ Metric.ball xStar r₁ ∧
                 IsSubspaceEmbedding (S xt (ω t)) (B xt) ε ∧
                 Ht.PosDef ∧
                 (1 - ε) • hessianMatrix F xt ≤ Ht ∧
                 Ht ≤ (1 + ε) • hessianMatrix F xt ∧
                 (0 < tol xt → refinedInnerIterCount F Ht xt (tol xt) ≤
                   refineStopBound K σ ε (tol xt) ‖gradient F xt‖) ∧
                 ‖inexactResidual F xt (refinedNewtonDir F Ht xt (tol xt))‖ ≤ tol xt ∧
                 xnext = xt - refinedNewtonDir F Ht xt (tol xt)) ∧
             ∀ t : Fin T,
               let xt := reSkeNewtonTraj F B S x₀ tol ω t.1 t.isLt.le
               let xnext := reSkeNewtonTraj F B S x₀ tol ω (t.1 + 1) t.isLt
               starNorm Hstar (xnext - xStar) ≤
                 (γbar + 6 * M * (1 - γbar) / (12 * M + 1)) * starNorm Hstar (xt - xStar)}) := by
  have hγ0 : 0 < γbar := pos_gammaBar_of_tol hU hmin hF hg hcont hpos htol_pos htol_le
  let stepDir : EuclideanSpace ℝ (Fin p) → Ω → EuclideanSpace ℝ (Fin p) :=
    fun y a ↦ refinedNewtonDir F (reSkeNewtonHessian (B y) (S y a)) y (tol y)
  have hprob := probReal_adaptiveOrbit_finiteHorizon (T := T) (NeZero.ne p) μ hU hmin hF hg
    hcont hpos stepDir (fun y a ↦ IsSubspaceEmbedding (S y a) (B y) ε) hδ1 hγ0.le hγbar
    hS_prob
    (fun y hy a ha ↦ (reSkeNewton_innerLoop_le (hhess y hy) (hK y hy) hK0 (hσ y hy) hσ0 hε0 hε1
      ha (htol_nn y hy) (htol_pos y hy)).2.2.2.2.trans (htol_le y hy))
    (measurable_reSkeNewton_prefix_and_goodDraw F hB_meas hS_meas htol_meas xStar ε)
  obtain ⟨r₀, hr₀_pos, r₁, hr₁_pos, hr₀_le, hr₁_U, hmain⟩ := hprob
  refine ⟨r₀, hr₀_pos, r₁, hr₁_pos, hr₀_le, hr₁_U, fun hx₀ ↦
    (hmain hx₀).trans (measureReal_mono fun ω hω ↦ ⟨fun t ↦ ?_, fun t ↦ (hω t).2.2.2⟩)⟩
  obtain ⟨hb, hemb, hstep, _⟩ := hω t
  obtain ⟨hpd, hlo, hhi, hcnt, hres⟩ := reSkeNewton_innerLoop_le (hhess _ (hr₁_U hb))
    (hK _ (hr₁_U hb)) hK0 (hσ _ (hr₁_U hb)) hσ0 hε0 hε1 hemb
    (htol_nn _ (hr₁_U hb)) (htol_pos _ (hr₁_U hb))
  exact ⟨hb, hemb, hpd, hlo, hhi, hcnt, hres, hstep⟩

/-- **Theorem 5, Lipschitz finite-horizon `(1 - δ) ^ T` linear-quadratic guarantee**: under the
hypotheses of `reSkeNewton_finiteHorizon_probReal` plus `HasLipschitzHessianOn F U L`, the
`(1 - δ) ^ T` event additionally yields `HasLinearQuadraticStep` at every step `t < T`. -/
theorem reSkeNewton_finiteHorizon_linearQuadratic_probReal {s m p T : ℕ} [NeZero p] {Ω : Type*}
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
    {K σ δ ε γbar L : ℝ} (hK : ∀ y ∈ U, ‖hessianMatrix F y‖ ≤ K) (hK0 : 0 < K)
    (hσ : ∀ y ∈ U, HasMinHessianEig F y σ) (hσ0 : 0 < σ)
    (hδ1 : δ ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hγbar : γbar < 1)
    (hL0 : 0 ≤ L) (hLip : HasLipschitzHessianOn F U L)
    (hS_prob : ∀ y ∈ U, 1 - δ ≤ μ.real {a | IsSubspaceEmbedding (S y a) (B y) ε})
    {tol : EuclideanSpace ℝ (Fin p) → ℝ}
    (htol_nn : ∀ y ∈ U, 0 ≤ tol y)
    (htol_pos : ∀ y ∈ U, gradient F y ≠ 0 → 0 < tol y)
    (htol_le : ∀ y ∈ U, tol y ≤ γbar * ‖gradient F y‖)
    (hB_meas : Measurable B) (hS_meas : Measurable (Function.uncurry S))
    (htol_meas : Measurable tol) :
    (let Hstar := hessianMatrix F xStar
     let M := max ‖Hstar‖ ‖Hstar⁻¹‖
     ∃ r₀ > 0, ∃ r₁ > 0, r₀ ≤ r₁ ∧ Metric.ball xStar r₁ ⊆ U ∧
       ∀ {x₀ : EuclideanSpace ℝ (Fin p)}, x₀ ∈ Metric.ball xStar r₀ →
         (1 - δ) ^ T ≤ (Measure.pi (fun _ : Fin T ↦ μ)).real
           {ω : Fin T → Ω |
             ∀ t : Fin T,
               let xt := reSkeNewtonTraj F B S x₀ tol ω t.1 t.isLt.le
               let xnext := reSkeNewtonTraj F B S x₀ tol ω (t.1 + 1) t.isLt
               HasLinearQuadraticStep Hstar xt xnext xStar γbar (14 * L * M ^ 2)}) := by
  have hcont := continuousOn_hessianMatrix_of_hasLipschitzHessianOn hLip
  have hγ0 : 0 < γbar := pos_gammaBar_of_tol hU hmin hF hg hcont hpos htol_pos htol_le
  let stepDir : EuclideanSpace ℝ (Fin p) → Ω → EuclideanSpace ℝ (Fin p) :=
    fun y a ↦ refinedNewtonDir F (reSkeNewtonHessian (B y) (S y a)) y (tol y)
  have hprob := probReal_adaptiveOrbit_linearQuadratic (T := T) (NeZero.ne p) μ hU hmin hF hg hpos
    stepDir (fun y a ↦ IsSubspaceEmbedding (S y a) (B y) ε) hδ1 hγ0.le hγbar hL0 hLip hS_prob
    (fun y hy a ha ↦ (reSkeNewton_innerLoop_le (hhess y hy) (hK y hy) hK0 (hσ y hy) hσ0 hε0 hε1
      ha (htol_nn y hy) (htol_pos y hy)).2.2.2.2.trans (htol_le y hy))
    (measurable_reSkeNewton_prefix_and_goodDraw F hB_meas hS_meas htol_meas xStar ε)
  obtain ⟨r₀, hr₀_pos, r₁, hr₁_pos, hr₀_le, hr₁_U, hmain⟩ := hprob
  exact ⟨r₀, hr₀_pos, r₁, hr₁_pos, hr₀_le, hr₁_U, fun hx₀ ↦
    (hmain hx₀).trans (measureReal_mono fun ω hω t ↦ (hω t).2.2)⟩

/-- **Theorem 5, Part 1 (`ReSkeNewton`, superlinear convergence)**: if
`∇² F(x t) = (B (x t))ᵀ * B (x t)` and `S t` is an `ε`-subspace embedding for `B (x t)`
(`0 < ε < 1/2`), with `0 ≤ tol t ≤ γ t * ‖∇ F(x t)‖` and `γ t → 0`, then the inner loop terminates
in at most `refineStopBound` iterations and `x` converges superlinearly to `xStar`. -/
theorem reSkeNewton_superlinear {s m p : ℕ} {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin p)} {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hmin : IsLocalMin F xStar)
    (hF : ∀ y ∈ U, DifferentiableAt ℝ F y)
    (hg : ∀ y ∈ U, DifferentiableAt ℝ (gradient F) y)
    (hcont : ContinuousOn (hessianMatrix F) U)
    (hpos : (hessianMatrix F xStar).PosDef)
    {B : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin p) ℝ}
    (hhess : ∀ y ∈ U, hessianMatrix F y = (B y)ᵀ * B y)
    {K σ ε γbar : ℝ} (hK : ∀ y ∈ U, ‖hessianMatrix F y‖ ≤ K) (hK0 : 0 < K)
    (hσ : ∀ y ∈ U, HasMinHessianEig F y σ) (hσ0 : 0 < σ)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hγbar : γbar < 1) :
    ∃ δ > 0, ∀ {x : ℕ → EuclideanSpace ℝ (Fin p)} {S : ℕ → Matrix (Fin s) (Fin m) ℝ}
      {tol : ℕ → ℝ} {γ : ℕ → ℝ},
      x 0 ∈ Metric.ball xStar δ → (∀ t, 0 ≤ γ t) → (∀ t, γ t ≤ γbar) →
      Tendsto γ atTop (𝓝 0) →
      (∀ t, x t ∈ U → 0 ≤ tol t ∧ (gradient F (x t) ≠ 0 → 0 < tol t) ∧
        tol t ≤ γ t * ‖gradient F (x t)‖) →
      (∀ t, x t ∈ U → IsSubspaceEmbedding (S t) (B (x t)) ε) →
      (∀ t, x (t + 1) =
        x t - refinedNewtonDir F (reSkeNewtonHessian (B (x t)) (S t)) (x t) (tol t)) →
      (∀ t, x t ∈ U → 0 < tol t →
        refinedInnerIterCount F (reSkeNewtonHessian (B (x t)) (S t)) (x t) (tol t) ≤
          refineStopBound K σ ε (tol t) ‖gradient F (x t)‖) ∧
        ConvergesSuperlinearly (hessianMatrix F xStar) x xStar := by
  obtain ⟨δ, hδ, hcore⟩ := refinedNewton_superlinear_core hU hmin hF hg hcont hpos hK hK0 hσ hσ0
    hε0 hε1 hγbar
  refine ⟨δ, hδ, fun {x S tol γ} hx0 hγ0 hγ1 hγt htol hS hx ↦
    hcore (H := fun t ↦ reSkeNewtonHessian (B (x t)) (S t)) hx0 hγ0 hγ1 hγt htol
      (fun t _ ↦ isSymm_reSkeNewtonHessian _ _) (fun t htU ↦ ?_) hx⟩
  have hloew := (isSubspaceEmbedding_iff_loewner (S t) (B (x t)) ε).mp (hS t htU)
  rwa [← hhess (x t) htU, ← reSkeNewtonHessian_def] at hloew

/-- **Theorem 5, Part 2 (`ReSkeNewton`, quadratic convergence)**: under the hypotheses of
`reSkeNewton_superlinear` together with `HasLipschitzHessianOn F U L`, if
`tol t ≤ C * ‖∇ F(x t)‖ ^ 2` and `tol t ≤ γbar * ‖∇ F(x t)‖`, then `x` converges quadratically
to `xStar`. -/
theorem reSkeNewton_quadratic {s m p : ℕ} {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin p)} {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hmin : IsLocalMin F xStar)
    (hF : ∀ y ∈ U, DifferentiableAt ℝ F y)
    (hg : ∀ y ∈ U, DifferentiableAt ℝ (gradient F) y)
    (hpos : (hessianMatrix F xStar).PosDef)
    {B : EuclideanSpace ℝ (Fin p) → Matrix (Fin m) (Fin p) ℝ}
    (hhess : ∀ y ∈ U, hessianMatrix F y = (B y)ᵀ * B y)
    {K σ ε γbar L : ℝ} (hK : ∀ y ∈ U, ‖hessianMatrix F y‖ ≤ K) (hK0 : 0 < K)
    (hσ : ∀ y ∈ U, HasMinHessianEig F y σ) (hσ0 : 0 < σ)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hγbar : γbar < 1)
    (hL0 : 0 ≤ L) (hLip : HasLipschitzHessianOn F U L) :
    ∃ δ > 0, ∀ {x : ℕ → EuclideanSpace ℝ (Fin p)} {S : ℕ → Matrix (Fin s) (Fin m) ℝ}
      {tol : ℕ → ℝ} {C : ℝ},
      x 0 ∈ Metric.ball xStar δ → 0 ≤ C →
      (∀ t, x t ∈ U → 0 ≤ tol t ∧ (gradient F (x t) ≠ 0 → 0 < tol t) ∧
        tol t ≤ C * ‖gradient F (x t)‖ ^ 2 ∧ tol t ≤ γbar * ‖gradient F (x t)‖) →
      (∀ t, x t ∈ U → IsSubspaceEmbedding (S t) (B (x t)) ε) →
      (∀ t, x (t + 1) =
        x t - refinedNewtonDir F (reSkeNewtonHessian (B (x t)) (S t)) (x t) (tol t)) →
      (∀ t, x t ∈ U → 0 < tol t →
        refinedInnerIterCount F (reSkeNewtonHessian (B (x t)) (S t)) (x t) (tol t) ≤
          refineStopBound K σ ε (tol t) ‖gradient F (x t)‖) ∧
        ConvergesQuadratically (hessianMatrix F xStar) x xStar := by
  obtain ⟨δ, hδ, hcore⟩ := refinedNewton_quadratic_core hU hmin hF hg hpos hK hK0 hσ hσ0
    hε0 hε1 hγbar hL0 hLip
  refine ⟨δ, hδ, fun {x S tol C} hx0 hC0 htol hS hx ↦
    hcore (H := fun t ↦ reSkeNewtonHessian (B (x t)) (S t)) hx0 hC0 htol
      (fun t _ ↦ isSymm_reSkeNewtonHessian _ _) (fun t htU ↦ ?_) hx⟩
  have hloew := (isSubspaceEmbedding_iff_loewner (S t) (B (x t)) ε).mp (hS t htU)
  rwa [← hhess (x t) htU, ← reSkeNewtonHessian_def] at hloew

end ReSkeNewton

/-! ### 3. Uniform-Coherence Subsampled Gram Newton (Corollary 6) -/

section UniformCoherenceReSubNewton

/-- Per-step `1 - δ` probability guarantee for `ReSubNewton` under uniform-coherence Gram
sampling (Corollary 6): sample size `|S| ≥ 3 * μ(B) * p * log(2p/δ) / ε²` is
independent of the Hessian condition number `K / σ`. -/
theorem corRandSamp_singleStep_probReal {n p sCard : ℕ} [NeZero n] [NeZero p]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {x : EuclideanSpace ℝ (Fin p)}
    {B : Matrix (Fin n) (Fin p) ℝ} {K σ δ ε tol : ℝ}
    (hhess : hessianMatrix (finiteSumObj f) x = (n : ℝ)⁻¹ • (Bᵀ * B))
    (hrows : ∀ i : Fin n, hessianMatrix (f i) x = Matrix.vecMulVec (B i) (B i))
    (hK : ‖hessianMatrix (finiteSumObj f) x‖ ≤ K) (hK0 : 0 < K)
    (hσ : HasMinHessianEig (finiteSumObj f) x σ) (hσ0 : 0 < σ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (htol_nn : 0 ≤ tol) (htol_pos : gradient (finiteSumObj f) x ≠ 0 → 0 < tol)
    (hs_card : 3 * matrixCoherence B * (p : ℝ) * Real.log (2 * (p : ℝ) / δ) / ε ^ 2 ≤
      (sCard : ℝ)) :
    1 - δ ≤ (uniformIndexProductMeasure n sCard).real
      {ω | (subsampledHessian f x ω).PosDef ∧
        (1 - ε) • hessianMatrix (finiteSumObj f) x ≤ subsampledHessian f x ω ∧
        subsampledHessian f x ω ≤ (1 + ε) • hessianMatrix (finiteSumObj f) x ∧
        (0 < tol → refinedInnerIterCount (finiteSumObj f) (subsampledHessian f x ω) x tol ≤
          refineStopBound K σ ε tol ‖gradient (finiteSumObj f) x‖) ∧
        ‖inexactResidual (finiteSumObj f) x
          (refinedNewtonDir (finiteSumObj f) (subsampledHessian f x ω) x tol)‖ ≤ tol} := by
  have hgram := probReal_uniform_subsampledGram_loewner hhess hσ hσ0 hε0 (hε1.trans (by norm_num))
    hδ0 hδ1 hs_card
  refine hgram.trans (measureReal_mono fun ω hω ↦ ?_)
  have hsub_eq : subsampledHessian f x ω =
      (sCard : ℝ)⁻¹ • ∑ j : Fin sCard, Matrix.vecMulVec (B (ω j)) (B (ω j)) := by
    simp only [subsampledHessian_def, hrows]
  rw [Set.mem_ofPred_eq] at hω ⊢
  rw [← hsub_eq] at hω
  have hA_symm : (hessianMatrix (finiteSumObj f) x).IsSymm := by
    rw [hhess]
    exact (Matrix.isHermitian_iff_isSymm.mp (by
      simpa using Matrix.isHermitian_conjTranspose_mul_self B)).smul _
  have hH_symm : (subsampledHessian f x ω).IsSymm := by
    rw [hsub_eq]
    refine (Finset.sum_induction (fun j ↦ Matrix.vecMulVec (B (ω j)) (B (ω j)))
      Matrix.IsSymm (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.isSymm_zero fun j _ ↦ ?_).smul _
    ext a b; simp [Matrix.vecMulVec_apply, mul_comm]
  have hH_pd : (subsampledHessian f x ω).PosDef :=
    (refineSeq_contract_rev (hσ.posDef hσ0 hA_symm) hH_symm hε0 hε1 hω.1 hω.2
      (gradient (finiteSumObj f) x) 0 0).1
  obtain ⟨hk_le, hk_res⟩ := refinedInnerIterCount_le_and_residual_le_guarded hA_symm hH_symm
    hK hK0 hσ hσ0 hε0 hε1 hω.1 hω.2 htol_nn htol_pos
  exact ⟨hH_pd, hω.1, hω.2, hk_le, hk_res⟩

/-- **Corollary 6 (`ReSubNewton`, finite-horizon `(1 - δ) ^ T` under uniform coherence)**:
with sample size `sCard ≥ 3 * matrixCoherence (B y) * p * log (2p/δ) / ε²`, all `T` iterates
stay in `U`, terminate their inner loop in at most `refineStopBound`, and satisfy the Theorem 3
linear contraction bound with probability at least `(1 - δ) ^ T`. -/
theorem corRandSamp_finiteHorizon_probReal {n p sCard T : ℕ} [NeZero n] [NeZero p]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {xStar : EuclideanSpace ℝ (Fin p)}
    {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hmin : IsLocalMin (finiteSumObj f) xStar)
    (hf : ∀ i : Fin n, ∀ y ∈ U, ContDiffAt ℝ 2 (f i) y)
    {B : EuclideanSpace ℝ (Fin p) → Matrix (Fin n) (Fin p) ℝ}
    (hhess : ∀ y ∈ U, hessianMatrix (finiteSumObj f) y = (n : ℝ)⁻¹ • ((B y)ᵀ * B y))
    (hrows : ∀ y ∈ U, ∀ i : Fin n, hessianMatrix (f i) y = Matrix.vecMulVec (B y i) (B y i))
    {K σ δ ε γbar : ℝ}
    (hK : ∀ y ∈ U, ‖hessianMatrix (finiteSumObj f) y‖ ≤ K) (hK0 : 0 < K)
    (hσ : ∀ y ∈ U, HasMinHessianEig (finiteSumObj f) y σ) (hσ0 : 0 < σ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hγbar : γbar < 1)
    (hs_card : ∀ y ∈ U,
      3 * matrixCoherence (B y) * (p : ℝ) * Real.log (2 * (p : ℝ) / δ) / ε ^ 2 ≤ (sCard : ℝ))
    {tol : EuclideanSpace ℝ (Fin p) → ℝ}
    (htol_nn : ∀ y ∈ U, 0 ≤ tol y)
    (htol_pos : ∀ y ∈ U, gradient (finiteSumObj f) y ≠ 0 → 0 < tol y)
    (htol_le : ∀ y ∈ U, tol y ≤ γbar * ‖gradient (finiteSumObj f) y‖) :
    (let F := finiteSumObj f
     let Hstar := hessianMatrix F xStar
     let M := max ‖Hstar‖ ‖Hstar⁻¹‖
     ∃ r₀ > 0, ∃ r₁ > 0, r₀ ≤ r₁ ∧ Metric.ball xStar r₁ ⊆ U ∧
       ∀ {x₀ : EuclideanSpace ℝ (Fin p)}, x₀ ∈ Metric.ball xStar r₀ →
         (1 - δ) ^ T ≤ (Measure.pi (fun _ : Fin T ↦ uniformIndexProductMeasure n sCard)).real
           {ω : Fin T → Fin sCard → Fin n |
             (∀ t : Fin T,
               let xt := reSubNewtonTraj f x₀ tol ω t.1 t.isLt.le
               let xnext := reSubNewtonTraj f x₀ tol ω (t.1 + 1) t.isLt
               let Ht := subsampledHessian f xt (ω t)
               xt ∈ Metric.ball xStar r₁ ∧
                 Ht.PosDef ∧
                 (1 - ε) • hessianMatrix F xt ≤ Ht ∧
                 Ht ≤ (1 + ε) • hessianMatrix F xt ∧
                 (0 < tol xt → refinedInnerIterCount F Ht xt (tol xt) ≤
                   refineStopBound K σ ε (tol xt) ‖gradient F xt‖) ∧
                 ‖inexactResidual F xt (refinedNewtonDir F Ht xt (tol xt))‖ ≤ tol xt ∧
                 xnext = xt - refinedNewtonDir F Ht xt (tol xt)) ∧
             ∀ t : Fin T,
               let xt := reSubNewtonTraj f x₀ tol ω t.1 t.isLt.le
               let xnext := reSubNewtonTraj f x₀ tol ω (t.1 + 1) t.isLt
               starNorm Hstar (xnext - xStar) ≤
                 (γbar + 6 * M * (1 - γbar) / (12 * M + 1)) * starNorm Hstar (xt - xStar)}) :=
  reSubNewton_finiteHorizon_of_step hU hmin hf hσ hσ0 hδ1.le hγbar htol_pos htol_le fun y hy ↦
    corRandSamp_singleStep_probReal (hhess y hy) (hrows y hy) (hK y hy) hK0
      (hσ y hy) hσ0 hδ0 hδ1 hε0 hε1 (htol_nn y hy) (htol_pos y hy) (hs_card y hy)

/-- **Corollary 6, Lipschitz finite-horizon `(1 - δ) ^ T` linear-quadratic guarantee**: under
the hypotheses of `corRandSamp_finiteHorizon_probReal` plus `HasLipschitzHessianOn`, the
`(1 - δ) ^ T` event yields `HasLinearQuadraticStep` at every step `t < T`. -/
theorem corRandSamp_finiteHorizon_linearQuadratic_probReal {n p sCard T : ℕ} [NeZero n] [NeZero p]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {xStar : EuclideanSpace ℝ (Fin p)}
    {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hmin : IsLocalMin (finiteSumObj f) xStar)
    (hf : ∀ i : Fin n, ∀ y ∈ U, ContDiffAt ℝ 2 (f i) y)
    {B : EuclideanSpace ℝ (Fin p) → Matrix (Fin n) (Fin p) ℝ}
    (hhess : ∀ y ∈ U, hessianMatrix (finiteSumObj f) y = (n : ℝ)⁻¹ • ((B y)ᵀ * B y))
    (hrows : ∀ y ∈ U, ∀ i : Fin n, hessianMatrix (f i) y = Matrix.vecMulVec (B y i) (B y i))
    {K σ δ ε γbar L : ℝ}
    (hK : ∀ y ∈ U, ‖hessianMatrix (finiteSumObj f) y‖ ≤ K) (hK0 : 0 < K)
    (hσ : ∀ y ∈ U, HasMinHessianEig (finiteSumObj f) y σ) (hσ0 : 0 < σ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hγbar : γbar < 1)
    (hL0 : 0 ≤ L) (hLip : HasLipschitzHessianOn (finiteSumObj f) U L)
    (hs_card : ∀ y ∈ U,
      3 * matrixCoherence (B y) * (p : ℝ) * Real.log (2 * (p : ℝ) / δ) / ε ^ 2 ≤ (sCard : ℝ))
    {tol : EuclideanSpace ℝ (Fin p) → ℝ}
    (htol_nn : ∀ y ∈ U, 0 ≤ tol y)
    (htol_pos : ∀ y ∈ U, gradient (finiteSumObj f) y ≠ 0 → 0 < tol y)
    (htol_le : ∀ y ∈ U, tol y ≤ γbar * ‖gradient (finiteSumObj f) y‖) :
    (let F := finiteSumObj f
     let Hstar := hessianMatrix F xStar
     let M := max ‖Hstar‖ ‖Hstar⁻¹‖
     ∃ r₀ > 0, ∃ r₁ > 0, r₀ ≤ r₁ ∧ Metric.ball xStar r₁ ⊆ U ∧
       ∀ {x₀ : EuclideanSpace ℝ (Fin p)}, x₀ ∈ Metric.ball xStar r₀ →
         (1 - δ) ^ T ≤ (Measure.pi (fun _ : Fin T ↦ uniformIndexProductMeasure n sCard)).real
           {ω : Fin T → Fin sCard → Fin n |
             ∀ t : Fin T,
               let xt := reSubNewtonTraj f x₀ tol ω t.1 t.isLt.le
               let xnext := reSubNewtonTraj f x₀ tol ω (t.1 + 1) t.isLt
               HasLinearQuadraticStep Hstar xt xnext xStar γbar (14 * L * M ^ 2)}) :=
  reSubNewton_finiteHorizon_lq_of_step hU hmin hf hσ hσ0 hδ1.le hγbar hL0 hLip htol_pos htol_le
    fun y hy ↦ corRandSamp_singleStep_probReal (hhess y hy) (hrows y hy) (hK y hy) hK0
      (hσ y hy) hσ0 hδ0 hδ1 hε0 hε1 (htol_nn y hy) (htol_pos y hy) (hs_card y hy)

private lemma loewner_of_gram_rowSubsampleSketch {n p sCard : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {y : EuclideanSpace ℝ (Fin p)}
    {B : Matrix (Fin n) (Fin p) ℝ} {ω : Fin sCard → Fin n} {ε : ℝ}
    (hhess : hessianMatrix (finiteSumObj f) y = (n : ℝ)⁻¹ • (Bᵀ * B))
    (hrows : ∀ i : Fin n, hessianMatrix (f i) y = Matrix.vecMulVec (B i) (B i))
    (hS : IsSubspaceEmbedding (Matrix.rowSubsampleSketch (fun _ ↦ (n : ℝ)⁻¹) ω) B ε) :
    (subsampledHessian f y ω).IsSymm ∧
      (1 - ε) • hessianMatrix (finiteSumObj f) y ≤ subsampledHessian f y ω ∧
      subsampledHessian f y ω ≤ (1 + ε) • hessianMatrix (finiteSumObj f) y := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsub_eq : subsampledHessian f y ω =
      (sCard : ℝ)⁻¹ • ∑ j : Fin sCard, Matrix.vecMulVec (B (ω j)) (B (ω j)) := by
    simp only [subsampledHessian_def, hrows]
  have hH_symm : (subsampledHessian f y ω).IsSymm := by
    rw [hsub_eq]
    refine (Finset.sum_induction (fun j ↦ Matrix.vecMulVec (B (ω j)) (B (ω j)))
      Matrix.IsSymm (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.isSymm_zero fun j _ ↦ ?_).smul _
    ext a b; simp [Matrix.vecMulVec_apply, mul_comm]
  have hloew := (isSubspaceEmbedding_iff_loewner _ B ε).mp hS
  have hgram : Bᵀ * (Matrix.rowSubsampleSketch (𝕜 := ℝ) (fun _ ↦ (n : ℝ)⁻¹) ω)ᵀ *
      Matrix.rowSubsampleSketch (𝕜 := ℝ) (fun _ ↦ (n : ℝ)⁻¹) ω * B =
      (n : ℝ) • subsampledHessian f y ω := by
    have hmul : Bᵀ * (Matrix.rowSubsampleSketch (𝕜 := ℝ) (fun _ ↦ (n : ℝ)⁻¹) ω)ᵀ *
        Matrix.rowSubsampleSketch (𝕜 := ℝ) (fun _ ↦ (n : ℝ)⁻¹) ω * B =
        (Matrix.rowSubsampleSketch (𝕜 := ℝ) (fun _ ↦ (n : ℝ)⁻¹) ω * B)ᴴ *
          (Matrix.rowSubsampleSketch (𝕜 := ℝ) (fun _ ↦ (n : ℝ)⁻¹) ω * B) := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hmul, Matrix.conjTranspose_rowSubsampleSketch_mul_self (𝕜 := ℝ)
      (fun _ : Fin n ↦ inv_nonneg.mpr hn_pos.le) ω B, hsub_eq]
    simp [inv_inv, Finset.smul_sum, smul_smul, mul_comm (n : ℝ) (sCard : ℝ)⁻¹]
  rw [hgram] at hloew
  have hscale : ∀ {A C : Matrix (Fin p) (Fin p) ℝ} {c : ℝ}, 0 ≤ c → A ≤ C → c • A ≤ c • C :=
    fun {A C c} hc hAC ↦ Matrix.le_iff.mpr (by
      rw [← smul_sub]; exact (Matrix.le_iff.mp hAC).smul hc)
  have h1 := hscale (inv_nonneg.mpr hn_pos.le) hloew.1
  have h2 := hscale (inv_nonneg.mpr hn_pos.le) hloew.2
  rw [smul_smul, mul_comm (n : ℝ)⁻¹ (1 - ε), ← smul_smul, ← hhess, smul_smul,
    inv_mul_cancel₀ hn_pos.ne', one_smul] at h1
  rw [smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul, smul_smul, mul_comm (n : ℝ)⁻¹ (1 + ε),
    ← smul_smul, ← hhess] at h2
  exact ⟨hH_symm, h1, h2⟩

/-- **Corollary 6, Part 1 (`ReSubNewton` under Gram subspace embeddings, superlinear convergence)**:
when `∇² F(y) = n⁻¹ • B(y)ᵀ * B(y)` and `∇² f_i(y) = B(y)_i ⊗ B(y)_i`, if the row-subsampling
sketch `rowSubsampleSketch` is an `ε`-subspace embedding for `B(x t)` (`0 < ε < 1/2`), with
`tol t / ‖∇ F(x t)‖ → 0`, then the inner loop terminates in at most `refineStopBound` iterations
and `x` converges superlinearly to `xStar`. -/
theorem corRandSamp_superlinear {n p sCard : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {xStar : EuclideanSpace ℝ (Fin p)}
    {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hmin : IsLocalMin (finiteSumObj f) xStar)
    (hF : ∀ y ∈ U, DifferentiableAt ℝ (finiteSumObj f) y)
    (hg : ∀ y ∈ U, DifferentiableAt ℝ (gradient (finiteSumObj f)) y)
    (hcont : ContinuousOn (hessianMatrix (finiteSumObj f)) U)
    (hpos : (hessianMatrix (finiteSumObj f) xStar).PosDef)
    {B : EuclideanSpace ℝ (Fin p) → Matrix (Fin n) (Fin p) ℝ}
    (hhess : ∀ y ∈ U, hessianMatrix (finiteSumObj f) y = (n : ℝ)⁻¹ • ((B y)ᵀ * B y))
    (hrows : ∀ y ∈ U, ∀ i : Fin n, hessianMatrix (f i) y = Matrix.vecMulVec (B y i) (B y i))
    {K σ ε γbar : ℝ} (hK : ∀ y ∈ U, ‖hessianMatrix (finiteSumObj f) y‖ ≤ K) (hK0 : 0 < K)
    (hσ : ∀ y ∈ U, HasMinHessianEig (finiteSumObj f) y σ) (hσ0 : 0 < σ)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hγbar : γbar < 1) :
    ∃ δ > 0, ∀ {x : ℕ → EuclideanSpace ℝ (Fin p)} {ω : ℕ → Fin sCard → Fin n}
      {tol : ℕ → ℝ} {γ : ℕ → ℝ},
      x 0 ∈ Metric.ball xStar δ → (∀ t, 0 ≤ γ t) → (∀ t, γ t ≤ γbar) →
      Tendsto γ atTop (𝓝 0) →
      (∀ t, x t ∈ U → 0 ≤ tol t ∧ (gradient (finiteSumObj f) (x t) ≠ 0 → 0 < tol t) ∧
        tol t ≤ γ t * ‖gradient (finiteSumObj f) (x t)‖) →
      (∀ t, x t ∈ U →
        IsSubspaceEmbedding (Matrix.rowSubsampleSketch (fun _ ↦ (n : ℝ)⁻¹) (ω t)) (B (x t)) ε) →
      (∀ t, x (t + 1) = x t - refinedNewtonDir (finiteSumObj f)
        (subsampledHessian f (x t) (ω t)) (x t) (tol t)) →
      (∀ t, x t ∈ U → 0 < tol t →
        refinedInnerIterCount (finiteSumObj f) (subsampledHessian f (x t) (ω t)) (x t) (tol t) ≤
          refineStopBound K σ ε (tol t) ‖gradient (finiteSumObj f) (x t)‖) ∧
        ConvergesSuperlinearly (hessianMatrix (finiteSumObj f) xStar) x xStar := by
  obtain ⟨δ, hδ, hcore⟩ := refinedNewton_superlinear_core hU hmin hF hg hcont hpos hK hK0 hσ hσ0
    hε0 hε1 hγbar
  refine ⟨δ, hδ, fun {x ω tol γ} hx0 hγ0 hγ1 hγt htol hS hx ↦
    hcore (H := fun t ↦ subsampledHessian f (x t) (ω t)) hx0 hγ0 hγ1 hγt htol
      (fun t htU ↦ (loewner_of_gram_rowSubsampleSketch (hhess (x t) htU) (hrows (x t) htU)
        (hS t htU)).1)
      (fun t htU ↦ (loewner_of_gram_rowSubsampleSketch (hhess (x t) htU) (hrows (x t) htU)
        (hS t htU)).2)
      hx⟩

/-- **Corollary 6, Part 2 (`ReSubNewton` under Gram subspace embeddings, quadratic convergence)**:
under the hypotheses of `corRandSamp_superlinear` together with `HasLipschitzHessianOn`, if
`tol t ≤ C * ‖∇ F(x t)‖ ^ 2` and `tol t ≤ γbar * ‖∇ F(x t)‖`, then `x` converges quadratically
to `xStar`. -/
theorem corRandSamp_quadratic {n p sCard : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {xStar : EuclideanSpace ℝ (Fin p)}
    {U : Set (EuclideanSpace ℝ (Fin p))}
    (hU : U ∈ 𝓝 xStar) (hmin : IsLocalMin (finiteSumObj f) xStar)
    (hF : ∀ y ∈ U, DifferentiableAt ℝ (finiteSumObj f) y)
    (hg : ∀ y ∈ U, DifferentiableAt ℝ (gradient (finiteSumObj f)) y)
    (hpos : (hessianMatrix (finiteSumObj f) xStar).PosDef)
    {B : EuclideanSpace ℝ (Fin p) → Matrix (Fin n) (Fin p) ℝ}
    (hhess : ∀ y ∈ U, hessianMatrix (finiteSumObj f) y = (n : ℝ)⁻¹ • ((B y)ᵀ * B y))
    (hrows : ∀ y ∈ U, ∀ i : Fin n, hessianMatrix (f i) y = Matrix.vecMulVec (B y i) (B y i))
    {K σ ε γbar L : ℝ} (hK : ∀ y ∈ U, ‖hessianMatrix (finiteSumObj f) y‖ ≤ K) (hK0 : 0 < K)
    (hσ : ∀ y ∈ U, HasMinHessianEig (finiteSumObj f) y σ) (hσ0 : 0 < σ)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hγbar : γbar < 1)
    (hL0 : 0 ≤ L) (hLip : HasLipschitzHessianOn (finiteSumObj f) U L) :
    ∃ δ > 0, ∀ {x : ℕ → EuclideanSpace ℝ (Fin p)} {ω : ℕ → Fin sCard → Fin n}
      {tol : ℕ → ℝ} {C : ℝ},
      x 0 ∈ Metric.ball xStar δ → 0 ≤ C →
      (∀ t, x t ∈ U → 0 ≤ tol t ∧ (gradient (finiteSumObj f) (x t) ≠ 0 → 0 < tol t) ∧
        tol t ≤ C * ‖gradient (finiteSumObj f) (x t)‖ ^ 2 ∧
        tol t ≤ γbar * ‖gradient (finiteSumObj f) (x t)‖) →
      (∀ t, x t ∈ U →
        IsSubspaceEmbedding (Matrix.rowSubsampleSketch (fun _ ↦ (n : ℝ)⁻¹) (ω t)) (B (x t)) ε) →
      (∀ t, x (t + 1) = x t - refinedNewtonDir (finiteSumObj f)
        (subsampledHessian f (x t) (ω t)) (x t) (tol t)) →
      (∀ t, x t ∈ U → 0 < tol t →
        refinedInnerIterCount (finiteSumObj f) (subsampledHessian f (x t) (ω t)) (x t) (tol t) ≤
          refineStopBound K σ ε (tol t) ‖gradient (finiteSumObj f) (x t)‖) ∧
        ConvergesQuadratically (hessianMatrix (finiteSumObj f) xStar) x xStar := by
  obtain ⟨δ, hδ, hcore⟩ := refinedNewton_quadratic_core hU hmin hF hg hpos hK hK0 hσ hσ0
    hε0 hε1 hγbar hL0 hLip
  refine ⟨δ, hδ, fun {x ω tol C} hx0 hC0 htol hS hx ↦
    hcore (H := fun t ↦ subsampledHessian f (x t) (ω t)) hx0 hC0 htol
      (fun t htU ↦ (loewner_of_gram_rowSubsampleSketch (hhess (x t) htU) (hrows (x t) htU)
        (hS t htU)).1)
      (fun t htU ↦ (loewner_of_gram_rowSubsampleSketch (hhess (x t) htU) (hrows (x t) htU)
        (hS t htU)).2)
      hx⟩

end UniformCoherenceReSubNewton

end Papers.arxiv_1608_02875

end

end
