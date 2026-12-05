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

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.StrictConvexSpace

/-!
# Counterexamples for Statement Discrepancies in `arXiv:1608.02875v2`

Compiling counterexamples on genuine `EuclideanSpace ℝ (Fin p)` and `Matrix (Fin p) (Fin p) ℝ`
carriers satisfying every standing assumption of `inexct_newton.tex` (`arXiv:1608.02875v2`,
submitted 2016-09-05) for the statement discrepancies documented in `README.md`
(`## Formalization Notes`):

1. `errata_lem_refine_plus_sign`: `+` sign in iterative refinement
   (Algorithms 3–4, lines 347, 365; Appendix A, Lemma 13, line 836) causes exponential
   divergence.
2. `errata_loewner_inversion_contraction`: reversed Loewner order, contraction rate `ε`
   versus `ε / (1 - ε)`, and omitted failure probability `δ`
   (Section 4, Theorems 4–5 and Corollary 6; Appendix D, lines 1072–1115).
3. `errata_matrix_chernoff_factor_two`: missing factor `2` in the Matrix Chernoff
   sample-size denominator (Appendix A, Lemma 12, lines 815 and 822).
4. `errata_inexact_newton_nonuniform_gamma`: missing uniform upper bound
   `γ^{(t)} ≤ γbar < 1` (Section 3, Eq. (7) and Theorem 3; Section 5.1, Theorem 7;
   inherited by Theorems 10–11).
5. `errata_newSamp_eta_gt_one`: missing `η^{(t)} ≤ 1` bound in `NewSamp`
   (Section 5.2, Theorem 8; Appendix C, line 999).
6. `errata_alg5_cg_bugs`: initialization, unpreconditioned step-length numerator, and
   output slips in Algorithm 5 (Section 1, lines 382, 385, 389).

## Source correspondence

From `inexct_newton.tex` (`arXiv:1608.02875v2`):
- Sec. 1 (Algorithms 3–5, lines 347, 365, 382, 385, 389), Sec. 3 (Eq. (7), Theorem 3),
  Sec. 4 (Theorems 4–5, Corollary 6), Sec. 5.1–5.4 (Theorems 7–8, 10–11),
  App. A (Lemmas 12–13), App. C (line 999), App. D (lines 1072–1115).

## Formalization Notes

All six theorems below witness concrete statement discrepancies in `arXiv:1608.02875v2` that are
repaired in the corresponding formalized theorems (see `README.md`, `## Formalization Notes`).
-/

public section

noncomputable section

open Filter InnerProductSpace Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_1608_02875

/-! ### 1. Note 1: `+` Sign in Iterative Refinement (Lemma 13, Algorithms 3–4) -/

/-- Iterative refinement written with the paper's `+` sign (`x + B⁻¹ (A x - b)`). -/
def badRefineSeq {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin p)) : ℕ → EuclideanSpace ℝ (Fin p)
  | 0 => x₀
  | t + 1 =>
    badRefineSeq A B b x₀ t + B⁻¹.toEuclideanLin (A.toEuclideanLin (badRefineSeq A B b x₀ t) - b)

/-- **Note 1 counterexample**: under symmetric `PosDef` matrices `A = 1`, `B = (5 / 4 : ℝ) • 1`
satisfying `(1 - 1 / 3) • B ≤ A ≤ (1 + 1 / 3) • B` (`ε = 1 / 3`), the paper's `+` update
`x^{(t+1)} = x^{(t)} + B⁻¹ (A x^{(t)} - b)` diverges unboundedly from `x₀ = 0`
(`x^{(t)} - x^* = -(9 / 5) ^ t • b`), violating `‖x^{(t+1)} - x^*‖_A ≤ (1 / 3) ^ (t + 1) ‖x^*‖_A`
already at `t = 0` and for all `t`. -/
theorem errata_lem_refine_plus_sign :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := (5 / 4 : ℝ) • 1
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let ε : ℝ := 1 / 3
    A.PosDef ∧ B.PosDef ∧
      (1 - ε) • B ≤ A ∧ A ≤ (1 + ε) • B ∧
      (∀ t : ℕ, badRefineSeq A B b 0 t - A⁻¹.toEuclideanLin b = (-((9 / 5 : ℝ) ^ t)) • b) ∧
      ((ε ^ 2 * matrixANorm A (A⁻¹.toEuclideanLin b)) <
        matrixANorm A (badRefineSeq A B b 0 2 - A⁻¹.toEuclideanLin b)) ∧
      (∀ C : ℝ, ∃ t : ℕ, C < matrixANorm A (badRefineSeq A B b 0 t - A⁻¹.toEuclideanLin b)) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := 1
  set B : Matrix (Fin 2) (Fin 2) ℝ := (5 / 4 : ℝ) • 1
  set b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hA_pd : A.PosDef := Matrix.PosDef.one
  have hB_pd : B.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hlo : (1 - (1 / 3 : ℝ)) • B ≤ A := by
    rw [Matrix.le_iff, show A - (1 - (1 / 3 : ℝ)) • B = (1 / 6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      by simp [A, B, smul_smul]; norm_num; module]
    exact Matrix.PosSemidef.one.smul (by norm_num)
  have hhi : A ≤ (1 + (1 / 3 : ℝ)) • B := by
    rw [Matrix.le_iff, show (1 + (1 / 3 : ℝ)) • B - A = (2 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      by simp [A, B, smul_smul]; norm_num; module]
    exact Matrix.PosSemidef.one.smul (by norm_num)
  have hB_inv : B⁻¹ = (4 / 5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    simp [B, smul_smul]
  have hA_inv : A⁻¹ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := inv_one
  have hone : ∀ v : EuclideanSpace ℝ (Fin 2),
      (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin v = v := fun v ↦ by
    ext i; simp [Matrix.toEuclideanLin]
  have hb_norm : ‖b‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [b, Fin.sum_univ_two]
  have hAnorm : ∀ v : EuclideanSpace ℝ (Fin 2), matrixANorm A v = ‖v‖ := fun v ↦ by
    have hsq : matrixANorm A v ^ 2 = ‖v‖ ^ 2 := by
      rw [matrixANorm_sq_eq_inner hA_pd.posSemidef v, hone, real_inner_self_eq_norm_sq]
    exact (sq_eq_sq₀ (matrixANorm_nonneg A v) (norm_nonneg v)).mp hsq
  have herr : ∀ t : ℕ, badRefineSeq A B b 0 t - A⁻¹.toEuclideanLin b =
      (-((9 / 5 : ℝ) ^ t)) • b := by
    intro t
    induction t with
    | zero =>
      simp only [badRefineSeq, hA_inv, hone, pow_zero, zero_sub]
      module
    | succ k ih =>
      have hstep : badRefineSeq A B b 0 (k + 1) - A⁻¹.toEuclideanLin b =
          (9 / 5 : ℝ) • (badRefineSeq A B b 0 k - A⁻¹.toEuclideanLin b) := by
        change badRefineSeq A B b 0 k + B⁻¹.toEuclideanLin
            (A.toEuclideanLin (badRefineSeq A B b 0 k) - b) - A⁻¹.toEuclideanLin b = _
        rw [show A = (1 : Matrix (Fin 2) (Fin 2) ℝ) from rfl, hB_inv, hA_inv, map_smul,
          LinearMap.smul_apply, hone, hone]
        norm_num; module
      rw [hstep, ih, smul_smul]
      congr 1
      rw [pow_succ']; ring
  refine ⟨hA_pd, hB_pd, hlo, hhi, herr, ?_, ?_⟩
  · rw [herr 2, matrixANorm_smul, hAnorm, hAnorm, hA_inv, hone, hb_norm]
    norm_num
  · intro C
    have hpow : Tendsto (fun t : ℕ ↦ (9 / 5 : ℝ) ^ t) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    obtain ⟨t, ht⟩ := (Filter.tendsto_atTop.mp hpow (max C 0 + 1)).exists
    refine ⟨t, ?_⟩
    rw [herr t, matrixANorm_smul, hAnorm, hb_norm, abs_neg,
      abs_of_nonneg (by positivity), mul_one]
    linarith [le_max_left C 0]

/-! ### 2. Note 2: Reversed Loewner Order & `ε / (1 - ε)` Contraction (Thms. 4–5, Cor. 6) -/

private lemma grad_half_norm_sq (y : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) y = y := by
  simpa using TauCeti.gradient_mul_norm_sq_add (1 : ℝ) 0 y

private lemma hess_half_norm_sq (y : EuclideanSpace ℝ (Fin 2)) :
    hessianMatrix (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) y = 1 := by
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_hessianMatrix]
  have hfd : fderiv ℝ (gradient fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) y =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [show gradient (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) = id from
      funext grad_half_norm_sq]
    exact fderiv_fun_id
  rw [← TauCeti.fderiv_gradient, hfd]
  ext1 v; ext i; simp [Matrix.toEuclideanLin]

/-- **Note 2 counterexample**: starting from `(1 - ε) • A ≤ H ≤ (1 + ε) • A` with
`ε = 2 / 5 < 1 / 2` (`A = 1`, `H = (3 / 5 : ℝ) • 1`):
1. the reversed sandwich `(1 - ε) • H ≤ A ≤ (1 + ε) • H` fails;
2. even with the repaired `-` sign, `‖x^{(t)} - x^*‖_A = (2 / 3) ^ t ‖x^*‖_A > (2 / 5) ^ t ‖x^*‖_A`
   for every `t ≥ 1`;
3. for `F(x) = (1 / 2) ‖x‖ ^ 2` (`K = 1, σ = 1`), `k = 2` exceeds the paper's bound
   `log(K ‖∇ F(x)‖ / (σ tol)) / log(1 / ε)` at `tol = 1 / 5`, yet the residual is
   `4 / 9 > 1 / 5`. -/
theorem errata_loewner_inversion_contraction :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let H : Matrix (Fin 2) (Fin 2) ℝ := (3 / 5 : ℝ) • 1
    let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let b : EuclideanSpace ℝ (Fin 2) := x
    let ε : ℝ := 2 / 5
    A.PosDef ∧ H.IsSymm ∧
      (1 - ε) • A ≤ H ∧ H ≤ (1 + ε) • A ∧
      ¬ ((1 - ε) • H ≤ A ∧ A ≤ (1 + ε) • H) ∧
      (∀ t ≥ 1, ε ^ t * matrixANorm A (A⁻¹.toEuclideanLin b) <
        matrixANorm A (refineSeq A H b 0 t - A⁻¹.toEuclideanLin b)) ∧
      (Real.log (1 * ‖gradient F x‖ / (1 * (1 / 5))) / Real.log (1 / ε) ≤ (2 : ℝ) ∧
        (1 / 5 : ℝ) <
          ‖inexactResidual F x (refineSeq (hessianMatrix F x) H (gradient F x) 0 2)‖) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := 1
  set H : Matrix (Fin 2) (Fin 2) ℝ := (3 / 5 : ℝ) • 1
  set F : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  set x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hA_pd : A.PosDef := Matrix.PosDef.one
  have hH_symm : H.IsSymm := (Matrix.isSymm_one).smul _
  have hlo : (1 - (2 / 5 : ℝ)) • A ≤ H := by rw [show (1 - (2 / 5 : ℝ)) = 3 / 5 by norm_num]
  have hhi : H ≤ (1 + (2 / 5 : ℝ)) • A := by
    rw [Matrix.le_iff, show (1 + (2 / 5 : ℝ)) • A - H = (4 / 5 : ℝ) • A by
      simp [A, H]; norm_num; module]
    exact Matrix.PosSemidef.one.smul (by norm_num)
  have hnot_rev : ¬ ((1 - (2 / 5 : ℝ)) • H ≤ A ∧ A ≤ (1 + (2 / 5 : ℝ)) • H) := by
    rintro ⟨-, hhi_rev⟩
    have hq := (Matrix.le_iff.mp hhi_rev).dotProduct_mulVec_nonneg ![1, 0]
    simp [A, H, dotProduct, mulVec] at hq
    norm_num at hq
  have hH_inv : H⁻¹ = (5 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    simp [H, smul_smul]
  have hA_inv : A⁻¹ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := inv_one
  have hone : ∀ v : EuclideanSpace ℝ (Fin 2),
      (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin v = v := fun v ↦ by
    ext i; simp [Matrix.toEuclideanLin]
  have hx_norm : ‖x‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [x, Fin.sum_univ_two]
  have hAnorm : ∀ v : EuclideanSpace ℝ (Fin 2), matrixANorm A v = ‖v‖ := fun v ↦ by
    have hsq : matrixANorm A v ^ 2 = ‖v‖ ^ 2 := by
      rw [matrixANorm_sq_eq_inner hA_pd.posSemidef v, hone, real_inner_self_eq_norm_sq]
    exact (sq_eq_sq₀ (matrixANorm_nonneg A v) (norm_nonneg v)).mp hsq
  have href : ∀ t : ℕ,
      refineSeq A H x 0 t - A⁻¹.toEuclideanLin x = (-((-(2 / 3 : ℝ)) ^ t)) • x := by
    intro t
    induction t with
    | zero => simp [refineSeq_zero, hA_inv]
    | succ k ih =>
      rw [refineSeq_succ, hH_inv, hA_inv]
      have hstep : refineSeq A H x 0 k -
          ((5 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin
            (A.toEuclideanLin (refineSeq A H x 0 k) - x) -
          (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin x =
          (-(2 / 3 : ℝ)) •
            (refineSeq A H x 0 k - (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin x) := by
        rw [show A = (1 : Matrix (Fin 2) (Fin 2) ℝ) from rfl, map_smul, LinearMap.smul_apply,
          hone, hone]
        norm_num; module
      change refineSeq A H x 0 k -
          ((5 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin
            (A.toEuclideanLin (refineSeq A H x 0 k) - x) -
          (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin x = _
      rw [hstep, show (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin x = A⁻¹.toEuclideanLin x by
        rw [hA_inv], ih, smul_smul]
      congr 1
      rw [pow_succ']; ring
  refine ⟨hA_pd, hH_symm, hlo, hhi, hnot_rev, fun t ht ↦ ?_, ?_, ?_⟩
  · rw [href t, matrixANorm_smul, hAnorm, hAnorm, hA_inv, hone, hx_norm]
    simp only [mul_one, abs_neg, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    have hpow : ((2 / 5 : ℝ)) ^ t < ((2 / 3 : ℝ)) ^ t := by gcongr; norm_num
    exact hpow
  · dsimp only [F]
    rw [grad_half_norm_sq x, hx_norm]
    have h5 : (5 : ℝ) ≤ (5 / 2 : ℝ) ^ 2 := by norm_num
    have hlog5 : Real.log 5 ≤ 2 * Real.log (5 / 2) := by
      calc Real.log 5 ≤ Real.log ((5 / 2 : ℝ) ^ 2) := Real.log_le_log (by norm_num) h5
        _ = 2 * Real.log (5 / 2) := by rw [Real.log_pow]; norm_num
    have hlog52_pos : 0 < Real.log (5 / 2) := Real.log_pos (by norm_num)
    rw [show (1 : ℝ) * 1 / (1 * (1 / 5)) = 5 by norm_num, show 1 / (2 / 5 : ℝ) = 5 / 2 by norm_num]
    exact (div_le_iff₀ hlog52_pos).mpr hlog5
  · dsimp only [F]
    rw [hess_half_norm_sq x, grad_half_norm_sq x, inexactResidual_def, hess_half_norm_sq x,
      grad_half_norm_sq x, hone]
    have h2 : refineSeq 1 H x 0 2 - x = (-(4 / 9 : ℝ)) • x := by
      have h := href 2
      rw [show A = (1 : Matrix (Fin 2) (Fin 2) ℝ) from rfl, hA_inv, hone] at h
      calc refineSeq 1 H x 0 2 - x
          = (-(-(2 / 3 : ℝ)) ^ 2) • x := h
        _ = (-(4 / 9 : ℝ)) • x := by norm_num
    rw [h2, norm_smul, hx_norm, mul_one, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num)]
    norm_num

/-! ### 3. Note 3: Matrix Chernoff Factor of `2` (Lemma 12, lines 815 & 822) -/

/-- **Note 3 counterexample**: on `p = 2, n = 5` with smooth convex quadratic components
`f 0 x = (5 / 2) * ‖x‖ ^ 2` and `f 1 = f 2 = f 3 = f 4 = 0` (`∇² F = 1`, `K = 5`, `σ = 1`,
`ε = 7 / 10`, `δ = 4 * exp (-23)`, `sCard = 235`), both the statement threshold
`K * log(2 * p / δ) / (σ * ε ^ 2)` (line 815) and proof threshold `K * log(p / δ) / (σ * ε ^ 2)`
(line 822) are satisfied, yet `P(λ_min(H_S) ≥ (1 - ε) * σ) < 1 - δ`. -/
theorem errata_matrix_chernoff_factor_two :
    let f : Fin 5 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun i x ↦ if i = 0 then (5 / 2 : ℝ) * ‖x‖ ^ 2 else 0
    let K : ℝ := 5
    let σ : ℝ := 1
    let ε : ℝ := 7 / 10
    let δ : ℝ := 4 * Real.exp (-23)
    let sCard : ℕ := 235
    (∀ i : Fin 5, ContDiff ℝ ⊤ (f i)) ∧
      (∀ i : Fin 5, ConvexOn ℝ Set.univ (f i)) ∧
      HasComponentHessianBound f 0 K ∧
      HasMinHessianEig (finiteSumObj f) 0 σ ∧
      0 < δ ∧ δ < 1 ∧ 0 < ε ∧ ε < 1 ∧
      K * Real.log (2 * (2 : ℝ) / δ) / (σ * ε ^ 2) ≤ (sCard : ℝ) ∧
      K * Real.log ((2 : ℝ) / δ) / (σ * ε ^ 2) ≤ (sCard : ℝ) ∧
      (uniformIndexProductMeasure 5 sCard).real
        {ω | (1 - ε) * σ ≤ (subsampledHessian f 0 ω).lambdaMin} < 1 - δ := by
  dsimp only
  set f : Fin 5 → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun i x ↦ if i = 0 then (5 / 2 : ℝ) * ‖x‖ ^ 2 else 0
  set K : ℝ := 5
  set σ : ℝ := 1
  set ε : ℝ := 7 / 10
  set δ : ℝ := 4 * Real.exp (-23)
  set sCard : ℕ := 235
  have hone : ∀ v : EuclideanSpace ℝ (Fin 2),
      (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin v = v := fun v ↦ by
    ext i; simp [Matrix.toEuclideanLin]
  have hf_hess : ∀ i : Fin 5, ∀ x : EuclideanSpace ℝ (Fin 2),
      hessianMatrix (f i) x = if i = 0 then (5 : ℝ) • 1 else 0 := fun i x ↦ by
    apply Matrix.toEuclideanLin.injective
    rw [toEuclideanLin_hessianMatrix]
    by_cases hi : i = 0
    · subst hi
      have hf0 : f 0 = fun y : EuclideanSpace ℝ (Fin 2) ↦ (5 / 2 : ℝ) * ‖y‖ ^ 2 := rfl
      have hgrad : gradient (f 0) = fun y : EuclideanSpace ℝ (Fin 2) ↦ (5 : ℝ) • y :=
        funext fun y ↦ by simpa [hf0] using TauCeti.gradient_mul_norm_sq_add (5 : ℝ) 0 y
      have hfd : fderiv ℝ (gradient (f 0)) x =
          (5 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
        rw [hgrad]; exact ((hasFDerivAt_id x).const_smul (5 : ℝ)).fderiv
      rw [← TauCeti.fderiv_gradient, hfd]
      ext1 v; simp
    · have hfi : f i = fun _ ↦ (0 : ℝ) :=
        funext fun y ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi
      have hgrad : gradient (f i) = fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2)) :=
        funext fun y ↦ by rw [hfi]; simp
      have hfd : fderiv ℝ (gradient (f i)) x = 0 := by rw [hgrad]; simp
      rw [← TauCeti.fderiv_gradient, hfd, ite_eq_right_iff.mpr fun h ↦ absurd h hi]
      ext1 v; simp
  have hF_hess : hessianMatrix (finiteSumObj f) 0 = 1 := by
    rw [hessianMatrix_avg_eq]
    · simp only [hf_hess, Fin.sum_univ_five, Fin.isValue, ↓reduceIte, Fin.reduceEq, add_zero]
      rw [smul_smul]; norm_num
    · intro i
      by_cases hi : i = 0
      · subst hi
        have hf0 : f 0 = fun z : EuclideanSpace ℝ (Fin 2) ↦ (5 / 2 : ℝ) * ‖z‖ ^ 2 := rfl
        exact Filter.Eventually.of_forall fun y ↦ by
          rw [hf0]
          exact ((contDiff_const (c := (5 / 2 : ℝ))).mul (contDiff_norm_sq ℝ)).differentiable
            (by simp : (⊤ : WithTop ℕ∞) ≠ 0) y
      · exact Filter.Eventually.of_forall fun y ↦ by
          have hfi : f i = fun _ ↦ (0 : ℝ) :=
            funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi
          rw [hfi]
          exact differentiableAt_const 0
    · intro i
      by_cases hi : i = 0
      · subst hi
        have hf0 : f 0 = fun y : EuclideanSpace ℝ (Fin 2) ↦ (5 / 2 : ℝ) * ‖y‖ ^ 2 := rfl
        have hgrad : gradient (f 0) = fun y : EuclideanSpace ℝ (Fin 2) ↦ (5 : ℝ) • y :=
          funext fun y ↦ by simpa [hf0] using TauCeti.gradient_mul_norm_sq_add (5 : ℝ) 0 y
        rw [hgrad]
        exact ((hasFDerivAt_id 0).const_smul (5 : ℝ)).differentiableAt
      · have hfi : f i = fun _ ↦ (0 : ℝ) :=
          funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi
        have h0 : gradient (f i) = fun _ ↦ 0 := by
          ext y; rw [hfi]; simp
        rw [h0]; exact differentiableAt_const 0
  have hδ0 : 0 < δ := by positivity
  have hexp23_lt : Real.exp (-23 : ℝ) < 1 / 9744800000 := by
    have h2718 : (2.718281828 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hpow : (2.718281828 : ℝ) ^ 23 < Real.exp 1 ^ 23 := by gcongr
    have hexp23 : Real.exp 1 ^ 23 = Real.exp 23 := by rw [← Real.exp_nat_mul]; norm_num
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 23) (by norm_num)]
    linarith [show (9744800000 : ℝ) < (2.718281828 : ℝ) ^ 23 by norm_num]
  have hδ1 : δ < 1 := by dsimp only [δ]; linarith
  have hlog2p : Real.log (2 * (2 : ℝ) / δ) = 23 := by
    rw [show 2 * (2 : ℝ) / δ = Real.exp 23 by
      dsimp only [δ]; rw [Real.exp_neg]; field_simp; ring]
    exact Real.log_exp 23
  have hlogp : Real.log ((2 : ℝ) / δ) ≤ 23 :=
    (Real.log_le_log (by positivity) (by
      rw [div_le_div_iff_of_pos_right hδ0]; norm_num)).trans_eq hlog2p
  have hthresh1 : K * Real.log (2 * (2 : ℝ) / δ) / (σ * ε ^ 2) ≤ (sCard : ℝ) := by
    rw [hlog2p]; norm_num [K, σ, ε, sCard]
  have hthresh2 : K * Real.log ((2 : ℝ) / δ) / (σ * ε ^ 2) ≤ (sCard : ℝ) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogp (by norm_num))
      (by positivity)).trans ?_
    norm_num [K, σ, ε, sCard]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_, ?_, hδ0, hδ1, by norm_num, by norm_num,
      hthresh1, hthresh2, ?_⟩
  · by_cases hi : i = 0
    · change ContDiff ℝ ⊤
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ if i = 0 then (5 / 2 : ℝ) * ‖x‖ ^ 2 else 0)
      subst hi
      simpa only [Fin.isValue, ↓reduceIte] using
        (contDiff_const (c := (5 / 2 : ℝ))).mul (contDiff_norm_sq ℝ (E := EuclideanSpace ℝ (Fin 2)))
    · have hfi : (fun x : EuclideanSpace ℝ (Fin 2) ↦
          if i = 0 then (5 / 2 : ℝ) * ‖x‖ ^ 2 else 0) = fun _ ↦ (0 : ℝ) :=
        funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi
      change ContDiff ℝ ⊤
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ if i = 0 then (5 / 2 : ℝ) * ‖x‖ ^ 2 else 0)
      rw [hfi]; exact contDiff_const
  · by_cases hi : i = 0
    · subst hi
      simpa [f] using TauCeti.convexOn_mul_norm_sq_add convex_univ (by norm_num : (0 : ℝ) ≤ 5) 0
    · have hfi : (fun x : EuclideanSpace ℝ (Fin 2) ↦
          if i = 0 then (5 / 2 : ℝ) * ‖x‖ ^ 2 else 0) = fun _ ↦ (0 : ℝ) :=
        funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi
      change ConvexOn ℝ Set.univ
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ if i = 0 then (5 / 2 : ℝ) * ‖x‖ ^ 2 else 0)
      rw [hfi]; exact convexOn_const 0 convex_univ
  · rw [hasComponentHessianBound_iff]
    intro i
    rw [hf_hess]; split_ifs
    · rw [norm_smul, Real.norm_of_nonneg (by norm_num), Matrix.l2_opNorm_one, mul_one]
    · simp [K]
  · rw [hasMinHessianEig_iff, hF_hess, Matrix.lambdaMin_one]
  · let E14 : Set (Fin sCard → Fin 5) :=
      {ω | (Finset.univ.filter fun j : Fin sCard ↦ ω j = 0).card = 14}
    have hE14_sub : E14 ⊆ {ω | (1 - ε) * σ ≤ (subsampledHessian f 0 ω).lambdaMin}ᶜ := by
      intro ω hω
      rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
      have hH_eq : subsampledHessian f 0 ω =
          ((14 * 5 : ℝ) / 235) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        rw [subsampledHessian_def]
        simp_rw [hf_hess]
        rw [← Finset.sum_filter, Finset.sum_const, show (Finset.univ.filter fun j : Fin sCard ↦
            ω j = 0).card = 14 from hω, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
        congr 1; norm_num [sCard]
      rw [hH_eq, (Matrix.isSymm_one).lambdaMin_smul (by norm_num), Matrix.lambdaMin_one, mul_one]
      norm_num [ε, σ]
    have hE14_meas : (uniformIndexProductMeasure 5 sCard).real E14 =
        (Nat.choose 235 14 : ℝ) * (1 / 5 : ℝ) ^ 14 * (4 / 5 : ℝ) ^ 221 := by
      let μ := uniformIndexProductMeasure 5 sCard
      have hcard_eq : E14 = ⋃ S ∈ Finset.univ.powersetCard 14,
          {ω : Fin sCard → Fin 5 | ∀ j : Fin sCard, j ∈ S ↔ ω j = 0} := by
        ext ω
        simp only [E14, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_powersetCard,
          Finset.subset_univ, true_and, exists_prop]
        constructor
        · intro hc
          exact ⟨Finset.univ.filter (fun j ↦ ω j = 0), hc, fun j ↦ by simp⟩
        · rintro ⟨S, hScard, hS⟩
          convert hScard using 2
          ext j; simp [hS j]
      have hdisj :
          ((Finset.univ : Finset (Fin sCard)).powersetCard 14 :
            Set (Finset (Fin sCard))).PairwiseDisjoint
            fun S ↦ {ω : Fin sCard → Fin 5 | ∀ j : Fin sCard, j ∈ S ↔ ω j = 0} := by
        intro S _ T _ hST
        refine Set.disjoint_left.mpr fun ω hS hT ↦ hST ?_
        ext j; rw [hS j, hT j]
      have hfiber : ∀ S ∈ (Finset.univ.powersetCard 14 : Finset (Finset (Fin sCard))),
          μ.real {ω : Fin sCard → Fin 5 | ∀ j : Fin sCard, j ∈ S ↔ ω j = 0} =
            (1 / 5 : ℝ) ^ 14 * (4 / 5 : ℝ) ^ 221 := by
        intro S hS
        have hScard : S.card = 14 := (Finset.mem_powersetCard.mp hS).2
        have hScard_c : Sᶜ.card = 221 := by
          rw [Finset.card_compl, Fintype.card_fin, hScard]
          norm_num [sCard]
        have hpi : {ω : Fin sCard → Fin 5 | ∀ j : Fin sCard, j ∈ S ↔ ω j = 0} =
            Set.pi Set.univ fun j : Fin sCard ↦
              if j ∈ S then ({0} : Set (Fin 5)) else ({0}ᶜ) := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
          refine forall_congr' fun j ↦ ?_
          split_ifs with hj <;> simp [hj]
        rw [hpi]
        dsimp only [μ]
        rw [uniformIndexProductMeasure_def, measureReal_def, Measure.pi_pi]
        have hsingle : ∀ j : Fin sCard,
            (uniformIndexPMF 5).toMeasure
              (if j ∈ S then ({0} : Set (Fin 5)) else ({0}ᶜ)) =
              if j ∈ S then (1 / 5 : ℝ≥0∞) else (4 / 5 : ℝ≥0∞) := by
          intro j
          split_ifs with hj
          · simp [uniformIndexPMF_apply]
          · rw [measure_compl (MeasurableSet.singleton 0) (measure_ne_top _ _),
              measure_univ, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton 0),
              uniformIndexPMF_apply]
            rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (ENNReal.div_ne_top (by norm_num)
                (by norm_num)), ENNReal.toReal_sub_of_le (by norm_num) (by simp)]
            simp only [ENNReal.toReal_one, ENNReal.toReal_div, ENNReal.toReal_ofNat]
            norm_num
        simp_rw [hsingle, Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter]
        have hfilter_compl : Finset.univ.filter (fun j : Fin sCard ↦ j ∉ S) = Sᶜ := by
          ext j; simp
        rw [hfilter_compl, Finset.prod_const, Finset.prod_const, hScard, hScard_c,
          ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow]
        norm_num
      rw [hcard_eq, measureReal_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete),
        Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    have hchoose : (Nat.choose 235 14 : ℝ) = 12107433408015369720600 := by
      have hc : Nat.choose 235 14 = (Nat.descFactorial 235 14) / Nat.factorial 14 :=
        Nat.choose_eq_descFactorial_div_factorial 235 14
      have hdesc : Nat.descFactorial 235 14 =
          235 * 234 * 233 * 232 * 231 * 230 * 229 * 228 * 227 * 226 * 225 * 224 * 223 * 222 := by
        decide
      have hfac : Nat.factorial 14 = 87178291200 := by decide
      have hc_nat : Nat.choose 235 14 = 12107433408015369720600 := by
        rw [hc, hdesc, hfac]
      exact_mod_cast hc_nat
    have hprob_gt : δ < (uniformIndexProductMeasure 5 sCard).real E14 := by
      rw [hE14_meas, hchoose]
      have hnum : (4 * (1 / 9744800000 : ℝ)) <
          (12107433408015369720600 : ℝ) * (1 / 5 : ℝ) ^ 14 * (4 / 5 : ℝ) ^ 221 := by
        norm_num
      have hδ_lt : δ < 4 * (1 / 9744800000 : ℝ) := by
        dsimp only [δ]; linarith
      exact hδ_lt.trans hnum
    have hcompl := measureReal_mono hE14_sub (measure_ne_top (uniformIndexProductMeasure 5 sCard) _)
    rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ] at hcompl
    linarith

/-! ### 4. Note 4: Non-Uniform Forcing Sequence `γ^{(t)} < 1` (Eq. (7), Theorems 3, 7, 10, 11) -/

/-- **Note 4 counterexample**: on `p = 2` with `F(x) = (1 / 2) ‖x‖ ^ 2` (`x^* = 0`, `∇² F = 1`
`PosDef`), the forcing sequence `γ t = ((t + 1) * (t + 3)) / (t + 2) ^ 2` satisfies
`0 < γ t < 1` for all `t`, with `H t = (1 - γ t)⁻¹ • 1` `PosDef` and
`‖(∇² F(x t) - H t) * (H t)⁻¹‖ = γ t < 1`, yet from any `x₀ ≠ 0` inside any `Metric.ball 0 δ`
the iterates satisfy `‖x t‖ ≥ (1 / 2) * ‖x₀‖` and fail to converge to `0`. -/
theorem errata_inexact_newton_nonuniform_gamma :
    let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let γ : ℕ → ℝ := fun t ↦ ((t + 1 : ℝ) * (t + 3)) / (t + 2 : ℝ) ^ 2
    let H : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ (1 - γ t)⁻¹ • 1
    IsLocalMin F 0 ∧
      (hessianMatrix F 0).PosDef ∧
      (∀ t, 0 < γ t ∧ γ t < 1) ∧
      (∀ t, (H t).PosDef) ∧
      (∀ t (y : EuclideanSpace ℝ (Fin 2)), ‖(hessianMatrix F y - H t) * (H t)⁻¹‖ = γ t) ∧
      (∀ δ > 0, ∃ x : ℕ → EuclideanSpace ℝ (Fin 2),
        x 0 ∈ Metric.ball 0 δ ∧
        (∀ t, x (t + 1) = x t - (H t)⁻¹.toEuclideanLin (gradient F (x t))) ∧
        (∀ t, ‖inexactResidual F (x t) ((H t)⁻¹.toEuclideanLin (gradient F (x t)))‖ =
          γ t * ‖gradient F (x t)‖) ∧
        ¬ Tendsto x atTop (𝓝 0) ∧
        ¬ ConvergesLinearly (hessianMatrix F 0) x 0) := by
  dsimp only
  set F : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  set γ : ℕ → ℝ := fun t ↦ ((t + 1 : ℝ) * (t + 3)) / (t + 2 : ℝ) ^ 2
  set H : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ (1 - γ t)⁻¹ • 1
  have hone : ∀ v : EuclideanSpace ℝ (Fin 2),
      (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin v = v := fun v ↦ by
    ext i; simp [Matrix.toEuclideanLin]
  have hγ_bounds : ∀ t, 0 < γ t ∧ γ t < 1 := fun t ↦ by
    have hden : 0 < (t + 2 : ℝ) ^ 2 := by positivity
    have h1 : 0 < ((t + 1 : ℝ) * (t + 3)) := by positivity
    have hsq : (t + 2 : ℝ) ^ 2 - (t + 1 : ℝ) * (t + 3) = 1 := by ring
    have h2 : (t + 1 : ℝ) * (t + 3) < (t + 2 : ℝ) ^ 2 := by linarith [hsq]
    exact ⟨div_pos h1 hden, (div_lt_one hden).mpr h2⟩
  have hH_pd : ∀ t, (H t).PosDef := fun t ↦
    Matrix.PosDef.one.smul (inv_pos.mpr (sub_pos.mpr (hγ_bounds t).2))
  have hH_inv : ∀ t, (H t)⁻¹ = (1 - γ t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun t ↦ by
    refine Matrix.inv_eq_right_inv ?_
    simp [H, smul_smul, (sub_pos.mpr (hγ_bounds t).2).ne']
  have hres_norm : ∀ t (y : EuclideanSpace ℝ (Fin 2)),
      ‖(hessianMatrix F y - H t) * (H t)⁻¹‖ = γ t := fun t y ↦ by
    dsimp only [F]
    rw [hess_half_norm_sq y, hH_inv t]
    have hmat : ((1 : Matrix (Fin 2) (Fin 2) ℝ) - H t) *
        ((1 - γ t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
        (-γ t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      dsimp only [H]
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, smul_smul, inv_mul_cancel₀ (sub_pos.mpr (hγ_bounds t).2).ne', one_smul]
      ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> ring
    rw [hmat, norm_smul, Matrix.l2_opNorm_one, mul_one, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (hγ_bounds t).1.le]
  refine ⟨?_, ?_, hγ_bounds, hH_pd, hres_norm, fun δ hδ ↦ ?_⟩
  · refine IsMinOn.isLocalMin (fun y _ ↦ ?_) Filter.univ_mem
    dsimp only [F]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact mul_nonneg (by norm_num) (sq_nonneg ‖y‖)
  · dsimp only [F]; rw [hess_half_norm_sq 0]; exact Matrix.PosDef.one
  · set x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![δ / 2, 0]
    set x : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ ((t + 2 : ℝ) / (2 * (t + 1 : ℝ))) • x₀
    have hx0_norm : ‖x₀‖ = δ / 2 := by
      rw [EuclideanSpace.norm_eq]
      simp only [x₀, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero]
      exact Real.sqrt_sq (by linarith : 0 ≤ δ / 2)
    have hsmul_lin : ∀ (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)),
        (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin v = c • v := fun c v ↦ by
      rw [map_smul, LinearMap.smul_apply, hone]
    have hx_step : ∀ t, x (t + 1) = x t - (H t)⁻¹.toEuclideanLin (gradient F (x t)) := fun t ↦ by
      dsimp only [F]
      rw [hH_inv t, grad_half_norm_sq (x t), hsmul_lin,
        show x t - (1 - γ t) • x t = γ t • x t by module]
      dsimp only [x]
      rw [smul_smul]
      congr 1
      have h1 : (t + 1 : ℝ) ≠ 0 := by positivity
      have h2 : (t + 2 : ℝ) ≠ 0 := by positivity
      dsimp only [γ]
      push_cast
      field_simp [h1, h2]; ring
    have hx_res : ∀ t, ‖inexactResidual F (x t) ((H t)⁻¹.toEuclideanLin (gradient F (x t)))‖ =
        γ t * ‖gradient F (x t)‖ := fun t ↦ by
      dsimp only [F]
      rw [inexactResidual_def, hess_half_norm_sq (x t), hH_inv t, grad_half_norm_sq (x t),
        hsmul_lin, hone, show (1 - γ t) • x t - x t = (-γ t) • x t by module, norm_smul,
        Real.norm_eq_abs, abs_neg, abs_of_nonneg (hγ_bounds t).1.le]
    have hnot_tend : ¬ Tendsto x atTop (𝓝 0) := by
      intro htend
      have hnorm : Tendsto (fun t ↦ ‖x t‖) atTop (𝓝 0) := by
        simpa using htend.norm
      have hge : ∀ t, δ / 4 ≤ ‖x t‖ := fun t ↦ by
        dsimp only [x]
        rw [norm_smul, Real.norm_of_nonneg (by positivity), hx0_norm]
        have hcoef : (1 / 2 : ℝ) ≤ (t + 2 : ℝ) / (2 * (t + 1 : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        nlinarith
      linarith [ge_of_tendsto hnorm (Eventually.of_forall hge)]
    refine ⟨x, ?_, hx_step, hx_res, hnot_tend,
      fun hlin ↦ hnot_tend (convergesLinearly_iff.mp hlin).1⟩
    rw [Metric.mem_ball, dist_zero_right, show x 0 = x₀ by simp [x], hx0_norm]
    linarith

/-! ### 5. Note 5: Missing `η^{(t)} ≤ 1` Bound in `NewSamp` (Theorem 8, Appendix C line 999) -/

/-- **Note 5 counterexample**: on `p = 2, n = 1, sCard = 200` with `f 0 x = (1 / 2) ‖x‖ ^ 2`
(`K = 1, σ = 1`, `r = 0`, `δ = 1 / 2`) and `η = 3 > 1`, `newSampXi < 1` holds strictly, yet:
1. the identity `‖1 - H_S * H⁻¹‖ = 1 - η * λ_p / λ_{r+1}` (Appendix C line 999) fails (`2 ≠ -2`);
2. the error bound `‖(∇² F - H) * H⁻¹‖ ≤ newSampXi` fails (`2 > newSampXi`);
3. the `NewSamp` trajectory `x (t + 1) = x t - H⁻¹ ∇ F(x t) = -2 • x t` diverges exponentially
   from every `x₀ ≠ 0`. -/
theorem errata_newSamp_eta_gt_one :
    let f : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let r : Fin 2 := ⟨0, by decide⟩
    let η : ℝ := 3
    let δ : ℝ := 1 / 2
    let sCard : ℕ := 200
    (∀ x, HasComponentHessianBound f x 1) ∧
      (∀ x, HasMinHessianEig (finiteSumObj f) x 1) ∧
      newSampXi 1 1 1 δ η 2 sCard < 1 ∧
      (∀ (ω : Fin sCard → Fin 1),
        let H_S := subsampledHessian f 0 ω
        let H := newSampHessian H_S r η
        ‖1 - H_S * H⁻¹‖ ≠ 1 - η * H_S.lambdaMin / newSampCutoff H_S r ∧
          newSampXi 1 H_S.lambdaMin (newSampCutoff H_S r) δ η 2 sCard <
            ‖(hessianMatrix (finiteSumObj f) 0 - H) * H⁻¹‖) ∧
      (∀ x₀ : EuclideanSpace ℝ (Fin 2), x₀ ≠ 0 →
        ∀ ω : ℕ → Fin sCard → Fin 1,
          let x : ℕ → EuclideanSpace ℝ (Fin 2) := Nat.rec x₀ fun t cur ↦
            cur - (newSampHessian (subsampledHessian f cur (ω t)) r η)⁻¹.toEuclideanLin
              (gradient (finiteSumObj f) cur)
          ∀ t, x t = (-2 : ℝ) ^ t • x₀ ∧ ‖x t‖ = 2 ^ t * ‖x₀‖) := by
  dsimp only
  set f : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  set r : Fin 2 := ⟨0, by decide⟩
  set η : ℝ := 3
  set δ : ℝ := 1 / 2
  set sCard : ℕ := 200
  have hone : ∀ v : EuclideanSpace ℝ (Fin 2),
      (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin v = v := fun v ↦ by
    ext i; simp [Matrix.toEuclideanLin]
  have hF_fun : finiteSumObj f = fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
    ext x
    rw [finiteSumObj_def]
    simp [f]
  have hgradF : ∀ y : EuclideanSpace ℝ (Fin 2), gradient (finiteSumObj f) y = y := fun y ↦ by
    rw [hF_fun]; exact grad_half_norm_sq y
  have hhess_f0 : ∀ y : EuclideanSpace ℝ (Fin 2), hessianMatrix (f 0) y = 1 := fun y ↦
    hess_half_norm_sq y
  have hhess_F : ∀ y : EuclideanSpace ℝ (Fin 2), hessianMatrix (finiteSumObj f) y = 1 := fun y ↦ by
    rw [hF_fun]; exact hess_half_norm_sq y
  have hsub_eq : ∀ y (ω : Fin sCard → Fin 1), subsampledHessian f y ω = 1 := fun y ω ↦ by
    rw [subsampledHessian_def]
    have h0 : ∀ j : Fin sCard, hessianMatrix (f (ω j)) y = 1 := fun j ↦ by
      rw [Fin.eq_zero (ω j)]; exact hhess_f0 y
    simp_rw [h0, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    norm_num [sCard]
  have hcut : newSampCutoff (1 : Matrix (Fin 2) (Fin 2) ℝ) r = 1 := by
    rw [newSampCutoff_eq (Matrix.isHermitian_one (n := Fin 2) (α := ℝ))]
    have h1 : (Matrix.isHermitian_one (n := Fin 2) (α := ℝ)).eigenvalues₀
        (r.cast (Fintype.card_fin 2).symm) ∈ spectrum ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
      have he : (Matrix.isHermitian_one (n := Fin 2) (α := ℝ)).eigenvalues
          (e (r.cast (Fintype.card_fin 2).symm)) =
          (Matrix.isHermitian_one (n := Fin 2) (α := ℝ)).eigenvalues₀
            (r.cast (Fintype.card_fin 2).symm) := by
        simp [Matrix.IsHermitian.eigenvalues, e]
      rw [← he]
      exact Matrix.IsHermitian.eigenvalues_mem_spectrum_real _ _
    rw [CFC.spectrum_one_eq (R := ℝ) (A := Matrix (Fin 2) (Fin 2) ℝ)] at h1
    exact Set.mem_singleton_iff.mp h1
  have hH_eq : newSampHessian (1 : Matrix (Fin 2) (Fin 2) ℝ) r η = (1 / 3 : ℝ) • 1 := by
    rw [newSampHessian_def, hcut]
    have hcongr : cfc (fun x : ℝ ↦ η⁻¹ * max x 1) (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        cfc (fun _ : ℝ ↦ η⁻¹) (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
      cfc_congr fun x hx ↦ by
        rw [CFC.spectrum_one_eq (R := ℝ) (A := Matrix (Fin 2) (Fin 2) ℝ)] at hx
        rw [Set.mem_singleton_iff.mp hx, max_self, mul_one]
    rw [hcongr, cfc_const η⁻¹ (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.isHermitian_one.isSelfAdjoint,
      Algebra.algebraMap_eq_smul_one]
    norm_num [η]
  have hH_inv : ((1 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = (3 : ℝ) • 1 := by
    refine Matrix.inv_eq_right_inv ?_
    simp [smul_smul]
  have hxi_lt : newSampXi 1 1 1 δ η 2 sCard < 1 := by
    rw [newSampXi_def]
    have hlog8 : Real.log (2 * (2 : ℝ) / δ) < 3 := by
      have he8 : (8 : ℝ) < Real.exp 3 := by
        have h27 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        have hpow : (2.7 : ℝ) ^ 3 < Real.exp 1 ^ 3 := by gcongr
        have hexp3 : Real.exp 1 ^ 3 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
        linarith [show (8 : ℝ) < (2.7 : ℝ) ^ 3 by norm_num]
      rw [show 2 * (2 : ℝ) / δ = 8 by norm_num [δ], Real.log_lt_iff_lt_exp (by norm_num)]
      exact he8
    have hsqrt : Real.sqrt (Real.log (2 * (2 : ℝ) / δ) / (sCard : ℝ)) ≤ 1 / 8 := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      norm_num [sCard]
      linarith
    have hmul : η * (4 * 1 / 1) * Real.sqrt (Real.log (2 * (2 : ℝ) / δ) / (sCard : ℝ)) ≤ 3 / 2 := by
      nlinarith
    linarith
  refine ⟨fun x ↦ ?_, fun x ↦ by rw [hasMinHessianEig_iff, hhess_F x, Matrix.lambdaMin_one],
      hxi_lt, fun ω ↦ ?_, fun x₀ _ ω t ↦ ?_⟩
  · rw [hasComponentHessianBound_iff]
    intro i
    rw [Fin.eq_zero i, hhess_f0 x, Matrix.l2_opNorm_one]
  · rw [hsub_eq 0 ω, hH_eq, hcut, Matrix.lambdaMin_one, hH_inv]
    have hn1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - 1 * (3 : ℝ) • 1‖ = 2 := by
      rw [Matrix.one_mul, show (1 : Matrix (Fin 2) (Fin 2) ℝ) - (3 : ℝ) • 1 = (-2 : ℝ) • 1 by
        module, norm_smul, Matrix.l2_opNorm_one, mul_one, Real.norm_eq_abs, abs_neg]
      norm_num
    have hn2 : ‖(hessianMatrix (finiteSumObj f) 0 - (1 / 3 : ℝ) • 1) * (3 : ℝ) • 1‖ = 2 := by
      rw [hhess_F 0, show ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 / 3 : ℝ) • 1) * (3 : ℝ) • 1 =
        (2 : ℝ) • 1 by
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul]
          norm_num; module,
        norm_smul, Matrix.l2_opNorm_one, mul_one, Real.norm_eq_abs]
      norm_num
    refine ⟨?_, ?_⟩
    · rw [hn1]; norm_num [η]
    · rw [hn2]; exact hxi_lt.trans (by norm_num)
  · have hstep_eq : ∀ s : ℕ,
        (Nat.rec x₀ (fun k cur ↦
          cur - (newSampHessian (subsampledHessian f cur (ω k)) r η)⁻¹.toEuclideanLin
            (gradient (finiteSumObj f) cur)) s) = (-2 : ℝ) ^ s • x₀ := fun s ↦ by
      induction s with
      | zero => simp
      | succ k ih =>
        dsimp only
        rw [hsub_eq _ (ω k), hH_eq, hH_inv, hgradF, ih]
        simp_rw [map_smul, LinearMap.smul_apply, hone, smul_smul]
        rw [← sub_smul, pow_succ']
        congr 1; ring
    refine ⟨hstep_eq t, ?_⟩
    rw [hstep_eq t, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_of_nonneg (by norm_num)]

/-! ### 6. Note 6: Algorithm 5 Initialization, Step Size, and Output Specification -/

/-- Unrepaired Algorithm 5 single CG step using `α = ⟪r, r⟫ / ⟪d, A d⟫` (line 385). -/
def badAlg5Step {p : ℕ} (A H : Matrix (Fin p) (Fin p) ℝ)
    (state : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) :=
  let (z, r, d) := state
  let y := H⁻¹.toEuclideanLin r
  let denom := ⟪d, A.toEuclideanLin d⟫_ℝ
  let α := if denom = 0 then 0 else ⟪r, r⟫_ℝ / denom
  let z' := z + α • d
  let r' := r + α • A.toEuclideanLin d
  let y' := H⁻¹.toEuclideanLin r'
  let ry := ⟪r, y⟫_ℝ
  let β := if ry = 0 then 0 else ⟪r', y'⟫_ℝ / ry
  (z', r', -y' + β • d)

/-- **Note 6 counterexample**: on `F(x) = (1 / 2) ‖x‖ ^ 2` (`∇² F = 1`):
1. with isotropic preconditioner `H = (1 / 2 : ℝ) • 1` at `x = ![1, 0]`, repaired `precondCGNext`
   terminates in 1 step (`r₁ = 0`, `inexactResidual F x (-z₁) = 0`), whereas Algorithm 5 line 385's
   unpreconditioned `α₀ = ⟨r₀, r₀⟩ / ⟨d₀, A d₀⟩` leaves `r₁ = ![1 / 2, 0] ≠ 0`;
2. with `H = Matrix.diagonal ![1, 2]` at `x = ![1, 1]`, line 385 breaks the `H⁻¹`-conjugate
   orthogonality `⟪r₁, H⁻¹ r₀⟫ = 0` (`⟪r₁, y₀⟫ = -1 / 2 ≠ 0`), whereas `precondCGNext` preserves
   `⟪r₁, y₀⟫ = 0`;
3. with `H = 1` at `x = ![1, 0]` (`r₁ = 0 ≤ 1 / 2`), line 389 outputs `p_bad = -r₁ = 0` instead
   of `-z₁ = ![1, 0]`, giving Newton residual `‖inexactResidual F x (-r₁)‖ = 1 > 1 / 2` and
   leaving `x - p_bad = x` stationary. -/
theorem errata_alg5_cg_bugs :
    let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let H₁ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let init₁ := (0, gradient F x₁, -(H₁⁻¹.toEuclideanLin (gradient F x₁)))
    let x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let H₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let init₂ := (0, gradient F x₂, -(H₂⁻¹.toEuclideanLin (gradient F x₂)))
    let H₃ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let init₃ := (0, gradient F x₁, -(H₃⁻¹.toEuclideanLin (gradient F x₁)))
    H₁.PosDef ∧ H₂.PosDef ∧ H₃.PosDef ∧
      ((precondCGNext (hessianMatrix F x₁) H₁ init₁).2.1 = 0 ∧
        (badAlg5Step (hessianMatrix F x₁) H₁ init₁).2.1 ≠ 0) ∧
      (⟪(precondCGNext (hessianMatrix F x₂) H₂ init₂).2.1,
          H₂⁻¹.toEuclideanLin (gradient F x₂)⟫_ℝ = 0 ∧
        ⟪(badAlg5Step (hessianMatrix F x₂) H₂ init₂).2.1,
          H₂⁻¹.toEuclideanLin (gradient F x₂)⟫_ℝ ≠ 0) ∧
      (‖(precondCGNext (hessianMatrix F x₁) H₃ init₃).2.1‖ ≤ (1 / 2 : ℝ) ∧
        ‖inexactResidual F x₁ (-(precondCGNext (hessianMatrix F x₁) H₃ init₃).1)‖ = 0 ∧
        (1 / 2 : ℝ) <
          ‖inexactResidual F x₁ (-(precondCGNext (hessianMatrix F x₁) H₃ init₃).2.1)‖) := by
  dsimp only
  set F : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  set x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  set H₁ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  set x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  set H₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  set H₃ : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hone : ∀ v : EuclideanSpace ℝ (Fin 2),
      (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin v = v := fun v ↦ by
    ext i; simp [Matrix.toEuclideanLin]
  have hx₁ : ‖x₁‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [x₁, Fin.sum_univ_two]
  have hx₁_inner : ⟪x₁, x₁⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hx₁, one_pow]
  have hx₂_inner : ⟪x₂, x₂⟫_ℝ = 2 := by
    rw [real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
    simp [x₂, Fin.sum_univ_two]; norm_num
  have hH₁_pd : H₁.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hH₂_pd : H₂.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hH₃_pd : H₃.PosDef := Matrix.PosDef.one
  have hH₁_inv : H₁⁻¹ = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    simp [H₁, smul_smul]
  have hH₂_inv : H₂⁻¹ = Matrix.diagonal ![1, 1 / 2] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [show H₂ = Matrix.diagonal ![1, 2] from rfl, Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hH₃_inv : H₃⁻¹ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := inv_one
  have hdiag : (Matrix.diagonal ![(1 : ℝ), 1 / 2]).toEuclideanLin x₂ =
      WithLp.toLp 2 ![1, 1 / 2] := by
    ext i; fin_cases i <;> simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, x₂]
  have hi1 : ⟪x₂, WithLp.toLp 2 ![(1 : ℝ), 1 / 2]⟫_ℝ = 3 / 2 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, x₂,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hi2 : ⟪WithLp.toLp 2 ![(1 : ℝ), 1 / 2], WithLp.toLp 2 ![(1 : ℝ), 1 / 2]⟫_ℝ = 5 / 4 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  refine ⟨hH₁_pd, hH₂_pd, hH₃_pd, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · dsimp only [F]
    rw [precondCGNext_def, hess_half_norm_sq, grad_half_norm_sq, hH₁_inv]
    dsimp only
    rw [map_smul, LinearMap.smul_apply, hone, hone, inner_neg_left, inner_neg_right, neg_neg,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, hx₁_inner]
    norm_num; module
  · intro h0
    have h0_eval := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    dsimp only [badAlg5Step, F] at h0_eval
    rw [hess_half_norm_sq, grad_half_norm_sq, hH₁_inv, map_smul, LinearMap.smul_apply, hone, hone,
      inner_neg_left, inner_neg_right, neg_neg, real_inner_smul_left, real_inner_smul_right,
      hx₁_inner] at h0_eval
    simp [x₁] at h0_eval
    norm_num at h0_eval
  · dsimp only [F]
    rw [precondCGNext_def, hess_half_norm_sq, grad_half_norm_sq, hH₂_inv]
    dsimp only
    rw [hone, hdiag, inner_neg_left, inner_neg_right, neg_neg, hi1, hi2]
    norm_num
    rw [inner_add_left, inner_neg_left, inner_smul_left, hi1, hi2]
    norm_num
  · dsimp only [badAlg5Step, F]
    rw [hess_half_norm_sq, grad_half_norm_sq, hH₂_inv, hone, hdiag, inner_neg_left,
      inner_neg_right, neg_neg, hx₂_inner, hi2, inner_add_left, inner_smul_left, inner_neg_left,
      hi1, hi2]
    norm_num
  · dsimp only [F]
    rw [precondCGNext_def, hess_half_norm_sq, grad_half_norm_sq, hH₃_inv]
    dsimp only
    rw [hone, hone, inner_neg_left, inner_neg_right, neg_neg, hx₁_inner]
    norm_num
  · dsimp only [F]
    rw [precondCGNext_def, hess_half_norm_sq, grad_half_norm_sq, hH₃_inv]
    dsimp only
    rw [inexactResidual_def, hess_half_norm_sq, grad_half_norm_sq, hone, hone, hone,
      inner_neg_left, inner_neg_right, neg_neg, hx₁_inner]
    norm_num
  · dsimp only [F]
    rw [precondCGNext_def, hess_half_norm_sq, grad_half_norm_sq, hH₃_inv]
    dsimp only
    rw [inexactResidual_def, hess_half_norm_sq, grad_half_norm_sq, hone, hone, hone,
      inner_neg_left, inner_neg_right, neg_neg, hx₁_inner]
    norm_num [hx₁]

end Papers.arxiv_1608_02875

end

end
