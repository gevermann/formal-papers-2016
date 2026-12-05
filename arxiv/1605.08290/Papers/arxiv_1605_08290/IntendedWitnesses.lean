module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Sun and Lizhi Cheng,
   "A note on alternating minimization algorithms: Bregman frame", arXiv:1605.08290v1
   (Bregman_frames_for_alternating_minimization_algorithm.tex, 2016-05-25),
   https://arxiv.org/abs/1605.08290. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.GroupSparse
public import PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_1605_08290.Convergence
public import Papers.arxiv_1605_08290.HybridExample
public import Papers.arxiv_1605_08290.MultiBlockConvergence

import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Semialgebraic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Non-Degenerate Intended-Domain Witnesses for `arXiv:1605.08290v1`

Constructs concrete, non-degenerate (`dim ≥ 2`, `A ≠ 0`, coupled blocks, nonzero initialization)
intended-domain witnesses jointly inhabiting the main convergence theorems of `arXiv:1605.08290v1`:

- **Problem Eq. (2) under `PLAM-AM` (`exists_problem2_plamam_kl_witness`)**:
  on $\mathbb{R}^2 \times (\mathbb{R}^2 \oplus \mathbb{R}^2)$ with $A y = (y, y)$,
  $\lambda_1 = \lambda_2 = 1$, and stepsize $\alpha_k = 10$, jointly satisfying all hypotheses of
  `plamam_problem2_kl_tendsto`.
- **Two-block Bregman AM (`exists_bregmanAM_kl_witness`)**: on $\mathbb{R}^2 \times \mathbb{R}^2$
  with $H(y, z) = \|y - z\|_2^2$, $\ell_1$ regularizers, and constant PLAM Bregman kernels,
  jointly satisfying all hypotheses of `bregmanAM_kl_tendsto`.
- **Multi-block Bregman AM (`exists_multiBlock_kl_witness`)**: on $3$ coupled $2$-dimensional
  blocks $\prod_{i=0}^2 \mathbb{R}^2$ with chain coupling
  $H(x_0, x_1, x_2) = \frac{1}{2}\|x_0 - x_1\|_2^2 + \frac{1}{2}\|x_1 - x_2\|_2^2$,
  $\ell_1$ regularizers, and quadratic Bregman kernels, jointly satisfying all hypotheses of
  `multiBlock_kl_tendsto`.

## Main declarations

- `Papers.arxiv_1605_08290.exists_problem2_plamam_kl_witness`
- `Papers.arxiv_1605_08290.exists_bregmanAM_kl_witness`
- `Papers.arxiv_1605_08290.exists_multiBlock_kl_witness`

## Source correspondence

- `Bregman_frames_for_alternating_minimization_algorithm.tex` (`arXiv:1605.08290v1`):
  - Intended-domain inhabitation checks for Eq. (2) (`plamam_problem2_kl_tendsto`),
    Section 3.2 (`bregmanAM_kl_tendsto`), and Section 4 (`multiBlock_kl_tendsto`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1605_08290

open Filter Set Optimization
open scoped InnerProductSpace Topology

/-! ### Non-Degenerate Intended-Domain Witnesses -/

section IntendedDomainWitnesses

private lemma gradient_eq_of_hasFDerivAt_innerSL {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ} {u v : E}
    (h : HasFDerivAt φ (innerSL ℝ v) u) :
    gradient φ u = v := by
  rw [h.hasGradientAt.gradient]
  exact (InnerProductSpace.toDual ℝ E).injective (by
    rw [LinearIsometryEquiv.apply_symm_apply]
    ext w
    simp [InnerProductSpace.toDual_apply_apply])

private lemma isDefinableFun_piLp2_norm_sq {n m : ℕ}
    (L : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
    Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ
      (fun x : Fin n → ℝ ↦ ‖L x‖ ^ 2) := by
  have hsum := isDefinableFun_finset_sum Finset.univ
    (fun (i : Fin m) (x : Fin n → ℝ) ↦ (L x i) ^ 2) fun i _ ↦ by
      let L_i : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun x ↦ L x i, map_add' := fun a b ↦ by simp,
          map_smul' := fun c a ↦ by simp }
      have hc := isDefinableFun_linearMap_apply L_i
      exact (hc.mul hc).congr fun x _ ↦ by simp [L_i, sq]
  exact hsum.congr fun x _ ↦ by rw [EuclideanSpace.real_norm_sq_eq]

private lemma isDefinableFun_weightedL1_linear {n m : ℕ} (ω : ℝ)
    (L : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
    Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ
      (fun x : Fin n → ℝ ↦ Optimization.weightedL1 ω (L x)) := by
  have hsum := isDefinableFun_finset_sum Finset.univ
    (fun (i : Fin m) (x : Fin n → ℝ) ↦ |(L x) i|) fun i _ ↦
      (isDefinableFun_linearMap_apply
        { toFun := fun x ↦ L x i, map_add' := fun a b ↦ by simp,
          map_smul' := fun c a ↦ by simp }).abs
  exact ((Real.OMinimalStructure.IsDefinableFun.const
    (Real.OMinimalStructure.IsDefinable.univ Real.semialgebraicOMinimalStructure n) ω).mul
      hsum).congr fun x _ ↦ by
    rw [Optimization.weightedL1_def]

private lemma isMinOn_two_sq_add_l1_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    {ω : ℝ} (hω : 0 ≤ ω) (a b : E) (u_star : E) :
    IsMinOn (fun u : E ↦ ((1 / 2 * ‖u - a‖ ^ 2 + 1 / 2 * ‖u - b‖ ^ 2 : ℝ) : EReal) +
        (Optimization.weightedL1 ω (e u) : EReal)) Set.univ u_star ↔
      e u_star = EuclideanSpace.softThreshold (ω / 2) ((1 / 2 : ℝ) • (e a + e b)) := by
  let m := (1 / 2 : ℝ) • (e a + e b)
  have hsq : ∀ u : E,
      (1 / 2 : ℝ) * ‖u - a‖ ^ 2 + (1 / 2 : ℝ) * ‖u - b‖ ^ 2 =
        2 * ((1 / 2 : ℝ) * ‖m - e u‖ ^ 2) + (1 / 4 : ℝ) * ‖a - b‖ ^ 2 := fun u ↦ by
    have hna : ‖u - a‖ ^ 2 = ‖e u - e a‖ ^ 2 := by rw [← map_sub, e.norm_map]
    have hnb : ‖u - b‖ ^ 2 = ‖e u - e b‖ ^ 2 := by rw [← map_sub, e.norm_map]
    have hnab : ‖a - b‖ ^ 2 = ‖e a - e b‖ ^ 2 := by rw [← map_sub, e.norm_map]
    rw [hna, hnb, hnab, norm_sub_sq_real (e u) (e a), norm_sub_sq_real (e u) (e b),
      norm_sub_sq_real m (e u), norm_sub_sq_real (e a) (e b)]
    dsimp only [m]
    rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), mul_pow,
      norm_add_sq_real (e a) (e b), real_inner_smul_left, inner_add_left,
      real_inner_comm (e u) (e a), real_inner_comm (e u) (e b)]
    ring
  have hmin : IsMinOn (fun u : E ↦ ((1 / 2 * ‖u - a‖ ^ 2 + 1 / 2 * ‖u - b‖ ^ 2 : ℝ) : EReal) +
        (Optimization.weightedL1 ω (e u) : EReal)) Set.univ u_star ↔
      ∀ v' : EuclideanSpace ℝ ι,
        (1 / 2 : ℝ) * ‖m - e u_star‖ ^ 2 + (ω / 2) * ∑ i : ι, |e u_star i| ≤
          (1 / 2 : ℝ) * ‖m - v'‖ ^ 2 + (ω / 2) * ∑ i : ι, |v' i| := by
    rw [isMinOn_iff]
    constructor
    · intro h v'
      have hu := h (e.symm v') (Set.mem_univ _)
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, hsq u_star,
        hsq (e.symm v'), e.apply_symm_apply, Optimization.weightedL1_def,
        Optimization.weightedL1_def] at hu
      linarith
    · intro h u _
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, hsq u_star, hsq u,
        Optimization.weightedL1_def, Optimization.weightedL1_def]
      linarith [h (e u)]
  rw [hmin, EuclideanSpace.proximal_le_forall_iff_eq_softThreshold (div_nonneg hω zero_le_two)]

private lemma isMinOn_three_sq_add_l1_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι] (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    {ω : ℝ} (hω : 0 ≤ ω) (a b c : E) (u_star : E) :
    IsMinOn (fun u : E ↦
        ((1 / 2 * ‖u - a‖ ^ 2 + 1 / 2 * ‖u - b‖ ^ 2 + 1 / 2 * ‖u - c‖ ^ 2 : ℝ) : EReal) +
        (Optimization.weightedL1 ω (e u) : EReal)) Set.univ u_star ↔
      e u_star = EuclideanSpace.softThreshold (ω / 3) ((1 / 3 : ℝ) • (e a + e b + e c)) := by
  let m := (1 / 3 : ℝ) • (e a + e b + e c)
  have hsq : ∀ u : E,
      (1 / 2 : ℝ) * ‖u - a‖ ^ 2 + (1 / 2 : ℝ) * ‖u - b‖ ^ 2 + (1 / 2 : ℝ) * ‖u - c‖ ^ 2 =
        3 * ((1 / 2 : ℝ) * ‖m - e u‖ ^ 2) +
          (1 / 6 : ℝ) * (‖a - b‖ ^ 2 + ‖b - c‖ ^ 2 + ‖c - a‖ ^ 2) := fun u ↦ by
    have hna : ‖u - a‖ ^ 2 = ‖e u - e a‖ ^ 2 := by rw [← map_sub, e.norm_map]
    have hnb : ‖u - b‖ ^ 2 = ‖e u - e b‖ ^ 2 := by rw [← map_sub, e.norm_map]
    have hnc : ‖u - c‖ ^ 2 = ‖e u - e c‖ ^ 2 := by rw [← map_sub, e.norm_map]
    have h1 : ‖a - b‖ ^ 2 = ‖e a - e b‖ ^ 2 := by rw [← map_sub, e.norm_map]
    have h2 : ‖b - c‖ ^ 2 = ‖e b - e c‖ ^ 2 := by rw [← map_sub, e.norm_map]
    have h3 : ‖c - a‖ ^ 2 = ‖e c - e a‖ ^ 2 := by rw [← map_sub, e.norm_map]
    rw [hna, hnb, hnc, h1, h2, h3, norm_sub_sq_real (e u) (e a), norm_sub_sq_real (e u) (e b),
      norm_sub_sq_real (e u) (e c), norm_sub_sq_real m (e u), norm_sub_sq_real (e a) (e b),
      norm_sub_sq_real (e b) (e c), norm_sub_sq_real (e c) (e a)]
    dsimp only [m]
    rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 3), mul_pow,
      norm_add_sq_real (e a + e b) (e c), norm_add_sq_real (e a) (e b),
      real_inner_smul_left, inner_add_left, inner_add_left, inner_add_left,
      real_inner_comm (e u) (e a), real_inner_comm (e u) (e b), real_inner_comm (e u) (e c),
      real_inner_comm (e c) (e a)]
    ring
  have hmin : IsMinOn (fun u : E ↦
        ((1 / 2 * ‖u - a‖ ^ 2 + 1 / 2 * ‖u - b‖ ^ 2 + 1 / 2 * ‖u - c‖ ^ 2 : ℝ) : EReal) +
        (Optimization.weightedL1 ω (e u) : EReal)) Set.univ u_star ↔
      ∀ v' : EuclideanSpace ℝ ι,
        (1 / 2 : ℝ) * ‖m - e u_star‖ ^ 2 + (ω / 3) * ∑ i : ι, |e u_star i| ≤
          (1 / 2 : ℝ) * ‖m - v'‖ ^ 2 + (ω / 3) * ∑ i : ι, |v' i| := by
    rw [isMinOn_iff]
    constructor
    · intro h v'
      have hu := h (e.symm v') (Set.mem_univ _)
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, hsq u_star,
        hsq (e.symm v'), e.apply_symm_apply, Optimization.weightedL1_def,
        Optimization.weightedL1_def] at hu
      linarith
    · intro h u _
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, hsq u_star, hsq u,
        Optimization.weightedL1_def, Optimization.weightedL1_def]
      linarith [h (e u)]
  rw [hmin, EuclideanSpace.proximal_le_forall_iff_eq_softThreshold
    (div_nonneg hω (by norm_num))]

/-- Non-degenerate intended-domain witness for `plamam_problem2_kl_tendsto`: on
$\mathbb{R}^2 \times (\mathbb{R}^2 \oplus \mathbb{R}^2)$ with nonzero coupling operator
$A y = (y, y)$, weights $\lambda_1 = \lambda_2 = 1$, stepsize $\alpha_k = 10$, and nonzero
non-stationary initialization, all hypotheses of `plamam_problem2_kl_tendsto` are jointly
satisfied and produce a finite-length convergent sequence toward a limiting critical point of
`problem2Obj`. -/
theorem exists_problem2_plamam_kl_witness :
    ∃ (A : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)))
      (y : ℕ → EuclideanSpace ℝ (Fin 2))
      (z : ℕ → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2))),
      A ≠ 0 ∧ y 0 ≠ 0 ∧ z 0 ≠ 0 ∧
      WithLp.toLp 2 (y 1, z 1) ≠ WithLp.toLp 2 (y 0, z 0) ∧
      (∃ ν_min > (0 : ℝ), 2 * ‖A‖ ^ 2 + ν_min ≤ (10 : ℝ)) ∧
      IsPLAMAMSeq (problem2H A) (fun p ↦ (2 : ℝ) • A.adjoint (A p.1 - p.2))
        (fun u ↦ (Optimization.weightedL1 1 u : EReal))
        (fun v ↦ (Optimization.weightedGroupL21 1 v : EReal)) (fun _ ↦ 10) y z ∧
      Summable (fun k ↦ ‖WithLp.toLp 2 (y (k + 1), z (k + 1)) - WithLp.toLp 2 (y k, z k)‖) ∧
      ∃ x_star : WithLp 2 (EuclideanSpace ℝ (Fin 2) ×
          PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2))),
        Tendsto (fun k ↦ WithLp.toLp 2 (y k, z k)) atTop (𝓝 x_star) ∧
        (0 : WithLp 2 (EuclideanSpace ℝ (Fin 2) ×
            PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2))) →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff (problem2Obj A 1 1) x_star := by
  let A_lin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) :=
    { toFun := fun u ↦ WithLp.toLp 2 ![u, u]
      map_add' := fun a b ↦ by ext i j; fin_cases i <;> simp
      map_smul' := fun c a ↦ by ext i j; fin_cases i <;> simp }
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) :=
    { toLinearMap := A_lin
      cont := A_lin.continuous_of_finiteDimensional }
  have hA_ne : A ≠ 0 := fun h ↦ by
    have hv := DFunLike.congr_fun h (WithLp.toLp 2 ![1, 0])
    have h0 := congr_arg (fun w : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) ↦ w 0 0) hv
    norm_num [A, A_lin] at h0
  have hA_norm : ‖A‖ ≤ Real.sqrt 2 := by
    refine ContinuousLinearMap.opNorm_le_bound A (Real.sqrt_nonneg 2) fun u ↦ ?_
    have hsq : ‖A u‖ ^ 2 ≤ (Real.sqrt 2 * ‖u‖) ^ 2 := by
      have hAu : ‖A u‖ ^ 2 = 2 * ‖u‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        change ‖u‖ ^ 2 + ‖u‖ ^ 2 = 2 * ‖u‖ ^ 2
        ring
      rw [hAu, mul_pow, Real.sq_sqrt zero_le_two]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg _))).1 hsq
  let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  let z₀ : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) :=
    WithLp.toLp 2 ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
  have hy₀_ne : y₀ ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h
    norm_num [y₀] at h0
  have hz₀_ne : z₀ ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun w : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) ↦ w 0 0) h
    norm_num [z₀] at h0
  obtain ⟨y, z, hy0, hz0, hseq⟩ :=
    exists_isPLAMAMSeq_problem2 A zero_le_one zero_le_one (α := fun _ ↦ 10) (fun _ ↦ by norm_num)
      y₀ z₀
  have hstep_ne : WithLp.toLp 2 (y 1, z 1) ≠ WithLp.toLp 2 (y 0, z 0) := fun h ↦ by
    have hp := WithLp.toLp_injective 2 h
    have hy10 : y 1 = y₀ := (Prod.ext_iff.1 hp).1.trans hy0
    have hz10 : z 1 = z₀ := (Prod.ext_iff.1 hp).2.trans hz0
    have hz_eq := ((isPLAMAMSeq_problem2_iff_eq_softThreshold A zero_le_one zero_le_one
      (α := fun _ ↦ 10) (fun _ ↦ by norm_num) y z).1 hseq 0).2
    rw [hy10, hz10] at hz_eq
    have hnorm_gt : (1 / 2 : ℝ) < ‖(A y₀) 0‖ := by
      have hAy₀ : (A y₀) 0 = y₀ := rfl
      rw [hAy₀]
      have hsq : (1 / 2 : ℝ) ^ 2 < ‖y₀‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        norm_num [y₀]
      nlinarith [norm_nonneg y₀]
    have hpos : 0 < ‖(A y₀) 0‖ := by linarith
    have hcoord := congr_arg (fun w : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) ↦
      w 0 1) hz_eq
    rw [Optimization.blockSoftThreshold_apply_of_lt_norm (A y₀) hnorm_gt hpos] at hcoord
    have hlhs : z₀ 0 1 = 0 := rfl
    have hrhs : (((1 : ℝ) - (1 : ℝ) / 2 / ‖(A y₀) 0‖) • (A y₀) 0) 1 =
        (1 - (1 / 2 : ℝ) / ‖(A y₀) 0‖) * 2 := rfl
    rw [hlhs, hrhs] at hcoord
    have hdiv_lt : (1 / 2 : ℝ) / ‖(A y₀) 0‖ < 1 := (div_lt_one hpos).2 hnorm_gt
    linarith
  have hα_lb : ∀ k : ℕ, 2 * ‖A‖ ^ 2 + 1 ≤ (10 : ℝ) := fun _ ↦ by
    have hsq : ‖A‖ ^ 2 ≤ 2 := by
      simpa [Real.sq_sqrt zero_le_two] using
        pow_le_pow_left₀ (norm_nonneg A) hA_norm 2
    linarith
  obtain ⟨hsumm, x_star, hx_lim, hcrit⟩ :=
    plamam_problem2_kl_tendsto A zero_lt_one zero_lt_one zero_lt_one
      hα_lb (fun _ ↦ le_rfl) hseq
  exact ⟨A, y, z, hA_ne, hy0 ▸ hy₀_ne, hz0 ▸ hz₀_ne, hstep_ne, ⟨1, zero_lt_one, hα_lb 0⟩,
    hseq, hsumm, x_star, hx_lim, hcrit⟩

/-- Non-degenerate intended-domain witness for `bregmanAM_kl_tendsto`: on
`EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)` with `H(y, z) = ‖y - z‖_2^2`,
`f = weightedL1 1`, `g = weightedL1 1`, constant PLAM Bregman kernels (`α = β = 10`), and nonzero
non-stationary initialization, all hypotheses of `bregmanAM_kl_tendsto` are jointly satisfied. -/
theorem exists_bregmanAM_kl_witness :
    let Y := EuclideanSpace ℝ (Fin 2)
    let H : Y × Y → ℝ := fun p ↦ ‖p.1 - p.2‖ ^ 2
    let g₁ : Y × Y → Y := fun p ↦ (2 : ℝ) • (p.1 - p.2)
    let g₂ : Y × Y → Y := fun p ↦ (2 : ℝ) • (p.2 - p.1)
    let f : Y → EReal := fun u ↦ (Optimization.weightedL1 1 u : EReal)
    ∃ (y z : ℕ → Y) (φ ψ : ℕ → Y → ℝ),
      y 0 ≠ 0 ∧ z 0 ≠ 0 ∧
      WithLp.toLp 2 (y 1, z 1) ≠ WithLp.toLp 2 (y 0, z 0) ∧
      IsBregmanAMSeq H f f φ ψ y z ∧
      (∀ u, f u ≠ ⊥) ∧ (∃ u₀, f u₀ ≠ ⊤) ∧ LowerSemicontinuous f ∧
      (∀ p, ContDiffAt ℝ 1 H p) ∧
      (∀ p, HasFDerivAt H
        ((innerSL ℝ (g₁ p)).comp (.fst ℝ Y Y) + (innerSL ℝ (g₂ p)).comp (.snd ℝ Y Y)) p) ∧
      (∀ k, StrongConvexOn Set.univ 8 (φ k) ∧ StrongConvexOn Set.univ 8 (ψ k)) ∧
      (∀ k u, DifferentiableAt ℝ (φ k) u) ∧
      (∀ k v, DifferentiableAt ℝ (ψ k) v) ∧
      (∀ k u₁ u₂, ‖gradient (φ k) u₁ - gradient (φ k) u₂‖ ≤ 12 * ‖u₁ - u₂‖) ∧
      (∀ k v₁ v₂, ‖gradient (ψ k) v₁ - gradient (ψ k) v₂‖ ≤ 12 * ‖v₁ - v₂‖) ∧
      (∀ s : Set (Y × Y), Bornology.IsBounded s →
        ∃ L_y ≥ (0 : ℝ), ∀ u ∈ s, ∀ v ∈ s, ‖g₁ u - g₁ v‖ ≤ L_y * ‖u - v‖) ∧
      VariationalAnalysis.IsSubdiffKLFun (twoBlockCompositeObj f H f) ∧
      Bornology.IsBounded (Set.range fun k ↦ WithLp.toLp 2 (y k, z k)) ∧
      Summable (fun k ↦ ‖WithLp.toLp 2 (y (k + 1), z (k + 1)) - WithLp.toLp 2 (y k, z k)‖) ∧
      ∃ x_star : WithLp 2 (Y × Y),
        Tendsto (fun k ↦ WithLp.toLp 2 (y k, z k)) atTop (𝓝 x_star) ∧
        (0 : WithLp 2 (Y × Y) →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff (twoBlockCompositeObj f H f) x_star := by
  intro Y H g₁ g₂ f
  let step : Y × Y → Y × Y := fun p ↦
    let yNext := EuclideanSpace.softThreshold (1 / 10) (p.1 - (1 / 10 : ℝ) • g₁ p)
    let zNext := EuclideanSpace.softThreshold (1 / 10) (p.2 - (1 / 10 : ℝ) • g₂ (yNext, p.2))
    (yNext, zNext)
  let seq : ℕ → Y × Y :=
    Nat.rec (WithLp.toLp 2 ![1, 2], WithLp.toLp 2 ![-1, 1]) (fun _ ↦ step)
  let y : ℕ → Y := fun k ↦ (seq k).1
  let z : ℕ → Y := fun k ↦ (seq k).2
  let φ : ℕ → Y → ℝ := fun k u ↦ (10 / 2 : ℝ) * ‖u‖ ^ 2 - H (u, z k)
  let ψ : ℕ → Y → ℝ := fun k v ↦ (10 / 2 : ℝ) * ‖v‖ ^ 2 - H (y (k + 1), v)
  have hH_c1 : ∀ p : Y × Y, ContDiffAt ℝ 1 H p := fun p ↦ by
    let L : (Y × Y) →L[ℝ] Y := .fst ℝ Y Y - .snd ℝ Y Y
    have heq : H = fun q ↦ ⟪L q, L q⟫_ℝ := funext fun q ↦ by
      dsimp only [H, L]
      rw [sub_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        real_inner_self_eq_norm_sq]
    rw [heq]
    exact (L.contDiff.inner ℝ L.contDiff).contDiffAt
  have hH_grad : ∀ p : Y × Y, HasFDerivAt H
      ((innerSL ℝ (g₁ p)).comp (.fst ℝ Y Y) + (innerSL ℝ (g₂ p)).comp (.snd ℝ Y Y)) p := by
    intro p
    let L : (Y × Y) →L[ℝ] Y := .fst ℝ Y Y - .snd ℝ Y Y
    have hcomp := (hasStrictFDerivAt_norm_sq (L p)).hasFDerivAt.comp p L.hasFDerivAt
    refine hcomp.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro q
    simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', innerSL_apply_apply, smul_apply,
      nsmul_eq_mul, real_inner_smul_left, L, sub_apply, g₁, g₂, Nat.cast_ofNat]
    simp only [inner_sub_left, inner_sub_right]
    ring
  have hH₁ : ∀ w u : Y, HasFDerivAt (fun x ↦ H (x, w)) (innerSL ℝ (g₁ (u, w))) u := fun w u ↦ by
    have hc := (hH_grad (u, w)).comp u
      ((hasFDerivAt_id (𝕜 := ℝ) u).prodMk (hasFDerivAt_const (𝕜 := ℝ) w u))
    refine hc.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      zero_apply, innerSL_apply_apply, inner_zero_right, add_zero]
  have hH₂ : ∀ u w : Y, HasFDerivAt (fun x ↦ H (u, x)) (innerSL ℝ (g₂ (u, w))) w := fun u w ↦ by
    have hc := (hH_grad (u, w)).comp w
      ((hasFDerivAt_const (𝕜 := ℝ) u w).prodMk (hasFDerivAt_id (𝕜 := ℝ) w))
    refine hc.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      zero_apply, innerSL_apply_apply, inner_zero_right, zero_add]
  have hplam : IsPLAMSeq g₁ g₂ f f (fun _ ↦ 10) (fun _ ↦ 10) y z := by
    intro k
    constructor
    · let w := y k - (1 / 10 : ℝ) • g₁ (y k, z k)
      have hmin : IsMinOn (fun u : Y ↦
            ((⟪g₁ (y k, z k), u - y k⟫_ℝ + 10 / 2 * ‖u - y k‖ ^ 2 : ℝ) : EReal) + f u)
          Set.univ (y (k + 1)) ↔
          ∀ u : Y, (1 / 2 : ℝ) * ‖w - y (k + 1)‖ ^ 2 + (1 / 10 : ℝ) * ∑ i : Fin 2, |y (k + 1) i| ≤
            (1 / 2 : ℝ) * ‖w - u‖ ^ 2 + (1 / 10 : ℝ) * ∑ i : Fin 2, |u i| := by
        rw [isMinOn_iff]
        refine forall_congr' fun u ↦ ?_
        simp only [Set.mem_univ, forall_true_left, f, ← EReal.coe_add, EReal.coe_le_coe_iff,
          Optimization.weightedL1_def,
          proximal_lin_sq_eq (by norm_num : (0 : ℝ) < 10) (y k) (g₁ (y k, z k))]
        constructor
        · intro h; linarith
        · intro h; linarith
      rw [hmin]
      exact (EuclideanSpace.proximal_le_forall_iff_eq_softThreshold (by norm_num) _ _).2 rfl
    · let w := z k - (1 / 10 : ℝ) • g₂ (y (k + 1), z k)
      have hmin : IsMinOn (fun v : Y ↦
            ((⟪g₂ (y (k + 1), z k), v - z k⟫_ℝ + 10 / 2 * ‖v - z k‖ ^ 2 : ℝ) : EReal) + f v)
          Set.univ (z (k + 1)) ↔
          ∀ v : Y, (1 / 2 : ℝ) * ‖w - z (k + 1)‖ ^ 2 + (1 / 10 : ℝ) * ∑ i : Fin 2, |z (k + 1) i| ≤
            (1 / 2 : ℝ) * ‖w - v‖ ^ 2 + (1 / 10 : ℝ) * ∑ i : Fin 2, |v i| := by
        rw [isMinOn_iff]
        refine forall_congr' fun v ↦ ?_
        simp only [Set.mem_univ, forall_true_left, f, ← EReal.coe_add, EReal.coe_le_coe_iff,
          Optimization.weightedL1_def,
          proximal_lin_sq_eq (by norm_num : (0 : ℝ) < 10) (z k) (g₂ (y (k + 1), z k))]
        constructor
        · intro h; linarith
        · intro h; linarith
      rw [hmin]
      exact (EuclideanSpace.proximal_le_forall_iff_eq_softThreshold (by norm_num) _ _).2 rfl
  have hbreq : IsBregmanAMSeq H f f φ ψ y z :=
    (isBregmanAMSeq_plam_iff_isPLAMSeq f f (fun _ ↦ 10) (fun _ ↦ 10) y z hH₁ hH₂).2 hplam
  have hg₁_lip_fst : ∀ w u₁ u₂ : Y, ‖g₁ (u₁, w) - g₁ (u₂, w)‖ ≤ 2 * ‖u₁ - u₂‖ :=
    fun w u₁ u₂ ↦ by
      rw [show g₁ (u₁, w) - g₁ (u₂, w) = (2 : ℝ) • (u₁ - u₂) by dsimp [g₁]; module,
        norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hg₂_lip_snd : ∀ u w₁ w₂ : Y, ‖g₂ (u, w₁) - g₂ (u, w₂)‖ ≤ 2 * ‖w₁ - w₂‖ :=
    fun u w₁ w₂ ↦ by
      rw [show g₂ (u, w₁) - g₂ (u, w₂) = (2 : ℝ) • (w₁ - w₂) by dsimp [g₂]; module,
        norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hφ_sc : ∀ k, StrongConvexOn Set.univ 8 (φ k) := fun k ↦ by
    have hsc := strongConvexOn_plamKernel (L := 2) (α := 10)
      (fun u ↦ hH₁ (z k) u) (hg₁_lip_fst (z k))
    rwa [show (10 - 2 : ℝ) = 8 by norm_num] at hsc
  have hψ_sc : ∀ k, StrongConvexOn Set.univ 8 (ψ k) := fun k ↦ by
    have hsc := strongConvexOn_plamKernel (L := 2) (α := 10)
      (fun v ↦ hH₂ (y (k + 1)) v) (hg₂_lip_snd (y (k + 1)))
    rwa [show (10 - 2 : ℝ) = 8 by norm_num] at hsc
  have hφ_diff : ∀ k u, DifferentiableAt ℝ (φ k) u := fun k u ↦ by
    have hq : DifferentiableAt ℝ (fun w : Y ↦ (10 / 2 : ℝ) * ‖w‖ ^ 2) u := by
      have h1 :=
        ((hasStrictFDerivAt_norm_sq u).hasFDerivAt.const_smul (10 / 2 : ℝ)).differentiableAt
      convert h1 using 1
    exact hq.sub (hH₁ (z k) u).differentiableAt
  have hψ_diff : ∀ k v, DifferentiableAt ℝ (ψ k) v := fun k v ↦ by
    have hq : DifferentiableAt ℝ (fun w : Y ↦ (10 / 2 : ℝ) * ‖w‖ ^ 2) v := by
      have h1 :=
        ((hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_smul (10 / 2 : ℝ)).differentiableAt
      convert h1 using 1
    exact hq.sub (hH₂ (y (k + 1)) v).differentiableAt
  have hL_φ : ∀ k u₁ u₂, ‖gradient (φ k) u₁ - gradient (φ k) u₂‖ ≤ 12 * ‖u₁ - u₂‖ :=
    fun k u₁ u₂ ↦ by
      have hgrad : ∀ u : Y, gradient (φ k) u = (10 : ℝ) • u - g₁ (u, z k) := fun u ↦ by
        have hq : HasFDerivAt (fun w : Y ↦ (10 / 2 : ℝ) * ‖w‖ ^ 2)
            (innerSL ℝ ((10 : ℝ) • u)) u := by
          have h1 := (hasFDerivAt_half_norm_sq u).const_smul (10 : ℝ)
          convert h1 using 1
          · ext w; simp only [Pi.smul_apply, smul_eq_mul]; ring
          · ext v; simp [innerSL_apply_apply]
        have hfd := hq.sub (hH₁ (z k) u)
        rw [show innerSL ℝ ((10 : ℝ) • u) - innerSL ℝ (g₁ (u, z k)) =
          innerSL ℝ ((10 : ℝ) • u - g₁ (u, z k)) from by ext v; simp [innerSL_apply_apply]] at hfd
        exact gradient_eq_of_hasFDerivAt_innerSL hfd
      rw [hgrad u₁, hgrad u₂]
      have hL := lipschitz_gradient_plamKernel (α := 10) (hg₁_lip_fst (z k)) u₁ u₂
      rwa [show |(10 : ℝ)| + 2 = 12 by norm_num] at hL
  have hL_ψ : ∀ k v₁ v₂, ‖gradient (ψ k) v₁ - gradient (ψ k) v₂‖ ≤ 12 * ‖v₁ - v₂‖ :=
    fun k v₁ v₂ ↦ by
      have hgrad : ∀ v : Y, gradient (ψ k) v = (10 : ℝ) • v - g₂ (y (k + 1), v) := fun v ↦ by
        have hq : HasFDerivAt (fun w : Y ↦ (10 / 2 : ℝ) * ‖w‖ ^ 2)
            (innerSL ℝ ((10 : ℝ) • v)) v := by
          have h1 := (hasFDerivAt_half_norm_sq v).const_smul (10 : ℝ)
          convert h1 using 1
          · ext w; simp only [Pi.smul_apply, smul_eq_mul]; ring
          · ext a; simp [innerSL_apply_apply]
        have hfd := hq.sub (hH₂ (y (k + 1)) v)
        rw [show innerSL ℝ ((10 : ℝ) • v) - innerSL ℝ (g₂ (y (k + 1), v)) =
          innerSL ℝ ((10 : ℝ) • v - g₂ (y (k + 1), v)) from by
            ext a; simp [innerSL_apply_apply]] at hfd
        exact gradient_eq_of_hasFDerivAt_innerSL hfd
      rw [hgrad v₁, hgrad v₂]
      have hL := lipschitz_gradient_plamKernel (α := 10) (hg₂_lip_snd (y (k + 1))) v₁ v₂
      rwa [show |(10 : ℝ)| + 2 = 12 by norm_num] at hL
  have hbdd : Bornology.IsBounded (Set.range fun k ↦ WithLp.toLp 2 (y k, z k)) := by
    let Φ := twoBlockCompositeObj f H f
    let C : ℝ := (Φ (WithLp.toLp 2 (y 0, z 0))).toReal
    have hC_eq : Φ (WithLp.toLp 2 (y 0, z 0)) = (C : EReal) := by
      change twoBlockCompositeObj f H f (WithLp.toLp 2 (y 0, z 0)) =
        ((twoBlockCompositeObj f H f (WithLp.toLp 2 (y 0, z 0))).toReal : EReal)
      rw [twoBlockCompositeObj_apply]
      dsimp only [f]
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.toReal_coe]
    have hdesc_mono : ∀ k, Φ (WithLp.toLp 2 (y (k + 1), z (k + 1))) ≤
        Φ (WithLp.toLp 2 (y k, z k)) := fun k ↦ by
      have hm := bregmanAM_monotone_descent hbreq
        (fun j ↦ strongConvexOn_zero.mp ((hφ_sc j).mono (by norm_num)))
        (fun j ↦ strongConvexOn_zero.mp ((hψ_sc j).mono (by norm_num)))
        (fun j ↦ hφ_diff j (y j)) (fun j ↦ hψ_diff j (z j)) k
      exact hm.1.trans hm.2
    have hle_C : ∀ k, Φ (WithLp.toLp 2 (y k, z k)) ≤ (C : EReal) := fun k ↦ by
      rw [← hC_eq]
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact (hdesc_mono k).trans ih
    rw [Metric.isBounded_iff_subset_closedBall (0 : WithLp 2 (Y × Y))]
    refine ⟨Real.sqrt (2 * (max C 0) ^ 2), ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hk := hle_C k
    change twoBlockCompositeObj f H f (WithLp.toLp 2 (y k, z k)) ≤ (C : EReal) at hk
    rw [twoBlockCompositeObj_apply, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hk
    have hw_y := Optimization.weightedL1_nonneg zero_le_one (y k)
    have hw_z := Optimization.weightedL1_nonneg zero_le_one (z k)
    have hH_nn : 0 ≤ H (y k, z k) := sq_nonneg _
    have hy_sum : ∑ i : Fin 2, |y k i| ≤ max C 0 := by
      have h1 : Optimization.weightedL1 1 (y k) ≤ max C 0 := by linarith [le_max_left C 0]
      simpa [Optimization.weightedL1_def] using h1
    have hz_sum : ∑ i : Fin 2, |z k i| ≤ max C 0 := by
      have h1 : Optimization.weightedL1 1 (z k) ≤ max C 0 := by linarith [le_max_left C 0]
      simpa [Optimization.weightedL1_def] using h1
    have hy_norm : ‖y k‖ ≤ max C 0 := by
      have hsq : ‖y k‖ ^ 2 ≤ (∑ i : Fin 2, |y k i|) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        calc ∑ i : Fin 2, y k i ^ 2
            = ∑ i : Fin 2, |y k i| ^ 2 := Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
          _ ≤ (∑ i : Fin 2, |y k i|) ^ 2 :=
              Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg _
      exact ((sq_le_sq₀ (norm_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).1 hsq).trans hy_sum
    have hz_norm : ‖z k‖ ≤ max C 0 := by
      have hsq : ‖z k‖ ^ 2 ≤ (∑ i : Fin 2, |z k i|) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        calc ∑ i : Fin 2, z k i ^ 2
            = ∑ i : Fin 2, |z k i| ^ 2 := Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
          _ ≤ (∑ i : Fin 2, |z k i|) ^ 2 :=
              Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg _
      exact ((sq_le_sq₀ (norm_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).1 hsq).trans hz_sum
    refine Real.le_sqrt_of_sq_le ?_
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖y k‖ ^ 2 + ‖z k‖ ^ 2 ≤ 2 * (max C 0) ^ 2
    nlinarith [pow_le_pow_left₀ (norm_nonneg (y k)) hy_norm 2,
      pow_le_pow_left₀ (norm_nonneg (z k)) hz_norm 2]
  have hkl : VariationalAnalysis.IsSubdiffKLFun (twoBlockCompositeObj f H f) := by
    let eLin : (Fin 4 → ℝ) ≃ₗ[ℝ] WithLp 2 (Y × Y) :=
      { toFun := fun x ↦ WithLp.toLp 2
          (WithLp.toLp 2 ![x 0, x 1], WithLp.toLp 2 ![x 2, x 3])
        map_add' := fun _ _ ↦ by
          apply WithLp.ofLp_injective
          refine Prod.ext ?_ ?_ <;> (ext i; fin_cases i <;> rfl)
        map_smul' := fun _ _ ↦ by
          apply WithLp.ofLp_injective
          refine Prod.ext ?_ ?_ <;> (ext i; fin_cases i <;> rfl)
        invFun := fun p ↦ ![p.fst 0, p.fst 1, p.snd 0, p.snd 1]
        left_inv := fun x ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun p ↦ by
          apply WithLp.ofLp_injective
          ext i <;> fin_cases i <;> rfl }
    let e : (Fin 4 → ℝ) ≃L[ℝ] WithLp 2 (Y × Y) :=
      { toLinearEquiv := eLin
        continuous_toFun := eLin.toLinearMap.continuous_of_finiteDimensional
        continuous_invFun := eLin.symm.toLinearMap.continuous_of_finiteDimensional }
    refine VariationalAnalysis.isSubdiffKLFun_of_isSemialgebraicEReal_comp e ?_
    have h1 := isSemialgebraicEReal_of_isDefinableFun (isDefinableFun_weightedL1_linear 1
      { toFun := fun x ↦ (e x).fst, map_add' := fun _ _ ↦ by simp,
        map_smul' := fun _ _ ↦ by simp })
    have h2 := isSemialgebraicEReal_of_isDefinableFun (isDefinableFun_piLp2_norm_sq
      { toFun := fun x ↦ (e x).fst - (e x).snd, map_add' := fun _ _ ↦ by simp; abel,
        map_smul' := fun _ _ ↦ by simp; module })
    have h3 := isSemialgebraicEReal_of_isDefinableFun (isDefinableFun_weightedL1_linear 1
      { toFun := fun x ↦ (e x).snd, map_add' := fun _ _ ↦ by simp,
        map_smul' := fun _ _ ↦ by simp })
    have hcomp : (twoBlockCompositeObj f H f ∘ e) =
        fun x ↦ (Optimization.weightedL1 1 (e x).fst : EReal) + (‖(e x).fst - (e x).snd‖ ^ 2 : ℝ) +
          (Optimization.weightedL1 1 (e x).snd : EReal) := by
      ext x
      simp only [Function.comp_apply, twoBlockCompositeObj_def, f, H]
    rw [hcomp]
    exact VariationalAnalysis.isSemialgebraicEReal_add
      (VariationalAnalysis.isSemialgebraicEReal_add h1 h2) h3
  have hg₁_lip_bdd : ∀ s : Set (Y × Y), Bornology.IsBounded s →
      ∃ L_y ≥ (0 : ℝ), ∀ u ∈ s, ∀ v ∈ s, ‖g₁ u - g₁ v‖ ≤ L_y * ‖u - v‖ :=
    fun _ _ ↦ ⟨4, by norm_num, fun p _ q _ ↦ by
      rw [show g₁ p - g₁ q = (2 : ℝ) • ((p.1 - q.1) - (p.2 - q.2)) by dsimp [g₁]; module,
        norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hpq1 : ‖p.1 - q.1‖ ≤ ‖p - q‖ := norm_fst_le (p - q)
      have hpq2 : ‖p.2 - q.2‖ ≤ ‖p - q‖ := norm_snd_le (p - q)
      linarith [norm_sub_le (p.1 - q.1) (p.2 - q.2)]⟩
  have hf_lsc : LowerSemicontinuous f :=
    (continuous_coe_real_ereal.comp (Optimization.continuous_weightedL1 1)).lowerSemicontinuous
  obtain ⟨hsumm, x_star, hx_lim, hcrit⟩ :=
    bregmanAM_kl_tendsto hbreq
      (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_bot _)
      ⟨0, EReal.coe_ne_top _⟩ ⟨0, EReal.coe_ne_top _⟩
      hf_lsc hf_lsc
      hH_c1 hH_grad hφ_sc hψ_sc hφ_diff hψ_diff (by norm_num : (0 : ℝ) < 8)
      (fun _ ↦ by norm_num) hL_φ hL_ψ (fun _ ↦ ⟨le_rfl, le_rfl⟩)
      hg₁_lip_bdd hkl hbdd
  have hy0 : y 0 ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun w : Y ↦ w 0) h
    norm_num [y, seq] at h0
  have hz0 : z 0 ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun w : Y ↦ w 0) h
    norm_num [z, seq] at h0
  have hstep_ne : WithLp.toLp 2 (y 1, z 1) ≠ WithLp.toLp 2 (y 0, z 0) := fun h ↦ by
    have hy10 : y 1 = y 0 := (Prod.ext_iff.1 (WithLp.toLp_injective 2 h)).1
    have hc := congr_arg (fun w : Y ↦ w 0) hy10
    have hy00 : y 0 0 = 1 := by simp [y, seq]
    have hy10_val : y 1 0 = 1 / 2 := by
      change (EuclideanSpace.softThreshold (1 / 10)
        (y 0 - (1 / 10 : ℝ) • g₁ (y 0, z 0))) 0 = 1 / 2
      rw [EuclideanSpace.softThreshold_apply]
      have harg : (y 0 - (1 / 10 : ℝ) • g₁ (y 0, z 0)) 0 = 3 / 5 := by
        change (1 : ℝ) - (1 / 10) * (2 * (1 - (-1))) = 3 / 5
        norm_num
      rw [harg, Real.softThreshold_of_ge (by norm_num) (by norm_num)]
      norm_num
    linarith
  exact ⟨y, z, φ, ψ, hy0, hz0, hstep_ne, hbreq,
    fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩, hf_lsc,
    hH_c1, hH_grad, fun k ↦ ⟨hφ_sc k, hψ_sc k⟩, hφ_diff, hψ_diff,
    hL_φ, hL_ψ, hg₁_lip_bdd, hkl, hbdd, hsumm, x_star, hx_lim, hcrit⟩

private lemma isMinOn_add_const_iff' {α : Type*} (φ : α → EReal) (c : ℝ) (s : Set α) (x : α) :
    IsMinOn (fun u ↦ φ u + (c : EReal)) s x ↔ IsMinOn φ s x := by
  refine forall₂_congr fun u _ ↦ ?_
  constructor
  · intro h
    change φ x + (c : EReal) ≤ φ u + (c : EReal) at h
    have h' := add_le_add h (le_refl ((-c : ℝ) : EReal))
    simp only [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero] at h'
    exact h'
  · intro h
    exact add_le_add h (le_refl (c : EReal))

/-- Non-degenerate intended-domain witness for `multiBlock_kl_tendsto`: on `3` coupled
`2`-dimensional blocks `PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2))` with
$H(x_0, x_1, x_2) = \frac{1}{2}\|x_0 - x_1\|_2^2 + \frac{1}{2}\|x_1 - x_2\|_2^2$,
$f_i(u) = \|u\|_1$, constant quadratic Bregman kernels $\phi_i^k(u) = \frac{1}{2}\|u\|_2^2$, and
nonzero non-stationary initialization, all hypotheses of `multiBlock_kl_tendsto` are jointly
satisfied. -/
theorem exists_multiBlock_kl_witness :
    let E : Fin 3 → Type := fun _ ↦ EuclideanSpace ℝ (Fin 2)
    let H : (∀ i : Fin 3, E i) → ℝ := fun x ↦
      (1 / 2 : ℝ) * ‖x 0 - x 1‖ ^ 2 + (1 / 2 : ℝ) * ‖x 1 - x 2‖ ^ 2
    let g : ∀ i : Fin 3, (∀ j : Fin 3, E j) → E i := fun i x ↦ match i with
      | ⟨0, _⟩ => x 0 - x 1
      | ⟨1, _⟩ => (2 : ℝ) • x 1 - x 0 - x 2
      | ⟨2, _⟩ => x 2 - x 1
    let f : ∀ i : Fin 3, E i → EReal := fun _ u ↦ (Optimization.weightedL1 1 u : EReal)
    ∃ (φ : ∀ i : Fin 3, ℕ → E i → ℝ) (x : ℕ → ∀ i : Fin 3, E i),
      x 0 0 ≠ 0 ∧ x 0 1 ≠ 0 ∧ x 0 2 ≠ 0 ∧
      WithLp.toLp 2 (x 1) ≠ WithLp.toLp 2 (x 0) ∧
      IsMultiBlockBregmanAMSeq H f φ x ∧
      (∀ i a, f i a ≠ ⊥) ∧ (∀ i, ∃ u₀ : E i, f i u₀ ≠ ⊤) ∧
      (∀ i, LowerSemicontinuous (f i)) ∧
      (∀ p, ContDiffAt ℝ 1 H p) ∧
      (∀ p, HasFDerivAt H
        (∑ i : Fin 3,
          (innerSL ℝ (g i p)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := E) i)) p) ∧
      (∀ i k, StrongConvexOn Set.univ (1 : ℝ) (φ i k)) ∧
      (∀ i k u, DifferentiableAt ℝ (φ i k) u) ∧
      (∀ i k u₁ u₂, ‖gradient (φ i k) u₁ - gradient (φ i k) u₂‖ ≤ 1 * ‖u₁ - u₂‖) ∧
      (∀ s : Set (∀ i : Fin 3, E i), Bornology.IsBounded s →
        ∃ M ≥ (0 : ℝ), ∀ u ∈ s, ∀ v ∈ s, ∀ i : Fin 3, ‖g i u - g i v‖ ≤ M * ‖u - v‖) ∧
      VariationalAnalysis.IsSubdiffKLFun (multiBlockCompositeObj f H) ∧
      Bornology.IsBounded (Set.range fun k ↦ WithLp.toLp 2 (x k)) ∧
      Summable (fun k ↦ ‖WithLp.toLp 2 (x (k + 1)) - WithLp.toLp 2 (x k)‖) ∧
      ∃ x_star : PiLp 2 E,
        Tendsto (fun k ↦ WithLp.toLp 2 (x k)) atTop (𝓝 x_star) ∧
        (0 : PiLp 2 E →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff (multiBlockCompositeObj f H) x_star := by
  intro E H g f
  let φ : ∀ i : Fin 3, ℕ → E i → ℝ := fun _ _ u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2
  let step : (∀ i : Fin 3, E i) → (∀ i : Fin 3, E i) := fun x ↦
    let x0 := EuclideanSpace.softThreshold (1 / 2) ((1 / 2 : ℝ) • (x 1 + x 0))
    let x1 := EuclideanSpace.softThreshold (1 / 3) ((1 / 3 : ℝ) • (x0 + x 2 + x 1))
    let x2 := EuclideanSpace.softThreshold (1 / 2) ((1 / 2 : ℝ) • (x1 + x 2))
    fun i ↦ match i with | ⟨0, _⟩ => x0 | ⟨1, _⟩ => x1 | ⟨2, _⟩ => x2
  let x₀ : ∀ i : Fin 3, E i := fun i ↦ match i with
    | ⟨0, _⟩ => WithLp.toLp 2 ![1, 0]
    | ⟨1, _⟩ => WithLp.toLp 2 ![0, 1]
    | ⟨2, _⟩ => WithLp.toLp 2 ![1, 1]
  let x : ℕ → ∀ i : Fin 3, E i := Nat.rec x₀ (fun _ prev ↦ step prev)
  have hH_c1 : ∀ p, ContDiffAt ℝ 1 H p := fun p ↦ by
    let D₀ : (∀ i : Fin 3, E i) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      .proj (R := ℝ) (φ := E) 0 - .proj (R := ℝ) (φ := E) 1
    let D₁ : (∀ i : Fin 3, E i) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      .proj (R := ℝ) (φ := E) 1 - .proj (R := ℝ) (φ := E) 2
    have heq : H = fun q ↦ (1 / 2 : ℝ) * ⟪D₀ q, D₀ q⟫_ℝ + (1 / 2 : ℝ) * ⟪D₁ q, D₁ q⟫_ℝ := by
      ext q
      simp only [H, D₀, D₁, sub_apply, ContinuousLinearMap.proj_apply,
        real_inner_self_eq_norm_sq]
    rw [heq]
    exact ((contDiff_const.mul (D₀.contDiff.inner ℝ D₀.contDiff)).add
      (contDiff_const.mul (D₁.contDiff.inner ℝ D₁.contDiff))).contDiffAt
  have hH_grad : ∀ p, HasFDerivAt H
      (∑ i : Fin 3, (innerSL ℝ (g i p)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := E) i)) p :=
    fun p ↦ by
      let D₀ : (∀ i : Fin 3, E i) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        .proj (R := ℝ) (φ := E) 0 - .proj (R := ℝ) (φ := E) 1
      let D₁ : (∀ i : Fin 3, E i) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        .proj (R := ℝ) (φ := E) 1 - .proj (R := ℝ) (φ := E) 2
      have h0 : HasFDerivAt (fun q ↦ (1 / 2 : ℝ) * ‖D₀ q‖ ^ 2)
          ((innerSL ℝ (D₀ p)).comp D₀) p :=
        (hasFDerivAt_half_norm_sq (D₀ p)).comp p D₀.hasFDerivAt
      have h1 : HasFDerivAt (fun q ↦ (1 / 2 : ℝ) * ‖D₁ q‖ ^ 2)
          ((innerSL ℝ (D₁ p)).comp D₁) p :=
        (hasFDerivAt_half_norm_sq (D₁ p)).comp p D₁.hasFDerivAt
      refine (h0.add h1).congr_fderiv ?_
      ext q
      simp only [add_apply, ContinuousLinearMap.comp_apply, sub_apply,
        ContinuousLinearMap.proj_apply, innerSL_apply_apply, Fin.sum_univ_three, D₀, D₁]
      change ⟪p 0 - p 1, q 0 - q 1⟫_ℝ + ⟪p 1 - p 2, q 1 - q 2⟫_ℝ =
        ⟪p 0 - p 1, q 0⟫_ℝ + ⟪(2 : ℝ) • p 1 - p 0 - p 2, q 1⟫_ℝ + ⟪p 2 - p 1, q 2⟫_ℝ
      simp only [inner_sub_right, inner_sub_left, real_inner_smul_left]
      ring
  have hseq : IsMultiBlockBregmanAMSeq H f φ x := by
    intro k i
    have hb_div : ∀ a b : EuclideanSpace ℝ (Fin 2),
        bregmanDivergence (fun u : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) a b =
          (1 / 2 : ℝ) * ‖a - b‖ ^ 2 := fun a b ↦ bregmanDivergence_half_norm_sq a b
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl
    · have hobj : (fun u : EuclideanSpace ℝ (Fin 2) ↦
          (H (Function.update (afterBlock (x (k + 1)) (x k) 0) 0 u) : EReal) + f 0 u +
            (bregmanDivergence (φ 0 k) u (x k 0) : EReal)) =
          fun u ↦ (((1 / 2 : ℝ) * ‖u - x k 1‖ ^ 2 + (1 / 2 : ℝ) * ‖u - x k 0‖ ^ 2 : ℝ) : EReal) +
            (Optimization.weightedL1 1 u : EReal) +
            (((1 / 2 : ℝ) * ‖x k 1 - x k 2‖ ^ 2 : ℝ) : EReal) := by
        ext u
        have hupd : Function.update (afterBlock (x (k + 1)) (x k) 0) 0 u =
            fun j : Fin 3 ↦ match j with | ⟨0, _⟩ => u | ⟨1, _⟩ => x k 1 | ⟨2, _⟩ => x k 2 := by
          ext j; fin_cases j <;> simp
        have hval : H (Function.update (afterBlock (x (k + 1)) (x k) 0) 0 u) +
            Optimization.weightedL1 1 u + bregmanDivergence (φ 0 k) u (x k 0) =
            ((1 / 2 : ℝ) * ‖u - x k 1‖ ^ 2 + (1 / 2 : ℝ) * ‖u - x k 0‖ ^ 2) +
              Optimization.weightedL1 1 u + (1 / 2 : ℝ) * ‖x k 1 - x k 2‖ ^ 2 := by
          rw [hupd, hb_div]
          dsimp only [H]
          ring
        simp only [f, ← EReal.coe_add, hval]
      change IsMinOn (fun u : EuclideanSpace ℝ (Fin 2) ↦
        (H (Function.update (afterBlock (x (k + 1)) (x k) 0) 0 u) : EReal) + f 0 u +
          (bregmanDivergence (φ 0 k) u (x k 0) : EReal)) Set.univ (x (k + 1) 0)
      rw [hobj, isMinOn_add_const_iff']
      exact (isMinOn_two_sq_add_l1_iff (LinearIsometryEquiv.refl ℝ _) zero_le_one (x k 1)
        (x k 0) (x (k + 1) 0)).2 rfl
    · have hobj : (fun u : EuclideanSpace ℝ (Fin 2) ↦
          (H (Function.update (afterBlock (x (k + 1)) (x k) 1) 1 u) : EReal) + f 1 u +
            (bregmanDivergence (φ 1 k) u (x k 1) : EReal)) =
          fun u ↦ (((1 / 2 : ℝ) * ‖u - x (k + 1) 0‖ ^ 2 + (1 / 2 : ℝ) * ‖u - x k 2‖ ^ 2 +
            (1 / 2 : ℝ) * ‖u - x k 1‖ ^ 2 : ℝ) : EReal) +
            (Optimization.weightedL1 1 u : EReal) := by
        ext u
        have hupd : Function.update (afterBlock (x (k + 1)) (x k) 1) 1 u =
            fun j : Fin 3 ↦ match j with
              | ⟨0, _⟩ => x (k + 1) 0 | ⟨1, _⟩ => u | ⟨2, _⟩ => x k 2 := by
          ext j; fin_cases j <;> simp
        have hval : H (Function.update (afterBlock (x (k + 1)) (x k) 1) 1 u) +
            Optimization.weightedL1 1 u + bregmanDivergence (φ 1 k) u (x k 1) =
            ((1 / 2 : ℝ) * ‖u - x (k + 1) 0‖ ^ 2 + (1 / 2 : ℝ) * ‖u - x k 2‖ ^ 2 +
              (1 / 2 : ℝ) * ‖u - x k 1‖ ^ 2) + Optimization.weightedL1 1 u := by
          rw [hupd, hb_div]
          dsimp only [H]
          rw [norm_sub_rev (x (k + 1) 0) u]
          ring
        simp only [f, ← EReal.coe_add, hval]
      change IsMinOn (fun u : EuclideanSpace ℝ (Fin 2) ↦
        (H (Function.update (afterBlock (x (k + 1)) (x k) 1) 1 u) : EReal) + f 1 u +
          (bregmanDivergence (φ 1 k) u (x k 1) : EReal)) Set.univ (x (k + 1) 1)
      rw [hobj]
      exact (isMinOn_three_sq_add_l1_iff (LinearIsometryEquiv.refl ℝ _) zero_le_one
        (x (k + 1) 0) (x k 2) (x k 1) (x (k + 1) 1)).2 rfl
    · have hobj : (fun u : EuclideanSpace ℝ (Fin 2) ↦
          (H (Function.update (afterBlock (x (k + 1)) (x k) 2) 2 u) : EReal) + f 2 u +
            (bregmanDivergence (φ 2 k) u (x k 2) : EReal)) =
          fun u ↦ (((1 / 2 : ℝ) * ‖u - x (k + 1) 1‖ ^ 2 + (1 / 2 : ℝ) * ‖u - x k 2‖ ^ 2 : ℝ) :
            EReal) + (Optimization.weightedL1 1 u : EReal) +
            (((1 / 2 : ℝ) * ‖x (k + 1) 0 - x (k + 1) 1‖ ^ 2 : ℝ) : EReal) := by
        ext u
        have hupd : Function.update (afterBlock (x (k + 1)) (x k) 2) 2 u =
            fun j : Fin 3 ↦ match j with
              | ⟨0, _⟩ => x (k + 1) 0 | ⟨1, _⟩ => x (k + 1) 1 | ⟨2, _⟩ => u := by
          ext j; fin_cases j <;> simp
        have hval : H (Function.update (afterBlock (x (k + 1)) (x k) 2) 2 u) +
            Optimization.weightedL1 1 u + bregmanDivergence (φ 2 k) u (x k 2) =
            ((1 / 2 : ℝ) * ‖u - x (k + 1) 1‖ ^ 2 + (1 / 2 : ℝ) * ‖u - x k 2‖ ^ 2) +
              Optimization.weightedL1 1 u + (1 / 2 : ℝ) * ‖x (k + 1) 0 - x (k + 1) 1‖ ^ 2 := by
          rw [hupd, hb_div]
          dsimp only [H]
          rw [norm_sub_rev (x (k + 1) 1) u]
          ring
        simp only [f, ← EReal.coe_add, hval]
      change IsMinOn (fun u : EuclideanSpace ℝ (Fin 2) ↦
        (H (Function.update (afterBlock (x (k + 1)) (x k) 2) 2 u) : EReal) + f 2 u +
          (bregmanDivergence (φ 2 k) u (x k 2) : EReal)) Set.univ (x (k + 1) 2)
      rw [hobj, isMinOn_add_const_iff']
      exact (isMinOn_two_sq_add_l1_iff (LinearIsometryEquiv.refl ℝ _) zero_le_one
        (x (k + 1) 1) (x k 2) (x (k + 1) 2)).2 rfl
  have hφ_sc : ∀ i k, StrongConvexOn Set.univ (1 : ℝ) (φ i k) := fun i k ↦ by
    have h0 : ∀ u₁ u₂ : E i, ‖(0 : E i) - 0‖ ≤ (0 : ℝ) * ‖u₁ - u₂‖ := fun _ _ ↦ by simp
    convert strongConvexOn_plamKernel (h := fun _ : E i ↦ (0 : ℝ)) (gh := fun _ ↦ 0)
      (fun u ↦ by simpa using hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) u) h0 (α := 1) using 1 <;>
      simp [φ]
  have hφ_diff : ∀ i k u, DifferentiableAt ℝ (φ i k) u := fun i k u ↦
    (hasFDerivAt_half_norm_sq u).differentiableAt
  have hL_φ : ∀ i k u₁ u₂, ‖gradient (φ i k) u₁ - gradient (φ i k) u₂‖ ≤ 1 * ‖u₁ - u₂‖ :=
    fun i k u₁ u₂ ↦ by
      have hg : ∀ u : E i, gradient (φ i k) u = u := fun u ↦
        gradient_eq_of_hasFDerivAt_innerSL (hasFDerivAt_half_norm_sq u)
      rw [hg u₁, hg u₂, one_mul]
  have hbdd : Bornology.IsBounded (Set.range fun k ↦ WithLp.toLp 2 (x k)) := by
    let Φ := multiBlockCompositeObj f H
    let C : ℝ := (Φ (WithLp.toLp 2 (x 0))).toReal
    have hC_eq : Φ (WithLp.toLp 2 (x 0)) = (C : EReal) := by
      change multiBlockCompositeObj f H (WithLp.toLp 2 (x 0)) =
        ((multiBlockCompositeObj f H (WithLp.toLp 2 (x 0))).toReal : EReal)
      rw [EReal.coe_toReal
        ((multiBlockCompositeObj_ne_top_iff (fun _ _ ↦ EReal.coe_ne_bot _) _).2
          fun _ ↦ EReal.coe_ne_top _)
        (multiBlockCompositeObj_ne_bot (fun _ _ ↦ EReal.coe_ne_bot _) _)]
    have hdesc_mono : ∀ k, Φ (WithLp.toLp 2 (x (k + 1))) ≤ Φ (WithLp.toLp 2 (x k)) := fun k ↦
      (multiBlock_monotone_descent hseq
        (fun i k ↦ strongConvexOn_zero.mp ((hφ_sc i k).mono zero_le_one))
        (fun i k ↦ hφ_diff i k (x k i)) k).2
    have hle_C : ∀ k, Φ (WithLp.toLp 2 (x k)) ≤ (C : EReal) := fun k ↦ by
      rw [← hC_eq]
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact (hdesc_mono k).trans ih
    rw [Metric.isBounded_iff_subset_closedBall (0 : PiLp 2 E)]
    refine ⟨max C 0, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hk := hle_C k
    have htoReal : (Φ (WithLp.toLp 2 (x k))).toReal =
        H (x k) + ∑ i : Fin 3, Optimization.weightedL1 1 (x k i) := by
      change (multiBlockCompositeObj f H (WithLp.toLp 2 (x k))).toReal = _
      rw [multiBlockCompositeObj_toReal (fun _ _ ↦ EReal.coe_ne_bot _)
        (fun _ ↦ EReal.coe_ne_top _)]
      dsimp only [f]
      simp only [EReal.toReal_coe]
    have hk' : (Φ (WithLp.toLp 2 (x k))).toReal ≤ max C 0 := by
      change multiBlockCompositeObj f H (WithLp.toLp 2 (x k)) ≤ (C : EReal) at hk
      rw [← EReal.coe_toReal
        ((multiBlockCompositeObj_ne_top_iff (fun _ _ ↦ EReal.coe_ne_bot _) _).2
          fun _ ↦ EReal.coe_ne_top _)
        (multiBlockCompositeObj_ne_bot (fun _ _ ↦ EReal.coe_ne_bot _) _),
        EReal.coe_le_coe_iff] at hk
      exact hk.trans (le_max_left C 0)
    rw [htoReal] at hk'
    have hH_nn : 0 ≤ H (x k) := add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg (by norm_num) (sq_nonneg _))
    have hxi_norm : ∀ i : Fin 3, ‖x k i‖ ≤ ∑ j : Fin 2, |x k i j| := fun i ↦ by
      have hsq : ‖x k i‖ ^ 2 ≤ (∑ j : Fin 2, |x k i j|) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        calc ∑ j : Fin 2, x k i j ^ 2
            = ∑ j : Fin 2, |x k i j| ^ 2 := Finset.sum_congr rfl fun j _ ↦ (sq_abs _).symm
          _ ≤ (∑ j : Fin 2, |x k i j|) ^ 2 :=
              Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ abs_nonneg _
      exact (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).1 hsq
    have hsum_norm : ∑ i : Fin 3, ‖x k i‖ ≤ max C 0 := by
      calc ∑ i : Fin 3, ‖x k i‖
          ≤ ∑ i : Fin 3, Optimization.weightedL1 1 (x k i) :=
            Finset.sum_le_sum fun i _ ↦ by
              simpa [Optimization.weightedL1_def] using hxi_norm i
        _ ≤ max C 0 := by linarith
    have hsq_p : ‖WithLp.toLp 2 (x k)‖ ^ 2 ≤ (max C 0) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc ∑ i : Fin 3, ‖x k i‖ ^ 2
          ≤ (∑ i : Fin 3, ‖x k i‖) ^ 2 :=
            Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ norm_nonneg _
        _ ≤ (max C 0) ^ 2 :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hsum_norm 2
    exact (sq_le_sq₀ (norm_nonneg _) (le_max_right C 0)).1 hsq_p
  have hkl : VariationalAnalysis.IsSubdiffKLFun (multiBlockCompositeObj f H) := by
    let eLin : (Fin 6 → ℝ) ≃ₗ[ℝ] PiLp 2 E :=
      { toFun := fun v ↦ WithLp.toLp 2
          (fun i : Fin 3 ↦ WithLp.toLp 2 (fun j : Fin 2 ↦ v ⟨2 * i.1 + j.1, by omega⟩))
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun p k ↦ p ⟨k.1 / 2, by omega⟩ ⟨k.1 % 2, by omega⟩
        left_inv := fun v ↦ by ext k; fin_cases k <;> rfl
        right_inv := fun p ↦ by ext i j; fin_cases i <;> fin_cases j <;> rfl }
    let e : (Fin 6 → ℝ) ≃L[ℝ] PiLp 2 E :=
      { toLinearEquiv := eLin
        continuous_toFun := eLin.toLinearMap.continuous_of_finiteDimensional
        continuous_invFun := eLin.symm.toLinearMap.continuous_of_finiteDimensional }
    refine VariationalAnalysis.isSubdiffKLFun_of_isSemialgebraicEReal_comp e ?_
    have hH_def : Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ
        (fun v : Fin 6 → ℝ ↦ H (e v).ofLp) := by
      have ha := isDefinableFun_piLp2_norm_sq
        { toFun := fun v ↦ (e v) 0 - (e v) 1, map_add' := fun _ _ ↦ by simp; abel,
          map_smul' := fun _ _ ↦ by simp; module }
      have hb := isDefinableFun_piLp2_norm_sq
        { toFun := fun v ↦ (e v) 1 - (e v) 2, map_add' := fun _ _ ↦ by simp; abel,
          map_smul' := fun _ _ ↦ by simp; module }
      have hc := Real.OMinimalStructure.IsDefinableFun.const
        (Real.OMinimalStructure.IsDefinable.univ Real.semialgebraicOMinimalStructure 6) (1 / 2 : ℝ)
      exact ((hc.mul ha).add (hc.mul hb)).congr fun v _ ↦ rfl
    have hf_def : ∀ i : Fin 3, Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ
        (fun v : Fin 6 → ℝ ↦ Optimization.weightedL1 1 ((e v) i)) := fun i ↦
      isDefinableFun_weightedL1_linear 1
        { toFun := fun v ↦ (e v) i, map_add' := fun _ _ ↦ by simp,
          map_smul' := fun _ _ ↦ by simp }
    have htot : Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ
        (fun v : Fin 6 → ℝ ↦
          H (e v).ofLp + ∑ i : Fin 3, Optimization.weightedL1 1 ((e v) i)) :=
      hH_def.add (isDefinableFun_finset_sum Finset.univ _ fun i _ ↦ hf_def i)
    have hsem := isSemialgebraicEReal_of_isDefinableFun htot
    convert hsem using 1
    ext v
    simp only [Function.comp_apply, multiBlockCompositeObj_def, Fin.sum_univ_three, f,
      ← EReal.coe_add]
  have hf_lsc : ∀ i : Fin 3, LowerSemicontinuous (f i) := fun _ ↦
    (continuous_coe_real_ereal.comp (Optimization.continuous_weightedL1 1)).lowerSemicontinuous
  have hg_lip_bdd : ∀ s : Set (∀ i : Fin 3, E i), Bornology.IsBounded s →
      ∃ M ≥ (0 : ℝ), ∀ u ∈ s, ∀ v ∈ s, ∀ i : Fin 3, ‖g i u - g i v‖ ≤ M * ‖u - v‖ :=
    fun _ _ ↦ ⟨4, by norm_num, fun u _ v _ i ↦ by
      have hpi : ∀ j : Fin 3, ‖u j - v j‖ ≤ ‖u - v‖ := fun j ↦ norm_le_pi_norm (u - v) j
      fin_cases i
      · rw [show g 0 u - g 0 v = (u 0 - v 0) - (u 1 - v 1) by dsimp [g]; module]
        exact (norm_sub_le _ _).trans (by linarith [hpi 0, hpi 1, norm_nonneg (u - v)])
      · rw [show g 1 u - g 1 v = (2 : ℝ) • (u 1 - v 1) - (u 0 - v 0) - (u 2 - v 2) by
            dsimp [g]; module]
        have h1 : ‖(2 : ℝ) • (u 1 - v 1) - (u 0 - v 0) - (u 2 - v 2)‖ ≤
            2 * ‖u 1 - v 1‖ + ‖u 0 - v 0‖ + ‖u 2 - v 2‖ := by
          calc _ ≤ ‖(2 : ℝ) • (u 1 - v 1) - (u 0 - v 0)‖ + ‖u 2 - v 2‖ := norm_sub_le _ _
            _ ≤ ‖(2 : ℝ) • (u 1 - v 1)‖ + ‖u 0 - v 0‖ + ‖u 2 - v 2‖ :=
                add_le_add (norm_sub_le _ _) le_rfl
            _ = 2 * ‖u 1 - v 1‖ + ‖u 0 - v 0‖ + ‖u 2 - v 2‖ := by
                rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact h1.trans (by linarith [hpi 0, hpi 1, hpi 2, norm_nonneg (u - v)])
      · rw [show g 2 u - g 2 v = (u 2 - v 2) - (u 1 - v 1) by dsimp [g]; module]
        exact (norm_sub_le _ _).trans (by linarith [hpi 2, hpi 1, norm_nonneg (u - v)])⟩
  obtain ⟨hsumm, x_star, hx_lim, hcrit⟩ :=
    multiBlock_kl_tendsto hseq (fun _ _ ↦ EReal.coe_ne_bot _)
      (fun _ ↦ ⟨0, EReal.coe_ne_top _⟩) hf_lsc
      hH_c1 hH_grad hφ_sc hφ_diff zero_lt_one (fun _ _ ↦ le_rfl) hL_φ (fun _ _ ↦ le_rfl)
      hg_lip_bdd hkl hbdd
  have hx0 : x 0 0 ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun w : E 0 ↦ w 0) h; norm_num [x, x₀] at h0
  have hx1 : x 0 1 ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun w : E 1 ↦ w 1) h; norm_num [x, x₀] at h0
  have hx2 : x 0 2 ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun w : E 2 ↦ w 0) h; norm_num [x, x₀] at h0
  have hstep_ne : WithLp.toLp 2 (x 1) ≠ WithLp.toLp 2 (x 0) := fun h ↦ by
    have hx10 := WithLp.toLp_injective 2 h
    have hc := congr_arg (fun w : ∀ i : Fin 3, E i ↦ w 0 0) hx10
    have hx00 : x 0 0 0 = 1 := by simp [x, x₀]
    have hx10_val : x 1 0 0 = 0 := by
      change (EuclideanSpace.softThreshold (1 / 2) ((1 / 2 : ℝ) • (x₀ 1 + x₀ 0))) 0 = 0
      rw [EuclideanSpace.softThreshold_apply]
      have harg : ((1 / 2 : ℝ) • (x₀ 1 + x₀ 0)) 0 = 1 / 2 := by
        change (1 / 2 : ℝ) * (0 + 1) = 1 / 2
        norm_num
      rw [harg, Real.softThreshold_of_abs_le (by norm_num)]
    linarith
  exact ⟨φ, x, hx0, hx1, hx2, hstep_ne, hseq,
    fun _ _ ↦ EReal.coe_ne_bot _, fun _ ↦ ⟨0, EReal.coe_ne_top _⟩, hf_lsc,
    hH_c1, hH_grad, hφ_sc, hφ_diff, hL_φ, hg_lip_bdd, hkl, hbdd,
    hsumm, x_star, hx_lim, hcrit⟩

end IntendedDomainWitnesses

end Papers.arxiv_1605_08290
