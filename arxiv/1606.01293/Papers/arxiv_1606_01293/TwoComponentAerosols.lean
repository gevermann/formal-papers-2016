module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Graham Alldredge, Tobias Kyrion, "Robust
   Inversion Methods for Aerosol Spectroscopy", arXiv:1606.01293v2,
   https://arxiv.org/abs/1606.01293. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_1606_01293.BayesianModelSelection
public import Papers.arxiv_1606_01293.PhysicalModel
public import Papers.arxiv_1606_01293.TikhonovConvergence
public import Papers.arxiv_1606_01293.TikhonovMonotonicity
public import Papers.arxiv_1606_01293.TwoComponentContinuity

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Sequences

/-!
# Two-Component Aerosols: Fraction Retrieval, Convergence, and Model Selection

Formalization of Sections 6.1 (uniqueness and noise-free limit), 6.2, 6.3, and 6.4 of
`RobustMethods.tex` (`arXiv:1606.01293v2`):

1. **Uniqueness and noise-free limit of retrieved fraction (Section 6.1, Propositions 6.3 and
   6.4)**: formulated for conical constraints `-C n ≤ 0` (`b = 0`), establishing the exact
   residual-difference identity `‖K_p n_p - r‖₂² - ‖K_s n_s - r‖₂² = -(K_p n_p - K_s n_s) ⬝ᵥ r`,
   uniqueness under condition (6.7), and convergence `p(δ) → t` as `‖δ‖₂ → 0`.
2. **Convergence with fraction retrieval (Section 6.2, Theorem 6.5)**: uniform `O(α^{1/2})` error
   bound across `p ∈ [0, 1]`, Borel-measurable canonical minimizer selector `argminResidualIcc`,
   and `L¹`-expectation convergence `lim_{δ → 0⁺} 𝔼(‖n_{p(δ, ·)}^{δ, α(δ)} - n_t‖₂) = 0` under
   `α(δ) → 0` and `δ² / α(δ) → 0`.
3. **Two-component model generation and model selection (Sections 6.3–6.4, Algorithm 3, Equations
   (6.13)–(6.14))**: discrepancy-principle admissibility across candidate fraction models `p_i`,
   uniform two-component hyperprior cancellation, and a concrete nontrivial `Fin 2` intended-domain
   witness.

## Main declarations

- `dotProduct_mulVec_sub_eq_zero_of_conical`, `twoComponentResidual_sq_sub_eq_of_conical`,
  `unique_twoComponent_fraction`, `tendsto_twoComponent_fraction`,
  `tendsto_twoComponent_fraction_cov`.
- `twoComponentNoiseFree_uniform_sol_bound`, `conicalZeroSol`, `argminResidualIcc`,
  `argminResidualIcc_mem_and_isMin`, `measurable_argminResidualIcc`,
  `twoComponentNoisy_convergence_of_bigO`, `twoComponentNoisy_convergence_gaussian`.
- `modelGenerationTwoComp_discrepancy_admissible`, `twoComponent_posteriorModelProbs_uniform`,
  `exists_twoComponent_fraction_witness_fin2`.

## Source correspondence

- Section 6.1 (Proposition 6.3, Equations (6.7)–(6.12), Proposition 6.4).
- Section 6.2 (Theorem 6.5).
- Section 6.3 (Algorithm 3) and Section 6.4 (Equations (6.13)–(6.14)).

## Formalization notes

In Section 6.1, Proposition 6.3 holds for conical constraints `-C n ≤ 0` (`b = 0`) and fails when
`b ≠ 0`; see `ErrataCounterexamples.lean` and `README.md` (`## Formalization Notes`).
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_1606_01293

/-! ### 1. Uniqueness and Noise-Free Limit of Retrieved Fraction (Section 6.1) -/

section FractionRetrieval

variable {ι ι_l κ : Type*} [Fintype ι] [Fintype ι_l]

private lemma norm_sq_eq_dot'' (v : ι_l → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ sq _

private lemma transpose_mulVec_dot'' {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (u : m → ℝ) (v : n → ℝ) :
    (Aᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (A *ᵥ v) := by
  rw [← vecMul_transpose, transpose_transpose, dotProduct_mulVec]

/-- Under conical constraints `-C n ≤ 0`, any unregularized (`γ = 0`) Tikhonov minimizer `n`
satisfies the orthogonality identity `(K *ᵥ n - r) ⬝ᵥ (K *ᵥ n) = 0`. -/
theorem dotProduct_mulVec_sub_eq_zero_of_conical [DecidableEq ι] {K : Matrix ι_l ι ℝ}
    {r : ι_l → ℝ} {C : Matrix κ ι ℝ} {n : ι → ℝ}
    (hopt : Optimization.IsQPPrimalOpt (tikhonovHessian K 0) (tikhonovGrad K r) (-C) 0 n) :
    (K *ᵥ n - r) ⬝ᵥ (K *ᵥ n) = 0 := by
  have h0_feas : Optimization.IsQPFeasible (-C) 0 (0 : ι → ℝ) := fun i ↦ by simp
  have h2_feas : Optimization.IsQPFeasible (-C) 0 ((2 : ℝ) • n) := fun i ↦ by
    have hni := hopt.feasible i
    simp only [neg_mulVec, Pi.neg_apply, Pi.zero_apply, neg_nonpos] at hni ⊢
    rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (by norm_num) hni
  have hvi0 := variational_ineq_tikhonov le_rfl hopt h0_feas
  have hvi2 := variational_ineq_tikhonov le_rfl hopt h2_feas
  have hdot : n ⬝ᵥ ((Kᵀ * K) *ᵥ n - Kᵀ *ᵥ r + (0 : ℝ) • n) = (K *ᵥ n - r) ⬝ᵥ (K *ᵥ n) := by
    rw [zero_smul, add_zero, dotProduct_sub, ← mulVec_mulVec, ← transpose_mulVec_dot'',
      transpose_transpose, dotProduct_comm n (Kᵀ *ᵥ r), transpose_mulVec_dot'',
      ← sub_dotProduct, dotProduct_comm]
  have h0_le : -((K *ᵥ n - r) ⬝ᵥ (K *ᵥ n)) ≥ 0 := by
    have hsub : (0 : ι → ℝ) - n = -n := zero_sub n
    rw [hsub, neg_dotProduct] at hvi0
    linarith
  have h2_le : (K *ᵥ n - r) ⬝ᵥ (K *ᵥ n) ≥ 0 := by
    have hsub : (2 : ℝ) • n - n = n := by ext i; simp; ring
    rw [hsub] at hvi2
    linarith
  linarith

/-- Exact residual-difference identity for conical constraints `-C n ≤ 0` (`b = 0`) in
Proposition 6.3 (Section 6.1):
`‖K_p n_p - r‖₂² - ‖K_s n_s - r‖₂² = -(K_p n_p - K_s n_s) ⬝ᵥ r`. -/
theorem twoComponentResidual_sq_sub_eq_of_conical [DecidableEq ι] {K : ℝ → Matrix ι_l ι ℝ}
    {r : ι_l → ℝ} {C : Matrix κ ι ℝ} {p s : ℝ} {np ns : ι → ℝ}
    (hopt_p : Optimization.IsQPPrimalOpt (tikhonovHessian (K p) 0) (tikhonovGrad (K p) r)
      (-C) 0 np)
    (hopt_s : Optimization.IsQPPrimalOpt (tikhonovHessian (K s) 0) (tikhonovGrad (K s) r)
      (-C) 0 ns) :
    ‖WithLp.toLp 2 (K p *ᵥ np - r)‖ ^ 2 - ‖WithLp.toLp 2 (K s *ᵥ ns - r)‖ ^ 2 =
      -((K p *ᵥ np - K s *ᵥ ns) ⬝ᵥ r) := by
  have hp0 := dotProduct_mulVec_sub_eq_zero_of_conical hopt_p
  have hs0 := dotProduct_mulVec_sub_eq_zero_of_conical hopt_s
  have hres_eq : ∀ {A : Matrix ι_l ι ℝ} {v : ι → ℝ},
      (A *ᵥ v - r) ⬝ᵥ (A *ᵥ v) = 0 →
      ‖WithLp.toLp 2 (A *ᵥ v - r)‖ ^ 2 = r ⬝ᵥ r - (A *ᵥ v) ⬝ᵥ r := fun {A} {v} h0 ↦ by
    rw [norm_sq_eq_dot'', dotProduct_sub, h0, zero_sub, sub_dotProduct, neg_sub]
  rw [hres_eq hp0, hres_eq hs0, sub_dotProduct]
  ring

/-- **Proposition 6.3 (Section 6.1)**, under conical constraints `-C n ≤ 0` (`b = 0`): if
`p ∈ [0, 1]` minimizes `s ↦ ‖K_s n_s - r‖₂²` on `[0, 1]` and condition (6.7)
(`(K_p n_p - K_s n_s) ⬝ᵥ r ≠ 0`) holds for every `s ∈ [0, 1]` with
`s ≠ p`, then `p` is the unique minimizer on `[0, 1]`. -/
theorem unique_twoComponent_fraction [DecidableEq ι] {K : ℝ → Matrix ι_l ι ℝ}
    {r : ι_l → ℝ} {C : Matrix κ ι ℝ} (n : ℝ → ι → ℝ)
    (hopt : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Optimization.IsQPPrimalOpt (tikhonovHessian (K s) 0) (tikhonovGrad (K s) r) (-C) 0 (n s))
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hmin : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖WithLp.toLp 2 (K p *ᵥ n p - r)‖ ^ 2 ≤ ‖WithLp.toLp 2 (K s *ᵥ n s - r)‖ ^ 2)
    (huniq : ∀ s ∈ Set.Icc (0 : ℝ) 1, s ≠ p → (K p *ᵥ n p - K s *ᵥ n s) ⬝ᵥ r ≠ 0) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖WithLp.toLp 2 (K s *ᵥ n s - r)‖ ^ 2 ≤ ‖WithLp.toLp 2 (K p *ᵥ n p - r)‖ ^ 2 → s = p := by
  intro s hs hle
  by_contra hne
  have heq : ‖WithLp.toLp 2 (K p *ᵥ n p - r)‖ ^ 2 - ‖WithLp.toLp 2 (K s *ᵥ n s - r)‖ ^ 2 = 0 :=
    sub_eq_zero.mpr (le_antisymm (hmin s hs) hle)
  rw [twoComponentResidual_sq_sub_eq_of_conical (hopt p hp) (hopt s hs), neg_eq_zero] at heq
  exact huniq s hs hne heq

/-- **Proposition 6.4 (Section 6.1)**, under continuous
injective `K` on `[0, 1]` and conical constraints `-C n ≤ 0` (`b = 0`): if `t ∈ [0, 1]` is the
unique minimizer of the noise-free unregularized residual `s ↦ ‖K_s n_s - r_true‖₂` on `[0, 1]`,
then any family `p(ρ) ∈ [0, 1]` minimizing the noisy unregularized residual
`s ↦ ‖K_s n_s^ρ - (r_true + ρ)‖₂` on `[0, 1]` satisfies `lim_{ρ → 0} p(ρ) = t`. -/
theorem tendsto_twoComponent_fraction [DecidableEq ι] {K : ℝ → Matrix ι_l ι ℝ}
    {rTrue : ι_l → ℝ} {C : Matrix κ ι ℝ}
    (hK_cont : ContinuousOn K (Set.Icc 0 1))
    (hK_inj : ∀ s ∈ Set.Icc (0 : ℝ) 1, Function.Injective (K s).mulVec)
    {nZero : ℝ → ι → ℝ}
    (hopt0 : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Optimization.IsQPPrimalOpt (tikhonovHessian (K s) 0) (tikhonovGrad (K s) rTrue)
        (-C) 0 (nZero s))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (ht_uniq : ∀ s ∈ Set.Icc (0 : ℝ) 1, s ≠ t →
      ‖WithLp.toLp 2 (K t *ᵥ nZero t - rTrue)‖ < ‖WithLp.toLp 2 (K s *ᵥ nZero s - rTrue)‖)
    {nNoisy : (ι_l → ℝ) → ℝ → ι → ℝ}
    (hoptN : ∀ ρ : ι_l → ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Optimization.IsQPPrimalOpt (tikhonovHessian (K s) 0) (tikhonovGrad (K s) (rTrue + ρ))
        (-C) 0 (nNoisy ρ s))
    {p : (ι_l → ℝ) → ℝ}
    (hp_mem : ∀ ρ, p ρ ∈ Set.Icc (0 : ℝ) 1)
    (hp_min : ∀ ρ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖WithLp.toLp 2 (K (p ρ) *ᵥ nNoisy ρ (p ρ) - (rTrue + ρ))‖ ≤
        ‖WithLp.toLp 2 (K s *ᵥ nNoisy ρ s - (rTrue + ρ))‖) :
    Tendsto p (𝓝 (0 : ι_l → ℝ)) (𝓝 t) := by
  have hcont_res0 := (twoComponentResidual_continuousOn_and_attainment rTrue le_rfl nZero hK_cont
    (fun _ ↦ hK_inj) hopt0).1
  have hcont_toLp : Continuous (WithLp.toLp 2 : (ι_l → ℝ) → EuclideanSpace ℝ ι_l) :=
    (EuclideanSpace.equiv ι_l ℝ).symm.continuous
  rw [Metric.tendsto_nhds]
  intro ε hε
  let F := Set.Icc (0 : ℝ) 1 \ Metric.ball t ε
  have hF_comp : IsCompact F := isCompact_Icc.diff Metric.isOpen_ball
  by_cases hF_ne : F.Nonempty
  · obtain ⟨s₀, hs₀_F, hs₀_min⟩ := hF_comp.exists_isMinOn hF_ne
      (hcont_res0.mono Set.sdiff_subset)
    have hs₀_ne : s₀ ≠ t := fun h0 ↦ hs₀_F.2 (h0 ▸ Metric.mem_ball_self hε)
    have hgap : 0 < ‖WithLp.toLp 2 (K s₀ *ᵥ nZero s₀ - rTrue)‖ -
        ‖WithLp.toLp 2 (K t *ᵥ nZero t - rTrue)‖ :=
      sub_pos.mpr (ht_uniq s₀ hs₀_F.1 hs₀_ne)
    let gap := ‖WithLp.toLp 2 (K s₀ *ᵥ nZero s₀ - rTrue)‖ -
      ‖WithLp.toLp 2 (K t *ᵥ nZero t - rTrue)‖
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuous_iff.mp hcont_toLp 0 (gap / 5) (by positivity)
    rw [Metric.eventually_nhds_iff]
    refine ⟨δ, hδ_pos, fun ρ hρ ↦ ?_⟩
    have hρ_norm : ‖WithLp.toLp 2 ρ‖ <
        (‖WithLp.toLp 2 (K s₀ *ᵥ nZero s₀ - rTrue)‖ -
          ‖WithLp.toLp 2 (K t *ᵥ nZero t - rTrue)‖) / 5 := by
      simpa only [dist_zero_right, WithLp.toLp_zero] using hδ_ball ρ hρ
    have hunif : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        |‖WithLp.toLp 2 (K s *ᵥ nNoisy ρ s - (rTrue + ρ))‖ -
          ‖WithLp.toLp 2 (K s *ᵥ nZero s - rTrue)‖| ≤ 2 * ‖WithLp.toLp 2 ρ‖ := fun s hs ↦ by
      have hlip := tikhonovResidual_lip_of_data le_rfl (hoptN ρ s hs) (hopt0 s hs)
      have hdiff_r : WithLp.toLp 2 ((rTrue + ρ) - rTrue) = WithLp.toLp 2 ρ := by ext i; simp
      rw [hdiff_r] at hlip
      have hvec : WithLp.toLp 2 (K s *ᵥ nNoisy ρ s - (rTrue + ρ)) -
            WithLp.toLp 2 (K s *ᵥ nZero s - rTrue) =
          WithLp.toLp 2 (K s *ᵥ (nNoisy ρ s - nZero s)) - WithLp.toLp 2 ρ := by
        ext i; simp [mulVec_sub]; ring
      calc |‖WithLp.toLp 2 (K s *ᵥ nNoisy ρ s - (rTrue + ρ))‖ -
              ‖WithLp.toLp 2 (K s *ᵥ nZero s - rTrue)‖|
          ≤ ‖WithLp.toLp 2 (K s *ᵥ nNoisy ρ s - (rTrue + ρ)) -
              WithLp.toLp 2 (K s *ᵥ nZero s - rTrue)‖ := abs_norm_sub_norm_le _ _
        _ = ‖WithLp.toLp 2 (K s *ᵥ (nNoisy ρ s - nZero s)) - WithLp.toLp 2 ρ‖ := by rw [hvec]
        _ ≤ ‖WithLp.toLp 2 (K s *ᵥ (nNoisy ρ s - nZero s))‖ + ‖WithLp.toLp 2 ρ‖ :=
            norm_sub_le _ _
        _ ≤ 2 * ‖WithLp.toLp 2 ρ‖ := by linarith
    have hp_lb := (abs_le.mp (hunif (p ρ) (hp_mem ρ))).1
    have ht_ub := (abs_le.mp (hunif t ht)).2
    have hp_min_t := hp_min ρ t ht
    have hf0_lt : ‖WithLp.toLp 2 (K (p ρ) *ᵥ nZero (p ρ) - rTrue)‖ <
        ‖WithLp.toLp 2 (K s₀ *ᵥ nZero s₀ - rTrue)‖ := by
      linarith
    by_contra hnot_ball
    have hp_F : p ρ ∈ F := ⟨hp_mem ρ, hnot_ball⟩
    have hge : ‖WithLp.toLp 2 (K s₀ *ᵥ nZero s₀ - rTrue)‖ ≤
        ‖WithLp.toLp 2 (K (p ρ) *ᵥ nZero (p ρ) - rTrue)‖ := hs₀_min hp_F
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hF_ne
    refine Eventually.of_forall fun ρ ↦ ?_
    by_contra hnot_ball
    have hp_F : p ρ ∈ F := ⟨hp_mem ρ, hnot_ball⟩
    rw [hF_ne] at hp_F
    exact hp_F

/-- Covariance-scaled version of Proposition 6.4 (`r = Σ^{-1/2} (e_true + δ)`): under
condition (6.7) at `r_true = Σ^{-1/2} e_true`, `lim_{δ → 0} p(δ) = t`. -/
theorem tendsto_twoComponent_fraction_cov [DecidableEq ι] [DecidableEq ι_l]
    {K_N : ℝ → Matrix ι_l ι ℝ} {eTrue σ : ι_l → ℝ} {C : Matrix κ ι ℝ}
    (hK_cont : ContinuousOn K_N (Set.Icc 0 1))
    (hK_inj : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Function.Injective (diagCovSqrtInv σ * K_N s).mulVec)
    {nZero : ℝ → ι → ℝ}
    (hopt0 : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Optimization.IsQPPrimalOpt
        (tikhonovHessian (diagCovSqrtInv σ * K_N s) 0)
        (tikhonovGrad (diagCovSqrtInv σ * K_N s) (diagCovSqrtInv σ *ᵥ eTrue)) (-C) 0 (nZero s))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (ht_min : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖WithLp.toLp 2 ((diagCovSqrtInv σ * K_N t) *ᵥ nZero t - diagCovSqrtInv σ *ᵥ eTrue)‖ ^ 2 ≤
        ‖WithLp.toLp 2 ((diagCovSqrtInv σ * K_N s) *ᵥ nZero s - diagCovSqrtInv σ *ᵥ eTrue)‖ ^ 2)
    (hcond : ∀ s ∈ Set.Icc (0 : ℝ) 1, s ≠ t →
      ((diagCovSqrtInv σ * K_N t) *ᵥ nZero t - (diagCovSqrtInv σ * K_N s) *ᵥ nZero s) ⬝ᵥ
        (diagCovSqrtInv σ *ᵥ eTrue) ≠ 0)
    {nNoisy : (ι_l → ℝ) → ℝ → ι → ℝ}
    (hoptN : ∀ δ : ι_l → ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Optimization.IsQPPrimalOpt
        (tikhonovHessian (diagCovSqrtInv σ * K_N s) 0)
        (tikhonovGrad (diagCovSqrtInv σ * K_N s) (diagCovSqrtInv σ *ᵥ (eTrue + δ)))
        (-C) 0 (nNoisy δ s))
    {p : (ι_l → ℝ) → ℝ}
    (hp_mem : ∀ δ, p δ ∈ Set.Icc (0 : ℝ) 1)
    (hp_min : ∀ δ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖WithLp.toLp 2 ((diagCovSqrtInv σ * K_N (p δ)) *ᵥ nNoisy δ (p δ) -
          diagCovSqrtInv σ *ᵥ (eTrue + δ))‖ ≤
        ‖WithLp.toLp 2 ((diagCovSqrtInv σ * K_N s) *ᵥ nNoisy δ s -
          diagCovSqrtInv σ *ᵥ (eTrue + δ))‖) :
    Tendsto p (𝓝 (0 : ι_l → ℝ)) (𝓝 t) := by
  let K : ℝ → Matrix ι_l ι ℝ := fun s ↦ diagCovSqrtInv σ * K_N s
  have hK_cont' : ContinuousOn K (Set.Icc 0 1) := by
    refine continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ ?_
    have heq : (fun s ↦ K s i j) =
        fun s ↦ ∑ k : ι_l, diagCovSqrtInv σ i k * K_N s k j := by
      ext s; exact Matrix.mul_apply
    rw [heq]
    exact continuousOn_finsetSum Finset.univ fun k _ ↦
      continuousOn_const.mul (continuousOn_pi.1 (continuousOn_pi.1 hK_cont k) j)
  have ht_uniq : ∀ s ∈ Set.Icc (0 : ℝ) 1, s ≠ t →
      ‖WithLp.toLp 2 (K t *ᵥ nZero t - diagCovSqrtInv σ *ᵥ eTrue)‖ <
        ‖WithLp.toLp 2 (K s *ᵥ nZero s - diagCovSqrtInv σ *ᵥ eTrue)‖ := by
    intro s hs hne
    have huniq := unique_twoComponent_fraction nZero hopt0 ht ht_min hcond s hs
    have hlt_sq :
        ‖WithLp.toLp 2 (K t *ᵥ nZero t - diagCovSqrtInv σ *ᵥ eTrue)‖ ^ 2 <
          ‖WithLp.toLp 2 (K s *ᵥ nZero s - diagCovSqrtInv σ *ᵥ eTrue)‖ ^ 2 := by
      by_contra hnot
      push Not at hnot
      exact hne (huniq hnot)
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hlt_sq
  let rTrue := diagCovSqrtInv σ *ᵥ eTrue
  have hcont_res0 := (twoComponentResidual_continuousOn_and_attainment rTrue le_rfl nZero hK_cont'
    (fun _ ↦ hK_inj) hopt0).1
  have hcont_toLp : Continuous (WithLp.toLp 2 : (ι_l → ℝ) → EuclideanSpace ℝ ι_l) :=
    (EuclideanSpace.equiv ι_l ℝ).symm.continuous
  have hcont_cov : Continuous (fun δ : ι_l → ℝ ↦ WithLp.toLp 2 (diagCovSqrtInv σ *ᵥ δ)) := by
    refine hcont_toLp.comp (continuous_pi fun i ↦ ?_)
    simp_rw [diagCovSqrtInv_mulVec_apply, div_eq_mul_inv]
    exact (continuous_apply i).mul continuous_const
  rw [Metric.tendsto_nhds]
  intro ε hε
  let F := Set.Icc (0 : ℝ) 1 \ Metric.ball t ε
  have hF_comp : IsCompact F := isCompact_Icc.diff Metric.isOpen_ball
  by_cases hF_ne : F.Nonempty
  · obtain ⟨s₀, hs₀_F, hs₀_min⟩ := hF_comp.exists_isMinOn hF_ne
      (hcont_res0.mono Set.sdiff_subset)
    have hs₀_ne : s₀ ≠ t := fun h0 ↦ hs₀_F.2 (h0 ▸ Metric.mem_ball_self hε)
    have hgap : 0 < ‖WithLp.toLp 2 (K s₀ *ᵥ nZero s₀ - rTrue)‖ -
        ‖WithLp.toLp 2 (K t *ᵥ nZero t - rTrue)‖ := sub_pos.mpr (ht_uniq s₀ hs₀_F.1 hs₀_ne)
    let gap := ‖WithLp.toLp 2 (K s₀ *ᵥ nZero s₀ - rTrue)‖ -
      ‖WithLp.toLp 2 (K t *ᵥ nZero t - rTrue)‖
    obtain ⟨η, hη_pos, hη_ball⟩ := Metric.continuous_iff.mp hcont_cov 0 (gap / 5) (by positivity)
    rw [Metric.eventually_nhds_iff]
    refine ⟨η, hη_pos, fun δ hδ ↦ ?_⟩
    have hρ_norm : ‖WithLp.toLp 2 (diagCovSqrtInv σ *ᵥ δ)‖ <
        (‖WithLp.toLp 2 (K s₀ *ᵥ nZero s₀ - rTrue)‖ -
          ‖WithLp.toLp 2 (K t *ᵥ nZero t - rTrue)‖) / 5 := by
      simpa only [dist_zero_right, mulVec_zero, WithLp.toLp_zero] using hη_ball δ hδ
    have hunif : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        |‖WithLp.toLp 2 (K s *ᵥ nNoisy δ s - diagCovSqrtInv σ *ᵥ (eTrue + δ))‖ -
          ‖WithLp.toLp 2 (K s *ᵥ nZero s - rTrue)‖| ≤
          2 * ‖WithLp.toLp 2 (diagCovSqrtInv σ *ᵥ δ)‖ := fun s hs ↦ by
      have hlip := tikhonovResidual_lip_of_data le_rfl (hoptN δ s hs) (hopt0 s hs)
      have hdiff_r : WithLp.toLp 2 (diagCovSqrtInv σ *ᵥ (eTrue + δ) - rTrue) =
          WithLp.toLp 2 (diagCovSqrtInv σ *ᵥ δ) := by
        ext i; simp [rTrue, mulVec_add]
      rw [hdiff_r] at hlip
      have hvec : WithLp.toLp 2 (K s *ᵥ nNoisy δ s - diagCovSqrtInv σ *ᵥ (eTrue + δ)) -
            WithLp.toLp 2 (K s *ᵥ nZero s - rTrue) =
          WithLp.toLp 2 (K s *ᵥ (nNoisy δ s - nZero s)) -
            WithLp.toLp 2 (diagCovSqrtInv σ *ᵥ δ) := by
        ext i; simp [rTrue, mulVec_add, mulVec_sub]; ring
      calc |‖WithLp.toLp 2 (K s *ᵥ nNoisy δ s - diagCovSqrtInv σ *ᵥ (eTrue + δ))‖ -
              ‖WithLp.toLp 2 (K s *ᵥ nZero s - rTrue)‖|
          ≤ ‖WithLp.toLp 2 (K s *ᵥ nNoisy δ s - diagCovSqrtInv σ *ᵥ (eTrue + δ)) -
              WithLp.toLp 2 (K s *ᵥ nZero s - rTrue)‖ := abs_norm_sub_norm_le _ _
        _ = ‖WithLp.toLp 2 (K s *ᵥ (nNoisy δ s - nZero s)) -
              WithLp.toLp 2 (diagCovSqrtInv σ *ᵥ δ)‖ := by rw [hvec]
        _ ≤ ‖WithLp.toLp 2 (K s *ᵥ (nNoisy δ s - nZero s))‖ +
              ‖WithLp.toLp 2 (diagCovSqrtInv σ *ᵥ δ)‖ := norm_sub_le _ _
        _ ≤ 2 * ‖WithLp.toLp 2 (diagCovSqrtInv σ *ᵥ δ)‖ := by linarith
    have hp_lb := (abs_le.mp (hunif (p δ) (hp_mem δ))).1
    have ht_ub := (abs_le.mp (hunif t ht)).2
    have hp_min_t :
        ‖WithLp.toLp 2 (K (p δ) *ᵥ nNoisy δ (p δ) - diagCovSqrtInv σ *ᵥ (eTrue + δ))‖ ≤
          ‖WithLp.toLp 2 (K t *ᵥ nNoisy δ t - diagCovSqrtInv σ *ᵥ (eTrue + δ))‖ :=
      hp_min δ t ht
    by_contra hnot_ball
    have hge : ‖WithLp.toLp 2 (K s₀ *ᵥ nZero s₀ - rTrue)‖ ≤
        ‖WithLp.toLp 2 (K (p δ) *ᵥ nZero (p δ) - rTrue)‖ := hs₀_min ⟨hp_mem δ, hnot_ball⟩
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hF_ne
    refine Eventually.of_forall fun δ ↦ ?_
    by_contra hnot_ball
    have hp_F : p δ ∈ F := ⟨hp_mem δ, hnot_ball⟩
    rw [hF_ne] at hp_F
    exact hp_F

end FractionRetrieval

/-! ### 4. Convergence of Regularized Reconstructions with Fraction Retrieval (Section 6.2) -/

section TwoComponentConvergence

variable {ι ι_l κ Ω : Type*} [Fintype ι] [Fintype ι_l]

/-- Uniform `O(α^{1/2})` noise-free Tikhonov solution error bound over `p ∈ [0, 1]` when `K` is
continuous and injective on `[0, 1]` under conical constraints `-C n ≤ 0`. -/
theorem twoComponentNoiseFree_uniform_sol_bound [DecidableEq ι] {K : ℝ → Matrix ι_l ι ℝ}
    {rTrue : ι_l → ℝ} {C : Matrix κ ι ℝ}
    (hK_cont : ContinuousOn K (Set.Icc 0 1))
    (hK_inj : ∀ p ∈ Set.Icc (0 : ℝ) 1, Function.Injective (K p).mulVec) :
    ∃ B c : ℝ, 0 ≤ B ∧ 0 < c ∧
      (∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ nZero : ι → ℝ,
        Optimization.IsQPPrimalOpt (tikhonovHessian (K p) 0) (tikhonovGrad (K p) rTrue)
          (-C) 0 nZero →
        ‖WithLp.toLp 2 nZero‖ ≤ B) ∧
      (∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ α : ℝ, 0 ≤ α → ∀ nZero nReg : ι → ℝ,
        Optimization.IsQPPrimalOpt (tikhonovHessian (K p) 0) (tikhonovGrad (K p) rTrue)
          (-C) 0 nZero →
        Optimization.IsQPPrimalOpt (tikhonovHessian (K p) α) (tikhonovGrad (K p) rTrue)
          (-C) 0 nReg →
        ‖WithLp.toLp 2 (nReg - nZero)‖ ≤ (B / c) * Real.sqrt α) := by
  have h0_feas : Optimization.IsQPFeasible (-C) 0 (0 : ι → ℝ) := fun i ↦ by simp
  obtain ⟨c, hc, hlb⟩ := exists_uniform_norm_mulVec_lb_of_injective hK_cont hK_inj
  obtain ⟨B, hB, hbound⟩ := twoComponentSol_norm_bound_Icc h0_feas hK_cont hK_inj rTrue 0
  refine ⟨B, c, hB, hc, fun p hp nZero hopt0 ↦ ?_, fun p hp α hα nZero nReg hopt0 hoptα ↦ ?_⟩
  · exact hbound p hp rTrue (by simp) 0 le_rfl nZero hopt0
  · have hB0 : ‖WithLp.toLp 2 nZero‖ ≤ B := hbound p hp rTrue (by simp) 0 le_rfl nZero hopt0
    have hrate := (tikhonov_noiseFree_residual_rate_sq hα hopt0 hoptα).2
    have hsub : ‖WithLp.toLp 2 (K p *ᵥ (nReg - nZero))‖ =
        ‖WithLp.toLp 2 (K p *ᵥ (nZero - nReg))‖ := by
      have h : WithLp.toLp 2 (K p *ᵥ (nReg - nZero)) =
          -WithLp.toLp 2 (K p *ᵥ (nZero - nReg)) := by
        ext i; simp [mulVec_sub]
      rw [h, norm_neg]
    have hc_le : c * ‖WithLp.toLp 2 (nReg - nZero)‖ ≤ B * Real.sqrt α := by
      calc c * ‖WithLp.toLp 2 (nReg - nZero)‖
          ≤ ‖WithLp.toLp 2 (K p *ᵥ (nReg - nZero))‖ := hlb p hp (nReg - nZero)
        _ = ‖WithLp.toLp 2 (K p *ᵥ (nZero - nReg))‖ := hsub
        _ ≤ Real.sqrt α * ‖WithLp.toLp 2 nZero‖ := hrate
        _ ≤ Real.sqrt α * B := mul_le_mul_of_nonneg_left hB0 (Real.sqrt_nonneg _)
        _ = B * Real.sqrt α := mul_comm _ _
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith

/-- Canonical unregularized (`γ = 0`) minimizer under conical constraints `-C n ≤ 0`. -/
noncomputable def conicalZeroSol [DecidableEq ι] [Finite κ] (K : Matrix ι_l ι ℝ)
    (C : Matrix κ ι ℝ) (y : ι_l → ℝ) : ι → ℝ :=
  Classical.choose (exists_tikhonovSol K y le_rfl (-C) 0 ⟨0, fun _ ↦ by simp⟩)

lemma conicalZeroSol_spec [DecidableEq ι] [Finite κ] (K : Matrix ι_l ι ℝ) (C : Matrix κ ι ℝ)
    (y : ι_l → ℝ) :
    Optimization.IsQPPrimalOpt (tikhonovHessian K 0) (tikhonovGrad K y) (-C) 0
      (conicalZeroSol K C y) :=
  Classical.choose_spec (exists_tikhonovSol K y le_rfl (-C) 0 ⟨0, fun _ ↦ by simp⟩)

/-- Canonical Borel-measurable fraction selector `p*(y) = inf argmin_{s ∈ [0, 1]} ‖K_s n_s^y - y‖₂`
for Section 6.2. -/
noncomputable def argminResidualIcc [DecidableEq ι] [Finite κ] (K : ℝ → Matrix ι_l ι ℝ)
    (C : Matrix κ ι ℝ) (y : ι_l → ℝ) : ℝ :=
  sInf {s ∈ Set.Icc (0 : ℝ) 1 | ∀ u ∈ Set.Icc (0 : ℝ) 1,
    ‖WithLp.toLp 2 (K s *ᵥ conicalZeroSol (K s) C y - y)‖ ≤
      ‖WithLp.toLp 2 (K u *ᵥ conicalZeroSol (K u) C y - y)‖}

lemma argminResidualIcc_def [DecidableEq ι] [Finite κ] (K : ℝ → Matrix ι_l ι ℝ)
    (C : Matrix κ ι ℝ) (y : ι_l → ℝ) :
    argminResidualIcc K C y =
      sInf {s ∈ Set.Icc (0 : ℝ) 1 | ∀ u ∈ Set.Icc (0 : ℝ) 1,
        ‖WithLp.toLp 2 (K s *ᵥ conicalZeroSol (K s) C y - y)‖ ≤
          ‖WithLp.toLp 2 (K u *ᵥ conicalZeroSol (K u) C y - y)‖} := rfl

private lemma continuousOn_conicalResidual_prod [DecidableEq ι] [Finite κ]
    {K : ℝ → Matrix ι_l ι ℝ} (C : Matrix κ ι ℝ) (hK_cont : ContinuousOn K (Set.Icc 0 1))
    (hK_inj : ∀ p ∈ Set.Icc (0 : ℝ) 1, Function.Injective (K p).mulVec) :
    ContinuousOn
      (fun q : ℝ × (ι_l → ℝ) ↦ ‖WithLp.toLp 2 (K q.1 *ᵥ conicalZeroSol (K q.1) C q.2 - q.2)‖)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
  have hsol := twoComponentSol_continuousOn_prod (Y := Set.univ) le_rfl
    (fun p y ↦ conicalZeroSol (K p) C y) hK_cont (fun _ ↦ hK_inj)
    (fun p _ y _ ↦ conicalZeroSol_spec (K p) C y)
  have hcont_toLp : Continuous (WithLp.toLp 2 : (ι_l → ℝ) → EuclideanSpace ℝ ι_l) :=
    (EuclideanSpace.equiv ι_l ℝ).symm.continuous
  have hcont_ofLp : Continuous (WithLp.ofLp : EuclideanSpace ℝ ι → (ι → ℝ)) :=
    (EuclideanSpace.equiv ι ℝ).continuous
  have hK_fst : ContinuousOn (fun q : ℝ × (ι_l → ℝ) ↦ K q.1)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) :=
    hK_cont.comp continuousOn_fst fun _ hq ↦ hq.1
  have hmul : ContinuousOn
      (fun q : ℝ × (ι_l → ℝ) ↦ K q.1 *ᵥ conicalZeroSol (K q.1) C q.2 - q.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
    refine continuousOn_pi.2 fun i ↦ ?_
    refine (continuousOn_finsetSum Finset.univ fun j _ ↦ ?_).sub
      ((continuous_apply i).comp continuous_snd).continuousOn
    have hKij : ContinuousOn (fun q : ℝ × (ι_l → ℝ) ↦ K q.1 i j)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) :=
      continuousOn_pi.1 (continuousOn_pi.1 hK_fst i) j
    have hnj : ContinuousOn (fun q : ℝ × (ι_l → ℝ) ↦ conicalZeroSol (K q.1) C q.2 j)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) :=
      ((continuous_apply j).comp hcont_ofLp).comp_continuousOn hsol
    exact hKij.mul hnj
  exact ContinuousOn.norm (hcont_toLp.comp_continuousOn hmul)

/-- `argminResidualIcc` lies in `[0, 1]` and minimizes `s ↦ ‖K_s n_s^y - y‖₂` over `[0, 1]`. -/
theorem argminResidualIcc_mem_and_isMin [DecidableEq ι] [Finite κ] {K : ℝ → Matrix ι_l ι ℝ}
    (C : Matrix κ ι ℝ) (hK_cont : ContinuousOn K (Set.Icc 0 1))
    (hK_inj : ∀ p ∈ Set.Icc (0 : ℝ) 1, Function.Injective (K p).mulVec) (y : ι_l → ℝ) :
    argminResidualIcc K C y ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ‖WithLp.toLp 2 (K (argminResidualIcc K C y) *ᵥ
            conicalZeroSol (K (argminResidualIcc K C y)) C y - y)‖ ≤
          ‖WithLp.toLp 2 (K s *ᵥ conicalZeroSol (K s) C y - y)‖ := by
  let A : Set ℝ := {s ∈ Set.Icc (0 : ℝ) 1 | ∀ u ∈ Set.Icc (0 : ℝ) 1,
    ‖WithLp.toLp 2 (K s *ᵥ conicalZeroSol (K s) C y - y)‖ ≤
      ‖WithLp.toLp 2 (K u *ᵥ conicalZeroSol (K u) C y - y)‖}
  have hres_cont := (twoComponentResidual_continuousOn_and_attainment y le_rfl
    (fun s ↦ conicalZeroSol (K s) C y) hK_cont (fun _ ↦ hK_inj)
    (fun s _ ↦ conicalZeroSol_spec (K s) C y)).1
  obtain ⟨sStar, hsStar, hsStar_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, le_rfl, zero_le_one⟩ hres_cont
  have hA_ne : A.Nonempty := ⟨sStar, hsStar, fun u hu ↦ hsStar_min hu⟩
  have hA_closed : IsClosed A := by
    have heq : A = Set.Icc (0 : ℝ) 1 ∩ ⋂ u ∈ Set.Icc (0 : ℝ) 1,
        {s ∈ Set.Icc (0 : ℝ) 1 |
          ‖WithLp.toLp 2 (K s *ᵥ conicalZeroSol (K s) C y - y)‖ ≤
            ‖WithLp.toLp 2 (K u *ᵥ conicalZeroSol (K u) C y - y)‖} := by
      ext s
      simp only [A, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨h.1, fun u hu ↦ ⟨h.1, h.2 u hu⟩⟩,
        fun h ↦ ⟨h.1, fun u hu ↦ (h.2 u hu).2⟩⟩
    rw [heq]
    refine isClosed_Icc.inter (isClosed_biInter fun u _ ↦ ?_)
    exact hres_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hA_bdd : BddBelow A := ⟨0, fun _ hs ↦ hs.1.1⟩
  have hmem : argminResidualIcc K C y ∈ A := hA_closed.csInf_mem hA_ne hA_bdd
  exact ⟨hmem.1, hmem.2⟩

/-- Lower semicontinuity and Borel measurability of the canonical minimizer `y ↦ argminResidualIcc
K C y`. -/
theorem measurable_argminResidualIcc [DecidableEq ι] [Finite κ] {K : ℝ → Matrix ι_l ι ℝ}
    (C : Matrix κ ι ℝ) (hK_cont : ContinuousOn K (Set.Icc 0 1))
    (hK_inj : ∀ p ∈ Set.Icc (0 : ℝ) 1, Function.Injective (K p).mulVec) :
    LowerSemicontinuous (argminResidualIcc K C) ∧ Measurable (argminResidualIcc K C) := by
  let f : ℝ × (ι_l → ℝ) → ℝ := fun q ↦
    ‖WithLp.toLp 2 (K q.1 *ᵥ conicalZeroSol (K q.1) C q.2 - q.2)‖
  have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) :=
    continuousOn_conicalResidual_prod C hK_cont hK_inj
  have hlsc : LowerSemicontinuous (argminResidualIcc K C) := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro a
    refine IsSeqClosed.isClosed fun y_seq y₀ hy_seq hy_tend ↦ ?_
    let s_seq : ℕ → ℝ := fun k ↦ argminResidualIcc K C (y_seq k)
    have hs_mem : ∀ k, s_seq k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
      (argminResidualIcc_mem_and_isMin C hK_cont hK_inj (y_seq k)).1
    obtain ⟨sStar, hsStar_Icc, φ, hφ_mono, hs_tend⟩ := isCompact_Icc.tendsto_subseq hs_mem
    have hsStar_le : sStar ≤ a :=
      le_of_tendsto hs_tend (Eventually.of_forall fun k ↦ hy_seq (φ k))
    have hsStar_min : ∀ u ∈ Set.Icc (0 : ℝ) 1, f (sStar, y₀) ≤ f (u, y₀) := by
      intro u hu
      have hpair_tend : Tendsto (fun k ↦ (s_seq (φ k), y_seq (φ k))) atTop (𝓝 (sStar, y₀)) :=
        hs_tend.prodMk_nhds (hy_tend.comp hφ_mono.tendsto_atTop)
      have hlhs : Tendsto (fun k ↦ f (s_seq (φ k), y_seq (φ k))) atTop (𝓝 (f (sStar, y₀))) := by
        have hcwa : ContinuousWithinAt f (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) (sStar, y₀) :=
          hf_cont (sStar, y₀) ⟨hsStar_Icc, Set.mem_univ _⟩
        exact hcwa.tendsto.comp
          (tendsto_nhdsWithin_iff.mpr
            ⟨hpair_tend, Eventually.of_forall fun k ↦ ⟨hs_mem (φ k), Set.mem_univ _⟩⟩)
      have hrhs_tend : Tendsto (fun k ↦ (u, y_seq (φ k))) atTop (𝓝 (u, y₀)) :=
        tendsto_const_nhds.prodMk_nhds (hy_tend.comp hφ_mono.tendsto_atTop)
      have hrhs : Tendsto (fun k ↦ f (u, y_seq (φ k))) atTop (𝓝 (f (u, y₀))) := by
        have hcwa : ContinuousWithinAt f (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) (u, y₀) :=
          hf_cont (u, y₀) ⟨hu, Set.mem_univ _⟩
        exact hcwa.tendsto.comp
          (tendsto_nhdsWithin_iff.mpr
            ⟨hrhs_tend, Eventually.of_forall fun _ ↦ ⟨hu, Set.mem_univ _⟩⟩)
      refine le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun k ↦ ?_)
      exact (argminResidualIcc_mem_and_isMin C hK_cont hK_inj (y_seq (φ k))).2 u hu
    have hA_bdd : BddBelow {s ∈ Set.Icc (0 : ℝ) 1 | ∀ u ∈ Set.Icc (0 : ℝ) 1,
        f (s, y₀) ≤ f (u, y₀)} := ⟨0, fun _ hs ↦ hs.1.1⟩
    have hinf_le : argminResidualIcc K C y₀ ≤ sStar :=
      csInf_le hA_bdd ⟨hsStar_Icc, hsStar_min⟩
    exact hinf_le.trans hsStar_le
  exact ⟨hlsc, hlsc.measurable⟩

/-- **Theorem 6.5 (Section 6.2)** for general `O(δ)` data perturbations and any
measurable minimizing fraction selector `p`: under `α(δ) → 0` and `δ² / α(δ) → 0`,
`lim_{δ → 0⁺} 𝔼(‖n_{p(δ, ·)}^{δ, α(δ)} - n_t‖₂) = 0`. -/
theorem twoComponentNoisy_convergence_of_bigO [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℝ → Matrix ι_l ι ℝ} {rTrue : ι_l → ℝ}
    {C : Matrix κ ι ℝ}
    (hK_cont : ContinuousOn K (Set.Icc 0 1))
    (hK_inj : ∀ p ∈ Set.Icc (0 : ℝ) 1, Function.Injective (K p).mulVec)
    {nZero : ℝ → ι → ℝ}
    (hopt0 : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Optimization.IsQPPrimalOpt (tikhonovHessian (K s) 0) (tikhonovGrad (K s) rTrue)
        (-C) 0 (nZero s))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (ht_min : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖WithLp.toLp 2 (K t *ᵥ nZero t - rTrue)‖ ^ 2 ≤
        ‖WithLp.toLp 2 (K s *ᵥ nZero s - rTrue)‖ ^ 2)
    (hcond : ∀ s ∈ Set.Icc (0 : ℝ) 1, s ≠ t →
      (K t *ᵥ nZero t - K s *ᵥ nZero s) ⬝ᵥ rTrue ≠ 0)
    {α : ℝ → ℝ} (hα_pos : ∀ δ, 0 < δ → 0 < α δ)
    (hα_zero : Tendsto α (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hδ_α : Tendsto (fun δ ↦ δ ^ 2 / α δ) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {r : ℝ → Ω → ι_l → ℝ}
    (hr_meas : ∀ δ, 0 < δ → Measurable (r δ))
    (hr_int : ∀ δ, 0 < δ → Integrable (fun ω ↦ ‖WithLp.toLp 2 (r δ ω - rTrue)‖) P)
    (hr_bigO : (fun δ ↦ ∫ ω, ‖WithLp.toLp 2 (r δ ω - rTrue)‖ ∂P) =O[𝓝[>] (0 : ℝ)] id)
    {p : ℝ → Ω → ℝ} (hp_meas : ∀ δ, 0 < δ → Measurable (p δ))
    (hp_mem : ∀ δ, 0 < δ → ∀ ω, p δ ω ∈ Set.Icc (0 : ℝ) 1)
    {nZeroNoisy : ℝ → Ω → ℝ → ι → ℝ}
    (hopt0_noisy : ∀ δ, 0 < δ → ∀ ω, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Optimization.IsQPPrimalOpt (tikhonovHessian (K s) 0) (tikhonovGrad (K s) (r δ ω))
        (-C) 0 (nZeroNoisy δ ω s))
    (hp_min : ∀ δ, 0 < δ → ∀ ω, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖WithLp.toLp 2 (K (p δ ω) *ᵥ nZeroNoisy δ ω (p δ ω) - r δ ω)‖ ≤
        ‖WithLp.toLp 2 (K s *ᵥ nZeroNoisy δ ω s - r δ ω)‖)
    {nNoisy : ℝ → Ω → ι → ℝ}
    (hopt_noisy : ∀ δ, 0 < δ → ∀ ω,
      Optimization.IsQPPrimalOpt (tikhonovHessian (K (p δ ω)) (α δ))
        (tikhonovGrad (K (p δ ω)) (r δ ω)) (-C) 0 (nNoisy δ ω)) :
    (∀ δ, 0 < δ → Integrable (fun ω ↦ ‖WithLp.toLp 2 (nNoisy δ ω - nZero t)‖) P) ∧
      Tendsto (fun δ ↦ ∫ ω, ‖WithLp.toLp 2 (nNoisy δ ω - nZero t)‖ ∂P)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h0_feas : Optimization.IsQPFeasible (-C) 0 (0 : ι → ℝ) := fun i ↦ by simp
  obtain ⟨B, c, hB, hc, hn0_bound, hreg_bound⟩ :=
    twoComponentNoiseFree_uniform_sol_bound (rTrue := rTrue) (C := C) hK_cont hK_inj
  have ht_uniq : ∀ s ∈ Set.Icc (0 : ℝ) 1, s ≠ t →
      ‖WithLp.toLp 2 (K t *ᵥ nZero t - rTrue)‖ < ‖WithLp.toLp 2 (K s *ᵥ nZero s - rTrue)‖ := by
    intro s hs hne
    have huniq := unique_twoComponent_fraction nZero hopt0 ht ht_min hcond s hs
    have hlt_sq : ‖WithLp.toLp 2 (K t *ᵥ nZero t - rTrue)‖ ^ 2 <
        ‖WithLp.toLp 2 (K s *ᵥ nZero s - rTrue)‖ ^ 2 := by
      by_contra hnot; push Not at hnot; exact hne (huniq hnot)
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hlt_sq
  choose solReg hsolReg_opt hsolReg_uniq using fun (a : {x : ℝ // 0 < x}) (s : ℝ) (y : ι_l → ℝ) ↦
    existsUnique_tikhonovSol (K s) y a.2 (-C) 0 ⟨0, h0_feas⟩
  let nRegDet : ℝ → ℝ → ι → ℝ := fun a s ↦
    if ha : 0 < a then solReg ⟨a, ha⟩ s rTrue else nZero s
  have hnRegDet_opt : ∀ a, 0 < a → ∀ s : ℝ,
      Optimization.IsQPPrimalOpt (tikhonovHessian (K s) a) (tikhonovGrad (K s) rTrue) (-C) 0
        (nRegDet a s) :=
    fun a ha s ↦ by simpa [nRegDet, ha] using hsolReg_opt ⟨a, ha⟩ s rTrue
  have hsolReg_cont : ∀ (a : {x : ℝ // 0 < x}),
      ContinuousOn (fun q : ℝ × (ι_l → ℝ) ↦ WithLp.toLp 2 (solReg a q.1 q.2))
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := fun a ↦
    twoComponentSol_continuousOn_prod (Y := Set.univ) a.2.le (fun s y ↦ solReg a s y) hK_cont
      (fun h0 ↦ absurd h0 a.2.ne') (fun s _ y _ ↦ hsolReg_opt a s y)
  have hint_noisy : ∀ δ, 0 < δ → Integrable (fun ω ↦ ‖WithLp.toLp 2 (nNoisy δ ω - nZero t)‖) P := by
    intro δ hδ
    have ha : 0 < α δ := hα_pos δ hδ
    let g : ℝ × (ι_l → ℝ) → ℝ := fun q ↦ ‖WithLp.toLp 2 (solReg ⟨α δ, ha⟩ q.1 q.2) -
      WithLp.toLp 2 (nZero t)‖
    have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) :=
      ((hsolReg_cont ⟨α δ, ha⟩).sub continuousOn_const).norm
    have hcomp_eq : (fun ω ↦ ‖WithLp.toLp 2 (nNoisy δ ω - nZero t)‖) =
        fun ω ↦ g (p δ ω, r δ ω) := by
      ext ω
      have heq : nNoisy δ ω = solReg ⟨α δ, ha⟩ (p δ ω) (r δ ω) :=
        hsolReg_uniq ⟨α δ, ha⟩ (p δ ω) (r δ ω) (nNoisy δ ω) (hopt_noisy δ hδ ω)
      simp [g, heq, WithLp.toLp_sub]
    have hmeas : AEStronglyMeasurable (fun ω ↦ ‖WithLp.toLp 2 (nNoisy δ ω - nZero t)‖) P := by
      rw [hcomp_eq]
      let f_sub : Ω → Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set (ι_l → ℝ)) := fun ω ↦
        ⟨(p δ ω, r δ ω), ⟨hp_mem δ hδ ω, Set.mem_univ _⟩⟩
      have hf_meas : Measurable f_sub :=
        Measurable.subtype_mk ((hp_meas δ hδ).prodMk (hr_meas δ hδ))
      have hg_sub : Continuous (fun x : Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set (ι_l → ℝ)) ↦ g x.1) :=
        continuousOn_iff_continuous_domRestrict.mp hg_cont
      exact (hg_sub.measurable.comp hf_meas).aestronglyMeasurable
    have hpoint : ∀ ω, ‖‖WithLp.toLp 2 (nNoisy δ ω - nZero t)‖‖ ≤
        ‖WithLp.toLp 2 (r δ ω - rTrue)‖ / Real.sqrt (α δ) +
          ((B / c) * Real.sqrt (α δ) + 2 * B) := fun ω ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      have h1 := tikhonovSol_lip_of_data ha (hopt_noisy δ hδ ω)
        (hnRegDet_opt (α δ) ha (p δ ω))
      have h2 := hreg_bound (p δ ω) (hp_mem δ hδ ω) (α δ) ha.le (nZero (p δ ω))
        (nRegDet (α δ) (p δ ω)) (hopt0 _ (hp_mem δ hδ ω)) (hnRegDet_opt (α δ) ha (p δ ω))
      have h3 : ‖WithLp.toLp 2 (nZero (p δ ω) - nZero t)‖ ≤ 2 * B := by
        have hp_b := hn0_bound (p δ ω) (hp_mem δ hδ ω) (nZero (p δ ω)) (hopt0 _ (hp_mem δ hδ ω))
        have ht_b := hn0_bound t ht (nZero t) (hopt0 t ht)
        have hsub : WithLp.toLp 2 (nZero (p δ ω) - nZero t) =
            WithLp.toLp 2 (nZero (p δ ω)) - WithLp.toLp 2 (nZero t) := by ext i; simp
        rw [hsub]; exact (norm_sub_le _ _).trans (by linarith)
      have htri : WithLp.toLp 2 (nNoisy δ ω - nZero t) =
          WithLp.toLp 2 (nNoisy δ ω - nRegDet (α δ) (p δ ω)) +
            WithLp.toLp 2 (nRegDet (α δ) (p δ ω) - nZero (p δ ω)) +
            WithLp.toLp 2 (nZero (p δ ω) - nZero t) := by
        ext i; simp
      rw [htri]
      have hadd1 :
          ‖WithLp.toLp 2 (nNoisy δ ω - nRegDet (α δ) (p δ ω)) +
              WithLp.toLp 2 (nRegDet (α δ) (p δ ω) - nZero (p δ ω))‖ ≤
            ‖WithLp.toLp 2 (nNoisy δ ω - nRegDet (α δ) (p δ ω))‖ +
              ‖WithLp.toLp 2 (nRegDet (α δ) (p δ ω) - nZero (p δ ω))‖ :=
        norm_add_le _ _
      have hadd2 :
          ‖WithLp.toLp 2 (nNoisy δ ω - nRegDet (α δ) (p δ ω)) +
              WithLp.toLp 2 (nRegDet (α δ) (p δ ω) - nZero (p δ ω)) +
              WithLp.toLp 2 (nZero (p δ ω) - nZero t)‖ ≤
            ‖WithLp.toLp 2 (nNoisy δ ω - nRegDet (α δ) (p δ ω)) +
                WithLp.toLp 2 (nRegDet (α δ) (p δ ω) - nZero (p δ ω))‖ +
              ‖WithLp.toLp 2 (nZero (p δ ω) - nZero t)‖ :=
        norm_add_le _ _
      linarith
    have hdom : Integrable (fun ω ↦ ‖WithLp.toLp 2 (r δ ω - rTrue)‖ / Real.sqrt (α δ) +
        ((B / c) * Real.sqrt (α δ) + 2 * B)) P :=
      ((hr_int δ hδ).div_const _).add (integrable_const _)
    exact hdom.mono' hmeas (ae_of_all _ hpoint)
  refine ⟨hint_noisy, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := min 1 (ε / (4 * (B + 1)))
  have hη_pos : 0 < η := lt_min zero_lt_one (by positivity)
  have hcont_t := (twoComponentSol_continuousOn rTrue le_rfl nZero hK_cont (fun _ ↦ hK_inj) hopt0)
    t ht
  obtain ⟨ξ_p, hξ_pos, hξ_ball⟩ := Metric.continuousWithinAt_iff.mp hcont_t η hη_pos
  -- Choose `ρ₀ > 0` such that minimizers at `rTrue + ρ` with `‖ρ‖₂ < ρ₀` stay within `ξ_p` of `t`:
  let F := Set.Icc (0 : ℝ) 1 \ Metric.ball t ξ_p
  have hF_comp : IsCompact F := isCompact_Icc.diff Metric.isOpen_ball
  have hρ_gap : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ δ, 0 < δ → ∀ ω,
      ‖WithLp.toLp 2 (r δ ω - rTrue)‖ < ρ₀ →
      ‖WithLp.toLp 2 (nZero (p δ ω) - nZero t)‖ < ε / 4 := by
    by_cases hF_ne : F.Nonempty
    · have hcont_res0 := (twoComponentResidual_continuousOn_and_attainment rTrue le_rfl nZero
        hK_cont (fun _ ↦ hK_inj) hopt0).1
      obtain ⟨s₀, hs₀_F, hs₀_min⟩ := hF_comp.exists_isMinOn hF_ne
        (hcont_res0.mono Set.sdiff_subset)
      have hs₀_ne : s₀ ≠ t := fun h0 ↦ hs₀_F.2 (h0 ▸ Metric.mem_ball_self hξ_pos)
      have hgap : 0 < ‖WithLp.toLp 2 (K s₀ *ᵥ nZero s₀ - rTrue)‖ -
          ‖WithLp.toLp 2 (K t *ᵥ nZero t - rTrue)‖ := sub_pos.mpr (ht_uniq s₀ hs₀_F.1 hs₀_ne)
      let gap := ‖WithLp.toLp 2 (K s₀ *ᵥ nZero s₀ - rTrue)‖ -
        ‖WithLp.toLp 2 (K t *ᵥ nZero t - rTrue)‖
      refine ⟨gap / 5, by dsimp only [gap]; positivity, fun δ hδ ω hρ_lt ↦ ?_⟩
      have hunif : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          |‖WithLp.toLp 2 (K s *ᵥ nZeroNoisy δ ω s - r δ ω)‖ -
            ‖WithLp.toLp 2 (K s *ᵥ nZero s - rTrue)‖| ≤
            2 * ‖WithLp.toLp 2 (r δ ω - rTrue)‖ := fun s hs ↦ by
        have hlip := tikhonovResidual_lip_of_data le_rfl (hopt0_noisy δ hδ ω s hs) (hopt0 s hs)
        have hvec : WithLp.toLp 2 (K s *ᵥ nZeroNoisy δ ω s - r δ ω) -
              WithLp.toLp 2 (K s *ᵥ nZero s - rTrue) =
            WithLp.toLp 2 (K s *ᵥ (nZeroNoisy δ ω s - nZero s)) -
              WithLp.toLp 2 (r δ ω - rTrue) := by
          ext i; simp [mulVec_sub]; ring
        calc |‖WithLp.toLp 2 (K s *ᵥ nZeroNoisy δ ω s - r δ ω)‖ -
                ‖WithLp.toLp 2 (K s *ᵥ nZero s - rTrue)‖|
            ≤ ‖WithLp.toLp 2 (K s *ᵥ nZeroNoisy δ ω s - r δ ω) -
                WithLp.toLp 2 (K s *ᵥ nZero s - rTrue)‖ := abs_norm_sub_norm_le _ _
          _ = ‖WithLp.toLp 2 (K s *ᵥ (nZeroNoisy δ ω s - nZero s)) -
                WithLp.toLp 2 (r δ ω - rTrue)‖ := by rw [hvec]
          _ ≤ ‖WithLp.toLp 2 (K s *ᵥ (nZeroNoisy δ ω s - nZero s))‖ +
                ‖WithLp.toLp 2 (r δ ω - rTrue)‖ := norm_sub_le _ _
          _ ≤ 2 * ‖WithLp.toLp 2 (r δ ω - rTrue)‖ := by linarith
      have hp_lb := (abs_le.mp (hunif (p δ ω) (hp_mem δ hδ ω))).1
      have ht_ub := (abs_le.mp (hunif t ht)).2
      have hp_min_t := hp_min δ hδ ω t ht
      dsimp only [gap] at hρ_lt
      have hp_in_ball : p δ ω ∈ Metric.ball t ξ_p := by
        by_contra hnot
        have hge : ‖WithLp.toLp 2 (K s₀ *ᵥ nZero s₀ - rTrue)‖ ≤
            ‖WithLp.toLp 2 (K (p δ ω) *ᵥ nZero (p δ ω) - rTrue)‖ :=
          hs₀_min ⟨hp_mem δ hδ ω, hnot⟩
        linarith
      have hsol_lt := hξ_ball (hp_mem δ hδ ω) hp_in_ball
      have hdist_eq : dist (WithLp.toLp 2 (nZero (p δ ω))) (WithLp.toLp 2 (nZero t)) =
          ‖WithLp.toLp 2 (nZero (p δ ω) - nZero t)‖ := by rw [dist_eq_norm, WithLp.toLp_sub]
      rw [hdist_eq] at hsol_lt
      calc ‖WithLp.toLp 2 (nZero (p δ ω) - nZero t)‖
          < η := hsol_lt
        _ ≤ ε / (4 * (B + 1)) := min_le_right _ _
        _ ≤ ε / 4 := div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith)
    · rw [Set.not_nonempty_iff_eq_empty] at hF_ne
      refine ⟨1, zero_lt_one, fun δ hδ ω _ ↦ ?_⟩
      have hp_in_ball : p δ ω ∈ Metric.ball t ξ_p := by
        by_contra hnot
        have hp_F : p δ ω ∈ F := ⟨hp_mem δ hδ ω, hnot⟩
        rw [hF_ne] at hp_F
        exact hp_F
      have hsol_lt := hξ_ball (hp_mem δ hδ ω) hp_in_ball
      rw [dist_eq_norm, ← WithLp.toLp_sub] at hsol_lt
      calc ‖WithLp.toLp 2 (nZero (p δ ω) - nZero t)‖
          < η := hsol_lt
        _ ≤ ε / (4 * (B + 1)) := min_le_right _ _
        _ ≤ ε / 4 := div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith)
  obtain ⟨ρ₀, hρ₀, hp_close⟩ := hρ_gap
  obtain ⟨C₀, hC₀_ev⟩ := Asymptotics.isBigO_iff.mp hr_bigO
  have hterm1 : Tendsto
      (fun δ ↦ (∫ ω, ‖WithLp.toLp 2 (r δ ω - rTrue)‖ ∂P) / Real.sqrt (α δ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hsqrt_lim : Tendsto (fun δ ↦ Real.sqrt (δ ^ 2 / α δ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hδ_α
    have hub_lim : Tendsto (fun δ ↦ max C₀ 0 * Real.sqrt (δ ^ 2 / α δ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hsqrt_lim
    refine squeeze_zero' (eventually_nhdsWithin_of_forall fun δ _ ↦
        div_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (Real.sqrt_nonneg _))
      ?_ hub_lim
    filter_upwards [hC₀_ev, self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with δ hδ_big hδ_pos
    have hnn_int : 0 ≤ ∫ ω, ‖WithLp.toLp 2 (r δ ω - rTrue)‖ ∂P :=
      integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_of_nonneg hnn_int, id_eq, Real.norm_of_nonneg hδ_pos.le] at hδ_big
    have hle_max : ∫ ω, ‖WithLp.toLp 2 (r δ ω - rTrue)‖ ∂P ≤ max C₀ 0 * δ :=
      hδ_big.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ_pos.le)
    calc (∫ ω, ‖WithLp.toLp 2 (r δ ω - rTrue)‖ ∂P) / Real.sqrt (α δ)
        ≤ (max C₀ 0 * δ) / Real.sqrt (α δ) :=
          div_le_div_of_nonneg_right hle_max (Real.sqrt_nonneg _)
      _ = max C₀ 0 * Real.sqrt (δ ^ 2 / α δ) := by
          rw [Real.sqrt_div (sq_nonneg δ), Real.sqrt_sq hδ_pos.le, mul_div_assoc]
  have hterm2 : Tendsto (fun δ ↦ (B / c) * Real.sqrt (α δ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp hα_zero
    simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using tendsto_const_nhds.mul h1
  have hterm3 : Tendsto (fun δ ↦ (2 * B / ρ₀) * ∫ ω, ‖WithLp.toLp 2 (r δ ω - rTrue)‖ ∂P)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hint_lim : Tendsto (fun δ ↦ ∫ ω, ‖WithLp.toLp 2 (r δ ω - rTrue)‖ ∂P)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hlim : Tendsto (fun δ : ℝ ↦ max C₀ 0 * δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hid : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        have hmul : Tendsto (fun δ : ℝ ↦ max C₀ 0 * δ) (𝓝[>] (0 : ℝ)) (𝓝 (max C₀ 0 * 0)) :=
          (tendsto_const_nhds (x := max C₀ 0)).mul hid
        rwa [mul_zero] at hmul
      refine squeeze_zero' (eventually_nhdsWithin_of_forall fun _ _ ↦
          integral_nonneg fun _ ↦ norm_nonneg _) ?_ hlim
      filter_upwards [hC₀_ev, self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with δ hδ_big hδ_pos
      have hnn_int : 0 ≤ ∫ ω, ‖WithLp.toLp 2 (r δ ω - rTrue)‖ ∂P :=
        integral_nonneg fun _ ↦ norm_nonneg _
      rw [Real.norm_of_nonneg hnn_int, id_eq, Real.norm_of_nonneg hδ_pos.le] at hδ_big
      exact hδ_big.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ_pos.le)
    have hmul0 :
        Tendsto (fun δ ↦ (2 * B / ρ₀) * ∫ ω, ‖WithLp.toLp 2 (r δ ω - rTrue)‖ ∂P)
          (𝓝[>] (0 : ℝ)) (𝓝 ((2 * B / ρ₀) * 0)) :=
      (tendsto_const_nhds (x := 2 * B / ρ₀)).mul hint_lim
    rwa [mul_zero] at hmul0
  have hev1 := Metric.tendsto_nhds.mp hterm1 (ε / 4) (by positivity)
  have hev2 := Metric.tendsto_nhds.mp hterm2 (ε / 4) (by positivity)
  have hev3 := Metric.tendsto_nhds.mp hterm3 (ε / 4) (by positivity)
  filter_upwards [hev1, hev2, hev3, self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with
    δ hm1 hm2 hm3 hδ_pos
  have hb1 : (∫ ω, ‖WithLp.toLp 2 (r δ ω - rTrue)‖ ∂P) / Real.sqrt (α δ) < ε / 4 := by
    have hnn : 0 ≤ (∫ ω, ‖WithLp.toLp 2 (r δ ω - rTrue)‖ ∂P) / Real.sqrt (α δ) :=
      div_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (Real.sqrt_nonneg _)
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnn] using hm1
  have hb2 : (B / c) * Real.sqrt (α δ) < ε / 4 := by
    have hnn : 0 ≤ (B / c) * Real.sqrt (α δ) := by positivity
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnn] using hm2
  have hb3 : (2 * B / ρ₀) * ∫ ω, ‖WithLp.toLp 2 (r δ ω - rTrue)‖ ∂P < ε / 4 := by
    have hnn : 0 ≤ (2 * B / ρ₀) * ∫ ω, ‖WithLp.toLp 2 (r δ ω - rTrue)‖ ∂P :=
      mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnn] using hm3
  have ha : 0 < α δ := hα_pos δ hδ_pos
  have hmarkov : P.real {ω | ρ₀ ≤ ‖WithLp.toLp 2 (r δ ω - rTrue)‖} ≤
      (∫ ω, ‖WithLp.toLp 2 (r δ ω - rTrue)‖ ∂P) / ρ₀ := by
    have hm := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun _ ↦ norm_nonneg _) (hr_int δ hδ_pos) ρ₀
    exact (le_div_iff₀ hρ₀).mpr (by linarith)
  have hbad_meas : MeasurableSet {ω | ρ₀ ≤ ‖WithLp.toLp 2 (r δ ω - rTrue)‖} := by
    have hcont : Continuous (fun y : ι_l → ℝ ↦ ‖WithLp.toLp 2 (y - rTrue)‖) :=
      ((EuclideanSpace.equiv ι_l ℝ).symm.continuous.comp (continuous_id.sub continuous_const)).norm
    exact (measurableSet_Ici.preimage (hcont.measurable.comp (hr_meas δ hδ_pos)))
  have h3_point : ∀ ω, ‖WithLp.toLp 2 (nZero (p δ ω) - nZero t)‖ ≤
      ε / 4 + Set.indicator {ω | ρ₀ ≤ ‖WithLp.toLp 2 (r δ ω - rTrue)‖} (fun _ ↦ 2 * B) ω := by
    intro ω
    by_cases hω : ρ₀ ≤ ‖WithLp.toLp 2 (r δ ω - rTrue)‖
    · have h3 : ‖WithLp.toLp 2 (nZero (p δ ω) - nZero t)‖ ≤ 2 * B := by
        have hp_b := hn0_bound (p δ ω) (hp_mem δ hδ_pos ω) (nZero (p δ ω))
          (hopt0 _ (hp_mem δ hδ_pos ω))
        have ht_b := hn0_bound t ht (nZero t) (hopt0 t ht)
        have hsub : WithLp.toLp 2 (nZero (p δ ω) - nZero t) =
            WithLp.toLp 2 (nZero (p δ ω)) - WithLp.toLp 2 (nZero t) := by ext i; simp
        rw [hsub]; exact (norm_sub_le _ _).trans (by linarith)
      rw [Set.indicator_of_mem hω]; linarith
    · have hω' : ω ∉ {ω | ρ₀ ≤ ‖WithLp.toLp 2 (r δ ω - rTrue)‖} := hω
      rw [Set.indicator_of_notMem hω', add_zero]
      exact (hp_close δ hδ_pos ω (lt_of_not_ge hω)).le
  have hpoint : ∀ ω, ‖WithLp.toLp 2 (nNoisy δ ω - nZero t)‖ ≤
      ‖WithLp.toLp 2 (r δ ω - rTrue)‖ / Real.sqrt (α δ) +
        ((B / c) * Real.sqrt (α δ) +
          (ε / 4 + Set.indicator {ω | ρ₀ ≤ ‖WithLp.toLp 2 (r δ ω - rTrue)‖}
            (fun _ ↦ 2 * B) ω)) := fun ω ↦ by
    have h1 := tikhonovSol_lip_of_data ha (hopt_noisy δ hδ_pos ω)
      (hnRegDet_opt (α δ) ha (p δ ω))
    have h2 := hreg_bound (p δ ω) (hp_mem δ hδ_pos ω) (α δ) ha.le (nZero (p δ ω))
      (nRegDet (α δ) (p δ ω)) (hopt0 _ (hp_mem δ hδ_pos ω)) (hnRegDet_opt (α δ) ha (p δ ω))
    have h3 := h3_point ω
    have htri : WithLp.toLp 2 (nNoisy δ ω - nZero t) =
        WithLp.toLp 2 (nNoisy δ ω - nRegDet (α δ) (p δ ω)) +
          WithLp.toLp 2 (nRegDet (α δ) (p δ ω) - nZero (p δ ω)) +
          WithLp.toLp 2 (nZero (p δ ω) - nZero t) := by
      ext i; simp
    rw [htri]
    calc ‖WithLp.toLp 2 (nNoisy δ ω - nRegDet (α δ) (p δ ω)) +
            WithLp.toLp 2 (nRegDet (α δ) (p δ ω) - nZero (p δ ω)) +
            WithLp.toLp 2 (nZero (p δ ω) - nZero t)‖
        ≤ ‖WithLp.toLp 2 (nNoisy δ ω - nRegDet (α δ) (p δ ω)) +
              WithLp.toLp 2 (nRegDet (α δ) (p δ ω) - nZero (p δ ω))‖ +
            ‖WithLp.toLp 2 (nZero (p δ ω) - nZero t)‖ := norm_add_le _ _
      _ ≤ ‖WithLp.toLp 2 (nNoisy δ ω - nRegDet (α δ) (p δ ω))‖ +
            ‖WithLp.toLp 2 (nRegDet (α δ) (p δ ω) - nZero (p δ ω))‖ +
            ‖WithLp.toLp 2 (nZero (p δ ω) - nZero t)‖ := by
          linarith [norm_add_le (WithLp.toLp 2 (nNoisy δ ω - nRegDet (α δ) (p δ ω)))
            (WithLp.toLp 2 (nRegDet (α δ) (p δ ω) - nZero (p δ ω)))]
      _ ≤ _ := by linarith
  have hint_ind : Integrable
      (Set.indicator {ω | ρ₀ ≤ ‖WithLp.toLp 2 (r δ ω - rTrue)‖} (fun _ ↦ 2 * B)) P :=
    (integrable_const (2 * B)).indicator hbad_meas
  have hint_dom : Integrable (fun ω ↦
      ‖WithLp.toLp 2 (r δ ω - rTrue)‖ / Real.sqrt (α δ) +
        ((B / c) * Real.sqrt (α δ) +
          (ε / 4 + Set.indicator {ω | ρ₀ ≤ ‖WithLp.toLp 2 (r δ ω - rTrue)‖}
            (fun _ ↦ 2 * B) ω))) P :=
    ((hr_int δ hδ_pos).div_const _).add
      ((integrable_const _).add ((integrable_const _).add hint_ind))
  have hint_mono := integral_mono (hint_noisy δ hδ_pos) hint_dom hpoint
  have hint1 :
      ∫ ω, (‖WithLp.toLp 2 (r δ ω - rTrue)‖ / Real.sqrt (α δ) +
          ((B / c) * Real.sqrt (α δ) +
            (ε / 4 + Set.indicator {ω | ρ₀ ≤ ‖WithLp.toLp 2 (r δ ω - rTrue)‖}
              (fun _ ↦ 2 * B) ω))) ∂P =
        (∫ ω, ‖WithLp.toLp 2 (r δ ω - rTrue)‖ / Real.sqrt (α δ) ∂P) +
          ∫ ω, ((B / c) * Real.sqrt (α δ) +
            (ε / 4 + Set.indicator {ω | ρ₀ ≤ ‖WithLp.toLp 2 (r δ ω - rTrue)‖}
              (fun _ ↦ 2 * B) ω)) ∂P := by
    simpa only [Pi.add_apply] using
      integral_add (f := fun ω ↦ ‖WithLp.toLp 2 (r δ ω - rTrue)‖ / Real.sqrt (α δ))
        (g := fun ω ↦ (B / c) * Real.sqrt (α δ) +
          (ε / 4 + Set.indicator {ω | ρ₀ ≤ ‖WithLp.toLp 2 (r δ ω - rTrue)‖} (fun _ ↦ 2 * B) ω))
        ((hr_int δ hδ_pos).div_const _)
        ((integrable_const _).add ((integrable_const _).add hint_ind))
  have hint2 :
      ∫ ω, ((B / c) * Real.sqrt (α δ) +
          (ε / 4 + Set.indicator {ω | ρ₀ ≤ ‖WithLp.toLp 2 (r δ ω - rTrue)‖}
            (fun _ ↦ 2 * B) ω)) ∂P =
        (∫ (_ : Ω), (B / c) * Real.sqrt (α δ) ∂P) +
          ∫ ω, (ε / 4 + Set.indicator {ω | ρ₀ ≤ ‖WithLp.toLp 2 (r δ ω - rTrue)‖}
            (fun _ ↦ 2 * B) ω) ∂P := by
    simpa only [Pi.add_apply] using
      integral_add (f := fun _ ↦ (B / c) * Real.sqrt (α δ))
        (g := fun ω ↦ ε / 4 +
          Set.indicator {ω | ρ₀ ≤ ‖WithLp.toLp 2 (r δ ω - rTrue)‖} (fun _ ↦ 2 * B) ω)
        (integrable_const _) ((integrable_const _).add hint_ind)
  have hint3 :
      ∫ ω, (ε / 4 + Set.indicator {ω | ρ₀ ≤ ‖WithLp.toLp 2 (r δ ω - rTrue)‖}
          (fun _ ↦ 2 * B) ω) ∂P =
        (∫ (_ : Ω), ε / 4 ∂P) +
          ∫ ω, Set.indicator {ω | ρ₀ ≤ ‖WithLp.toLp 2 (r δ ω - rTrue)‖}
            (fun _ ↦ 2 * B) ω ∂P := by
    simpa only [Pi.add_apply] using
      integral_add (f := fun _ ↦ ε / 4)
        (g := Set.indicator {ω | ρ₀ ≤ ‖WithLp.toLp 2 (r δ ω - rTrue)‖} (fun _ ↦ 2 * B))
        (integrable_const _) hint_ind
  have hint_div : ∫ ω, ‖WithLp.toLp 2 (r δ ω - rTrue)‖ / Real.sqrt (α δ) ∂P =
      (∫ ω, ‖WithLp.toLp 2 (r δ ω - rTrue)‖ ∂P) / Real.sqrt (α δ) :=
    integral_div _ _
  have hint_c1 : ∫ (_ : Ω), (B / c) * Real.sqrt (α δ) ∂P = (B / c) * Real.sqrt (α δ) := by
    rw [integral_const, probReal_univ, one_smul]
  have hint_c2 : ∫ (_ : Ω), ε / 4 ∂P = ε / 4 := by
    rw [integral_const, probReal_univ, one_smul]
  have hint_c3 :
      ∫ ω, Set.indicator {ω | ρ₀ ≤ ‖WithLp.toLp 2 (r δ ω - rTrue)‖} (fun _ ↦ 2 * B) ω ∂P =
      P.real {ω | ρ₀ ≤ ‖WithLp.toLp 2 (r δ ω - rTrue)‖} * (2 * B) := by
    rw [integral_indicator hbad_meas, setIntegral_const, smul_eq_mul]
  have hint_rhs :
      ∫ ω, (‖WithLp.toLp 2 (r δ ω - rTrue)‖ / Real.sqrt (α δ) +
        ((B / c) * Real.sqrt (α δ) +
          (ε / 4 + Set.indicator {ω | ρ₀ ≤ ‖WithLp.toLp 2 (r δ ω - rTrue)‖}
            (fun _ ↦ 2 * B) ω))) ∂P =
      (∫ ω, ‖WithLp.toLp 2 (r δ ω - rTrue)‖ ∂P) / Real.sqrt (α δ) +
        ((B / c) * Real.sqrt (α δ) +
          (ε / 4 + P.real {ω | ρ₀ ≤ ‖WithLp.toLp 2 (r δ ω - rTrue)‖} * (2 * B))) := by
    calc ∫ ω, (‖WithLp.toLp 2 (r δ ω - rTrue)‖ / Real.sqrt (α δ) +
          ((B / c) * Real.sqrt (α δ) +
            (ε / 4 + Set.indicator {ω | ρ₀ ≤ ‖WithLp.toLp 2 (r δ ω - rTrue)‖}
              (fun _ ↦ 2 * B) ω))) ∂P
        = (∫ ω, ‖WithLp.toLp 2 (r δ ω - rTrue)‖ / Real.sqrt (α δ) ∂P) +
            ∫ ω, ((B / c) * Real.sqrt (α δ) +
              (ε / 4 + Set.indicator {ω | ρ₀ ≤ ‖WithLp.toLp 2 (r δ ω - rTrue)‖}
                (fun _ ↦ 2 * B) ω)) ∂P := hint1
      _ = (∫ ω, ‖WithLp.toLp 2 (r δ ω - rTrue)‖ ∂P) / Real.sqrt (α δ) +
            ((∫ (_ : Ω), (B / c) * Real.sqrt (α δ) ∂P) +
              ∫ ω, (ε / 4 + Set.indicator {ω | ρ₀ ≤ ‖WithLp.toLp 2 (r δ ω - rTrue)‖}
                (fun _ ↦ 2 * B) ω) ∂P) := by rw [hint_div, hint2]
      _ = (∫ ω, ‖WithLp.toLp 2 (r δ ω - rTrue)‖ ∂P) / Real.sqrt (α δ) +
            ((B / c) * Real.sqrt (α δ) +
              ((∫ (_ : Ω), ε / 4 ∂P) +
                ∫ ω, Set.indicator {ω | ρ₀ ≤ ‖WithLp.toLp 2 (r δ ω - rTrue)‖}
                  (fun _ ↦ 2 * B) ω ∂P)) := by rw [hint_c1, hint3]
      _ = _ := by rw [hint_c2, hint_c3]
  rw [hint_rhs] at hint_mono
  have hind_bound : P.real {ω | ρ₀ ≤ ‖WithLp.toLp 2 (r δ ω - rTrue)‖} * (2 * B) ≤
      (2 * B / ρ₀) * ∫ ω, ‖WithLp.toLp 2 (r δ ω - rTrue)‖ ∂P := by
    calc P.real {ω | ρ₀ ≤ ‖WithLp.toLp 2 (r δ ω - rTrue)‖} * (2 * B)
        ≤ ((∫ ω, ‖WithLp.toLp 2 (r δ ω - rTrue)‖ ∂P) / ρ₀) * (2 * B) :=
          mul_le_mul_of_nonneg_right hmarkov (by positivity)
      _ = (2 * B / ρ₀) * ∫ ω, ‖WithLp.toLp 2 (r δ ω - rTrue)‖ ∂P := by ring
  have hdist_res : dist (∫ ω, ‖WithLp.toLp 2 (nNoisy δ ω - nZero t)‖ ∂P) 0 =
      ∫ ω, ‖WithLp.toLp 2 (nNoisy δ ω - nZero t)‖ ∂P := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  rw [hdist_res]
  linarith

/-- Gaussian-noise specialization of **Theorem 6.5 (Section 6.2)** using the canonical Borel
selector `argminResidualIcc`: under Assumption 3.8, condition (6.7) at `r_true = Σ^{-1/2} e_true`,
`α(δ) → 0`, and `δ² / α(δ) → 0`,
`lim_{δ → 0⁺} 𝔼(‖n_{p(δ, ·)}^{δ, α(δ)} - n_t‖₂) = 0`. -/
theorem twoComponentNoisy_convergence_gaussian [DecidableEq ι] [DecidableEq ι_l] [Finite κ]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {K_N : ℝ → Matrix ι_l ι ℝ}
    {eTrue σ : ι_l → ℝ} {C : Matrix κ ι ℝ}
    (hσ : ∀ i, 0 < σ i)
    (hK_cont : ContinuousOn K_N (Set.Icc 0 1))
    (hK_inj : ∀ p ∈ Set.Icc (0 : ℝ) 1,
      Function.Injective (diagCovSqrtInv σ * K_N p).mulVec)
    {nZero : ℝ → ι → ℝ}
    (hopt0 : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Optimization.IsQPPrimalOpt
        (tikhonovHessian (diagCovSqrtInv σ * K_N s) 0)
        (tikhonovGrad (diagCovSqrtInv σ * K_N s) (diagCovSqrtInv σ *ᵥ eTrue)) (-C) 0 (nZero s))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (ht_min : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖WithLp.toLp 2 ((diagCovSqrtInv σ * K_N t) *ᵥ nZero t - diagCovSqrtInv σ *ᵥ eTrue)‖ ^ 2 ≤
        ‖WithLp.toLp 2 ((diagCovSqrtInv σ * K_N s) *ᵥ nZero s - diagCovSqrtInv σ *ᵥ eTrue)‖ ^ 2)
    (hcond : ∀ s ∈ Set.Icc (0 : ℝ) 1, s ≠ t →
      ((diagCovSqrtInv σ * K_N t) *ᵥ nZero t - (diagCovSqrtInv σ * K_N s) *ᵥ nZero s) ⬝ᵥ
        (diagCovSqrtInv σ *ᵥ eTrue) ≠ 0)
    {α : ℝ → ℝ} (hα_pos : ∀ δ, 0 < δ → 0 < α δ)
    (hα_zero : Tendsto α (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hδ_α : Tendsto (fun δ ↦ δ ^ 2 / α δ) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {ξ : ℝ → ι_l → Ω → ℝ}
    (hξ_meas : ∀ δ, 0 < δ → ∀ i, Measurable (ξ δ i))
    (hξ_indep : ∀ δ, 0 < δ → iIndepFun (ξ δ) P)
    (hξ_law : ∀ δ, 0 < δ → ∀ i, HasLaw (ξ δ i) (gaussianReal 0 ⟨(δ * σ i) ^ 2, sq_nonneg _⟩) P)
    {nNoisy : ℝ → Ω → ι → ℝ}
    (hopt_noisy : ∀ δ, 0 < δ → ∀ ω,
      let rω := diagCovSqrtInv σ *ᵥ (eTrue + fun i ↦ ξ δ i ω)
      let pω := argminResidualIcc (fun s ↦ diagCovSqrtInv σ * K_N s) C rω
      Optimization.IsQPPrimalOpt (tikhonovHessian (diagCovSqrtInv σ * K_N pω) (α δ))
        (tikhonovGrad (diagCovSqrtInv σ * K_N pω) rω) (-C) 0 (nNoisy δ ω)) :
    Tendsto (fun δ ↦ ∫ ω, ‖WithLp.toLp 2 (nNoisy δ ω - nZero t)‖ ∂P)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let K : ℝ → Matrix ι_l ι ℝ := fun s ↦ diagCovSqrtInv σ * K_N s
  have hK_cont' : ContinuousOn K (Set.Icc 0 1) := by
    refine continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ ?_
    have heq : (fun s ↦ K s i j) =
        fun s ↦ ∑ k : ι_l, diagCovSqrtInv σ i k * K_N s k j := by
      ext s; exact Matrix.mul_apply
    rw [heq]
    exact continuousOn_finsetSum Finset.univ fun k _ ↦
      continuousOn_const.mul (continuousOn_pi.1 (continuousOn_pi.1 hK_cont k) j)
  let rTrue := diagCovSqrtInv σ *ᵥ eTrue
  let r : ℝ → Ω → ι_l → ℝ := fun δ ω ↦ diagCovSqrtInv σ *ᵥ (eTrue + fun i ↦ ξ δ i ω)
  have hr_diff : ∀ δ ω, r δ ω - rTrue = diagCovSqrtInv σ *ᵥ fun i ↦ ξ δ i ω := fun δ ω ↦ by
    simp only [r, rTrue, mulVec_add, add_sub_cancel_left]
  have hr_meas : ∀ δ, 0 < δ → Measurable (r δ) := fun δ hδ ↦ by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    simp only [r, diagCovSqrtInv_mulVec_apply, Pi.add_apply]
    exact (measurable_const.add (hξ_meas δ hδ i)).div_const (σ i)
  have hmom := fun δ hδ ↦ noiseNormalizedNormSq_expectation hδ hσ (hξ_indep δ hδ) (hξ_law δ hδ)
  have hr_int : ∀ δ, 0 < δ → Integrable (fun ω ↦ ‖WithLp.toLp 2 (r δ ω - rTrue)‖) P :=
    fun δ hδ ↦ by simp_rw [hr_diff δ]; exact (hmom δ hδ).2.1
  have hr_bigO : (fun δ ↦ ∫ ω, ‖WithLp.toLp 2 (r δ ω - rTrue)‖ ∂P) =O[𝓝[>] (0 : ℝ)] id := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨Real.sqrt (Fintype.card ι_l : ℝ), eventually_nhdsWithin_of_forall fun δ hδ ↦ ?_⟩
    have hδ_pos : 0 < δ := hδ
    simp_rw [hr_diff δ]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), id_eq,
      Real.norm_of_nonneg hδ_pos.le]
    exact (hmom δ hδ_pos).2.2.2
  let p : ℝ → Ω → ℝ := fun δ ω ↦ argminResidualIcc K C (r δ ω)
  have hp_meas : ∀ δ, 0 < δ → Measurable (p δ) := fun δ hδ ↦
    (measurable_argminResidualIcc C hK_cont' hK_inj).2.comp (hr_meas δ hδ)
  have hp_mem : ∀ δ, 0 < δ → ∀ ω, p δ ω ∈ Set.Icc (0 : ℝ) 1 := fun δ _ ω ↦
    (argminResidualIcc_mem_and_isMin C hK_cont' hK_inj (r δ ω)).1
  have hp_min : ∀ δ, 0 < δ → ∀ ω, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖WithLp.toLp 2 (K (p δ ω) *ᵥ conicalZeroSol (K (p δ ω)) C (r δ ω) - r δ ω)‖ ≤
        ‖WithLp.toLp 2 (K s *ᵥ conicalZeroSol (K s) C (r δ ω) - r δ ω)‖ := fun δ _ ω ↦
    (argminResidualIcc_mem_and_isMin C hK_cont' hK_inj (r δ ω)).2
  exact (twoComponentNoisy_convergence_of_bigO hK_cont' hK_inj hopt0 ht ht_min hcond hα_pos hα_zero
    hδ_α hr_meas hr_int hr_bigO hp_meas hp_mem (fun δ _ ω s _ ↦ conicalZeroSol_spec (K s) C (r δ ω))
    hp_min hopt_noisy).2

end TwoComponentConvergence

/-! ### 5. Two-Component Model Generation & Selection and Concrete Witness (Sections 6.3–6.4) -/

section TwoComponentModelSelection

/-- **Algorithm 3 (Section 6.3)**: for any selected
candidate fraction `p ∈ [0, 1]` and discretization order `N` with unregularized nonnegative
least-squares minimizer `n₀` (`‖K_p n₀ - r‖₂² = R(p)`), whenever the discrepancy check
`R(p) < τ N_l δ² < ‖r‖₂²` (with `K_p = Σ^{-1/2} K_{p,k}`, `r = Σ^{-1/2} e_real`) holds, there
exists a unique strictly positive `γ > 0` and unique nonnegative minimizer `nTrial ≥ 0` matching the
target squared residual `τ N_l δ²`. -/
theorem modelGenerationTwoComp_discrepancy_admissible {N N_l : ℕ}
    (K : ℝ → Matrix (Fin N_l) (Fin N) ℝ) (r : Fin N_l → ℝ) (p : ℝ)
    {R : Matrix (Fin N) (Fin N) ℝ} (hR : R.PosDef) {n₀ : Fin N → ℝ}
    (hopt0 : Optimization.IsQPPrimalOpt (tikhonovHessian (K p) 0) (tikhonovGrad (K p) r)
      (-(1 : Matrix (Fin N) (Fin N) ℝ)) 0 n₀)
    {τTarget : ℝ} (hlow : ‖WithLp.toLp 2 (K p *ᵥ n₀ - r)‖ ^ 2 < τTarget)
    (hhigh : τTarget < ‖WithLp.toLp 2 r‖ ^ 2) :
    ∃! γ : ℝ, 0 < γ ∧ ∃! nTrial : Fin N → ℝ,
      (∀ i, 0 ≤ nTrial i) ∧
      (∀ m : Fin N → ℝ, (∀ i, 0 ≤ m i) →
        (1 / 2 : ℝ) * ‖WithLp.toLp 2 (K p *ᵥ nTrial - r)‖ ^ 2 +
            (1 / 2 : ℝ) * γ * (nTrial ⬝ᵥ (R *ᵥ nTrial)) ≤
          (1 / 2 : ℝ) * ‖WithLp.toLp 2 (K p *ᵥ m - r)‖ ^ 2 +
            (1 / 2 : ℝ) * γ * (m ⬝ᵥ (R *ᵥ m))) ∧
      ‖WithLp.toLp 2 (K p *ᵥ nTrial - r)‖ ^ 2 = τTarget :=
  modelGeneration_discrepancy_admissible (K p) r hR hopt0 hlow hhigh

/-- **Section 6.4 (Equations (6.13)–(6.14))**: under uniform prior model probabilities
`p(N_u, K_{vu}, γ_{uvw}) = 1 / N_total` over a nonempty finite triplet index set
`(u, v(u), w(u, v))`, the constant prior factor cancels in Bayes' normalization and the posterior
model probabilities coincide with normalized `marginalLikelihood`s, are strictly positive, and sum
to `1`. -/
theorem twoComponent_posteriorModelProbs_uniform {N_l : ℕ}
    {M : Type*} [Nonempty M] [Fintype M] {dim : M → ℕ}
    (K : ∀ m : M, Matrix (Fin N_l) (Fin (dim m)) ℝ) {covMat : Matrix (Fin N_l) (Fin N_l) ℝ}
    (hcov : covMat.PosDef) (R : ∀ m : M, Matrix (Fin (dim m)) (Fin (dim m)) ℝ)
    (hR : ∀ m, (R m).PosDef) (γ : M → ℝ) (hγ : ∀ m, 0 < γ m) (e : Fin N_l → ℝ) :
    let ml := fun m : M ↦ marginalLikelihood (K m) covMat (R m) (γ m) e
    let prior := fun _ : M ↦ ((Fintype.card M : ℝ))⁻¹
    (∀ k : M, posteriorModelProbs (fun m ↦ ml m * prior m) k = posteriorModelProbs ml k) ∧
      (∀ k : M, 0 < posteriorModelProbs (fun m ↦ ml m * prior m) k) ∧
      ∑ k : M, posteriorModelProbs (fun m ↦ ml m * prior m) k = 1 := by
  intro ml prior
  have hcard : (Fintype.card M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc_ne : ((Fintype.card M : ℝ))⁻¹ ≠ 0 := inv_ne_zero hcard
  have hcancel : ∀ k : M,
      posteriorModelProbs (fun m ↦ ml m * prior m) k = posteriorModelProbs ml k := by
    intro k
    rw [posteriorModelProbs_def, posteriorModelProbs_def]
    simp only [prior, ← Finset.sum_mul]
    exact mul_div_mul_right _ _ hc_ne
  have hml := posteriorModelProbs_marginalLikelihood_sum_eq_one K hcov R hR γ hγ e
  refine ⟨hcancel, fun k ↦ ?_, ?_⟩
  · rw [hcancel k]; exact hml.1 k
  · simp_rw [hcancel]; exact hml.2

/-- Concrete nontrivial `Fin 2` intended-domain witness verifying that all hypotheses of
`unique_twoComponent_fraction` and `tendsto_twoComponent_fraction` hold simultaneously on a
genuine continuous injective `p ↦ K_p` with `n ≥ 0` (`C = I₂`), unique interior fraction
`t = 1/2`, and strictly minimal residual at `t = 1/2`. -/
theorem exists_twoComponent_fraction_witness_fin2 :
    ∃ (K : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (rTrue : Fin 2 → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ)
      (nZero : ℝ → Fin 2 → ℝ) (t : ℝ),
      ContinuousOn K (Set.Icc 0 1) ∧
      (∀ p ∈ Set.Icc (0 : ℝ) 1, Function.Injective (K p).mulVec) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        Optimization.IsQPPrimalOpt (tikhonovHessian (K s) 0) (tikhonovGrad (K s) rTrue)
          (-C) 0 (nZero s)) ∧
      t ∈ Set.Icc (0 : ℝ) 1 ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        ‖WithLp.toLp 2 (K t *ᵥ nZero t - rTrue)‖ ^ 2 ≤
          ‖WithLp.toLp 2 (K s *ᵥ nZero s - rTrue)‖ ^ 2) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, s ≠ t →
        (K t *ᵥ nZero t - K s *ᵥ nZero s) ⬝ᵥ rTrue ≠ 0) := by
  have hsq_eval_fin2 : ∀ (p : ℝ) (w : Fin 2 → ℝ),
      ‖WithLp.toLp 2
        ((Matrix.of fun i j : Fin 2 ↦
          if i = 0 ∧ j = 0 then (1 : ℝ)
          else if i = 0 ∧ j = 1 then (p - 1 / 2) ^ 2
          else if i = 1 ∧ j = 1 then 1
          else 0) *ᵥ w - ![-1, 2])‖ ^ 2 =
        (w 0 + (p - 1 / 2) ^ 2 * w 1 + 1) ^ 2 + (w 1 - 2) ^ 2 := by
    intro p w
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 1
      else if i = 0 ∧ j = 1 then (p - 1 / 2) ^ 2
      else if i = 1 ∧ j = 1 then 1
      else 0
    have h0 : (M *ᵥ w - (![-1, 2] : Fin 2 → ℝ)) 0 = w 0 + (p - 1 / 2) ^ 2 * w 1 + 1 := by
      simp only [M, Pi.sub_apply, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero]
      norm_num
    have h1 : (M *ᵥ w - (![-1, 2] : Fin 2 → ℝ)) 1 = w 1 - 2 := by
      simp only [M, Pi.sub_apply, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [h0, h1]
  refine ⟨
    (fun p ↦ Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 1
      else if i = 0 ∧ j = 1 then (p - 1 / 2) ^ 2
      else if i = 1 ∧ j = 1 then 1
      else 0),
    ![-1, 2],
    (1 : Matrix (Fin 2) (Fin 2) ℝ),
    (fun p ↦ ![0, (2 - (p - 1 / 2) ^ 2) / (1 + (p - 1 / 2) ^ 4)]),
    1 / 2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ ?_
    fin_cases i <;> fin_cases j <;> dsimp only [Matrix.of_apply] <;> split_ifs <;> fun_prop
  · intro p _ u v huv
    have h0 := congrFun huv 0
    have h1 := congrFun huv 1
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply] at h0 h1
    have hu1 : u 1 = v 1 := by simpa using h1
    have hu0 : u 0 = v 0 := by
      have h0' : u 0 + (p - 1 / 2) ^ 2 * u 1 = v 0 + (p - 1 / 2) ^ 2 * v 1 := by simpa using h0
      rw [hu1] at h0'
      linarith
    ext j; fin_cases j <;> [exact hu0; exact hu1]
  · intro s hs
    let a := (s - 1 / 2 : ℝ) ^ 2
    have ha_nn : 0 ≤ a := sq_nonneg _
    have ha_le : a ≤ 1 / 4 := by
      have hs0 := hs.1
      have hs1 := hs.2
      dsimp only [a]; nlinarith
    have hden : 1 + a ^ 2 ≠ 0 := by positivity
    rw [tikhonov_isQPPrimalOpt_iff]
    refine ⟨fun i ↦ ?_, fun m hm ↦ ?_⟩
    · simp only [neg_mulVec, one_mulVec, Pi.neg_apply, Pi.zero_apply, neg_nonpos]
      fin_cases i
      · exact le_rfl
      · dsimp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have ha4 : (s - 1 / 2 : ℝ) ^ 4 = a ^ 2 := by dsimp only [a]; ring
        rw [ha4]
        exact div_nonneg (by dsimp only [a] at *; linarith) (by positivity)
    · have hm0 : 0 ≤ m 0 := by
        have h0 := hm 0
        simp only [neg_mulVec, one_mulVec, Pi.neg_apply, Pi.zero_apply, neg_nonpos] at h0
        exact h0
      have hm1 : 0 ≤ m 1 := by
        have h1 := hm 1
        simp only [neg_mulVec, one_mulVec, Pi.neg_apply, Pi.zero_apply, neg_nonpos] at h1
        exact h1
      rw [tikhonovObj_def, tikhonovObj_def]
      simp only [mul_zero, zero_mul, add_zero]
      rw [hsq_eval_fin2 s _, hsq_eval_fin2 s m]
      have ha4 : (s - 1 / 2 : ℝ) ^ 4 = a ^ 2 := by dsimp only [a]; ring
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [ha4]
      change (1 / 2 : ℝ) * ((0 + a * ((2 - a) / (1 + a ^ 2)) + 1) ^ 2 +
          ((2 - a) / (1 + a ^ 2) - 2) ^ 2) ≤
        (1 / 2 : ℝ) * ((m 0 + a * m 1 + 1) ^ 2 + (m 1 - 2) ^ 2)
      have hid1 : (m 0 + a * m 1 + 1) ^ 2 - (0 + a * m 1 + 1) ^ 2 =
          m 0 * (m 0 + 2 * (a * m 1 + 1)) := by ring
      have hmono0 : (0 + a * m 1 + 1) ^ 2 + (m 1 - 2) ^ 2 ≤
          (m 0 + a * m 1 + 1) ^ 2 + (m 1 - 2) ^ 2 := by
        have hnn : 0 ≤ m 0 * (m 0 + 2 * (a * m 1 + 1)) :=
          mul_nonneg hm0 (by positivity)
        linarith
      have hquad : ((0 + a * m 1 + 1) ^ 2 + (m 1 - 2) ^ 2) -
          ((0 + a * ((2 - a) / (1 + a ^ 2)) + 1) ^ 2 +
            ((2 - a) / (1 + a ^ 2) - 2) ^ 2) =
          (1 + a ^ 2) * (m 1 - (2 - a) / (1 + a ^ 2)) ^ 2 := by
        field_simp [hden]; ring
      have hquad_nn : 0 ≤ (1 + a ^ 2) * (m 1 - (2 - a) / (1 + a ^ 2)) ^ 2 := by positivity
      linarith
  · norm_num
  · intro s hs
    let a := (s - 1 / 2 : ℝ) ^ 2
    have ha_nn : 0 ≤ a := sq_nonneg _
    have ha_le : a ≤ 1 / 4 := by
      have hs0 := hs.1
      have hs1 := hs.2
      dsimp only [a]; nlinarith
    have hden : 0 < 1 + a ^ 2 := by positivity
    rw [hsq_eval_fin2 (1 / 2) _, hsq_eval_fin2 s _]
    have hlhs : (![0, (2 - ((1 / 2 : ℝ) - 1 / 2) ^ 2) / (1 + ((1 / 2 : ℝ) - 1 / 2) ^ 4)] 0 +
        ((1 / 2 : ℝ) - 1 / 2) ^ 2 *
          ![0, (2 - ((1 / 2 : ℝ) - 1 / 2) ^ 2) / (1 + ((1 / 2 : ℝ) - 1 / 2) ^ 4)] 1 + 1) ^ 2 +
        (![0, (2 - ((1 / 2 : ℝ) - 1 / 2) ^ 2) /
          (1 + ((1 / 2 : ℝ) - 1 / 2) ^ 4)] 1 - 2) ^ 2 = 1 := by
      norm_num
    rw [hlhs]
    have ha4 : (s - 1 / 2 : ℝ) ^ 4 = a ^ 2 := by dsimp only [a]; ring
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [ha4]
    change 1 ≤ (0 + a * ((2 - a) / (1 + a ^ 2)) + 1) ^ 2 + ((2 - a) / (1 + a ^ 2) - 2) ^ 2
    have h1 : 0 ≤ a * ((2 - a) / (1 + a ^ 2)) := mul_nonneg ha_nn (div_nonneg (by linarith) hden.le)
    have h2 : 1 ≤ (0 + a * ((2 - a) / (1 + a ^ 2)) + 1) ^ 2 := by nlinarith
    have h3 : 0 ≤ ((2 - a) / (1 + a ^ 2) - 2) ^ 2 := sq_nonneg _
    linarith
  · intro s hs hne
    let a := (s - 1 / 2 : ℝ) ^ 2
    have ha_pos : 0 < a := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have ha_le : a ≤ 1 / 4 := by
      have hs0 := hs.1
      have hs1 := hs.2
      dsimp only [a]; nlinarith
    have hden : 0 < 1 + a ^ 2 := by positivity
    let f₀ : Fin 2 → ℝ := ![0, (2 - ((1 / 2 : ℝ) - 1 / 2) ^ 2) / (1 + ((1 / 2 : ℝ) - 1 / 2) ^ 4)]
    let fₛ : Fin 2 → ℝ := ![0, (2 - (s - 1 / 2) ^ 2) / (1 + (s - 1 / 2) ^ 4)]
    have hval :
        ((Matrix.of fun i j : Fin 2 ↦
            if i = 0 ∧ j = 0 then (1 : ℝ)
            else if i = 0 ∧ j = 1 then ((1 / 2 : ℝ) - 1 / 2) ^ 2
            else if i = 1 ∧ j = 1 then 1
            else 0) *ᵥ f₀ -
          (Matrix.of fun i j : Fin 2 ↦
            if i = 0 ∧ j = 0 then (1 : ℝ)
            else if i = 0 ∧ j = 1 then (s - 1 / 2) ^ 2
            else if i = 1 ∧ j = 1 then 1
            else 0) *ᵥ fₛ) ⬝ᵥ ![-1, 2] =
          a * ((2 - a) / (1 + a ^ 2)) + 2 * (2 - (2 - a) / (1 + a ^ 2)) := by
      have hsub0 :
          ((Matrix.of fun i j : Fin 2 ↦
              if i = 0 ∧ j = 0 then (1 : ℝ)
              else if i = 0 ∧ j = 1 then ((1 / 2 : ℝ) - 1 / 2) ^ 2
              else if i = 1 ∧ j = 1 then 1
              else 0) *ᵥ f₀ -
            (Matrix.of fun i j : Fin 2 ↦
              if i = 0 ∧ j = 0 then (1 : ℝ)
              else if i = 0 ∧ j = 1 then (s - 1 / 2) ^ 2
              else if i = 1 ∧ j = 1 then 1
              else 0) *ᵥ fₛ) 0 =
            -(a * ((2 - a) / (1 + a ^ 2))) := by
        simp only [Pi.sub_apply, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, f₀, fₛ,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        norm_num
        have ha4 : (s - 1 / 2 : ℝ) ^ 4 = a ^ 2 := by dsimp only [a]; ring
        rw [ha4]
      have hsub1 :
          ((Matrix.of fun i j : Fin 2 ↦
              if i = 0 ∧ j = 0 then (1 : ℝ)
              else if i = 0 ∧ j = 1 then ((1 / 2 : ℝ) - 1 / 2) ^ 2
              else if i = 1 ∧ j = 1 then 1
              else 0) *ᵥ f₀ -
            (Matrix.of fun i j : Fin 2 ↦
              if i = 0 ∧ j = 0 then (1 : ℝ)
              else if i = 0 ∧ j = 1 then (s - 1 / 2) ^ 2
              else if i = 1 ∧ j = 1 then 1
              else 0) *ᵥ fₛ) 1 =
            2 - (2 - a) / (1 + a ^ 2) := by
        simp only [Pi.sub_apply, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, f₀, fₛ,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        norm_num
        have ha4 : (s - 1 / 2 : ℝ) ^ 4 = a ^ 2 := by dsimp only [a]; ring
        rw [ha4]
      rw [dotProduct, Fin.sum_univ_two, hsub0, hsub1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [hval]
    have hterm1 : 0 < a * ((2 - a) / (1 + a ^ 2)) :=
      mul_pos ha_pos (div_pos (by linarith) hden)
    have hterm2 : 0 < 2 * (2 - (2 - a) / (1 + a ^ 2)) := by
      have hlt2 : (2 - a) / (1 + a ^ 2) < 2 := by
        rw [div_lt_iff₀ hden]
        nlinarith [sq_nonneg a]
      linarith
    linarith

end TwoComponentModelSelection

end Papers.arxiv_1606_01293
