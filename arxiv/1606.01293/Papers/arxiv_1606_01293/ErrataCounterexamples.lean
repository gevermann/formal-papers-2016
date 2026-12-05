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
public import Papers.arxiv_1606_01293.PhysicalModel
public import Papers.arxiv_1606_01293.TikhonovMonotonicity

/-!
# Counterexamples Documenting Clarified Hypotheses in `arXiv:1606.01293v2`

Compiling Lean 4 counterexamples on genuine Euclidean and matrix carriers satisfying all standing
assumptions of `RobustMethods.tex` (`arXiv:1606.01293v2`), showing that three stated results
require the additional hypotheses made explicit in `TikhonovConvergence.lean`,
`TwoComponentContinuity.lean`, and `TwoComponentAerosols.lean`:

1. **Section 6.1, Proposition 6.1 and Corollary 6.2**: continuity of the unregularized (`γ = 0`)
   minimizer `n_p` and attainment of `min_{p ∈ [0, 1]} ‖K_p n_p - r‖₂` both fail without requiring
   `K_p` to be injective (full column rank) for every `p ∈ [0, 1]`. Counterexample:
   `K_p = (p, p²)ᵀ`, `r = (1, 0)ᵀ`, `n ≥ 0` (`C = -I₁`, `b = 0`).
2. **Section 6.1, Proposition 6.3**: uniqueness of the unregularized minimizing fraction under
   condition (6.7) (`⟨K_p n_p - K_s n_s, r⟩ ≠ 0`) fails for general linear constraints `C n ≤ b`
   with `b ≠ 0`, even when `K_p` is polynomial and injective everywhere on `[0, 1]`.
   Counterexample: `K_p = (1 + (2/5) p², p - (1/5) p²)ᵀ`, `r = (2, 0)ᵀ`, `n ≤ 1` (`C = I₁`,
   `b = (1)`), where both `p = 0` and `p = 1` globally minimize the residual while
   `⟨K_0 n_0 - K_s n_s, r⟩ = -(4/5) s² ≠ 0` for all `s ∈ (0, 1]`.
3. **Section 3.4, Proposition 3.9**: `lim_{α → 0⁺} n_α = n₀` fails if `n₀` is an arbitrary
   feasible solution with `K n₀ = r` rather than the minimum-norm feasible solution (or `K`
   injective). Counterexample: `K = diag(1, 0)`, `r = (1, 0)ᵀ`, `n ≥ 0`, `n₀ = (1, 1)ᵀ`, where
   `n_α = (1/(1+α), 0)ᵀ → (1, 0)ᵀ ≠ n₀`.

## Main declarations

- `erratum_twoComponent_continuity_attainment_counterexample`
- `erratum_unique_fraction_nonzero_b_counterexample`
- `erratum_convergence_nonMinNorm_counterexample`

## Source correspondence

See `README.md` (`## Formalization Notes`) for full prose explanations and compiled source
references.
-/

@[expose] public section

open Filter Matrix Set
open scoped BigOperators Topology

namespace Papers.arxiv_1606_01293

private lemma norm_sq_toLp_fin2 (v : Fin 2 → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma norm_sq_toLp_fin1 (v : Fin 1 → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = (v 0) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
  simp only [Real.norm_eq_abs, sq_abs]

/-- **Counterexample for Proposition 6.1 and Corollary 6.2 (Section 6.1)**:
with continuous `K p = (p, p²)ᵀ`, `r = (1, 0)ᵀ`, and full-row-rank nonnegativity constraint
`-n ≤ 0` (`b = 0`), `K p` is injective on `(0, 1]` but rank-deficient at `p = 0`. For every choice
of unregularized (`γ = 0`) minimizer family `n p`, both `p ↦ n p` and the minimal residual
`p ↦ ‖K p n p - r‖₂` are discontinuous on `[0, 1]`, and the residual fails to attain its infimum
on `[0, 1]`. -/
theorem erratum_twoComponent_continuity_attainment_counterexample :
    ∃ (K : ℝ → Matrix (Fin 2) (Fin 1) ℝ) (r : Fin 2 → ℝ)
      (C : Matrix (Fin 1) (Fin 1) ℝ) (b : Fin 1 → ℝ),
      Continuous K ∧
      LinearIndependent ℝ C ∧
      (∀ p ∈ Set.Ioc (0 : ℝ) 1, Function.Injective (K p).mulVec) ∧
      (∀ p ∈ Set.Icc (0 : ℝ) 1,
        ∃ n, Optimization.IsQPPrimalOpt (tikhonovHessian (K p) 0) (tikhonovGrad (K p) r) C b n) ∧
      ∀ n : ℝ → Fin 1 → ℝ,
        (∀ p ∈ Set.Icc (0 : ℝ) 1,
          Optimization.IsQPPrimalOpt (tikhonovHessian (K p) 0) (tikhonovGrad (K p) r) C b (n p)) →
        (¬ ContinuousOn (fun p ↦ WithLp.toLp 2 (n p)) (Set.Icc 0 1)) ∧
        (¬ ContinuousOn (fun p ↦ ‖WithLp.toLp 2 (K p *ᵥ n p - r)‖) (Set.Icc 0 1)) ∧
        (¬ ∃ pStar ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ Set.Icc (0 : ℝ) 1,
          ‖WithLp.toLp 2 (K pStar *ᵥ n pStar - r)‖ ≤ ‖WithLp.toLp 2 (K p *ᵥ n p - r)‖) := by
  let K : ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun p ↦ Matrix.of fun i _ ↦ if i = 0 then p else p ^ 2
  let r : Fin 2 → ℝ := ![1, 0]
  let C : Matrix (Fin 1) (Fin 1) ℝ := -1
  let b : Fin 1 → ℝ := 0
  have hK_cont : Continuous K := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    fin_cases i <;> fin_cases j <;> dsimp only [K, Matrix.of_apply] <;> split_ifs <;> fun_prop
  have hC_li : LinearIndependent ℝ C := by
    change LinearIndependent ℝ (fun i j : Fin 1 ↦ (-1 : Matrix (Fin 1) (Fin 1) ℝ) i j)
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have hi := congrFun ha 0
    fin_cases i
    simpa [Pi.smul_apply] using hi
  have hK_inj : ∀ p ∈ Set.Ioc (0 : ℝ) 1, Function.Injective (K p).mulVec := by
    intro p hp u v huv
    have h0 := congrFun huv 0
    simp only [K, mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, ↓reduceIte] at h0
    ext j; fin_cases j
    exact mul_left_cancel₀ hp.1.ne' h0
  have hres_formula : ∀ (p : ℝ) (m : Fin 1 → ℝ),
      ‖WithLp.toLp 2 (K p *ᵥ m - r)‖ ^ 2 = (p * m 0 - 1) ^ 2 + (p ^ 2 * m 0) ^ 2 := by
    intro p m
    rw [norm_sq_toLp_fin2]
    simp [K, r, mulVec, dotProduct]
  have hcomp_sq : ∀ {p : ℝ}, 0 < p → ∀ (m : Fin 1 → ℝ),
      (p * m 0 - 1) ^ 2 + (p ^ 2 * m 0) ^ 2 =
        p ^ 2 * (1 + p ^ 2) * (m 0 - 1 / (p * (1 + p ^ 2))) ^ 2 + p ^ 2 / (1 + p ^ 2) := by
    intro p hp m
    have hden : p * (1 + p ^ 2) ≠ 0 := mul_ne_zero hp.ne' (by positivity)
    have hden2 : 1 + p ^ 2 ≠ 0 := by positivity
    field_simp [hden, hden2]
    ring
  have hfeas_iff : ∀ m : Fin 1 → ℝ, Optimization.IsQPFeasible C b m ↔ 0 ≤ m 0 := by
    intro m
    simp [Optimization.isQPFeasible_iff, C, b, Fin.forall_fin_one, neg_mulVec, one_mulVec]
  have hex : ∀ p ∈ Set.Icc (0 : ℝ) 1,
      ∃ n, Optimization.IsQPPrimalOpt (tikhonovHessian (K p) 0) (tikhonovGrad (K p) r) C b n := by
    intro p hp
    rcases eq_or_lt_of_le hp.1 with rfl | hp_pos
    · refine ⟨0, (tikhonov_isQPPrimalOpt_iff (K 0) r 0 C b 0).mpr ⟨(hfeas_iff 0).mpr le_rfl, ?_⟩⟩
      intro m _
      simp only [tikhonovObj_def, mul_zero, zero_mul, add_zero, hres_formula]
      norm_num
    · let np : Fin 1 → ℝ := fun _ ↦ 1 / (p * (1 + p ^ 2))
      refine ⟨np, (tikhonov_isQPPrimalOpt_iff (K p) r 0 C b np).mpr ⟨?_, ?_⟩⟩
      · rw [hfeas_iff]; dsimp [np]; positivity
      · intro m _
        simp only [tikhonovObj_def, mul_zero, zero_mul, add_zero, hres_formula, hcomp_sq hp_pos]
        dsimp [np]
        rw [sub_self, zero_pow two_ne_zero, mul_zero, zero_add]
        have hnn : 0 ≤ p ^ 2 * (1 + p ^ 2) * (m 0 - 1 / (p * (1 + p ^ 2))) ^ 2 := by positivity
        linarith
  refine ⟨K, r, C, b, hK_cont, hC_li, hK_inj, hex, fun n hn ↦ ?_⟩
  have hval_pos : ∀ p ∈ Set.Ioc (0 : ℝ) 1, n p 0 = 1 / (p * (1 + p ^ 2)) ∧
      ‖WithLp.toLp 2 (K p *ᵥ n p - r)‖ = p / Real.sqrt (1 + p ^ 2) := by
    intro p hp
    have hp_pos : 0 < p := hp.1
    let np : Fin 1 → ℝ := fun _ ↦ 1 / (p * (1 + p ^ 2))
    have hnp_feas : Optimization.IsQPFeasible C b np := by
      rw [hfeas_iff]; dsimp [np]; positivity
    have hmin := ((tikhonov_isQPPrimalOpt_iff (K p) r 0 C b (n p)).mp (hn p ⟨hp_pos.le, hp.2⟩)).2
      np hnp_feas
    simp only [tikhonovObj_def, mul_zero, zero_mul, add_zero, hres_formula, hcomp_sq hp_pos] at hmin
    dsimp [np] at hmin
    rw [sub_self, zero_pow two_ne_zero, mul_zero, zero_add] at hmin
    have hc_pos : 0 < p ^ 2 * (1 + p ^ 2) := by positivity
    have hsq0 : (n p 0 - 1 / (p * (1 + p ^ 2))) ^ 2 ≤ 0 := by nlinarith
    have hneq : n p 0 = 1 / (p * (1 + p ^ 2)) :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))
    refine ⟨hneq, ?_⟩
    have hres_sq : ‖WithLp.toLp 2 (K p *ᵥ n p - r)‖ ^ 2 = (p / Real.sqrt (1 + p ^ 2)) ^ 2 := by
      rw [hres_formula, hcomp_sq hp_pos, hneq, sub_self, zero_pow two_ne_zero, mul_zero, zero_add,
        div_pow, Real.sq_sqrt (by positivity)]
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hres_sq
  have hres_zero : ‖WithLp.toLp 2 (K 0 *ᵥ n 0 - r)‖ = 1 := by
    have hsq : ‖WithLp.toLp 2 (K 0 *ᵥ n 0 - r)‖ ^ 2 = 1 ^ 2 := by
      rw [hres_formula]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  refine ⟨?_, ?_, ?_⟩
  · -- Discontinuity of `p ↦ WithLp.toLp 2 (n p)` on `[0, 1]`:
    intro hcont
    have h0_cont := hcont 0 ⟨le_rfl, zero_le_one⟩
    have hbound : ∃ M : ℝ, ∀ p ∈ Set.Icc (0 : ℝ) 1, ‖WithLp.toLp 2 (n p)‖ ≤ M := by
      obtain ⟨pMax, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le_one⟩
        hcont.norm
      exact ⟨‖WithLp.toLp 2 (n pMax)‖, fun p hp ↦ hmax hp⟩
    obtain ⟨M, hM⟩ := hbound
    let p := min (1 : ℝ) (1 / (2 * (max M 0 + 1)))
    have hp_pos : 0 < p := lt_min zero_lt_one (by positivity)
    have hp_le1 : p ≤ 1 := min_le_left _ _
    have hp_Ioc : p ∈ Set.Ioc (0 : ℝ) 1 := ⟨hp_pos, hp_le1⟩
    have hnorm_p : ‖WithLp.toLp 2 (n p)‖ = 1 / (p * (1 + p ^ 2)) := by
      have hsq : ‖WithLp.toLp 2 (n p)‖ ^ 2 = (1 / (p * (1 + p ^ 2))) ^ 2 := by
        rw [norm_sq_toLp_fin1, (hval_pos p hp_Ioc).1]
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    have hle_M := hM p ⟨hp_pos.le, hp_le1⟩
    rw [hnorm_p] at hle_M
    have h1p2 : 1 + p ^ 2 ≤ 2 := by nlinarith
    have hp_ub : p ≤ 1 / (2 * (max M 0 + 1)) := min_le_right _ _
    have hprod_le : p * (1 + p ^ 2) ≤ 1 / (max M 0 + 1) := by
      calc p * (1 + p ^ 2) ≤ (1 / (2 * (max M 0 + 1))) * 2 :=
            mul_le_mul hp_ub h1p2 (by positivity) (by positivity)
        _ = 1 / (max M 0 + 1) := by field_simp [(show max M 0 + 1 ≠ 0 by positivity)]
    have hinv_ge : max M 0 + 1 ≤ 1 / (p * (1 + p ^ 2)) := by
      rw [le_div_iff₀ (by positivity)]
      calc (max M 0 + 1) * (p * (1 + p ^ 2))
          ≤ (max M 0 + 1) * (1 / (max M 0 + 1)) :=
            mul_le_mul_of_nonneg_left hprod_le (by positivity)
        _ = 1 := by field_simp [(show max M 0 + 1 ≠ 0 by positivity)]
    linarith [le_max_left M 0]
  · -- Discontinuity of `p ↦ ‖K p *ᵥ n p - r‖₂` at `p = 0`:
    intro hcont
    have h0 := (Metric.continuousWithinAt_iff.mp (hcont 0 ⟨le_rfl, zero_le_one⟩)) (1 / 2)
      (by norm_num)
    obtain ⟨δ, hδ, hball⟩ := h0
    let p := min (1 / 4 : ℝ) (δ / 2)
    have hp_pos : 0 < p := lt_min (by norm_num) (half_pos hδ)
    have hp_le1 : p ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hp_dist : dist p 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hp_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ)
    have hres_dist := hball ⟨hp_pos.le, hp_le1⟩ hp_dist
    rw [Real.dist_eq, (hval_pos p ⟨hp_pos, hp_le1⟩).2, hres_zero] at hres_dist
    have h1le : 1 ≤ Real.sqrt (1 + p ^ 2) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + p ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    have hfrac_le : p / Real.sqrt (1 + p ^ 2) ≤ 1 / 4 := by
      calc p / Real.sqrt (1 + p ^ 2) ≤ p / 1 :=
            div_le_div_of_nonneg_left hp_pos.le zero_lt_one h1le
        _ = p := div_one p
        _ ≤ 1 / 4 := min_le_left _ _
    linarith [abs_lt.mp hres_dist]
  · -- Non-attainment of the infimum on `[0, 1]`:
    rintro ⟨pStar, hpStar, hmin⟩
    rcases eq_or_lt_of_le hpStar.1 with rfl | hpStar_pos
    · have hle := hmin (1 / 2) ⟨by norm_num, by norm_num⟩
      rw [hres_zero, (hval_pos (1 / 2) ⟨by norm_num, by norm_num⟩).2] at hle
      have h1le : 1 ≤ Real.sqrt (1 + (1 / 2 : ℝ) ^ 2) := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (1 + (1 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      have hlt : (1 / 2 : ℝ) / Real.sqrt (1 + (1 / 2 : ℝ) ^ 2) < 1 := by
        calc (1 / 2 : ℝ) / Real.sqrt (1 + (1 / 2 : ℝ) ^ 2) ≤ (1 / 2 : ℝ) / 1 :=
              div_le_div_of_nonneg_left (by norm_num) zero_lt_one h1le
          _ < 1 := by norm_num
      linarith
    · let p' := pStar / 2
      have hp'_pos : 0 < p' := half_pos hpStar_pos
      have hp'_le1 : p' ≤ 1 := (half_lt_self hpStar_pos).le.trans hpStar.2
      have hle := hmin p' ⟨hp'_pos.le, hp'_le1⟩
      rw [(hval_pos pStar ⟨hpStar_pos, hpStar.2⟩).2,
        (hval_pos p' ⟨hp'_pos, hp'_le1⟩).2] at hle
      have hsq_le := (sq_le_sq₀ (by positivity) (by positivity)).mpr hle
      rw [div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq_le
      have hcross : pStar ^ 2 * (1 + p' ^ 2) ≤ p' ^ 2 * (1 + pStar ^ 2) := by
        have h1 : 0 < 1 + pStar ^ 2 := by positivity
        have h2 : 0 < 1 + p' ^ 2 := by positivity
        rw [div_le_div_iff₀ h1 h2] at hsq_le
        exact hsq_le
      have hlt_sq : p' ^ 2 < pStar ^ 2 := by
        dsimp [p']; nlinarith [sq_pos_of_pos hpStar_pos]
      nlinarith

/-- **Counterexample for Proposition 6.3 (Section 6.1) when `b ≠ 0`**: with polynomial
`K p = (1 + (2/5) p², p - (1/5) p²)ᵀ` (continuous and injective for every `p ∈ [0, 1]`),
`r = (2, 0)ᵀ`, and full-row-rank linear constraint `n ≤ 1` (`C = I₁`, `b = (1)`), the unique
minimizer is `n p = (1)` for every `p ∈ [0, 1]`, both `p = 0` and `p = 1` globally minimize the
residual over `[0, 1]`, and condition (6.7) `⟨K 0 n 0 - K s n s, r⟩ ≠ 0` holds for every
`s ∈ [0, 1]` with `s ≠ 0`, yet `p = 0` is not the unique minimizer. -/
theorem erratum_unique_fraction_nonzero_b_counterexample :
    ∃ (K : ℝ → Matrix (Fin 2) (Fin 1) ℝ) (r : Fin 2 → ℝ)
      (C : Matrix (Fin 1) (Fin 1) ℝ) (b : Fin 1 → ℝ) (n : ℝ → Fin 1 → ℝ),
      Continuous K ∧
      LinearIndependent ℝ C ∧
      (∀ p ∈ Set.Icc (0 : ℝ) 1, Function.Injective (K p).mulVec) ∧
      (∀ p ∈ Set.Icc (0 : ℝ) 1,
        Optimization.IsQPPrimalOpt (tikhonovHessian (K p) 0) (tikhonovGrad (K p) r) C b (n p)) ∧
      (∀ p ∈ Set.Icc (0 : ℝ) 1,
        ‖WithLp.toLp 2 (K 0 *ᵥ n 0 - r)‖ ^ 2 ≤ ‖WithLp.toLp 2 (K p *ᵥ n p - r)‖ ^ 2) ∧
      (∀ p ∈ Set.Icc (0 : ℝ) 1,
        ‖WithLp.toLp 2 (K 1 *ᵥ n 1 - r)‖ ^ 2 ≤ ‖WithLp.toLp 2 (K p *ᵥ n p - r)‖ ^ 2) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, s ≠ 0 → (K 0 *ᵥ n 0 - K s *ᵥ n s) ⬝ᵥ r ≠ 0) ∧
      (0 : ℝ) ≠ 1 := by
  let K : ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun p ↦
    Matrix.of fun i _ ↦ if i = 0 then 1 + (2 / 5 : ℝ) * p ^ 2 else p - (1 / 5 : ℝ) * p ^ 2
  let r : Fin 2 → ℝ := ![2, 0]
  let C : Matrix (Fin 1) (Fin 1) ℝ := 1
  let b : Fin 1 → ℝ := ![1]
  let n : ℝ → Fin 1 → ℝ := fun _ _ ↦ 1
  have hK_cont : Continuous K := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    fin_cases i <;> fin_cases j <;> dsimp only [K, Matrix.of_apply] <;> split_ifs <;> fun_prop
  have hC_li : LinearIndependent ℝ C := by
    change LinearIndependent ℝ (fun i j : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) i j)
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have hi := congrFun ha 0
    fin_cases i
    simpa [Pi.smul_apply] using hi
  have hK_inj : ∀ p ∈ Set.Icc (0 : ℝ) 1, Function.Injective (K p).mulVec := by
    intro p _ u v huv
    have h0 := congrFun huv 0
    simp only [K, mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, ↓reduceIte] at h0
    have hpos : (1 : ℝ) + (2 / 5 : ℝ) * p ^ 2 ≠ 0 := by positivity
    ext j; fin_cases j
    exact mul_left_cancel₀ hpos h0
  have hres_sq : ∀ (p : ℝ) (m : Fin 1 → ℝ),
      ‖WithLp.toLp 2 (K p *ᵥ m - r)‖ ^ 2 =
        ((1 + (2 / 5 : ℝ) * p ^ 2) * m 0 - 2) ^ 2 + ((p - (1 / 5 : ℝ) * p ^ 2) * m 0) ^ 2 := by
    intro p m
    rw [norm_sq_toLp_fin2]
    simp [K, r, mulVec, dotProduct]
  have hres_at1 : ∀ p : ℝ,
      ‖WithLp.toLp 2 (K p *ᵥ n p - r)‖ ^ 2 = 1 + (1 / 5 : ℝ) * p ^ 2 * (1 - p) ^ 2 := by
    intro p
    rw [hres_sq]
    dsimp [n]
    ring
  have hopt : ∀ p ∈ Set.Icc (0 : ℝ) 1,
      Optimization.IsQPPrimalOpt (tikhonovHessian (K p) 0) (tikhonovGrad (K p) r) C b (n p) := by
    intro p hp
    rw [tikhonov_isQPPrimalOpt_iff]
    refine ⟨fun i ↦ by fin_cases i; simp [C, b, n], fun m hm ↦ ?_⟩
    have hm1 : m 0 ≤ 1 := by simpa [Optimization.isQPFeasible_iff, C, b] using hm 0
    simp only [tikhonovObj_def, mul_zero, zero_mul, add_zero, hres_sq]
    have hident :
        ((1 + (2 / 5 : ℝ) * p ^ 2) * m 0 - 2) ^ 2 + ((p - (1 / 5 : ℝ) * p ^ 2) * m 0) ^ 2 -
          (((1 + (2 / 5 : ℝ) * p ^ 2) * 1 - 2) ^ 2 + ((p - (1 / 5 : ℝ) * p ^ 2) * 1) ^ 2) =
        ((1 + (2 / 5 : ℝ) * p ^ 2) ^ 2 + (p - (1 / 5 : ℝ) * p ^ 2) ^ 2) * (1 - m 0) ^ 2 +
          2 * (1 - m 0) * (1 - p ^ 2 + (2 / 5 : ℝ) * p ^ 3 - (1 / 5 : ℝ) * p ^ 4) := by ring
    have hterm1 : 0 ≤ ((1 + (2 / 5 : ℝ) * p ^ 2) ^ 2 + (p - (1 / 5 : ℝ) * p ^ 2) ^ 2) *
        (1 - m 0) ^ 2 := by positivity
    have hpoly : 0 ≤ 1 - p ^ 2 + (2 / 5 : ℝ) * p ^ 3 - (1 / 5 : ℝ) * p ^ 4 := by
      have hp0 : 0 ≤ p := hp.1
      have hp1 : p ≤ 1 := hp.2
      have hfactor : 1 - p ^ 2 + (2 / 5 : ℝ) * p ^ 3 - (1 / 5 : ℝ) * p ^ 4 =
          (1 - p ^ 2) + (1 / 5 : ℝ) * p ^ 3 * (2 - p) := by ring
      rw [hfactor]
      have h1 : 0 ≤ 1 - p ^ 2 := by nlinarith
      have h2 : 0 ≤ (1 / 5 : ℝ) * p ^ 3 * (2 - p) := by
        have : 0 ≤ p ^ 3 := pow_nonneg hp0 3
        nlinarith
      linarith
    have hterm2 : 0 ≤ 2 * (1 - m 0) * (1 - p ^ 2 + (2 / 5 : ℝ) * p ^ 3 - (1 / 5 : ℝ) * p ^ 4) :=
      mul_nonneg (by linarith) hpoly
    dsimp [n]
    linarith
  have hmin0 : ∀ p ∈ Set.Icc (0 : ℝ) 1,
      ‖WithLp.toLp 2 (K 0 *ᵥ n 0 - r)‖ ^ 2 ≤ ‖WithLp.toLp 2 (K p *ᵥ n p - r)‖ ^ 2 := by
    intro p _
    rw [hres_at1 0, hres_at1 p]
    have hnn : 0 ≤ (1 / 5 : ℝ) * p ^ 2 * (1 - p) ^ 2 := by positivity
    linarith
  have hmin1 : ∀ p ∈ Set.Icc (0 : ℝ) 1,
      ‖WithLp.toLp 2 (K 1 *ᵥ n 1 - r)‖ ^ 2 ≤ ‖WithLp.toLp 2 (K p *ᵥ n p - r)‖ ^ 2 := by
    intro p _
    rw [hres_at1 1, hres_at1 p]
    have hnn : 0 ≤ (1 / 5 : ℝ) * p ^ 2 * (1 - p) ^ 2 := by positivity
    linarith
  have hcond : ∀ s ∈ Set.Icc (0 : ℝ) 1, s ≠ 0 → (K 0 *ᵥ n 0 - K s *ᵥ n s) ⬝ᵥ r ≠ 0 := by
    intro s _ hs
    have hval : (K 0 *ᵥ n 0 - K s *ᵥ n s) ⬝ᵥ r = -(4 / 5 : ℝ) * s ^ 2 := by
      simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply, K, n, r, mulVec, Fin.sum_univ_one,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num; ring
    rw [hval]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hs)
  exact ⟨K, r, C, b, n, hK_cont, hC_li, hK_inj, hopt, hmin0, hmin1, hcond, zero_ne_one⟩

/-- **Counterexample for Proposition 3.9 (Section 3.4) without the
minimum-norm condition**: with `K = diag(1, 0)`, `r = (1, 0)ᵀ`, nonnegativity constraints
`n ≥ 0` (`C = -I₂`, `b = 0`, full row rank), and exact feasible solution `n₀ = (1, 1)ᵀ`
(`K n₀ = r`), the unique regularized minimizer for every `α > 0` is `n_α = (1/(1+α), 0)ᵀ`, which
stays at distance `≥ 1` from `n₀` and therefore does not converge to `n₀` as `α → 0⁺`. -/
theorem erratum_convergence_nonMinNorm_counterexample :
    ∃ (K : Matrix (Fin 2) (Fin 2) ℝ) (r : Fin 2 → ℝ)
      (C : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ)
      (n₀ : Fin 2 → ℝ) (n : ℝ → Fin 2 → ℝ),
      LinearIndependent ℝ C ∧
      Optimization.IsQPFeasible C b n₀ ∧
      K *ᵥ n₀ = r ∧
      (∀ α, 0 < α →
        Optimization.IsQPPrimalOpt (tikhonovHessian K α) (tikhonovGrad K r) C b (n α)) ∧
      ¬ Tendsto (fun α ↦ WithLp.toLp 2 (n α)) (𝓝[>] (0 : ℝ)) (𝓝 (WithLp.toLp 2 n₀)) := by
  let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let r : Fin 2 → ℝ := ![1, 0]
  let C : Matrix (Fin 2) (Fin 2) ℝ := -1
  let b : Fin 2 → ℝ := 0
  let n₀ : Fin 2 → ℝ := ![1, 1]
  let n : ℝ → Fin 2 → ℝ := fun α ↦ ![1 / (1 + α), 0]
  have hC_li : LinearIndependent ℝ C := by
    change LinearIndependent ℝ (fun i j : Fin 2 ↦ (-1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have hi := congrFun ha i
    simp [Matrix.one_apply] at hi
    fin_cases i <;> simpa using hi
  have hn0_feas : Optimization.IsQPFeasible C b n₀ := fun i ↦ by
    simp only [C, b, neg_mulVec, one_mulVec, Pi.neg_apply, Pi.zero_apply, neg_nonpos]
    fin_cases i <;> simp [n₀]
  have hn0_eq : K *ᵥ n₀ = r := by
    ext i; fin_cases i <;> simp [K, n₀, r, mulVec, dotProduct]
  have hopt : ∀ α, 0 < α →
      Optimization.IsQPPrimalOpt (tikhonovHessian K α) (tikhonovGrad K r) C b (n α) := by
    intro α hα
    rw [tikhonov_isQPPrimalOpt_iff]
    refine ⟨fun i ↦ ?_, fun m _ ↦ ?_⟩
    · simp only [C, b, neg_mulVec, one_mulVec, Pi.neg_apply, Pi.zero_apply, neg_nonpos]
      fin_cases i
      · change 0 ≤ 1 / (1 + α); positivity
      · simp [n]
    · rw [tikhonovObj_def, tikhonovObj_def, norm_sq_toLp_fin2, norm_sq_toLp_fin2,
        norm_sq_toLp_fin2, norm_sq_toLp_fin2]
      have hK_mul : ∀ v : Fin 2 → ℝ, K *ᵥ v - r = ![v 0 - 1, 0] := fun v ↦ by
        ext i; fin_cases i <;> simp [K, r, mulVec, dotProduct]
      rw [hK_mul m, hK_mul (n α)]
      simp only [n, Matrix.cons_val_zero, Matrix.cons_val_one, zero_pow two_ne_zero, add_zero]
      have h1α : 1 + α ≠ 0 := by linarith
      have hdiff : ((1 / 2 : ℝ) * (m 0 - 1) ^ 2 + (1 / 2 : ℝ) * α * (m 0 ^ 2 + m 1 ^ 2)) -
          ((1 / 2 : ℝ) * (1 / (1 + α) - 1) ^ 2 + (1 / 2 : ℝ) * α * (1 / (1 + α)) ^ 2) =
          (1 / 2 : ℝ) * (1 + α) * (m 0 - 1 / (1 + α)) ^ 2 + (1 / 2 : ℝ) * α * m 1 ^ 2 := by
        field_simp [h1α]; ring
      have hnn : 0 ≤ (1 / 2 : ℝ) * (1 + α) * (m 0 - 1 / (1 + α)) ^ 2 +
          (1 / 2 : ℝ) * α * m 1 ^ 2 := by positivity
      linarith
  have hnot_tend : ¬ Tendsto (fun α ↦ WithLp.toLp 2 (n α)) (𝓝[>] (0 : ℝ))
      (𝓝 (WithLp.toLp 2 n₀)) := by
    intro htend
    have hdist := Metric.tendsto_nhds.mp htend (1 / 2) (by norm_num)
    obtain ⟨α, hα_dist, hα_pos⟩ := (hdist.and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
    have hge1 : 1 ≤ dist (WithLp.toLp 2 (n α)) (WithLp.toLp 2 n₀) := by
      rw [dist_eq_norm, ← WithLp.toLp_sub]
      have hsq : 1 ^ 2 ≤ ‖WithLp.toLp 2 (n α - n₀)‖ ^ 2 := by
        rw [norm_sq_toLp_fin2]
        simp only [Pi.sub_apply, n, n₀, Matrix.cons_val_zero, Matrix.cons_val_one]
        nlinarith [sq_nonneg (1 / (1 + α) - 1)]
      exact (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp hsq
    linarith
  exact ⟨K, r, C, b, n₀, n, hC_li, hn0_feas, hn0_eq, hopt, hnot_tend⟩

end Papers.arxiv_1606_01293
