module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yijin Gao, "One Example about the Relationship
between the CD Inequality and CDE' Inequality", arXiv:1610.05871 (v1),
https://arxiv.org/abs/1610.05871. Original paper copyright (c) 2016 Yijin Gao, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_1610_05871.CurvatureOperators

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases

/-!
# Three-Vertex Path Counterexample: $CD(0, 2)$ Does Not Imply $CDE'(0, 2)$

This module formalizes Section 3 of Yijin Gao,
*One Example about the Relationship between the CD Inequality and CDE' Inequality*
(`arXiv:1610.05871v1`), proving that the three-vertex path graph `pathGraph 3` (`exampleGraph`)
satisfies the Bakry–Émery curvature-dimension condition `CD(0, m)` if and only if `2 ≤ m` (for
`0 < m`), in particular `CD(0, 2)`, yet fails the modified exponential curvature-dimension
condition `CDE'(0, 2)` (and indeed `CDE'(0, m)` for all `0 < m ≤ 2`).

## Main declarations

- Three-vertex path graph `EG = pathGraph 3` and adjacency/degree structure:
  `Papers.arxiv_1610_05871.exampleGraph`,
  `Papers.arxiv_1610_05871.exampleGraph_connected`,
  `Papers.arxiv_1610_05871.exampleGraph_adj_zero_one`,
  `Papers.arxiv_1610_05871.exampleGraph_adj_one_two`,
  `Papers.arxiv_1610_05871.exampleGraph_not_adj_zero_two`,
  `Papers.arxiv_1610_05871.exampleGraph_neighborFinset_zero`,
  `Papers.arxiv_1610_05871.exampleGraph_neighborFinset_one`,
  `Papers.arxiv_1610_05871.exampleGraph_neighborFinset_two`,
  `Papers.arxiv_1610_05871.exampleGraph_degree_zero`,
  `Papers.arxiv_1610_05871.exampleGraph_degree_one`,
  `Papers.arxiv_1610_05871.exampleGraph_degree_two`.
- Local operator identities and exact $CD(0, m)$ characterization on `exampleGraph`:
  `Papers.arxiv_1610_05871.normLaplacian_exampleGraph_zero`,
  `Papers.arxiv_1610_05871.normLaplacian_exampleGraph_one`,
  `Papers.arxiv_1610_05871.normLaplacian_exampleGraph_two`,
  `Papers.arxiv_1610_05871.gammaSq_exampleGraph_zero`,
  `Papers.arxiv_1610_05871.gammaSq_exampleGraph_one`,
  `Papers.arxiv_1610_05871.gammaSq_exampleGraph_two`,
  `Papers.arxiv_1610_05871.gammaTwo_exampleGraph_zero`,
  `Papers.arxiv_1610_05871.gammaTwo_exampleGraph_zero_poly`,
  `Papers.arxiv_1610_05871.gammaTwo_exampleGraph_zero_eq_half_sq_add`,
  `Papers.arxiv_1610_05871.gammaTwo_exampleGraph_zero_ge_half_sq`,
  `Papers.arxiv_1610_05871.gammaTwo_exampleGraph_zero_attained`,
  `Papers.arxiv_1610_05871.two_le_of_satisfiesCDAt_exampleGraph_zero`,
  `Papers.arxiv_1610_05871.two_le_of_satisfiesCD_exampleGraph`,
  `Papers.arxiv_1610_05871.gammaTwo_exampleGraph_one`,
  `Papers.arxiv_1610_05871.gammaTwo_exampleGraph_two_eq_half_sq_add`,
  `Papers.arxiv_1610_05871.satisfiesCD_exampleGraph_zero_of_two_le`,
  `Papers.arxiv_1610_05871.satisfiesCD_exampleGraph_zero_two`,
  `Papers.arxiv_1610_05871.satisfiesCD_exampleGraph_zero_iff`.
- Exponential curvature evaluation, Case I / Case II analysis, and failure of $CDE'(0, 2)$:
  `Papers.arxiv_1610_05871.tildeGammaTwo_exampleGraph_zero_normalized`,
  `Papers.arxiv_1610_05871.tildeGammaTwo_exampleGraph_zero_sq`,
  `Papers.arxiv_1610_05871.tildeGammaTwo_exampleGraph_zero_ge_sq`,
  `Papers.arxiv_1610_05871.caseI_aux_nonneg`,
  `Papers.arxiv_1610_05871.caseI_log_sq_le`,
  `Papers.arxiv_1610_05871.caseII_aux_factor`,
  `Papers.arxiv_1610_05871.caseII_aux_neg`,
  `Papers.arxiv_1610_05871.counterexampleFn`,
  `Papers.arxiv_1610_05871.counterexampleFn_def`,
  `Papers.arxiv_1610_05871.counterexampleFn_zero`,
  `Papers.arxiv_1610_05871.counterexampleFn_one`,
  `Papers.arxiv_1610_05871.counterexampleFn_two`,
  `Papers.arxiv_1610_05871.counterexampleFn_pos`,
  `Papers.arxiv_1610_05871.normLaplacian_counterexampleFn_zero`,
  `Papers.arxiv_1610_05871.tildeGammaTwo_counterexampleFn_zero`,
  `Papers.arxiv_1610_05871.tildeGammaTwo_counterexampleFn_lt`,
  `Papers.arxiv_1610_05871.not_satisfiesCDEPrimeAt_exampleGraph_zero_two`,
  `Papers.arxiv_1610_05871.not_satisfiesCDEPrime_exampleGraph_zero_two`,
  `Papers.arxiv_1610_05871.not_satisfiesCDEPrime_exampleGraph_of_le_two`.
- Headline counterexample theorems:
  `Papers.arxiv_1610_05871.exampleGraph_satisfiesCD_and_not_satisfiesCDEPrime`,
  `Papers.arxiv_1610_05871.exists_connected_graph_satisfiesCD_not_satisfiesCDEPrime`,
  `Papers.arxiv_1610_05871.not_forall_satisfiesCD_imp_satisfiesCDEPrime`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1610.05871v1`), Abstract (line 96) and Section 3 (lines 215–378):
- Lines 216–217 (Remark 3.1 defining $EG$): `exampleGraph` (`pathGraph 3`) and structural lemmas
  `exampleGraph_connected`, `exampleGraph_adj_*`, `exampleGraph_neighborFinset_*`,
  `exampleGraph_degree_*`.
- Lines 219–248 (Lemma 3.2: $CD(0, m)$ on $EG$ implies $m \ge 2$, plus sharpness $CD(0, 2)$):
  `normLaplacian_exampleGraph_*`, `gammaSq_exampleGraph_*`, `gammaTwo_exampleGraph_zero`,
  `gammaTwo_exampleGraph_zero_poly`, `gammaTwo_exampleGraph_zero_eq_half_sq_add`,
  `gammaTwo_exampleGraph_zero_ge_half_sq`, `gammaTwo_exampleGraph_zero_attained`,
  `two_le_of_satisfiesCDAt_exampleGraph_zero`, `two_le_of_satisfiesCD_exampleGraph`,
  `gammaTwo_exampleGraph_one`, `gammaTwo_exampleGraph_two_eq_half_sq_add`,
  `satisfiesCD_exampleGraph_zero_of_two_le`, `satisfiesCD_exampleGraph_zero_two`,
  `satisfiesCD_exampleGraph_zero_iff`.
- Lines 255–329 (normalized test function evaluation of `\tilde{\Gamma}_2` at `0`):
  `tildeGammaTwo_exampleGraph_zero_normalized`, `tildeGammaTwo_exampleGraph_zero_sq`,
  `tildeGammaTwo_exampleGraph_zero_ge_sq`.
- Lines 333–349 (Case I, `y > 1`): `caseI_aux_nonneg`, `caseI_log_sq_le`.
- Lines 354–376 (Case II, `0 < y < 1`, and witness `y = 0.1`): `caseII_aux_factor`,
  `caseII_aux_neg`, `counterexampleFn`, `counterexampleFn_pos`,
  `normLaplacian_counterexampleFn_zero`, `tildeGammaTwo_counterexampleFn_zero`,
  `tildeGammaTwo_counterexampleFn_lt`.
- Lines 96 and 252–378 (Theorem 3.3: `EG` satisfies `CD(0, 2)` but not `CDE'(0, 2)`):
  `not_satisfiesCDEPrimeAt_exampleGraph_zero_two`, `not_satisfiesCDEPrime_exampleGraph_zero_two`,
  `not_satisfiesCDEPrime_exampleGraph_of_le_two`,
  `exampleGraph_satisfiesCD_and_not_satisfiesCDEPrime`,
  `exists_connected_graph_satisfiesCD_not_satisfiesCDEPrime`,
  `not_forall_satisfiesCD_imp_satisfiesCDEPrime`.

## Formalization notes

No statement-level mathematical discrepancies arise in Section 3 of `main.tex`
(`arXiv:1610.05871v1`) under the standing dimension positivity assumption `0 < m`. Minor notation
slips in Section 3: line 299 writes `CDE'(m, 0)` in place of `CDE'(0, 2)`, line 344 omits a
factor `2` on `1 / y^3` on the left-hand side, line 355 writes `\log f` in place of `\log y`, and
lines 359–376 check negativity of `Q(y)` against the upper bound
`4 (1 / y - 1) ^ 2 ≥ 4 (\log (1 / y)) ^ 2` before giving the decisive explicit witness `y = 0.1`.
-/

public section

open SimpleGraph

namespace Papers.arxiv_1610_05871

section ExampleGraph

/-- The three-vertex path graph `P_3` (`EG`) on `Fin 3`, with vertex `0` adjacent to `1`,
vertex `1` adjacent to `0` and `2`, and vertices `0` and `2` non-adjacent. -/
abbrev exampleGraph : SimpleGraph (Fin 3) := pathGraph 3

/-- The three-vertex path graph `exampleGraph` is connected. -/
theorem exampleGraph_connected : exampleGraph.Connected :=
  connected_pathGraph_add_one 2

/-- Vertices `0` and `1` are adjacent in `exampleGraph`. -/
theorem exampleGraph_adj_zero_one : exampleGraph.Adj 0 1 := by
  simp [pathGraph_adj]

/-- Vertices `1` and `2` are adjacent in `exampleGraph`. -/
theorem exampleGraph_adj_one_two : exampleGraph.Adj 1 2 := by
  simp [pathGraph_adj]

/-- Vertices `0` and `2` are not adjacent in `exampleGraph`. -/
theorem exampleGraph_not_adj_zero_two : ¬ exampleGraph.Adj 0 2 := by
  simp [pathGraph_adj]

/-- The neighbor finset of vertex `0` in `exampleGraph` is `{1}`. -/
theorem exampleGraph_neighborFinset_zero : exampleGraph.neighborFinset 0 = {1} := by
  ext y
  fin_cases y <;> simp [pathGraph_adj]

/-- The neighbor finset of vertex `1` in `exampleGraph` is `{0, 2}`. -/
theorem exampleGraph_neighborFinset_one : exampleGraph.neighborFinset 1 = {0, 2} := by
  ext y
  fin_cases y <;> simp [pathGraph_adj]

/-- The neighbor finset of vertex `2` in `exampleGraph` is `{1}`. -/
theorem exampleGraph_neighborFinset_two : exampleGraph.neighborFinset 2 = {1} := by
  ext y
  fin_cases y <;> simp [pathGraph_adj]

/-- Vertex `0` has degree `1` in `exampleGraph`. -/
theorem exampleGraph_degree_zero : exampleGraph.degree 0 = 1 := by
  rw [← exampleGraph.card_neighborFinset_eq_degree, exampleGraph_neighborFinset_zero]
  simp

/-- Vertex `1` has degree `2` in `exampleGraph`. -/
theorem exampleGraph_degree_one : exampleGraph.degree 1 = 2 := by
  rw [← exampleGraph.card_neighborFinset_eq_degree, exampleGraph_neighborFinset_one]
  decide

/-- Vertex `2` has degree `1` in `exampleGraph`. -/
theorem exampleGraph_degree_two : exampleGraph.degree 2 = 1 := by
  rw [← exampleGraph.card_neighborFinset_eq_degree, exampleGraph_neighborFinset_two]
  simp

private lemma invDegWeight_exampleGraph_zero : invDegWeight exampleGraph 0 = 1 := by
  rw [invDegWeight_def, exampleGraph_degree_zero]
  norm_num

private lemma invDegWeight_exampleGraph_one : invDegWeight exampleGraph 1 = 1 / 2 := by
  rw [invDegWeight_def, exampleGraph_degree_one]
  norm_num

private lemma invDegWeight_exampleGraph_two : invDegWeight exampleGraph 2 = 1 := by
  rw [invDegWeight_def, exampleGraph_degree_two]
  norm_num

end ExampleGraph

section CDLowerBound

/-- Normalized Laplacian at endpoint `0` of `exampleGraph`: `\Delta f(0) = f(1) - f(0)`. -/
theorem normLaplacian_exampleGraph_zero (f : Fin 3 → ℝ) :
    normLaplacian exampleGraph f 0 = f 1 - f 0 := by
  rw [normLaplacian_def, invDegWeight_exampleGraph_zero, exampleGraph_neighborFinset_zero,
    Finset.sum_singleton]
  ring

/-- Normalized Laplacian at middle vertex `1` of `exampleGraph`:
`\Delta f(1) = \frac{1}{2} ((f(0) - f(1)) + (f(2) - f(1)))`. -/
theorem normLaplacian_exampleGraph_one (f : Fin 3 → ℝ) :
    normLaplacian exampleGraph f 1 = (1 / 2) * ((f 0 - f 1) + (f 2 - f 1)) := by
  rw [normLaplacian_def, invDegWeight_exampleGraph_one, exampleGraph_neighborFinset_one,
    Finset.sum_pair (by decide)]

/-- Normalized Laplacian at endpoint `2` of `exampleGraph`: `\Delta f(2) = f(1) - f(2)`. -/
theorem normLaplacian_exampleGraph_two (f : Fin 3 → ℝ) :
    normLaplacian exampleGraph f 2 = f 1 - f 2 := by
  rw [normLaplacian_def, invDegWeight_exampleGraph_two, exampleGraph_neighborFinset_two,
    Finset.sum_singleton]
  ring

/-- Gradient squared operator at endpoint `0` of `exampleGraph`:
`\Gamma(f)(0) = \frac{1}{2} (f(1) - f(0))^2`. -/
theorem gammaSq_exampleGraph_zero (f : Fin 3 → ℝ) :
    gammaSq exampleGraph f 0 = (1 / 2) * (f 1 - f 0) ^ 2 := by
  rw [gammaSq_eq_half_sum_valDiff_sq, invDegWeight_exampleGraph_zero,
    exampleGraph_neighborFinset_zero, Finset.sum_singleton, valDiff_def]
  ring

/-- Gradient squared operator at middle vertex `1` of `exampleGraph`:
`\Gamma(f)(1) = \frac{1}{4} ((f(0) - f(1))^2 + (f(2) - f(1))^2)`. -/
theorem gammaSq_exampleGraph_one (f : Fin 3 → ℝ) :
    gammaSq exampleGraph f 1 = (1 / 4) * ((f 0 - f 1) ^ 2 + (f 2 - f 1) ^ 2) := by
  rw [gammaSq_eq_half_sum_valDiff_sq, invDegWeight_exampleGraph_one,
    exampleGraph_neighborFinset_one, Finset.sum_pair (by decide), valDiff_def, valDiff_def]
  ring

/-- Gradient squared operator at endpoint `2` of `exampleGraph`:
`\Gamma(f)(2) = \frac{1}{2} (f(1) - f(2))^2`. -/
theorem gammaSq_exampleGraph_two (f : Fin 3 → ℝ) :
    gammaSq exampleGraph f 2 = (1 / 2) * (f 1 - f 2) ^ 2 := by
  rw [gammaSq_eq_half_sum_valDiff_sq, invDegWeight_exampleGraph_two,
    exampleGraph_neighborFinset_two, Finset.sum_singleton, valDiff_def]
  ring

/-- Exact formula for `\Gamma_2(f)(0)` on `exampleGraph`. -/
theorem gammaTwo_exampleGraph_zero (f : Fin 3 → ℝ) :
    gammaTwo exampleGraph f 0 =
      (3 / 4) * (f 1 - f 0) ^ 2 + (1 / 4) * (f 2 - f 1) ^ 2 - (1 / 8) * (f 2 - f 0) ^ 2 := by
  rw [gammaTwo_eq_half_sq_add_double_sum, normLaplacian_exampleGraph_zero,
    invDegWeight_exampleGraph_zero, exampleGraph_neighborFinset_zero, Finset.sum_singleton,
    invDegWeight_exampleGraph_one, exampleGraph_neighborFinset_one, Finset.sum_pair (by decide)]
  simp only [valDiff_apply]
  ring

/-- Expanded quadratic polynomial form of `\Gamma_2(f)(0)` on `exampleGraph`. -/
theorem gammaTwo_exampleGraph_zero_poly (f : Fin 3 → ℝ) :
    gammaTwo exampleGraph f 0 =
      (1 / 8) * ((f 2) ^ 2 + f 2 * (2 * f 0 - 4 * f 1) +
        8 * (f 1) ^ 2 + 5 * (f 0) ^ 2 - 12 * f 0 * f 1) := by
  rw [gammaTwo_exampleGraph_zero]
  ring

/-- Completed-square formula for `\Gamma_2(f)(0)` on `exampleGraph`. -/
theorem gammaTwo_exampleGraph_zero_eq_half_sq_add (f : Fin 3 → ℝ) :
    gammaTwo exampleGraph f 0 =
      (1 / 2) * (f 1 - f 0) ^ 2 + (1 / 8) * (f 2 - (2 * f 1 - f 0)) ^ 2 := by
  rw [gammaTwo_exampleGraph_zero]
  ring

/-- Sharp quadratic lower bound `\frac{1}{2} (f(1) - f(0))^2 ≤ \Gamma_2(f)(0)` on
`exampleGraph`. -/
theorem gammaTwo_exampleGraph_zero_ge_half_sq (f : Fin 3 → ℝ) :
    (1 / 2) * (f 1 - f 0) ^ 2 ≤ gammaTwo exampleGraph f 0 := by
  rw [gammaTwo_exampleGraph_zero_eq_half_sq_add]
  linarith [sq_nonneg (f 2 - (2 * f 1 - f 0))]

/-- Attainment of the lower bound `\frac{1}{2} (y - x)^2` for `\Gamma_2(f)(0)` on
`exampleGraph` at `f = ![x, y, 2 * y - x]`. -/
theorem gammaTwo_exampleGraph_zero_attained (x y : ℝ) :
    gammaTwo exampleGraph ![x, y, 2 * y - x] 0 = (1 / 2) * (y - x) ^ 2 := by
  rw [gammaTwo_exampleGraph_zero_eq_half_sq_add]
  norm_num

/-- If `exampleGraph` satisfies `CD(0, m)` at vertex `0` with `0 < m`, then `2 ≤ m`. -/
theorem two_le_of_satisfiesCDAt_exampleGraph_zero {m : ℝ} (hm : 0 < m)
    (h : SatisfiesCDAt exampleGraph 0 m 0) : 2 ≤ m := by
  have hf := (satisfiesCDAt_iff exampleGraph 0 m 0).mp h ![0, 1, 2]
  rw [normLaplacian_exampleGraph_zero, gammaTwo_exampleGraph_zero_eq_half_sq_add] at hf
  have hle : 1 / m ≤ 1 / (2 : ℝ) := by
    norm_num at hf
    simpa [one_div] using hf
  exact (one_div_le_one_div hm (by norm_num : (0 : ℝ) < 2)).mp hle

/-- If `exampleGraph` satisfies `CD(0, m)` globally with `0 < m`, then `2 ≤ m`. -/
theorem two_le_of_satisfiesCD_exampleGraph {m : ℝ} (hm : 0 < m)
    (h : SatisfiesCD exampleGraph 0 m) : 2 ≤ m :=
  two_le_of_satisfiesCDAt_exampleGraph_zero hm ((satisfiesCD_iff exampleGraph 0 m).mp h 0)

/-- Exact formula at the middle vertex `1` of `exampleGraph`:
`\Gamma_2(f)(1) = \frac{1}{2} (\Delta f(1))^2 + \Gamma(f)(1)`. -/
theorem gammaTwo_exampleGraph_one (f : Fin 3 → ℝ) :
    gammaTwo exampleGraph f 1 =
      (1 / 2) * (normLaplacian exampleGraph f 1) ^ 2 + gammaSq exampleGraph f 1 := by
  rw [gammaTwo_eq_half_sq_add_double_sum, invDegWeight_exampleGraph_one,
    exampleGraph_neighborFinset_one, Finset.sum_pair (by decide), invDegWeight_exampleGraph_zero,
    invDegWeight_exampleGraph_two, exampleGraph_neighborFinset_zero,
    exampleGraph_neighborFinset_two, Finset.sum_singleton, Finset.sum_singleton,
    gammaSq_exampleGraph_one]
  simp only [valDiff_apply]
  ring

/-- Completed-square formula for `\Gamma_2(f)(2)` at endpoint `2` of `exampleGraph`. -/
theorem gammaTwo_exampleGraph_two_eq_half_sq_add (f : Fin 3 → ℝ) :
    gammaTwo exampleGraph f 2 =
      (1 / 2) * (f 1 - f 2) ^ 2 + (1 / 8) * (f 0 - (2 * f 1 - f 2)) ^ 2 := by
  rw [gammaTwo_eq_half_sq_add_double_sum, normLaplacian_exampleGraph_two,
    invDegWeight_exampleGraph_two, exampleGraph_neighborFinset_two, Finset.sum_singleton,
    invDegWeight_exampleGraph_one, exampleGraph_neighborFinset_one, Finset.sum_pair (by decide)]
  simp only [valDiff_apply]
  ring

/-- `exampleGraph` satisfies global `CD(0, m)` for every `2 ≤ m`. -/
theorem satisfiesCD_exampleGraph_zero_of_two_le {m : ℝ} (hm : 2 ≤ m) :
    SatisfiesCD exampleGraph 0 m := by
  simp only [satisfiesCD_iff, satisfiesCDAt_iff]
  intro x f
  have hdiv : 1 / m ≤ 1 / (2 : ℝ) := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hm
  have h1 :
      (1 / m) * (normLaplacian exampleGraph f x) ^ 2 + 0 * gammaSq exampleGraph f x ≤
        (1 / 2) * (normLaplacian exampleGraph f x) ^ 2 := by
    rw [zero_mul, add_zero]
    exact mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)
  have h2 : (1 / 2) * (normLaplacian exampleGraph f x) ^ 2 ≤ gammaTwo exampleGraph f x := by
    fin_cases x <;> dsimp
    · rw [normLaplacian_exampleGraph_zero]
      exact gammaTwo_exampleGraph_zero_ge_half_sq f
    · rw [gammaTwo_exampleGraph_one]
      have hγ : 0 ≤ gammaSq exampleGraph f 1 := by
        rw [gammaSq_exampleGraph_one]
        positivity
      linarith
    · rw [normLaplacian_exampleGraph_two, gammaTwo_exampleGraph_two_eq_half_sq_add]
      linarith [sq_nonneg (f 0 - (2 * f 1 - f 2))]
  exact h1.trans h2

/-- `exampleGraph` satisfies the global Bakry–Émery condition `CD(0, 2)`. -/
theorem satisfiesCD_exampleGraph_zero_two : SatisfiesCD exampleGraph 0 2 :=
  satisfiesCD_exampleGraph_zero_of_two_le le_rfl

/-- Exact characterization of `CD(0, m)` on `exampleGraph` for `0 < m`:
`SatisfiesCD exampleGraph 0 m ↔ 2 ≤ m`. -/
theorem satisfiesCD_exampleGraph_zero_iff {m : ℝ} (hm : 0 < m) :
    SatisfiesCD exampleGraph 0 m ↔ 2 ≤ m :=
  ⟨two_le_of_satisfiesCD_exampleGraph hm, satisfiesCD_exampleGraph_zero_of_two_le⟩

end CDLowerBound

section CDEPrimeCounterexample

/-- Exact completed-square evaluation of `\tilde{\Gamma}_2` at vertex `0` of `exampleGraph` for
the normalized function `![1, y, z]` with `0 < y`. -/
theorem tildeGammaTwo_exampleGraph_zero_normalized {y z : ℝ} (hy : 0 < y) :
    tildeGammaTwo exampleGraph ![1, y, z] 0 =
      (1 / 8) * (y ^ 3 - 2 * y + 1 / y) + (1 / (8 * y)) * (z - y ^ 2) ^ 2 := by
  rw [tildeGammaTwo_def, gammaTwo_exampleGraph_zero, gammaLeibniz_eq_half_sum,
    invDegWeight_exampleGraph_zero, exampleGraph_neighborFinset_zero, Finset.sum_singleton,
    valDiff_apply, valDiff_apply, gammaSq_exampleGraph_one, gammaSq_exampleGraph_zero]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hy.ne']
  ring

/-- Minimum value of `\tilde{\Gamma}_2` at vertex `0` of `exampleGraph` for `![1, y, z]` when
`z = y ^ 2` (`0 < y`). -/
theorem tildeGammaTwo_exampleGraph_zero_sq {y : ℝ} (hy : 0 < y) :
    tildeGammaTwo exampleGraph ![1, y, y ^ 2] 0 = (1 / 8) * (y ^ 3 - 2 * y + 1 / y) := by
  rw [tildeGammaTwo_exampleGraph_zero_normalized hy]
  ring

/-- Lower bound over all `z : ℝ` for `\tilde{\Gamma}_2` at vertex `0` of `exampleGraph` on
`![1, y, z]` with `0 < y`. -/
theorem tildeGammaTwo_exampleGraph_zero_ge_sq {y : ℝ} (hy : 0 < y) (z : ℝ) :
    (1 / 8) * (y ^ 3 - 2 * y + 1 / y) ≤ tildeGammaTwo exampleGraph ![1, y, z] 0 := by
  rw [tildeGammaTwo_exampleGraph_zero_normalized hy]
  have hnn : 0 ≤ (1 / (8 * y)) * (z - y ^ 2) ^ 2 := by positivity
  linarith

/-- Nonnegativity of the auxiliary rational function `y^3 - 4 y^2 + 6 y - 4 + 1 / y` for all
`0 < y`. -/
theorem caseI_aux_nonneg {y : ℝ} (hy : 0 < y) :
    0 ≤ y ^ 3 - 4 * y ^ 2 + 6 * y - 4 + 1 / y := by
  have hid : y ^ 3 - 4 * y ^ 2 + 6 * y - 4 + 1 / y = (y - 1) ^ 4 / y := by
    field_simp [hy.ne']
    ring
  rw [hid]
  positivity

/-- Logarithmic inequality `4 (\log y)^2 ≤ y^3 - 2 y + 1 / y` for all `1 ≤ y`. -/
theorem caseI_log_sq_le {y : ℝ} (hy : 1 ≤ y) :
    4 * (Real.log y) ^ 2 ≤ y ^ 3 - 2 * y + 1 / y := by
  have hy0 : 0 < y := lt_of_lt_of_le one_pos hy
  have hlog_nonneg : 0 ≤ Real.log y := Real.log_nonneg hy
  have hlog_le : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy0
  have hsq : (Real.log y) ^ 2 ≤ (y - 1) ^ 2 := by nlinarith
  have haux : 0 ≤ y ^ 3 - 4 * y ^ 2 + 6 * y - 4 + 1 / y := caseI_aux_nonneg hy0
  linarith

/-- Exact algebraic factorization
`y^3 - 2 y + 1 / y - 4 (1 / y - 1)^2 = (y - 1)^3 (1 + 3 / y + 4 / y^2)` for `y ≠ 0`. -/
theorem caseII_aux_factor {y : ℝ} (hy : y ≠ 0) :
    y ^ 3 - 2 * y + 1 / y - 4 * (1 / y - 1) ^ 2 = (y - 1) ^ 3 * (1 + 3 / y + 4 / y ^ 2) := by
  field_simp [hy]
  ring

/-- Strict negativity `y^3 - 2 y + 1 / y - 4 (1 / y - 1)^2 < 0` on `0 < y < 1`. -/
theorem caseII_aux_neg {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    y ^ 3 - 2 * y + 1 / y - 4 * (1 / y - 1) ^ 2 < 0 := by
  rw [caseII_aux_factor hy0.ne']
  have hsub : y - 1 < 0 := sub_neg.mpr hy1
  have h1 : (y - 1) ^ 3 < 0 := Odd.pow_neg (by decide : Odd 3) hsub
  have h2 : 0 < 1 + 3 / y + 4 / y ^ 2 := by positivity
  exact mul_neg_of_neg_of_pos h1 h2

/-- Witness vertex function `![1, 1 / 10, 1 / 100]` refuting `CDE'(0, 2)` at vertex `0` of
`exampleGraph`. -/
@[expose] noncomputable def counterexampleFn : Fin 3 → ℝ := ![1, 1 / 10, 1 / 100]

lemma counterexampleFn_def : counterexampleFn = ![1, 1 / 10, 1 / 100] := rfl

@[simp]
lemma counterexampleFn_zero : counterexampleFn 0 = 1 := rfl

@[simp]
lemma counterexampleFn_one : counterexampleFn 1 = 1 / 10 := rfl

@[simp]
lemma counterexampleFn_two : counterexampleFn 2 = 1 / 100 := by
  simp [counterexampleFn_def]

/-- Every value of `counterexampleFn` is strictly positive. -/
theorem counterexampleFn_pos : ∀ v : Fin 3, 0 < counterexampleFn v := fun v ↦ by
  fin_cases v <;> norm_num

/-- At vertex `0`, the normalized Laplacian of `counterexampleFn` equals `-9 / 10` (hence `< 0`). -/
theorem normLaplacian_counterexampleFn_zero :
    normLaplacian exampleGraph counterexampleFn 0 = -9 / 10 := by
  rw [normLaplacian_exampleGraph_zero]
  norm_num

/-- At vertex `0`, `\tilde{\Gamma}_2` of `counterexampleFn` evaluates to `9801 / 8000`. -/
theorem tildeGammaTwo_counterexampleFn_zero :
    tildeGammaTwo exampleGraph counterexampleFn 0 = 9801 / 8000 := by
  have hfun : counterexampleFn = ![1, (1 / 10 : ℝ), (1 / 10 : ℝ) ^ 2] := by
    ext v
    fin_cases v <;> norm_num
  rw [hfun, tildeGammaTwo_exampleGraph_zero_sq (by norm_num)]
  norm_num

/-- Strict violation of the `CDE'(0, 2)` inequality at vertex `0` of `exampleGraph` for
`counterexampleFn`. -/
theorem tildeGammaTwo_counterexampleFn_lt :
    tildeGammaTwo exampleGraph counterexampleFn 0 <
      (1 / 2) * (counterexampleFn 0) ^ 2 *
        (normLaplacian exampleGraph (fun v ↦ Real.log (counterexampleFn v)) 0) ^ 2 := by
  have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hexp2 : Real.exp 2 < 10 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have hlog10 : 2 < Real.log 10 := by
    rw [← Real.log_exp 2]
    exact Real.log_lt_log (Real.exp_pos 2) hexp2
  have hlap :
      normLaplacian exampleGraph (fun v ↦ Real.log (counterexampleFn v)) 0 = -Real.log 10 := by
    rw [normLaplacian_exampleGraph_zero, counterexampleFn_one, counterexampleFn_zero,
      Real.log_one, sub_zero, one_div, Real.log_inv]
  have hsq :
      4 < (normLaplacian exampleGraph (fun v ↦ Real.log (counterexampleFn v)) 0) ^ 2 := by
    rw [hlap, neg_sq]
    nlinarith
  rw [tildeGammaTwo_counterexampleFn_zero, counterexampleFn_zero]
  nlinarith

/-- `exampleGraph` fails the pointwise `CDE'(0, 2)` condition at vertex `0`. -/
theorem not_satisfiesCDEPrimeAt_exampleGraph_zero_two :
    ¬ SatisfiesCDEPrimeAt exampleGraph 0 2 0 := by
  rw [satisfiesCDEPrimeAt_iff]
  intro h
  have hΔ : normLaplacian exampleGraph counterexampleFn 0 < 0 := by
    rw [normLaplacian_counterexampleFn_zero]
    norm_num
  have hineq := h counterexampleFn counterexampleFn_pos hΔ
  rw [zero_mul, add_zero] at hineq
  linarith [tildeGammaTwo_counterexampleFn_lt]

/-- `exampleGraph` fails the global `CDE'(0, 2)` condition. -/
theorem not_satisfiesCDEPrime_exampleGraph_zero_two :
    ¬ SatisfiesCDEPrime exampleGraph 0 2 :=
  fun h ↦ not_satisfiesCDEPrimeAt_exampleGraph_zero_two
    ((satisfiesCDEPrime_iff exampleGraph 0 2).mp h 0)

/-- `exampleGraph` fails the global `CDE'(0, m)` condition for every `0 < m ≤ 2`. -/
theorem not_satisfiesCDEPrime_exampleGraph_of_le_two {m : ℝ} (hm0 : 0 < m) (hm2 : m ≤ 2) :
    ¬ SatisfiesCDEPrime exampleGraph 0 m := by
  simp only [satisfiesCDEPrime_iff, satisfiesCDEPrimeAt_iff]
  intro h
  have hΔ : normLaplacian exampleGraph counterexampleFn 0 < 0 := by
    rw [normLaplacian_counterexampleFn_zero]
    norm_num
  have hineq := h 0 counterexampleFn counterexampleFn_pos hΔ
  rw [zero_mul, add_zero] at hineq
  have hdiv : 1 / (2 : ℝ) ≤ 1 / m := one_div_le_one_div_of_le hm0 hm2
  have hnonneg :
      0 ≤ (counterexampleFn 0) ^ 2 *
        (normLaplacian exampleGraph (fun v ↦ Real.log (counterexampleFn v)) 0) ^ 2 := by
    positivity
  have hcmp :
      (1 / 2) * (counterexampleFn 0) ^ 2 *
          (normLaplacian exampleGraph (fun v ↦ Real.log (counterexampleFn v)) 0) ^ 2 ≤
        (1 / m) * (counterexampleFn 0) ^ 2 *
          (normLaplacian exampleGraph (fun v ↦ Real.log (counterexampleFn v)) 0) ^ 2 := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right hdiv hnonneg
  linarith [tildeGammaTwo_counterexampleFn_lt]

/-- Main counterexample theorem on `exampleGraph = pathGraph 3`: `exampleGraph` is connected and
satisfies `CD(0, 2)`, yet does not satisfy `CDE'(0, 2)`. -/
theorem exampleGraph_satisfiesCD_and_not_satisfiesCDEPrime :
    exampleGraph.Connected ∧
      SatisfiesCD exampleGraph 0 2 ∧
      ¬ SatisfiesCDEPrime exampleGraph 0 2 :=
  ⟨exampleGraph_connected, satisfiesCD_exampleGraph_zero_two,
    not_satisfiesCDEPrime_exampleGraph_zero_two⟩

/-- Existence of a connected locally finite simple graph satisfying `CD(0, 2)` and failing
`CDE'(0, 2)`. -/
theorem exists_connected_graph_satisfiesCD_not_satisfiesCDEPrime :
    ∃ (G : SimpleGraph (Fin 3)) (inst : G.LocallyFinite),
      G.Connected ∧ @SatisfiesCD _ G inst 0 2 ∧ ¬ @SatisfiesCDEPrime _ G inst 0 2 :=
  ⟨exampleGraph, inferInstance, exampleGraph_satisfiesCD_and_not_satisfiesCDEPrime⟩

/-- Global `CD(0, 2)` does not imply global `CDE'(0, 2)` on connected locally finite graphs. -/
theorem not_forall_satisfiesCD_imp_satisfiesCDEPrime :
    ¬ ∀ (G : SimpleGraph (Fin 3)) [G.LocallyFinite],
      G.Connected → SatisfiesCD G 0 2 → SatisfiesCDEPrime G 0 2 := by
  intro h
  exact not_satisfiesCDEPrime_exampleGraph_zero_two
    (h exampleGraph exampleGraph_connected satisfiesCD_exampleGraph_zero_two)

end CDEPrimeCounterexample

end Papers.arxiv_1610_05871
