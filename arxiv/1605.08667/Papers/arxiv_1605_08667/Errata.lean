module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Kucharczyk, Agnieszka Wylomanska,
   Radoslaw Zimroz, "Structural break detection method based on the Adaptive Regression Splines
   technique", arXiv:1605.08667 (v1), https://arxiv.org/abs/1605.08667. Original paper copyright
   (c) 2016 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.AnsariBradley.Basic
public import Papers.arxiv_1605_08667.MarsSpline
public import Papers.arxiv_1605_08667.QuantileVariance

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Stable.SecondMoment
import TauCeti.Probability.Moments.Chebyshev

/-!
# Printed-vs-Repaired Formula Comparisons and Standing-Assumption Counterexamples

Side-by-side formalization of printed formulations and standing-assumption counterexamples alongside
their repaired counterparts for five statement discrepancies in `arXiv:1605.08667v1` (*Structural
break detection method based on the Adaptive Regression Splines technique*, by Daniel Kucharczyk,
Agnieszka Wyłomańska, and Radosław Zimroz), instantiated on Gaussian and Lévy $\alpha$-stable
product probability spaces (`twoRegimeProductLaw`, `Measure.pi`) matching Section 3 (`n = 1800`,
`l = 800`, $\alpha = 1 / 20$).

## Main declarations

- **Transposed piecewise-affine spline expansion**: `printedBrokenLineMars`,
  `printedBrokenLineMars_of_le`, `printedBrokenLineMars_of_gt`, `printedBrokenLineMars_self`,
  `printedBrokenLineMars_eq_marsKnotModel`, `marsKnotModel_eq_printedBrokenLineMars_iff`,
  `scaleLaw_two_gaussianReal_zero_four`,
  `integral_cumAbsDevCenter_gaussian_1800_800_ne_printedBrokenLineMars`.
- **Ansari–Bradley centering swap, fixed-sample limit, and one-sided normal $p$-value**:
  `printedAnsariBradleyZStat`, `measurable_printedAnsariBradleyZStat`,
  `printedAnsariBradleyZStat_eq_add_shift`, `printedAnsariBradleyZStat_of_even`,
  `printedAnsariBradleyZStat_of_odd`, `printedAnsariBradleyZStat_gaussian_null_800_1000`,
  `not_tendstoInDistribution_printedAnsariBradleyZStat_gaussian`,
  `not_tendstoInDistribution_ansariBradleyZStat_odd_one_gaussian`,
  `one_half_lt_ansariBradleyLeftPValue_of_pos`, `not_ansariBradleyLeftPValue_le_of_pos`,
  `ansariBradleyLeftPValue_vs_twoSided_gaussian_8_2`,
  `measureReal_ansariBradleyLeftPValue_le_lt_one_half_of_large_scale`.
- **Post-break second-moment expectation and heavy-tailed non-integrability**:
  `integral_cumSqStat_gaussian_1800_800_ne_printed`, `not_integrable_cumSqStat_stable_1800_800`.
- **Subtracted vs summed two-segment ordinary least-squares criterion**:
  `printedGswDiffRSS`, `printedGswDiffRSS_mono`, `printedGswDiffRSS_one_le`,
  `printedGswDiffRSS_of_le_two_nonpos`, `printedGswDiffRSS_expectedCumSqVec_1800_800`.
- **Printed upper threshold $1 - q_{\alpha / 2}$ vs upper quantile $q_{1 - \alpha / 2}$**:
  `printedGswQuantileStat`, `printedGswQuantileStat_le`, `measurable_printedGswQuantileStat`,
  `measureReal_printedGswBand_gaussian_1800_800_lt_one_half`,
  `not_hasLaw_printedGswQuantileStat_binomial_1800_800`.

## Source correspondence

From `kucharczyk_wylomanska_zimroz.tex` (`arXiv:1605.08667v1`):
- Section 2.1, `\label{eq:basicMarsModel}` and lines 252–259: `printedBrokenLineMars`,
  `marsKnotModel_eq_printedBrokenLineMars_iff`,
  `integral_cumAbsDevCenter_gaussian_1800_800_ne_printedBrokenLineMars`.
- Section 2.1, `\label{eq:ansariStatsW}` and lines 274–283: `printedAnsariBradleyZStat`,
  `printedAnsariBradleyZStat_gaussian_null_800_1000`,
  `not_tendstoInDistribution_printedAnsariBradleyZStat_gaussian`,
  `not_tendstoInDistribution_ansariBradleyZStat_odd_one_gaussian`,
  `ansariBradleyLeftPValue_vs_twoSided_gaussian_8_2`,
  `measureReal_ansariBradleyLeftPValue_le_lt_one_half_of_large_scale`.
- Section 2.2, `\label{eq:EGajdaEtAllStats}` and lines 332–342:
  `integral_cumSqStat_gaussian_1800_800_ne_printed`, `not_integrable_cumSqStat_stable_1800_800`.
- Section 2.2, `\label{eq:hatGajda}` (lines 344–346): `printedGswDiffRSS`,
  `printedGswDiffRSS_mono`, `printedGswDiffRSS_expectedCumSqVec_1800_800`.
- Section 2.2, line 350 and `\label{eq:quantileTestStats}` (line 357), with Section 3 Table 1
  (`\label{tbl:TypeIerror}`): `printedGswQuantileStat`,
  `measureReal_printedGswBand_gaussian_1800_800_lt_one_half`,
  `not_hasLaw_printedGswQuantileStat_binomial_1800_800`.

## Formalization notes

1. **Transposed branch indices in Section 2.1 (lines 252–259)**: expanding
   $\beta_0 + \beta_1 \max(0, j - l) + \beta_2 \max(0, l - j)$ gives $(\beta_0 + \beta_2 l) -
   \beta_2 j$ for $j \le l$ and $(\beta_0 - \beta_1 l) + \beta_1 j$ for $j > l$, whereas the
   displayed array transposes the branches (`printedBrokenLineMars`), disagreeing for $j \ne l$
   whenever $\beta_1 + \beta_2 \ne 0$.
2. **Ansari–Bradley centering swap, fixed-sample limit, and one-sided $p$-value in
   `\label{eq:ansariStatsW}` and lines 274–283**: line 274 sums folded ranks over sample $T$ of
   size $m$ (null mean $\mu_{\mathrm{AB}}(m, n)$), while `\label{eq:ansariStatsW}` subtracts
   $\mu_{\mathrm{AB}}(n, m)$ (`printedAnsariBradleyZStat`). Line 282 omits $n \to \infty$
   ($|W_{2k-1,1}^*| < \sqrt{3}$), and line 283 uses $\Phi(W^*)$ (`ansariBradleyLeftPValue`), which
   exceeds $1 / 2$ whenever $W^* > 0$.
3. **Post-break second-moment intercept and infinite-moment remark in `\label{eq:EGajdaEtAllStats}`
   (lines 332–342)**: for $j > l$, $\mathbb{E}[C_j] = l \sigma_T^2 + (j - l) \sigma_Y^2 \ne
   j \sigma_Y^2$ when $l > 0$ and $\sigma_T^2 \ne \sigma_Y^2$; for $\alpha$-stable regimes with
   $\alpha \in (1, 2)$ and positive scale, $C_j$ is not integrable for any $j \ge 1$.
4. **Printed difference vs repaired sum in `\label{eq:hatGajda}` (lines 344–346)**: subtracting the
   suffix residual sum of squares from the prefix residual sum of squares (`printedGswDiffRSS`) is
   monotone and prefers $k = 1$ over $k = l$, whereas `gswTotalRSS` vanishes only at
   $k \in \{l - 1, l\}$.
5. **Printed upper endpoint $1 - q_{\alpha / 2}$ vs upper quantile $q_{1 - \alpha / 2}$ in line 350
   and `\label{eq:quantileTestStats}` (line 357)**: capping $X^2$ at $1 - q_{\alpha / 2} \le 1$
   (`printedGswQuantileStat`) drops coverage on `gaussianReal 0 4` at $\alpha = 1 / 20$ below
   $1 / 2$ and invalidates the $\mathrm{Binomial}(1000, 19/20)$ null law.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1605_08667

open Filter Finset MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

/-! ### 1. Transposed piecewise-affine MARS expansion -/

section PrintedBrokenLineMars

/-- Printed two-branch affine formula assigning `(β₀ - β₁ * l) + β₁ * x` to `x ≤ l` and
`(β₀ + β₂ * l) + (-β₂) * x` to `l < x`, with pre-knot and post-knot branch parameters transposed
relative to `marsKnotModel`. -/
def printedBrokenLineMars (β₀ β₁ β₂ l x : ℝ) : ℝ :=
  brokenLineEval l (β₀ - β₁ * l) β₁ (β₀ + β₂ * l) (-β₂) x

/-- Definitional expansion of `Papers.arxiv_1605_08667.printedBrokenLineMars`. -/
lemma printedBrokenLineMars_def (β₀ β₁ β₂ l x : ℝ) :
    printedBrokenLineMars β₀ β₁ β₂ l x =
      brokenLineEval l (β₀ - β₁ * l) β₁ (β₀ + β₂ * l) (-β₂) x := rfl

/-- Pre-knot evaluation (`x ≤ l`) of `printedBrokenLineMars`. -/
@[grind =] theorem printedBrokenLineMars_of_le (β₀ β₁ β₂ : ℝ) {l x : ℝ} (hx : x ≤ l) :
    printedBrokenLineMars β₀ β₁ β₂ l x = (β₀ - β₁ * l) + β₁ * x := by
  rw [printedBrokenLineMars_def, brokenLineEval_of_le _ _ _ _ hx]

/-- Strict post-knot evaluation (`l < x`) of `printedBrokenLineMars`. -/
@[grind =] theorem printedBrokenLineMars_of_gt (β₀ β₁ β₂ : ℝ) {l x : ℝ} (hx : l < x) :
    printedBrokenLineMars β₀ β₁ β₂ l x = (β₀ + β₂ * l) + (-β₂) * x := by
  rw [printedBrokenLineMars_def, brokenLineEval_of_gt _ _ _ _ hx]

@[simp, grind =] theorem printedBrokenLineMars_self (β₀ β₁ β₂ l : ℝ) :
    printedBrokenLineMars β₀ β₁ β₂ l l = β₀ := by
  rw [printedBrokenLineMars_of_le β₀ β₁ β₂ le_rfl]; ring

/-- `printedBrokenLineMars β₀ β₁ β₂ l` coincides with `marsKnotModel β₀ (-β₂) (-β₁) l`, exhibiting
the transposition `(β₁, β₂) ↦ (-β₂, -β₁)` of the hinge coefficients. -/
theorem printedBrokenLineMars_eq_marsKnotModel (β₀ β₁ β₂ l x : ℝ) :
    printedBrokenLineMars β₀ β₁ β₂ l x = marsKnotModel β₀ (-β₂) (-β₁) l x := by
  rcases le_or_gt x l with hx | hx
  · rw [printedBrokenLineMars_of_le β₀ β₁ β₂ hx, marsKnotModel_of_le β₀ (-β₂) (-β₁) hx]; ring
  · rw [printedBrokenLineMars_of_gt β₀ β₁ β₂ hx, marsKnotModel_of_ge β₀ (-β₂) (-β₁) hx.le]; ring

/-- At any evaluation point `x ≠ l`, `marsKnotModel β₀ β₁ β₂ l x` and
`printedBrokenLineMars β₀ β₁ β₂ l x` agree iff the slope-change sum `β₁ + β₂` vanishes. -/
theorem marsKnotModel_eq_printedBrokenLineMars_iff {β₀ β₁ β₂ l x : ℝ} (hx : x ≠ l) :
    marsKnotModel β₀ β₁ β₂ l x = printedBrokenLineMars β₀ β₁ β₂ l x ↔ β₁ + β₂ = 0 := by
  have hdiff : marsKnotModel β₀ β₁ β₂ l x - printedBrokenLineMars β₀ β₁ β₂ l x =
      (β₁ + β₂) * |x - l| := by
    rcases le_or_gt x l with hle | hgt
    · rw [marsKnotModel_of_le β₀ β₁ β₂ hle, printedBrokenLineMars_of_le β₀ β₁ β₂ hle,
        abs_of_nonpos (sub_nonpos.mpr hle)]; ring
    · rw [marsKnotModel_of_ge β₀ β₁ β₂ hgt.le, printedBrokenLineMars_of_gt β₀ β₁ β₂ hgt,
        abs_of_pos (sub_pos.mpr hgt)]; ring
  rw [← sub_eq_zero, hdiff, mul_eq_zero, abs_eq_zero, sub_eq_zero]
  exact or_iff_left hx

/-- Rescaling `gaussianReal 0 4` by scale factor `2` yields `gaussianReal 0 16`. -/
theorem scaleLaw_two_gaussianReal_zero_four :
    scaleLaw 2 (gaussianReal 0 4) = gaussianReal 0 16 := by
  rw [scaleLaw_def, gaussianReal_map_const_mul]
  congr 1
  · ring
  · ext; norm_num

/-- Gaussian two-regime benchmark (`n = 1800`, `l = 800`, `gaussianReal 0 4` and
`gaussianReal 0 16`): the centered cumulative absolute deviation expectation equals
`marsKnotModel β₀ β₁ β₂ 800 (j : ℝ)` for every `j ≤ 1800` with `0 < β₁ + β₂`, yet differs from
`printedBrokenLineMars β₀ β₁ β₂ 800 (j : ℝ)` at every `j < 800` and every `800 < j ≤ 1800`. -/
theorem integral_cumAbsDevCenter_gaussian_1800_800_ne_printedBrokenLineMars :
    let μT := gaussianReal 0 4; let μY := gaussianReal 0 16
    let P := twoRegimeProductLaw 1800 800 μT μY
    let β₀ := (800 : ℝ) * ∫ u, |u| ∂μT
    let β₁ := ∫ u, |u| ∂μY; let β₂ := -∫ u, |u| ∂μT
    IsProbabilityMeasure P ∧ NullSingletonClass μT ∧ NullSingletonClass μY ∧
      Integrable (id : ℝ → ℝ) μT ∧ Integrable (id : ℝ → ℝ) μY ∧ scaleLaw 2 μT = μY ∧
      IsTwoRegimeSample (fun i (ω : Fin 1800 → ℝ) ↦ ω i) 800 μT μY P ∧ 0 < β₁ + β₂ ∧
      (∀ j ≤ 1800, ∫ ω, cumAbsDevCenter 0 ω j ∂P = marsKnotModel β₀ β₁ β₂ 800 (j : ℝ)) ∧
      (∀ j < 800, ∫ ω, cumAbsDevCenter 0 ω j ∂P ≠
        printedBrokenLineMars β₀ β₁ β₂ 800 (j : ℝ)) ∧
      (∀ j, 800 < j → j ≤ 1800 → ∫ ω, cumAbsDevCenter 0 ω j ∂P ≠
        printedBrokenLineMars β₀ β₁ β₂ 800 (j : ℝ)) := by
  intro μT μY P β₀ β₁ β₂
  have hSample := isTwoRegimeSample_twoRegimeProductLaw (n := 1800) (l := 800) (by omega) μT μY
  have hT_int : Integrable (id : ℝ → ℝ) μT := integrable_id_gaussianReal 0 4
  have hY_int : Integrable (id : ℝ → ℝ) μY := integrable_id_gaussianReal 0 16
  have hβ_pos : 0 < β₁ + β₂ := by
    dsimp only [β₁, β₂, μT, μY]
    rw [TauCeti.Probability.integral_abs_gaussianReal 16,
      TauCeti.Probability.integral_abs_gaussianReal 4]
    linarith [Real.sqrt_lt_sqrt (by positivity)
      (div_lt_div_of_pos_right (by norm_num : (2 * (4 : ℝ≥0) : ℝ) < 2 * (16 : ℝ≥0)) Real.pi_pos)]
  have hmars : ∀ j ≤ 1800, ∫ ω, cumAbsDevCenter 0 ω j ∂P =
      marsKnotModel β₀ β₁ β₂ 800 (j : ℝ) := fun j hj ↦ by
    simpa only [sub_zero, Nat.cast_ofNat] using
      hSample.integral_cumAbsDevCenter_eq_marsKnotModel hT_int hY_int 0 hj
  refine ⟨inferInstance, noAtoms_gaussianReal_of_pos (by norm_num),
    noAtoms_gaussianReal_of_pos (by norm_num), hT_int, hY_int,
    scaleLaw_two_gaussianReal_zero_four, hSample, hβ_pos, hmars,
    fun j hj heq ↦ hβ_pos.ne' ((marsKnotModel_eq_printedBrokenLineMars_iff
      (by exact_mod_cast hj.ne)).mp ((hmars j (by omega)).symm.trans heq)),
    fun j hj800 hj1800 heq ↦ hβ_pos.ne' ((marsKnotModel_eq_printedBrokenLineMars_iff
      (by exact_mod_cast hj800.ne')).mp ((hmars j hj1800).symm.trans heq))⟩

end PrintedBrokenLineMars

/-! ### 2. Ansari–Bradley centering swap, fixed-`n` limit, and one-sided `p`-value -/

section PrintedAnsariBradley

/-- Printed standardized Ansari–Bradley statistic subtracting `ansariBradleyMean n m` (with sample
sizes `(m, n)` swapped in the centering constant) from `ansariBradleyStat m n z`. -/
def printedAnsariBradleyZStat (m n : ℕ) (z : Fin (m + n) → ℝ) : ℝ :=
  (ansariBradleyStat m n z - ansariBradleyMean n m) / √(ansariBradleyVar m n)

/-- Definitional expansion of `Papers.arxiv_1605_08667.printedAnsariBradleyZStat`. -/
lemma printedAnsariBradleyZStat_def (m n : ℕ) (z : Fin (m + n) → ℝ) :
    printedAnsariBradleyZStat m n z =
      (ansariBradleyStat m n z - ansariBradleyMean n m) / √(ansariBradleyVar m n) := rfl

/-- Borel measurability of `printedAnsariBradleyZStat m n`. -/
@[fun_prop] theorem measurable_printedAnsariBradleyZStat (m n : ℕ) :
    Measurable (printedAnsariBradleyZStat m n) := by
  rw [funext (printedAnsariBradleyZStat_def m n)]
  exact ((measurable_ansariBradleyStat m n).sub measurable_const).div measurable_const

/-- Exact decomposition of `printedAnsariBradleyZStat m n z` as `ansariBradleyZStat m n z` plus the
deterministic centering shift `(ansariBradleyMean m n - ansariBradleyMean n m) / √σ²`. -/
theorem printedAnsariBradleyZStat_eq_add_shift (m n : ℕ) (z : Fin (m + n) → ℝ) :
    printedAnsariBradleyZStat m n z =
      ansariBradleyZStat m n z +
        (ansariBradleyMean m n - ansariBradleyMean n m) / √(ansariBradleyVar m n) := by
  rw [printedAnsariBradleyZStat_def, ansariBradleyZStat_eq_div]; ring

/-- Even-parity rational expansion of `printedAnsariBradleyZStat m n z`. -/
theorem printedAnsariBradleyZStat_of_even {m n : ℕ} (h : Even (m + n)) (z : Fin (m + n) → ℝ) :
    printedAnsariBradleyZStat m n z =
      (ansariBradleyStat m n z - (n : ℝ) * (((n + m : ℕ) : ℝ) + 2) / 4) /
        √((n : ℝ) * (m : ℝ) * (((n + m : ℕ) : ℝ) + 2) * (((n + m : ℕ) : ℝ) - 2) /
          (48 * (((n + m : ℕ) : ℝ) - 1))) := by
  rw [printedAnsariBradleyZStat_def, ansariBradleyMean_of_even (add_comm m n ▸ h),
    ansariBradleyVar_of_even h, add_comm m n, mul_comm (m : ℝ) (n : ℝ)]

/-- Odd-parity rational expansion of `printedAnsariBradleyZStat m n z`. -/
theorem printedAnsariBradleyZStat_of_odd {m n : ℕ} (h : Odd (m + n)) (z : Fin (m + n) → ℝ) :
    printedAnsariBradleyZStat m n z =
      (ansariBradleyStat m n z -
          (n : ℝ) * (((n + m : ℕ) : ℝ) + 1) ^ 2 / (4 * ((n + m : ℕ) : ℝ))) /
        √((n : ℝ) * (m : ℝ) * (((n + m : ℕ) : ℝ) + 1) * (3 + ((n + m : ℕ) : ℝ) ^ 2) /
          (48 * ((n + m : ℕ) : ℝ) ^ 2)) := by
  rw [printedAnsariBradleyZStat_def, ansariBradleyMean_of_odd (add_comm m n ▸ h),
    ansariBradleyVar_of_odd h, add_comm m n, mul_comm (m : ℝ) (n : ℝ)]

/-- Null Gaussian benchmark (`n_total = 1800`, `m = 800`, `n = 1000`, common marginal
`gaussianReal 0 4`): `ansariBradleyStat 800 1000` has exact expectation `360400 ≠ 450500 =
ansariBradleyMean 1000 800`, so `printedAnsariBradleyZStat 800 1000` has strictly negative (nonzero)
null expectation, whereas `ansariBradleyZStat 800 1000` has zero null expectation. -/
theorem printedAnsariBradleyZStat_gaussian_null_800_1000 :
    let μ := gaussianReal 0 4; let P := twoRegimeProductLaw 1800 800 μ μ
    IsTwoRegimeSample (fun i (ω : Fin 1800 → ℝ) ↦ ω i) 800 μ μ P ∧
      IsHomogeneousSample (fun i (ω : Fin 1800 → ℝ) ↦ ω i) μ P ∧
      (∫ ω, ansariBradleyStat 800 1000 ω ∂P) = 360400 ∧
      ansariBradleyMean 1000 800 = 450500 ∧
      (∫ ω, ansariBradleyStat 800 1000 ω ∂P) ≠ ansariBradleyMean 1000 800 ∧
      (∫ ω, ansariBradleyZStat 800 1000 ω ∂P) = 0 ∧
      (∫ ω, printedAnsariBradleyZStat 800 1000 ω ∂P) < 0 ∧
      (∫ ω, printedAnsariBradleyZStat 800 1000 ω ∂P) ≠ 0 := by
  intro μ P
  let _ : NullSingletonClass μ := noAtoms_gaussianReal_of_pos (by norm_num)
  have hSample := isTwoRegimeSample_twoRegimeProductLaw (n := 1800) (l := 800) (by omega) μ μ
  have hHom := hSample.isHomogeneousSample_of_eq rfl
  have hMean800 : ansariBradleyMean 800 1000 = 360400 := by
    rw [ansariBradleyMean_of_even (by decide)]; norm_num
  have hMean1000 : ansariBradleyMean 1000 800 = 450500 := by
    rw [ansariBradleyMean_of_even (by decide)]; norm_num
  have hIntW : (∫ ω, ansariBradleyStat 800 1000 ω ∂P) = 360400 :=
    (integral_ansariBradleyStat_of_iIndepFun_noAtoms (m := 800) (n := 1000) (by omega)
      hHom.iIndepFun hHom.hasLaw).trans hMean800
  have hIntZ : (∫ ω, ansariBradleyZStat 800 1000 ω ∂P) = 0 :=
    integral_ansariBradleyZStat_of_iIndepFun_noAtoms (m := 800) (n := 1000) (by omega)
      hHom.iIndepFun hHom.hasLaw
  have hIntbleZ : Integrable (fun ω : Fin 1800 → ℝ ↦ ansariBradleyZStat 800 1000 ω) P := by
    rw [funext (ansariBradleyZStat_eq_div 800 1000)]
    exact ((integrable_ansariBradleyStat 800 1000 aemeasurable_id).sub
      (integrable_const _)).div_const _
  have hVarPos : 0 < ansariBradleyVar 800 1000 :=
    ansariBradleyVar_pos_iff.mpr ⟨by omega, by omega, by omega⟩
  have hIntPrinted : (∫ ω, printedAnsariBradleyZStat 800 1000 ω ∂P) < 0 := by
    rw [funext (printedAnsariBradleyZStat_eq_add_shift 800 1000),
      integral_add hIntbleZ (integrable_const _), hIntZ, zero_add, integral_const,
      probReal_univ, one_smul, hMean800, hMean1000]
    exact div_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.mpr hVarPos)
  exact ⟨hSample, hHom, hIntW, hMean1000, by rw [hIntW, hMean1000]; norm_num,
    hIntZ, hIntPrinted, hIntPrinted.ne⟩

private lemma shift_printedAnsariBradleyZStat_le_neg_two (k : ℕ) :
    (ansariBradleyMean (2 * (k + 1)) (4 * (k + 1)) -
        ansariBradleyMean (4 * (k + 1)) (2 * (k + 1))) /
      √(ansariBradleyVar (2 * (k + 1)) (4 * (k + 1))) ≤ -2 := by
  set m : ℕ := 2 * (k + 1); set n : ℕ := 4 * (k + 1)
  have heven : Even (m + n) := ⟨3 * (k + 1), by dsimp [m, n]; ring⟩
  set r : ℝ := (k : ℝ) + 1
  have hr : 1 ≤ r := by dsimp [r]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hmR : (m : ℝ) = 2 * r := by dsimp [m, r]; push_cast; ring
  have hnR : (n : ℝ) = 4 * r := by dsimp [n, r]; push_cast; ring
  have hmnR : ((m + n : ℕ) : ℝ) = 6 * r := by dsimp [m, n, r]; push_cast; ring
  have hdiff : ansariBradleyMean m n - ansariBradleyMean n m = -r * (3 * r + 1) := by
    rw [ansariBradleyMean_of_even heven, ansariBradleyMean_of_even (add_comm m n ▸ heven),
      Nat.add_comm n m, hmR, hnR, hmnR]; ring
  have hvpos : 0 < ansariBradleyVar m n :=
    ansariBradleyVar_pos_iff.mpr ⟨by dsimp [m]; omega, by dsimp [n]; omega, by dsimp [m, n]; omega⟩
  have hv_le : ansariBradleyVar m n ≤ 2 * r ^ 3 := by
    rw [ansariBradleyVar_of_even heven, hmR, hnR, hmnR, div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg (r - 1)]
  have hsqrt_le : 2 * √(ansariBradleyVar m n) ≤ r * (3 * r + 1) :=
    le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt hvpos.le]; nlinarith [hv_le, sq_nonneg r])
      (by positivity)
  rw [hdiff, div_le_iff₀ (Real.sqrt_pos.mpr hvpos)]; linarith

/-- Proportional unequal-regime null divergence: along `m_k = 2 * (k + 1)` and `n_k = 4 * (k + 1)`
under i.i.d. `gaussianReal 0 4` product laws `P_k`, every `P_k` assigns probability at least `3 / 4`
to `printedAnsariBradleyZStat m_k n_k ≤ 0`, so `printedAnsariBradleyZStat m_k n_k` does not converge
in distribution to `gaussianReal 0 1` as `k → ∞`. -/
theorem not_tendstoInDistribution_printedAnsariBradleyZStat_gaussian :
    let μ := gaussianReal 0 4
    let P : ∀ k : ℕ, Measure (Fin (2 * (k + 1) + 4 * (k + 1)) → ℝ) :=
      fun k ↦ Measure.pi fun _ : Fin (2 * (k + 1) + 4 * (k + 1)) ↦ μ
    (∀ k, IsHomogeneousSample (fun i ω ↦ ω i) μ (P k)) ∧
      (∀ k, 3 / 4 ≤ (P k).real
        {ω | printedAnsariBradleyZStat (2 * (k + 1)) (4 * (k + 1)) ω ≤ 0}) ∧
      ¬ TendstoInDistribution
          (fun k ω ↦ printedAnsariBradleyZStat (2 * (k + 1)) (4 * (k + 1)) ω)
          atTop id P (gaussianReal 0 1) := by
  intro μ P
  let _ : NullSingletonClass μ := noAtoms_gaussianReal_of_pos (by norm_num)
  have hHom : ∀ k, IsHomogeneousSample (fun i ω ↦ ω i) μ (P k) := fun k ↦
    ⟨iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id,
      fun i ↦ (MeasureTheory.measurePreserving_eval (fun _ ↦ μ) i).hasLaw⟩
  have hprob : ∀ k, 3 / 4 ≤ (P k).real
      {ω | printedAnsariBradleyZStat (2 * (k + 1)) (4 * (k + 1)) ω ≤ 0} := fun k ↦ by
    set m : ℕ := 2 * (k + 1); set n : ℕ := 4 * (k + 1)
    let Z : (Fin (m + n) → ℝ) → ℝ := ansariBradleyZStat m n
    have hMemLp : MemLp Z 2 (P k) := by
      have hrw : Z = fun ω ↦ (ansariBradleyStat m n ω - ansariBradleyMean m n) *
          (√(ansariBradleyVar m n))⁻¹ := by
        ext ω; dsimp only [Z]; rw [ansariBradleyZStat_eq_div, div_eq_mul_inv]
      rw [hrw]
      exact ((memLp_ansariBradleyStat m n aemeasurable_id 2).sub (memLp_const _)).mul_const _
    have hMean0 : ∫ ω, Z ω ∂(P k) = 0 :=
      integral_ansariBradleyZStat_of_iIndepFun_noAtoms (by dsimp [m, n]; omega)
        (hHom k).iIndepFun (hHom k).hasLaw
    have hVar1 : Var[Z; P k] = 1 :=
      variance_ansariBradleyZStat_of_iIndepFun_noAtoms (by dsimp [m]; omega)
        (by dsimp [n]; omega) (by dsimp [m, n]; omega) (hHom k).iIndepFun (hHom k).hasLaw
    have hSq1 : ∫ ω, ‖Z ω‖ ^ 2 ∂(P k) = 1 := by
      have hv := variance_eq_sub hMemLp; rw [hVar1, hMean0] at hv
      simp only [Pi.pow_apply, Real.norm_eq_abs, sq_abs] at hv ⊢; linarith
    have hCheb := TauCeti.meas_ge_le_integral_norm_sq_div_sq (μ := P k) (Y := Z)
      (by simpa only [Real.norm_eq_abs, sq_abs] using hMemLp.integrable_sq)
      (by norm_num : (0 : ℝ) < 2)
    rw [hSq1] at hCheb
    have hTail : (P k).real {ω | 2 ≤ ‖Z ω‖} ≤ 1 / 4 := by
      rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hCheb).trans_eq
        (by rw [ENNReal.toReal_ofReal (by positivity)]; norm_num)
    have hCompl : 3 / 4 ≤ (P k).real {ω : Fin (m + n) → ℝ | 2 ≤ ‖Z ω‖}ᶜ := by
      rw [probReal_compl_eq_one_sub
        (measurableSet_le measurable_const (measurable_ansariBradleyZStat m n).norm)]; linarith
    refine hCompl.trans (measureReal_mono fun ω hω ↦ ?_)
    have hnot : ¬ (2 ≤ ‖Z ω‖) := hω
    rw [not_le, Real.norm_eq_abs] at hnot
    rw [Set.mem_ofPred_eq, printedAnsariBradleyZStat_eq_add_shift]
    linarith [(le_abs_self (Z ω)).trans_lt hnot, shift_printedAnsariBradleyZStat_le_neg_two k]
  refine ⟨hHom, hprob, fun hconv ↦ ?_⟩
  have hno : NullSingletonClass ((gaussianReal 0 1).map id) := by
    rw [Measure.map_id]; exact nullSingletonClass_gaussianReal one_ne_zero
  have hcdf := hconv.tendsto_cdf 0
  rw [Measure.map_id, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at hcdf
  simp_rw [show ∀ k, cdf ((P k).map
      (fun ω ↦ printedAnsariBradleyZStat (2 * (k + 1)) (4 * (k + 1)) ω)) 0 =
      (P k).real {ω | printedAnsariBradleyZStat (2 * (k + 1)) (4 * (k + 1)) ω ≤ 0} from fun k ↦
    Measure.cdf_map (P k) _ (measurable_printedAnsariBradleyZStat _ _).aemeasurable 0] at hcdf
  linarith [ge_of_tendsto hcdf (Eventually.of_forall hprob)]

/-- Single-sample divergence (`m = 2 * k - 1 → ∞` with fixed `n = 1`) instantiated on concrete
i.i.d. `gaussianReal 0 4` null product spaces `P_k`: `|ansariBradleyZStat (2 * k - 1) 1 ω| < √3`
for all `k ≥ 1`, and `ansariBradleyZStat (2 * k - 1) 1` fails to converge in distribution to
`gaussianReal 0 1` as `k → ∞`. -/
theorem not_tendstoInDistribution_ansariBradleyZStat_odd_one_gaussian :
    let μ := gaussianReal 0 4
    let P : ∀ k : ℕ, Measure (Fin ((2 * k - 1) + 1) → ℝ) :=
      fun k ↦ Measure.pi fun _ : Fin ((2 * k - 1) + 1) ↦ μ
    (∀ k, IsProbabilityMeasure (P k)) ∧ NullSingletonClass μ ∧
      (∀ k, IsHomogeneousSample (fun i ω ↦ ω i) μ (P k)) ∧
      (∀ k, 1 ≤ k → ∀ ω : Fin ((2 * k - 1) + 1) → ℝ,
        |ansariBradleyZStat (2 * k - 1) 1 ω| < √3) ∧
      ¬ TendstoInDistribution (fun k ω ↦ ansariBradleyZStat (2 * k - 1) 1 ω)
          atTop id P (gaussianReal 0 1) := by
  intro μ P
  exact ⟨fun _ ↦ inferInstance, noAtoms_gaussianReal_of_pos (by norm_num),
    fun _ ↦ ⟨iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id,
      fun i ↦ (MeasureTheory.measurePreserving_eval (fun _ ↦ μ) i).hasLaw⟩,
    fun _ hk ω ↦ abs_ansariBradleyZStat_odd_one_lt_sqrt_three hk ω,
    not_tendstoInDistribution_ansariBradleyZStat_odd_one P fun _ ω ↦ ω⟩

/-- Whenever `0 < ansariBradleyZStat m n z`, the lower-tail normal $p$-value
`ansariBradleyLeftPValue m n z = Φ(W*)` strictly exceeds `1 / 2`. -/
theorem one_half_lt_ansariBradleyLeftPValue_of_pos {m n : ℕ} {z : Fin (m + n) → ℝ}
    (hz : 0 < ansariBradleyZStat m n z) :
    1 / 2 < ansariBradleyLeftPValue m n z := by
  rw [ansariBradleyLeftPValue_def, ← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hz

/-- Whenever `0 < ansariBradleyZStat m n z` and `α ≤ 1 / 2`, the one-sided test
`ansariBradleyLeftPValue m n z ≤ α` does not reject. -/
theorem not_ansariBradleyLeftPValue_le_of_pos {m n : ℕ} {z : Fin (m + n) → ℝ} {α : ℝ}
    (hz : 0 < ansariBradleyZStat m n z) (hα : α ≤ 1 / 2) :
    ¬ ansariBradleyLeftPValue m n z ≤ α :=
  not_le_of_gt (hα.trans_lt (one_half_lt_ansariBradleyLeftPValue_of_pos hz))

private lemma tupleRank_lt_of_lt {N : ℕ} {z : Fin N → ℝ} {i j : Fin N} (h : z i < z j) :
    tupleRank z i < tupleRank z j := by
  by_contra! hle
  have hmono := Tuple.monotone_sort z hle
  simp only [Function.comp_apply, sort_tupleRank_apply] at hmono; linarith

private lemma card_lt_le_val_tupleRank {N : ℕ} (z : Fin N → ℝ) (i : Fin N) :
    #{j : Fin N | z j < z i} ≤ (tupleRank z i).val := by
  have hsub : (Finset.univ.filter fun j : Fin N ↦ z j < z i).image (tupleRank z) ⊆
      Finset.Iio (tupleRank z i) := fun r hr ↦ by
    rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
    exact Finset.mem_Iio.mpr (tupleRank_lt_of_lt (Finset.mem_filter.mp hj).2)
  rw [← Finset.card_image_of_injective _ (tupleRank z).injective, ← Fin.card_Iio (tupleRank z i)]
  exact Finset.card_le_card hsub

private lemma card_gt_le_sub_val_tupleRank {N : ℕ} (z : Fin N → ℝ) (i : Fin N) :
    #{j : Fin N | z i < z j} ≤ N - 1 - (tupleRank z i).val := by
  have hsub : (Finset.univ.filter fun j : Fin N ↦ z i < z j).image (tupleRank z) ⊆
      Finset.Ioi (tupleRank z i) := fun r hr ↦ by
    rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
    exact Finset.mem_Ioi.mpr (tupleRank_lt_of_lt (Finset.mem_filter.mp hj).2)
  rw [← Finset.card_image_of_injective _ (tupleRank z).injective, ← Fin.card_Ioi (tupleRank z i)]
  exact Finset.card_le_card hsub

private lemma measureReal_gaussianReal_Icc_le {v : ℝ≥0} (hv : v ≠ 0) {a : ℝ} (ha : 0 ≤ a) :
    (gaussianReal 0 v).real (Set.Icc (-a) a) ≤ 2 * a / √(2 * Real.pi * (v : ℝ)) := by
  have hpdf_le : ∀ x : ℝ, gaussianPDFReal 0 v x ≤ (√(2 * Real.pi * (v : ℝ)))⁻¹ := fun x ↦ by
    rw [gaussianPDFReal_def]
    exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _)) <|
      Real.exp_le_one_iff.mpr <|
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 hv,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun x _ ↦
      gaussianPDFReal_nonneg 0 v x)]
  refine (setIntegral_mono (integrable_gaussianPDFReal 0 v).integrableOn
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) hpdf_le).trans_eq ?_
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]; ring

private lemma one_sub_cdf_gaussianReal_le_mills {z : ℝ} (hz : 0 < z) :
    1 - cdf (gaussianReal 0 1) z ≤
      (z * √(2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2) / 2) := by
  let c : ℝ := (z * √(2 * Real.pi))⁻¹
  let H : ℝ → ℝ := fun x ↦ cdf (gaussianReal 0 1) x + c * Real.exp (-(x ^ 2) / 2)
  have hderiv : ∀ x : ℝ, HasDerivAt H
      (gaussianPDFReal 0 1 x - (x / z) * gaussianPDFReal 0 1 x) x := fun x ↦ by
    have h1 := TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x
    have h2 : HasDerivAt (fun y : ℝ ↦ -(y ^ 2) / 2) (-x) x := by
      convert (((hasDerivAt_pow 2 x).neg).div_const (2 : ℝ)) using 1; ring
    convert h1.add ((h2.exp).const_mul c) using 1
    rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero, c, mul_inv]; ring
  have hanti : AntitoneOn H (Set.Ici z) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici z)
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hderiv x).hasDerivWithinAt) fun x hx ↦ ?_
    have h1 : 1 ≤ x / z := (one_le_div hz).mpr (interior_subset hx)
    nlinarith [gaussianPDFReal_nonneg 0 1 x]
  have hquad : Tendsto (fun x : ℝ ↦ -(x ^ 2) / 2) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_id)).atBot_div_const (by norm_num)
  have hlim : Tendsto H atTop (𝓝 1) := by
    have h0 : Tendsto (fun x : ℝ ↦ c * Real.exp (-(x ^ 2) / 2)) atTop (𝓝 (c * 0)) :=
      (Real.tendsto_exp_atBot.comp hquad).const_mul c
    simpa only [mul_zero, add_zero] using (tendsto_cdf_atTop (gaussianReal 0 1)).add h0
  have hge : 1 ≤ H z :=
    le_of_tendsto hlim ((eventually_ge_atTop z).mono fun x hx ↦ hanti Set.self_mem_Ici hx hx)
  dsimp only [H, c] at hge; linarith

private lemma one_sub_cdf_gaussianReal_sqrt_21_div_5_lt :
    1 - cdf (gaussianReal 0 1) √(21 / 5) < 1 / 40 := by
  set z : ℝ := √(21 / 5)
  have hz_pos : 0 < z := Real.sqrt_pos.mpr (by norm_num)
  have hz_sq : z ^ 2 = 21 / 5 := Real.sq_sqrt (by norm_num)
  have hmills := one_sub_cdf_gaussianReal_le_mills hz_pos
  rw [hz_sq] at hmills
  have h5 : 5 < z * √(2 * Real.pi) :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) <| by
      rw [mul_pow, hz_sq, Real.sq_sqrt (by positivity)]; linarith [Real.pi_gt_three]
  have hexp8 : 8 < Real.exp (21 / 10) := by
    have he1 := Real.exp_one_gt_d9
    have he01 : (11 / 10 : ℝ) ≤ Real.exp (1 / 10) := by
      linarith [Real.add_one_le_exp (1 / 10 : ℝ)]
    rw [show (21 / 10 : ℝ) = 1 + 1 + 1 / 10 by norm_num, Real.exp_add, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have hprod : 40 < (z * √(2 * Real.pi)) * Real.exp (21 / 10) := by nlinarith
  have hrw : (z * √(2 * Real.pi))⁻¹ * Real.exp (-(21 / 5 : ℝ) / 2) =
      1 / ((z * √(2 * Real.pi)) * Real.exp (21 / 10)) := by
    rw [show -(21 / 5 : ℝ) / 2 = -(21 / 10 : ℝ) by norm_num, Real.exp_neg, ← mul_inv, one_div]
  rw [hrw] at hmills
  exact hmills.trans_lt (one_div_lt_one_div_of_lt (by norm_num) hprod)

/-- Positive-probability scale-increase event on `twoRegimeProductLaw 8 2 (gaussianReal 0 4)
(gaussianReal 0 16)` (`m = 2`, `n = 6`, significance level `α = 1 / 20`): on an explicit open
cylinder event `E` of strictly positive Gaussian probability, `ansariBradleyTwoSidedPValue 2 6 ω ≤
1 / 20` rejects the null hypothesis, whereas `ansariBradleyLeftPValue 2 6 ω > 19 / 20` fails to
reject. -/
theorem ansariBradleyLeftPValue_vs_twoSided_gaussian_8_2 :
    let μT := gaussianReal 0 4
    let μY := gaussianReal 0 16
    let P := twoRegimeProductLaw 8 2 μT μY
    let E : Set (Fin 8 → ℝ) :=
      {ω | |ω 0| < 1 ∧ |ω 1| < 1 ∧ ω 2 < -1 ∧ ω 3 < -1 ∧ ω 4 < -1 ∧
        1 < ω 5 ∧ 1 < ω 6 ∧ 1 < ω 7}
    IsTwoRegimeSample (fun i (ω : Fin 8 → ℝ) ↦ ω i) 2 μT μY P ∧ 0 < P.real E ∧
      (∀ ω ∈ E, ansariBradleyZStat 2 6 ω = √(21 / 5)) ∧
      (∀ ω ∈ E, ansariBradleyTwoSidedPValue 2 6 ω ≤ 1 / 20) ∧
      (∀ ω ∈ E, 19 / 20 < ansariBradleyLeftPValue 2 6 ω) ∧
      (∀ ω ∈ E, ¬ ansariBradleyLeftPValue 2 6 ω ≤ 1 / 20) := by
  intro μT μY P E
  have hSample : IsTwoRegimeSample (fun i (ω : Fin 8 → ℝ) ↦ ω i) 2 μT μY P :=
    isTwoRegimeSample_twoRegimeProductLaw (by omega) μT μY
  let S : Fin 8 → Set ℝ := fun i ↦
    if i.val < 2 then Set.Ioo (-1) 1 else if i.val < 5 then Set.Iio (-1) else Set.Ioi 1
  have hE_eq : E = Set.pi Set.univ S := by
    ext ω; simp only [E, S, Set.mem_ofPred_eq, Set.mem_univ_pi, Fin.forall_fin_succ, abs_lt]
    norm_num
  have hS_pos : ∀ i : Fin 8, 0 < twoRegimeRegimeLaw 2 μT μY i (S i) := fun i ↦ by
    rcases lt_or_ge i.val 2 with hi2 | hi2
    · rw [twoRegimeRegimeLaw_of_lt μT μY hi2]; dsimp only [S]; rw [ite_eq_left hi2]
      have hp := TauCeti.Probability.gaussianReal_preimage_Ioo_pos 0 (v := 4) (by norm_num)
        (l := ((-1 : ℝ) : EReal)) (r := ((1 : ℝ) : EReal)) (EReal.coe_lt_coe_iff.mpr (by norm_num))
      rwa [EReal.preimage_coe_Ioo] at hp
    · rw [twoRegimeRegimeLaw_of_le μT μY hi2]; dsimp only [S]; rw [ite_eq_right (not_lt.mpr hi2)]
      split_ifs with hi5
      · have hp := TauCeti.Probability.gaussianReal_preimage_Ioo_pos 0 (v := 16) (by norm_num)
          (l := ((-2 : ℝ) : EReal)) (r := ((-1 : ℝ) : EReal))
          (EReal.coe_lt_coe_iff.mpr (by norm_num))
        rw [EReal.preimage_coe_Ioo] at hp; exact hp.trans_le (measure_mono fun _ hx ↦ hx.2)
      · have hp := TauCeti.Probability.gaussianReal_preimage_Ioo_pos 0 (v := 16) (by norm_num)
          (l := ((1 : ℝ) : EReal)) (r := ((2 : ℝ) : EReal))
          (EReal.coe_lt_coe_iff.mpr (by norm_num))
        rw [EReal.preimage_coe_Ioo] at hp; exact hp.trans_le (measure_mono fun _ hx ↦ hx.1)
  have hP_pos : 0 < P.real E := by
    dsimp only [P]; rw [hE_eq, measureReal_def, twoRegimeProductLaw_def, Measure.pi_pi]
    exact ENNReal.toReal_pos (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hS_pos i).ne')
      (ENNReal.prod_lt_top fun i _ ↦ measure_lt_top _ _).ne
  have hZ : ∀ ω ∈ E, ansariBradleyZStat 2 6 ω = √(21 / 5) := fun ω hω ↦ by
    rcases hω with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    have h0' := abs_lt.mp h0; have h1' := abs_lt.mp h1
    have hscore : ∀ i : Fin 2,
        ansariBradleyScore 8 (tupleRank ω (Fin.castAdd 6 i)) = 4 := fun i ↦ by
      have hwi : -1 < ω (Fin.castAdd 6 i) ∧ ω (Fin.castAdd 6 i) < 1 := by
        fin_cases i
        · exact h0'
        · exact h1'
      have hge3 : 3 ≤ (tupleRank ω (Fin.castAdd 6 i)).val :=
        le_trans (le_trans (by decide : 3 ≤ #({2, 3, 4} : Finset (Fin 8)))
          (Finset.card_le_card fun j hj ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ j,
              by rcases hj with rfl | rfl | rfl <;> linarith⟩))
          (card_lt_le_val_tupleRank ω (Fin.castAdd 6 i))
      have hgt3 : 3 ≤ #{j : Fin 8 | ω (Fin.castAdd 6 i) < ω j} :=
        le_trans (by decide : 3 ≤ #({5, 6, 7} : Finset (Fin 8)))
          (Finset.card_le_card fun j hj ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ j,
              by rcases hj with rfl | rfl | rfl <;> linarith⟩)
      have hbd := card_gt_le_sub_val_tupleRank ω (Fin.castAdd 6 i)
      rw [ansariBradleyScore_def]; omega
    have hstat : ansariBradleyStat 2 6 ω = 8 := by
      rw [ansariBradleyStat_eq_sum, Fin.sum_univ_two, hscore 0, hscore 1]; norm_num
    have hmean : ansariBradleyMean 2 6 = 5 := by
      rw [ansariBradleyMean_of_even (by decide)]; norm_num
    have hvar : ansariBradleyVar 2 6 = 15 / 7 := by
      rw [ansariBradleyVar_of_even (by decide)]; norm_num
    rw [ansariBradleyZStat_eq_div, hstat, hmean, hvar,
      div_eq_iff (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 15 / 7)).ne',
      ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 21 / 5),
      show (21 / 5 : ℝ) * (15 / 7) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have htail := one_sub_cdf_gaussianReal_sqrt_21_div_5_lt
  refine ⟨hSample, hP_pos, hZ,
    fun ω hω ↦ by
      rw [ansariBradleyTwoSidedPValue_def, hZ ω hω, abs_of_nonneg (Real.sqrt_nonneg _)]; linarith,
    fun ω hω ↦ by rw [ansariBradleyLeftPValue_def, hZ ω hω]; linarith,
    fun ω hω ↦ by rw [ansariBradleyLeftPValue_def, hZ ω hω]; linarith⟩

private lemma measureReal_forall_postBreak_eight {μT μY : Measure ℝ}
    [IsProbabilityMeasure μT] [IsProbabilityMeasure μY]
    {s : Set ℝ} (hs : μY s = ENNReal.ofReal (1 / 2)) :
    (twoRegimeProductLaw 8 2 μT μY).real {ω : Fin 8 → ℝ | ∀ j : Fin 6, ω (Fin.natAdd 2 j) ∈ s} =
      1 / 64 := by
  let S : Fin 8 → Set ℝ := fun i ↦ if i.val < 2 then Set.univ else s
  have heq : {ω : Fin 8 → ℝ | ∀ j : Fin 6, ω (Fin.natAdd 2 j) ∈ s} = Set.pi Set.univ S := by
    ext ω; simp only [S, Set.mem_ofPred_eq, Set.mem_univ_pi, Fin.forall_fin_succ]; norm_num
  rw [heq, measureReal_def, twoRegimeProductLaw_def, Measure.pi_pi]
  change (∏ i : Fin (2 + 6), twoRegimeRegimeLaw 2 μT μY i (S i)).toReal = 1 / 64
  rw [Fin.prod_univ_add]
  have h1 : ∀ i : Fin 2, twoRegimeRegimeLaw 2 μT μY (Fin.castAdd 6 i) (S (Fin.castAdd 6 i)) = 1 :=
    fun i ↦ by
      have hi : (Fin.castAdd 6 i).val < 2 := i.isLt
      rw [twoRegimeRegimeLaw_of_lt _ _ hi]; dsimp only [S]; rw [ite_eq_left hi, measure_univ]
  have h2 : ∀ j : Fin 6, twoRegimeRegimeLaw 2 μT μY (Fin.natAdd 2 j) (S (Fin.natAdd 2 j)) =
      ENNReal.ofReal (1 / 2) := fun j ↦ by
    have hj : 2 ≤ (Fin.natAdd 2 j).val := by simp
    rw [twoRegimeRegimeLaw_of_le _ _ hj]; dsimp only [S]; rw [ite_eq_right (not_lt.mpr hj), hs]
  simp only [h1, h2, Finset.prod_const_one, one_mul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [ENNReal.toReal_ofReal (by positivity)]; norm_num

/-- Uniform power failure of the one-sided test `ansariBradleyLeftPValue 2 6 ω ≤ 1 / 20` under
arbitrarily large post-break scale increases: for every post-break variance `v : ℝ≥0` with
`6400 ≤ v` on `P_v := twoRegimeProductLaw 8 2 (gaussianReal 0 1) (gaussianReal 0 v)`, the rejection
probability `P_v.real {ω | ansariBradleyLeftPValue 2 6 ω ≤ 1 / 20}` is strictly below `1 / 2`. -/
theorem measureReal_ansariBradleyLeftPValue_le_lt_one_half_of_large_scale
    {v : ℝ≥0} (hv : 6400 ≤ v) :
    let P := twoRegimeProductLaw 8 2 (gaussianReal 0 1) (gaussianReal 0 v)
    IsTwoRegimeSample (fun i (ω : Fin 8 → ℝ) ↦ ω i) 2 (gaussianReal 0 1) (gaussianReal 0 v) P ∧
      P.real {ω | ansariBradleyLeftPValue 2 6 ω ≤ 1 / 20} < 1 / 2 := by
  intro P
  have hv_ne : v ≠ 0 := by intro h0; subst h0; norm_num at hv
  have hSample : IsTwoRegimeSample (fun i (ω : Fin 8 → ℝ) ↦ ω i) 2
      (gaussianReal 0 1) (gaussianReal 0 v) P :=
    isTwoRegimeSample_twoRegimeProductLaw (by omega) (gaussianReal 0 1) (gaussianReal 0 v)
  let M : ℝ := √(21 / 5)
  have hM_pos : 0 < M := Real.sqrt_pos.mpr (by norm_num)
  let B0 : Set (Fin 8 → ℝ) := {ω | M ≤ |ω 0|}
  let B1 : Set (Fin 8 → ℝ) := {ω | M ≤ |ω 1|}
  let Bmid : Fin 6 → Set (Fin 8 → ℝ) := fun j ↦ {ω | |ω (Fin.natAdd 2 j)| ≤ M}
  let Bpos : Set (Fin 8 → ℝ) := {ω | ∀ j : Fin 6, ω (Fin.natAdd 2 j) ∈ Set.Ici (0 : ℝ)}
  let Bneg : Set (Fin 8 → ℝ) := {ω | ∀ j : Fin 6, ω (Fin.natAdd 2 j) ∈ Set.Iic (0 : ℝ)}
  have hsub : {ω : Fin 8 → ℝ | ansariBradleyLeftPValue 2 6 ω ≤ 1 / 20} ⊆
      B0 ∪ B1 ∪ (⋃ j : Fin 6, Bmid j) ∪ Bpos ∪ Bneg := fun ω hω ↦ by
    by_contra hgood
    simp only [Set.mem_union, Set.mem_iUnion, B0, B1, Bmid, Bpos, Bneg, Set.mem_ofPred_eq,
      Set.mem_Ici, Set.mem_Iic, not_or, not_exists, not_le, not_forall] at hgood
    rcases hgood with ⟨⟨⟨⟨h0, h1⟩, hmid⟩, ⟨j₁, hj₁⟩⟩, ⟨j₂, hj₂⟩⟩
    have h0' := abs_lt.mp h0; have h1' := abs_lt.mp h1
    let negSet : Finset (Fin 6) := Finset.univ.filter fun j : Fin 6 ↦ ω (Fin.natAdd 2 j) < -M
    let posSet : Finset (Fin 6) := Finset.univ.filter fun j : Fin 6 ↦ M < ω (Fin.natAdd 2 j)
    have hpart : ∀ j : Fin 6, ω (Fin.natAdd 2 j) < -M ∨ M < ω (Fin.natAdd 2 j) :=
      fun j ↦ (lt_abs.mp (hmid j)).symm.imp lt_neg.mp id
    have hpos_eq : posSet = Finset.univ.filter (fun j : Fin 6 ↦ ¬ ω (Fin.natAdd 2 j) < -M) := by
      ext j; simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h hlt ↦ by linarith, fun h ↦ (hpart j).resolve_left h⟩
    have hcard_sum : #negSet + #posSet = 6 := by
      rw [hpos_eq]; exact Finset.card_filter_add_card_filter_not _
    have hk_ge1 : 1 ≤ #negSet := Finset.card_pos.mpr ⟨j₁, Finset.mem_filter.mpr
      ⟨Finset.mem_univ j₁, (hpart j₁).resolve_right fun hgt ↦ by linarith⟩⟩
    have hpos_ge1 : 1 ≤ #posSet := Finset.card_pos.mpr ⟨j₂, Finset.mem_filter.mpr
      ⟨Finset.mem_univ j₂, (hpart j₂).resolve_left fun hlt ↦ by linarith⟩⟩
    have hr_bounds : ∀ i : Fin 2,
        #negSet ≤ (tupleRank ω (Fin.castAdd 6 i)).val ∧
          (tupleRank ω (Fin.castAdd 6 i)).val ≤ #negSet + 1 := fun i ↦ by
      have hwi : -M < ω (Fin.castAdd 6 i) ∧ ω (Fin.castAdd 6 i) < M := by
        fin_cases i
        · exact h0'
        · exact h1'
      have hlo : #negSet ≤ (tupleRank ω (Fin.castAdd 6 i)).val := by
        rw [← Finset.card_image_of_injective negSet (Fin.natAdd_injective 6 2)]
        exact (Finset.card_le_card fun x hx ↦ by
          rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.trans hwi.1⟩
        ).trans (card_lt_le_val_tupleRank ω (Fin.castAdd 6 i))
      have hhi : #posSet ≤ 7 - (tupleRank ω (Fin.castAdd 6 i)).val := by
        rw [← Finset.card_image_of_injective posSet (Fin.natAdd_injective 6 2)]
        exact (Finset.card_le_card fun x hx ↦ by
          rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwi.2.trans (Finset.mem_filter.mp hj).2⟩
        ).trans (card_gt_le_sub_val_tupleRank ω (Fin.castAdd 6 i))
      omega
    set r0 := (tupleRank ω (Fin.castAdd 6 0)).val
    set r1 := (tupleRank ω (Fin.castAdd 6 1)).val
    have hr_ne : r0 ≠ r1 := fun heq ↦ by
      have hinj := (tupleRank ω).injective (Fin.ext heq); simp at hinj
    obtain ⟨hr0_lo, hr0_hi⟩ := hr_bounds 0; obtain ⟨hr1_lo, hr1_hi⟩ := hr_bounds 1
    have hsum_ge5 : 5 ≤ ansariBradleyScore 8 (tupleRank ω (Fin.castAdd 6 0)) +
        ansariBradleyScore 8 (tupleRank ω (Fin.castAdd 6 1)) := by
      rw [ansariBradleyScore_def, ansariBradleyScore_def]
      change 5 ≤ min (r0 + 1) (8 - r0) + min (r1 + 1) (8 - r1); omega
    have hstat_ge5 : 5 ≤ ansariBradleyStat 2 6 ω := by
      rw [ansariBradleyStat_eq_sum, Fin.sum_univ_two]; exact_mod_cast hsum_ge5
    have hmean5 : ansariBradleyMean 2 6 = 5 := by
      rw [ansariBradleyMean_of_even (by decide)]; norm_num
    have hz_nonneg : 0 ≤ ansariBradleyZStat 2 6 ω := by
      rw [ansariBradleyZStat_eq_div, hmean5]; exact div_nonneg (by linarith) (Real.sqrt_nonneg _)
    have hp_ge_half : 1 / 2 ≤ ansariBradleyLeftPValue 2 6 ω := by
      rw [ansariBradleyLeftPValue_def, ← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
      exact monotone_cdf (gaussianReal 0 1) hz_nonneg
    linarith [Set.mem_ofPred_eq.mp hω]
  have hB_pre : ∀ i : Fin 2, P.real {ω : Fin 8 → ℝ | M ≤ |ω (Fin.castAdd 6 i)|} < 1 / 20 :=
    fun i ↦ by
      have hLaw := hSample.hasLaw_of_lt (Fin.castAdd 6 i) i.isLt
      change P.real ((fun ω : Fin 8 → ℝ ↦ ω (Fin.castAdd 6 i)) ⁻¹' {x : ℝ | M ≤ |x|}) < 1 / 20
      rw [← map_measureReal_apply_of_aemeasurable hLaw.aemeasurable
        (measurableSet_le measurable_const continuous_abs.measurable), hLaw.map_eq,
        show ({x : ℝ | M ≤ |x|} : Set ℝ) = Set.Iic (-M) ∪ Set.Ici M by
          ext x; simp [le_abs, le_neg, or_comm]]
      let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
      refine (measureReal_union_le _ _).trans_lt ?_
      rw [← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_zero_one_neg M,
        measureReal_congr Ioi_ae_eq_Ici.symm, Measure.measureReal_Ioi_eq_one_sub_cdf]
      linarith [one_sub_cdf_gaussianReal_sqrt_21_div_5_lt]
  have hBmid : ∀ j : Fin 6, P.real (Bmid j) < 3 / 80 := fun j ↦ by
    have hLaw := hSample.hasLaw_of_le (Fin.natAdd 2 j) (by simp)
    have hpre : Bmid j = (fun ω : Fin 8 → ℝ ↦ ω (Fin.natAdd 2 j)) ⁻¹' Set.Icc (-M) M := by
      ext ω; simp [Bmid, abs_le]
    rw [hpre, ← map_measureReal_apply_of_aemeasurable hLaw.aemeasurable measurableSet_Icc,
      hLaw.map_eq]
    have hM3 : M ≤ 3 := by dsimp only [M]; rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hsub3 : Set.Icc (-M) M ⊆ Set.Icc (-3 : ℝ) 3 :=
      fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hvR : (6400 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
    have hden : 160 < √(2 * Real.pi * (v : ℝ)) :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity) <| by
        rw [Real.sq_sqrt (by positivity)]; nlinarith [Real.pi_gt_three]
    exact ((measureReal_mono hsub3).trans
      (measureReal_gaussianReal_Icc_le hv_ne (by norm_num))).trans_lt
        ((div_lt_iff₀ (by positivity)).mpr (by linarith))
  let _ : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv_ne
  have hBpos : P.real Bpos = 1 / 64 := measureReal_forall_postBreak_eight <| by
    rw [← MeasureTheory.ofReal_measureReal, measureReal_congr Ioi_ae_eq_Ici.symm,
      Measure.measureReal_Ioi_eq_one_sub_cdf,
      TauCeti.Probability.cdf_gaussianReal_self 0 hv_ne]; norm_num
  have hBneg : P.real Bneg = 1 / 64 := measureReal_forall_postBreak_eight <| by
    rw [← MeasureTheory.ofReal_measureReal, ← cdf_eq_real,
      TauCeti.Probability.cdf_gaussianReal_self 0 hv_ne]
  have hBmid_sum : P.real (⋃ j : Fin 6, Bmid j) < 9 / 40 :=
    (measureReal_iUnion_fintype_le Bmid).trans_lt <|
      (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hBmid j).trans_eq (by norm_num)
  refine ⟨hSample, (measureReal_mono hsub).trans_lt ?_⟩
  have hB0 : P.real B0 < 1 / 20 := hB_pre 0; have hB1 : P.real B1 < 1 / 20 := hB_pre 1
  linarith [measureReal_union_le (B0 ∪ B1 ∪ (⋃ j : Fin 6, Bmid j) ∪ Bpos) Bneg (μ := P),
    measureReal_union_le (B0 ∪ B1 ∪ (⋃ j : Fin 6, Bmid j)) Bpos (μ := P),
    measureReal_union_le (B0 ∪ B1) (⋃ j : Fin 6, Bmid j) (μ := P),
    measureReal_union_le B0 B1 (μ := P)]

end PrintedAnsariBradley

/-! ### 3. Post-break second-moment expectation and heavy-tailed non-integrability -/

section PrintedCumSqExpectation

/-- Gaussian two-regime benchmark (`n = 1800`, `l = 800`, `gaussianReal 0 4` and
`gaussianReal 0 16`): for `j ≤ 800`, `𝔼[cumSqStat ω j] = 4 * j`, whereas for every `800 < j ≤ 1800`,
`𝔼[cumSqStat ω j] = 800 * 4 + (j - 800) * 16` and strictly differs from `j * 16`. -/
theorem integral_cumSqStat_gaussian_1800_800_ne_printed :
    let μT := gaussianReal 0 4; let μY := gaussianReal 0 16
    let P := twoRegimeProductLaw 1800 800 μT μY
    IsTwoRegimeSample (fun i (ω : Fin 1800 → ℝ) ↦ ω i) 800 μT μY P ∧
      (∀ j ≤ 800, (∫ ω, cumSqStat ω j ∂P) = (j : ℝ) * 4) ∧
      (∀ j, 800 < j → j ≤ 1800 →
        (∫ ω, cumSqStat ω j ∂P) = 800 * 4 + ((j - 800 : ℕ) : ℝ) * 16 ∧
          (∫ ω, cumSqStat ω j ∂P) ≠ (j : ℝ) * 16) := by
  intro μT μY P
  have hSample := isTwoRegimeSample_twoRegimeProductLaw (n := 1800) (l := 800) (by omega) μT μY
  have hT_sq : Integrable (fun u : ℝ ↦ u ^ 2) μT :=
    (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).integrable_sq
  have hY_sq : Integrable (fun u : ℝ ↦ u ^ 2) μY :=
    (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).integrable_sq
  have hmT : (∫ u, u ^ 2 ∂μT) = 4 := by
    dsimp [μT]; rw [TauCeti.Probability.integral_sq_gaussianReal]; norm_num
  have hmY : (∫ u, u ^ 2 ∂μY) = 16 := by
    dsimp [μY]; rw [TauCeti.Probability.integral_sq_gaussianReal]; norm_num
  refine ⟨hSample, fun j hj ↦ by rw [hSample.integral_cumSqStat_of_le_break hT_sq hj, hmT],
    fun j hj800 hj1800 ↦ ?_⟩
  have heq : (∫ ω, cumSqStat ω j ∂P) = 800 * 4 + ((j - 800 : ℕ) : ℝ) * 16 := by
    rw [hSample.integral_cumSqStat_of_break_le hT_sq hY_sq hj800.le hj1800, hmT, hmY,
      Nat.cast_sub hj800.le]; norm_num
  exact ⟨heq, by rw [heq, Nat.cast_sub hj800.le]; push_cast; linarith⟩

/-- Heavy-tailed Lévy $\alpha$-stable benchmark (`n = 1800`, `l = 800`, `stableMeasure 1.9 0 2 0`
and `stableMeasure 1.9 0 4 0`): `cumAbsDevMedian ω j` is integrable at every `j : ℕ`, whereas
`cumSqStat ω j` is not integrable for any `1 ≤ j ≤ 1800`. -/
theorem not_integrable_cumSqStat_stable_1800_800 :
    let μT := TauCeti.Probability.stableMeasure 1.9 0 2 0
    let μY := TauCeti.Probability.stableMeasure 1.9 0 4 0
    let P := twoRegimeProductLaw 1800 800 μT μY
    IsTwoRegimeSample (fun i (ω : Fin 1800 → ℝ) ↦ ω i) 800 μT μY P ∧
      NullSingletonClass μT ∧ NullSingletonClass μY ∧
      (∀ j : ℕ, Integrable (fun ω ↦ cumAbsDevMedian ω j) P) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 1800 → ¬ Integrable (fun ω ↦ cumSqStat ω j) P) := by
  intro μT μY P
  have hα0 : (1.9 : ℝ) ∈ Set.Ioc 0 2 := by norm_num
  have hβ : |(0 : ℝ)| ≤ 1 := by norm_num
  let _ : IsProbabilityMeasure μT :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure hα0 hβ 2 0
  let _ : IsProbabilityMeasure μY :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure hα0 hβ 4 0
  have hSample := isTwoRegimeSample_twoRegimeProductLaw (n := 1800) (l := 800) (by omega) μT μY
  obtain ⟨hintV, hnotC⟩ :=
    hSample.integrable_cumAbsDevMedian_and_not_integrable_cumSqStat_stableMeasure
      (by omega) (by norm_num) hβ (by norm_num) (by norm_num) hβ
  exact ⟨hSample, noAtoms_stableMeasure_of_pos hα0 hβ (by norm_num),
    noAtoms_stableMeasure_of_pos hα0 hβ (by norm_num), hintV, fun j hj1 _ ↦ hnotC j hj1⟩

end PrintedCumSqExpectation

/-! ### 4. Subtracted vs summed two-segment ordinary least-squares criterion -/

section PrintedGswDiffRSS

/-- Printed two-segment least-squares criterion `prefixLineMinRSS c k - suffixLineMinRSS c k` with
a minus sign between the minimized prefix and suffix residual sums of squares. -/
def printedGswDiffRSS {n : ℕ} (c : Fin n → ℝ) (k : ℕ) : ℝ :=
  prefixLineMinRSS c k - suffixLineMinRSS c k

/-- Definitional expansion of `Papers.arxiv_1605_08667.printedGswDiffRSS`. -/
lemma printedGswDiffRSS_def {n : ℕ} (c : Fin n → ℝ) (k : ℕ) :
    printedGswDiffRSS c k = prefixLineMinRSS c k - suffixLineMinRSS c k := rfl

/-- `printedGswDiffRSS c` is globally monotone in the cut index `k : ℕ` for every trajectory `c`. -/
theorem printedGswDiffRSS_mono {n : ℕ} (c : Fin n → ℝ) : Monotone (printedGswDiffRSS c) :=
  fun _ _ hk ↦ sub_le_sub (prefixLineMinRSS_mono c hk) (suffixLineMinRSS_anti c hk)

/-- For every trajectory `c : Fin n → ℝ` and every `1 ≤ k`, `printedGswDiffRSS c 1 ≤
printedGswDiffRSS c k`, so `k = 1` always minimizes `printedGswDiffRSS c` over `1 ≤ k ≤ n`. -/
theorem printedGswDiffRSS_one_le {n : ℕ} (c : Fin n → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    printedGswDiffRSS c 1 ≤ printedGswDiffRSS c k :=
  printedGswDiffRSS_mono c hk

/-- For `k ≤ 2`, `printedGswDiffRSS c k = -suffixLineMinRSS c k ≤ 0`. -/
theorem printedGswDiffRSS_of_le_two_nonpos {n : ℕ} (c : Fin n → ℝ) {k : ℕ} (hk : k ≤ 2) :
    printedGswDiffRSS c k ≤ 0 := by
  rw [printedGswDiffRSS_def, prefixLineMinRSS_of_le_two c hk, zero_sub]
  exact neg_nonpos.mpr (suffixLineMinRSS_nonneg c k)

/-- Noiseless Gaussian expectation trajectory (`n = 1800`, `l = 800`, variances `4` and `16`):
`expectedCumSqVec 1800 800 4 16` equals the coordinatewise expectation of `cumSqVec` under
`twoRegimeProductLaw 1800 800 (gaussianReal 0 4) (gaussianReal 0 16)`, `printedGswDiffRSS c 1` is
strictly smaller than `printedGswDiffRSS c 800` (and `printedGswDiffRSS c 799`), whereas the summed
objective `gswTotalRSS c k` vanishes if and only if `k = 799` or `k = 800`. -/
theorem printedGswDiffRSS_expectedCumSqVec_1800_800 :
    let c := expectedCumSqVec 1800 800 4 16
    let P := twoRegimeProductLaw 1800 800 (gaussianReal 0 4) (gaussianReal 0 16)
    (∀ j : Fin 1800, (∫ ω, cumSqVec ω j ∂P) = c j) ∧
      printedGswDiffRSS c 1 < printedGswDiffRSS c 800 ∧
      printedGswDiffRSS c 1 < printedGswDiffRSS c 799 ∧
      (∀ k : ℕ, gswTotalRSS c k = 0 ↔ k = 799 ∨ k = 800) := by
  intro c P
  have hSample := isTwoRegimeSample_twoRegimeProductLaw (n := 1800) (l := 800)
    (by omega) (gaussianReal 0 4) (gaussianReal 0 16)
  have hT_sq : Integrable (fun u : ℝ ↦ u ^ 2) (gaussianReal 0 4) :=
    (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).integrable_sq
  have hY_sq : Integrable (fun u : ℝ ↦ u ^ 2) (gaussianReal 0 16) :=
    (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).integrable_sq
  have hvec : ∀ j : Fin 1800, (∫ ω, cumSqVec ω j ∂P) = c j := fun j ↦ by
    dsimp only [c]
    rw [hSample.integral_cumSqVec_eq_expectedCumSqVec hT_sq hY_sq j,
      TauCeti.Probability.integral_sq_gaussianReal,
      TauCeti.Probability.integral_sq_gaussianReal]
    norm_num
  have hpos1 : 0 < gswTotalRSS c 1 :=
    gswTotalRSS_expectedCumSqVec_pos_of_ne (n := 1800) (l := 800) (k := 1)
      (by omega) (by omega) (by norm_num) (by omega) (by omega)
  have hdiff1_neg : printedGswDiffRSS c 1 < 0 := by
    rw [gswTotalRSS_def, prefixLineMinRSS_of_le_two c (by omega), zero_add] at hpos1
    rw [printedGswDiffRSS_def, prefixLineMinRSS_of_le_two c (by omega), zero_sub]; linarith
  have hdiff800 : printedGswDiffRSS c 800 = 0 := by
    obtain ⟨hp, hs⟩ := (gswTotalRSS_eq_zero_iff c 800).mp
      (gswTotalRSS_expectedCumSqVec_self 1800 800 4 16)
    rw [printedGswDiffRSS_def, hp, hs, sub_zero]
  have hdiff799 : printedGswDiffRSS c 799 = 0 := by
    obtain ⟨hp, hs⟩ := (gswTotalRSS_eq_zero_iff c 799).mp
      (gswTotalRSS_expectedCumSqVec_pred 1800 800 4 16)
    rw [printedGswDiffRSS_def, hp, hs, sub_zero]
  exact ⟨hvec, by linarith, by linarith, fun k ↦
    gswTotalRSS_expectedCumSqVec_eq_zero_iff (n := 1800) (l := 800) (k := k)
      (by omega) (by omega) (by norm_num)⟩

end PrintedGswDiffRSS

/-! ### 5. Printed upper endpoint `1 - q_{α/2}` vs upper quantile `q_{1 - α/2}` -/

section PrintedGswQuantileStat

/-- Printed post-break squared-observation band count replacing `sqUpperQuantile μ α` with the
complemented lower quantile `1 - sqLowerQuantile μ α`. -/
def printedGswQuantileStat {n : ℕ} (l : ℕ) (hl : l ≤ n) (μ : Measure ℝ) (α : ℝ)
    (x : Fin n → ℝ) : ℕ :=
  quantileBandCount (sqLowerQuantile μ α) (1 - sqLowerQuantile μ α) (postBreakSample l hl x)

/-- Definitional expansion of `Papers.arxiv_1605_08667.printedGswQuantileStat`. -/
lemma printedGswQuantileStat_def {n : ℕ} (l : ℕ) (hl : l ≤ n) (μ : Measure ℝ) (α : ℝ)
    (x : Fin n → ℝ) :
    printedGswQuantileStat l hl μ α x =
      quantileBandCount (sqLowerQuantile μ α) (1 - sqLowerQuantile μ α)
        (postBreakSample l hl x) := rfl

/-- Upper bound `printedGswQuantileStat l hl μ α x ≤ n - l`. -/
theorem printedGswQuantileStat_le {n : ℕ} (l : ℕ) (hl : l ≤ n) (μ : Measure ℝ) (α : ℝ)
    (x : Fin n → ℝ) : printedGswQuantileStat l hl μ α x ≤ n - l :=
  quantileBandCount_le _ _ _

/-- Borel measurability of `printedGswQuantileStat l hl μ α`. -/
@[fun_prop] theorem measurable_printedGswQuantileStat {n : ℕ} (l : ℕ) (hl : l ≤ n) (μ : Measure ℝ)
    (α : ℝ) : Measurable (printedGswQuantileStat l hl μ α : (Fin n → ℝ) → ℕ) :=
  (measurable_quantileBandCount _ _).comp (measurable_postBreakSample l hl)

private lemma sqLaw_measureReal_printedBand_gaussianReal_zero_four_lt :
    (sqLaw (gaussianReal 0 4)).real
      (Set.Icc (sqLowerQuantile (gaussianReal 0 4) (1 / 20))
        (1 - sqLowerQuantile (gaussianReal 0 4) (1 / 20))) < 1 / 2 := by
  set μ := gaussianReal 0 4
  let _ : NullSingletonClass μ := noAtoms_gaussianReal_of_pos (by norm_num)
  have hq_nonneg : 0 ≤ sqLowerQuantile μ (1 / 20) := sqLowerQuantile_nonneg μ (by norm_num)
  rw [sqLaw_def, map_measureReal_apply (continuous_pow 2).measurable measurableSet_Icc]
  have hsub : (fun x : ℝ ↦ x ^ 2) ⁻¹'
      Set.Icc (sqLowerQuantile μ (1 / 20)) (1 - sqLowerQuantile μ (1 / 20)) ⊆
      Set.Icc (-1 : ℝ) 1 := fun x hx ↦
    abs_le.mp (abs_le_one_iff_mul_self_le_one.mpr (by simpa [sq] using hx.2.trans (by linarith)))
  have hden : 4 < √(2 * Real.pi * (4 : ℝ≥0)) :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) <| by
      rw [Real.sq_sqrt (by positivity)]; push_cast; linarith [Real.pi_gt_three]
  exact ((measureReal_mono hsub).trans
    (measureReal_gaussianReal_Icc_le (v := 4) (by norm_num) (by norm_num))).trans_lt
      ((div_lt_iff₀ (by positivity)).mpr (by linarith))

/-- Single-observation coverage comparison on the Gaussian null benchmark (`n = 1800`, `l = 800`,
`gaussianReal 0 4`, significance level `α = 1 / 20`): for every coordinate `i : Fin 1800`, the
printed band `[q_{α/2}, 1 - q_{α/2}]` has coverage strictly below `1 / 2` (hence `≠ 1 - 1 / 20`),
whereas `[q_{α/2}, q_{1 - α/2}]` has exact coverage `1 - 1 / 20`. -/
theorem measureReal_printedGswBand_gaussian_1800_800_lt_one_half (i : Fin 1800) :
    let μ := gaussianReal 0 4; let P := twoRegimeProductLaw 1800 800 μ μ
    P.real {ω | sqLowerQuantile μ (1 / 20) ≤ (ω i) ^ 2 ∧
        (ω i) ^ 2 ≤ 1 - sqLowerQuantile μ (1 / 20)} < 1 / 2 ∧
      P.real {ω | sqLowerQuantile μ (1 / 20) ≤ (ω i) ^ 2 ∧
        (ω i) ^ 2 ≤ 1 - sqLowerQuantile μ (1 / 20)} ≠ 1 - 1 / 20 ∧
      P.real {ω | sqLowerQuantile μ (1 / 20) ≤ (ω i) ^ 2 ∧
        (ω i) ^ 2 ≤ sqUpperQuantile μ (1 / 20)} = 1 - 1 / 20 := by
  intro μ P
  let _ : NullSingletonClass μ := noAtoms_gaussianReal_of_pos (by norm_num)
  have hHom := (isTwoRegimeSample_twoRegimeProductLaw (n := 1800) (l := 800)
    (by omega) μ μ).isHomogeneousSample_of_eq rfl
  have hsq := hasLaw_sq (hHom.hasLaw i)
  have hlt : P.real {ω | sqLowerQuantile μ (1 / 20) ≤ (ω i) ^ 2 ∧
      (ω i) ^ 2 ≤ 1 - sqLowerQuantile μ (1 / 20)} < 1 / 2 := by
    change P.real ((fun ω : Fin 1800 → ℝ ↦ (ω i) ^ 2) ⁻¹'
      Set.Icc (sqLowerQuantile μ (1 / 20)) (1 - sqLowerQuantile μ (1 / 20))) < 1 / 2
    rw [← map_measureReal_apply_of_aemeasurable hsq.aemeasurable measurableSet_Icc, hsq.map_eq]
    exact sqLaw_measureReal_printedBand_gaussianReal_zero_four_lt
  exact ⟨hlt, by linarith,
    measureReal_sq_mem_Icc_sqLowerQuantile_sqUpperQuantile (hHom.hasLaw i) (by norm_num)⟩

/-- Post-break binomial null-law comparison on `twoRegimeProductLaw 1800 800 (gaussianReal 0 4)
(gaussianReal 0 4)` at `α = 1 / 20`: `printedGswQuantileStat` does not follow
`ProbabilityTheory.binomial 1000 (1 - 1 / 20)`, whereas `gswQuantileStat` has exact law
`ProbabilityTheory.binomial 1000 (1 - 1 / 20)`. -/
theorem not_hasLaw_printedGswQuantileStat_binomial_1800_800 :
    let μ := gaussianReal 0 4; let P := twoRegimeProductLaw 1800 800 μ μ
    IsTwoRegimeSample (fun i (ω : Fin 1800 → ℝ) ↦ ω i) 800 μ μ P ∧
      ¬ HasLaw (fun ω ↦ printedGswQuantileStat 800 (by decide) μ (1 / 20) ω)
          (ProbabilityTheory.binomial 1000 ⟨1 - 1 / 20, by norm_num, by norm_num⟩) P ∧
      HasLaw (fun ω ↦ gswQuantileStat 800 (by decide) μ (1 / 20) ω)
        (ProbabilityTheory.binomial 1000 ⟨1 - 1 / 20, by norm_num, by norm_num⟩) P := by
  intro μ P
  let _ : NullSingletonClass μ := noAtoms_gaussianReal_of_pos (by norm_num)
  have hSample := isTwoRegimeSample_twoRegimeProductLaw (n := 1800) (l := 800) (by omega) μ μ
  refine ⟨hSample, fun hBad ↦ ?_,
    hSample.hasLaw_gswQuantileStat_of_forall_cdf_eq (by decide) (fun _ ↦ rfl) (by norm_num)⟩
  have hActual :=
    (isHomogeneousSample_postBreakSample hSample (by decide)).hasLaw_quantileBandCount_Icc
      (sqLowerQuantile μ (1 / 20)) (1 - sqLowerQuantile μ (1 / 20))
  let p₁ : unitInterval := ⟨(sqLaw μ).real (Set.Icc (sqLowerQuantile μ (1 / 20))
    (1 - sqLowerQuantile μ (1 / 20))), measureReal_nonneg, measureReal_le_one⟩
  let p₂ : unitInterval := ⟨1 - 1 / 20, by norm_num, by norm_num⟩
  have hCastEq : Bin(ℝ, 1000, p₁) = Bin(ℝ, 1000, p₂) :=
    congrArg (fun ν : Measure ℕ ↦ ν.map (Nat.cast : ℕ → ℝ))
      (hActual.map_eq.symm.trans hBad.map_eq)
  have hInt1 := ProbabilityTheory.integral_of_hasLaw_binomial (HasLaw.id (μ := Bin(ℝ, 1000, p₁)))
  have hInt2 := ProbabilityTheory.integral_of_hasLaw_binomial (HasLaw.id (μ := Bin(ℝ, 1000, p₂)))
  rw [hCastEq] at hInt1
  have hp_eq : (p₁ : ℝ) * 1000 = (1 - 1 / 20 : ℝ) * 1000 := hInt1.symm.trans hInt2
  linarith [show (p₁ : ℝ) < 1 / 2 from sqLaw_measureReal_printedBand_gaussianReal_zero_four_lt]

end PrintedGswQuantileStat

end Papers.arxiv_1605_08667
